import GraphlangServer.Persist
import GraphlangEngine.Socket
import Graphlang.Mesh.Group
import Graphlang.Mesh.Protocol
import Std.Async.DNS

/-!
# Multi-instance quorum replication & cross-instance subscription sync

Wires `Graphlang.Mesh.Group`'s generalized threshold quorum policy (`n=1, k=1` singleton,
`2k > n` CFT strict majority, `k=n` unanimity) into `graphlang-node`:

- Configured via environment variables (zero overhead when `GRAPHLANG_PEERS` is unset):
  - `GRAPHLANG_PEERS`: comma-separated peer ports (e.g. `55452,55453` or `127.0.0.1:55452`)
  - `GRAPHLANG_QUORUM`: quorum threshold `k` (defaults to `1` when alone, or `(peers+1)/2 + 1`
    CFT majority when peers are configured)
  - `GRAPHLANG_CLUSTER_SECRET`: shared secret authenticating `cap/replicate` peer RPCs
- 2-phase quorum replication (`prepare` → local atomic commit → `apply`) guarantees:
  - Minority partitions fail cleanly with `"no_quorum"` without dirtying local disk;
  - Concurrent cross-replica mutations on the same pool/variable serialize via `expectFacts` +
    quorum intersection (`Mesh.Group.group_quorum_agreement`);
  - Replicated commits carry the chain head (`graphlang.chains`), so client failover retries
    after a leader crash are absorbed as `duplicate` (exactly-once wallet/pool execution);
  - Receiving replicas immediately fan out `sub/<scope>` and `sub/manifest/<prefix>` events to
    their own live subscribers.
-/

namespace Graphlang.Cluster

open Lean PuddingDB Std Async
open Graphlang.Mesh
open Fos.Core.Finite (FNode)

/-- Expected prior value of a durable fact key (for cross-replica pool/variable linearizability). -/
structure ExpectFact where
  key : String
  expected : Option FNode

instance : ToJson ExpectFact where
  toJson ef := Json.mkObj ([("key", (ef.key : Json))] ++
    (match ef.expected with | some n => [("expected", Eval.show_ n)] | none => []))

instance : FromJson ExpectFact where
  fromJson? j := do
    let key ← j.getObjValAs? String "key"
    match j.getObjVal? "expected" with
    | .error _ | .ok .null => return ⟨key, none⟩
    | .ok written => return ⟨key, some (← Eval.nodeOf written)⟩

/-- One commit as it is sent between peers and made again on each: what it writes to what
the instance serves, and the chain head that goes with it. -/
structure ReplicationEntry where
  sourceId : String
  author : String
  message : String
  writes : List Persist.Write := []
  chain : List Persist.Write := []
  expectFacts : Array ExpectFact := #[]

instance : ToJson ReplicationEntry where
  toJson e := Json.mkObj [("sourceId", e.sourceId), ("author", e.author), ("message", e.message),
    ("writes", toJson (e.writes.map Persist.writeJson)), ("chain", toJson (e.chain.map Persist.writeJson)),
    ("expectFacts", toJson e.expectFacts)]

instance : FromJson ReplicationEntry where
  fromJson? j := do
    let writes := fun (key : String) => do
      match j.getObjVal? key with
      | .error _ => pure []
      | .ok ws => (← (fromJson? ws : Except String (List Json))).mapM Persist.writeOfJson
    return { sourceId := ← j.getObjValAs? String "sourceId", author := ← j.getObjValAs? String "author"
             message := ← j.getObjValAs? String "message", writes := ← writes "writes", chain := ← writes "chain"
             expectFacts := (j.getObjValAs? (Array ExpectFact) "expectFacts").toOption.getD #[] }

/-! ### The replication log

Each entry is kept as a node, so that it can be made again on a peer that missed it. -/

def replScope := Persist.ownScope "repl"

private def padSeq (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (10 - min 10 s.length) '0') ++ s

private def writeNode (w : Persist.Write) : FNode :=
  Read.obj ([("scope", Read.ofStr w.place.scope), ("key", w.place.key)] ++
    (match w.node with | some n => [("node", n)] | none => []))

private def writeOfNode (n : FNode) : Option Persist.Write := do
  some ⟨⟨← (Read.get n "scope").bind Read.str?, ← Read.get n "key"⟩, Read.get n "node"⟩

def entryNode (e : ReplicationEntry) : FNode :=
  Read.obj [("sourceId", Read.ofStr e.sourceId), ("author", Read.ofStr e.author), ("message", Read.ofStr e.message),
    ("writes", Read.ofItems (e.writes.map writeNode)), ("chain", Read.ofItems (e.chain.map writeNode)),
    ("expect", Read.ofItems (e.expectFacts.toList.map fun ef =>
      Read.obj ([("key", Read.ofStr ef.key)] ++
        (match ef.expected with | some n => [("expected", n)] | none => []))))]

def entryOf? (n : FNode) : Option ReplicationEntry := do
  let text := fun (k : String) => (Read.get n k).bind Read.str?
  let writes := fun (k : String) => ((Read.get n k).bind Read.items?).bind fun ws => ws.mapM writeOfNode
  let expect ← ((Read.get n "expect").bind Read.items?).bind fun es => es.mapM fun e => do
    some (⟨← (Read.get e "key").bind Read.str?, Read.get e "expected"⟩ : ExpectFact)
  some { sourceId := ← text "sourceId", author := ← text "author", message := ← text "message"
         writes := ← writes "writes", chain := ← writes "chain", expectFacts := expect.toArray }

def keepEntry (kept : Persist.Handler) (index : Nat) (e : ReplicationEntry) : IO Unit :=
  kept.keep ("repl " ++ padSeq index) [Persist.put replScope (padSeq index) (entryNode e)]

def keptEntries (kept : Persist.Handler) : IO (Std.HashSet String × Array ReplicationEntry) := do
  let mut seen : Std.HashSet String := {}
  let mut entries : Array ReplicationEntry := #[]
  for (_, n) in ← kept.named (← kept.head) replScope do
    let some e := entryOf? n | continue
    seen := seen.insert e.sourceId
    entries := entries.push e
  return (seen, entries)

/-- A reachable peer endpoint: IPv4, IPv6, or DNS hostname plus TCP port. -/
structure PeerAddr where
  host : String := "127.0.0.1"
  port : UInt16 := 0
  deriving BEq, DecidableEq, Inhabited, Hashable

def PeerAddr.toString (p : PeerAddr) : String :=
  if p.host.contains ':' then s!"[{p.host}]:{p.port}" else s!"{p.host}:{p.port}"

instance : ToString PeerAddr := ⟨PeerAddr.toString⟩

def PeerAddr.parse? (raw : String) : Option PeerAddr := do
  let s := raw.trimAscii.toString
  if s.isEmpty then none
  else if s.startsWith "[" then
    match (s.drop 1).toString.splitOn "]:" with
    | [host, portStr] =>
      let n ← portStr.toNat?
      if !host.isEmpty && n > 0 && n < 65536 then some ⟨host, n.toUInt16⟩ else none
    | _ => none
  else
    match s.splitOn ":" with
    | [p] =>
      let n ← p.toNat?
      if n > 0 && n < 65536 then some ⟨"127.0.0.1", n.toUInt16⟩ else none
    | [host, p] =>
      let n ← p.toNat?
      let h := if host.isEmpty then "127.0.0.1" else host
      if n > 0 && n < 65536 then some ⟨h, n.toUInt16⟩ else none
    | _ => none

def PeerAddr.resolve (p : PeerAddr) : Async Std.Net.SocketAddress := do
  if let some v4 := Std.Net.IPv4Addr.ofString p.host then
    return .v4 ⟨v4, p.port⟩
  if let some v6 := Std.Net.IPv6Addr.ofString p.host then
    return .v6 ⟨v6, p.port⟩
  let addrs : Array Std.Net.IPAddr ← DNS.getAddrInfo p.host (ToString.toString p.port)
  match addrs.toList with
  | Std.Net.IPAddr.v4 v4 :: _ => return .v4 ⟨v4, p.port⟩
  | Std.Net.IPAddr.v6 v6 :: _ => return .v6 ⟨v6, p.port⟩
  | [] => throw (IO.userError s!"could not resolve peer host '{p.host}'")

/-- Runtime cluster configuration read from environment variables. -/
structure Config where
  peers : List PeerAddr := []
  quorum : Nat := 1
  secret : String := ""
  prepareTtlMs : Nat := 5000
  place : String := ""
  bindHost : String := "127.0.0.1"
  advertiseHost : String := ""
  deriving Inhabited

def Config.fromEnv : IO Config := do
  let rawPeers := (← IO.getEnv "GRAPHLANG_PEERS").getD ""
  let peers := (rawPeers.splitOn ",").filterMap PeerAddr.parse?
  let total := peers.length + 1
  let defaultQuorum := if peers.isEmpty then 1 else total / 2 + 1
  let quorum := ((← IO.getEnv "GRAPHLANG_QUORUM").bind String.toNat?).getD defaultQuorum
  let secret := (← IO.getEnv "GRAPHLANG_CLUSTER_SECRET").getD ""
  let prepareTtlMs := ((← IO.getEnv "GRAPHLANG_PREPARE_TTL_MS").bind String.toNat?).getD 5000
  let place := ((← IO.getEnv "GRAPHLANG_PLACE").getD "").trimAscii.toString
  let bindHost := ((← IO.getEnv "GRAPHLANG_BIND").getD "127.0.0.1").trimAscii.toString
  let advertiseHost := ((← IO.getEnv "GRAPHLANG_ADVERTISE").getD "").trimAscii.toString
  return {
    peers, quorum := max 1 quorum, secret, prepareTtlMs := max 100 prepareTtlMs, place,
    bindHost := if bindHost.isEmpty then "127.0.0.1" else bindHost,
    advertiseHost }

/-- Determine the `PeerAddr` this instance advertises to cluster peers. -/
def Config.selfAddr (cfg : Config) (port : UInt16) : PeerAddr :=
  if !cfg.advertiseHost.isEmpty then
    match PeerAddr.parse? cfg.advertiseHost with
    | some addr => addr
    | none => ⟨cfg.advertiseHost, port⟩
  else if cfg.bindHost == "0.0.0.0" || cfg.bindHost == "::" then
    ⟨"127.0.0.1", port⟩
  else
    ⟨cfg.bindHost, port⟩

/-- Parse `PeerAddr` from a peer RPC payload (accepts `"addr"`, `"host"`+`"port"`, or legacy `"port"`). -/
def peerAddrOfPayload (payload : Json) : Option PeerAddr :=
  if let .ok s := payload.getObjValAs? String "addr" then
    PeerAddr.parse? s
  else
    let port := ((payload.getObjValAs? Nat "port").toOption.getD 0).toUInt16
    if port == 0 then none
    else
      let host := ((payload.getObjValAs? String "host").toOption.getD "127.0.0.1").trimAscii.toString
      some ⟨if host.isEmpty then "127.0.0.1" else host, port⟩

/-- Send one `cap/replicate` RPC envelope to a peer over TCP (IPv4, IPv6, or DNS hostname),
returning `some answerValue` or `none` if the peer is unreachable, refused, or timed out. -/
def sendPeerRpc (peer : PeerAddr) (secret op : String) (payload : Json)
    (timeoutMs : Nat := 1500) : IO (Option Json) := do
  let task ← IO.asTask (prio := .dedicated) do
    try
      Async.block do
        let sockAddr ← peer.resolve
        let c ← TCP.Socket.Client.mk
        c.connect sockAddr
        let body := Json.mkObj [("op", toJson op), ("secret", toJson secret), ("payload", payload)]
        let env := Json.mkObj [
          ("v", (0 : Nat)),
          ("path", toJson (["cap", "replicate"] : List String)),
          ("verb", toJson "goal"),
          ("body", body),
          ("prev", toJson (String.ofList (List.replicate 64 '0'))),
          ("auth", .null)]
        PuddingDB.Socket.writeFrame c env
        let reply ← PuddingDB.Socket.readFrame c (timed := true)
        let kind := ((reply.getObjValAs? (List String) "path").toOption.bind (·.head?)).getD ""
        if kind == "answer" then
          let val := ((reply.getObjVal? "body").toOption.bind fun b => (b.getObjVal? "value").toOption).getD .null
          return some val
        return none
    catch _ =>
      return none
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if ← IO.hasFinished task then
      match task.get with
      | .ok res => return res
      | .error _ => return none
    if (← IO.monoMsNow) ≥ deadline then
      return none
    IO.sleep 10

/-- Run `prepare` across all peers in parallel; returns `(preparedPeers, hadConflict)`. -/
def preparePeers (cfg : Config) (entry : ReplicationEntry) : IO (List PeerAddr × Bool) := do
  if cfg.peers.isEmpty || cfg.quorum ≤ 1 then return ([], false)
  let payload := toJson entry
  let tasks ← cfg.peers.mapM fun peer =>
    IO.asTask (prio := .dedicated) do
      let res ← sendPeerRpc peer cfg.secret "prepare" payload 1500
      return (peer, res)
  let mut prepared : List PeerAddr := []
  let mut conflict := false
  for t in tasks do
    match t.get with
    | .ok (peer, some val) =>
      if (val.getObjValAs? Bool "ok").toOption == some true then
        prepared := peer :: prepared
      else if (val.getObjValAs? String "reason").toOption == some "conflict" then
        conflict := true
    | _ => pure ()
  return (prepared, conflict)

/-- Send `abort` to peers that prepared a rejected transaction (best-effort, parallel). -/
def abortPeers (cfg : Config) (peers : List PeerAddr) (sourceId : String) : IO Unit := do
  if peers.isEmpty then return
  let payload := Json.mkObj [("sourceId", toJson sourceId)]
  for peer in peers do
    discard <| IO.asTask (prio := .dedicated) do
      discard <| sendPeerRpc peer cfg.secret "abort" payload 1000

/-- Send `apply` to all peers in parallel, waiting for completion when `cfg.quorum > 1`. -/
def applyPeers (cfg : Config) (entry : ReplicationEntry) : IO Nat := do
  if cfg.peers.isEmpty then return 1
  let payload := toJson entry
  let tasks ← cfg.peers.mapM fun peer =>
    IO.asTask (prio := .dedicated) do
      let res ← sendPeerRpc peer cfg.secret "apply" payload 2000
      return match res with
        | some val => (val.getObjValAs? Bool "ok").toOption == some true
        | none => false
  if cfg.quorum ≤ 1 then return 1
  let mut acks := 1
  for t in tasks do
    if let .ok true := t.get then
      acks := acks + 1
  return acks

/-- Fetch missed `ReplicationEntry`s, plus replicated `revoked` and `issued` delegation state,
from a peer. -/
def fetchCatchup (cfg : Config) (peer : PeerAddr) (known : Array String) :
    IO (Option (Array ReplicationEntry × List String × List (String × String))) := do
  let payload := Json.mkObj [("known", toJson known)]
  match ← sendPeerRpc peer cfg.secret "catchup" payload 2000 with
  | some val =>
    let entries := (val.getObjValAs? (Array ReplicationEntry) "entries").toOption.getD #[]
    let revoked := (val.getObjValAs? (List String) "revoked").toOption.getD []
    let issued := (val.getObjValAs? (List (String × String)) "issued").toOption.getD []
    return some (entries, revoked, issued)
  | none => return none

/-- Broadcast a delegation issuance or revocation (`kind = "issue" | "revoke"`) to all peers. -/
def broadcastMeta (cfg : Config) (kind id owner : String) : IO Unit := do
  if cfg.peers.isEmpty then return
  let payload := Json.mkObj [("kind", toJson kind), ("id", toJson id), ("owner", toJson owner)]
  let tasks ← cfg.peers.mapM fun peer =>
    IO.asTask (prio := .dedicated) do
      discard <| sendPeerRpc peer cfg.secret "meta" payload 1500
  for t in tasks do
    discard <| pure t.get

/-- Broadcast an ephemeral live capability announcement or withdrawal to all peers. -/
def broadcastPresence (cfg : Config) (action : String) (selfAddr : PeerAddr)
    (path : List String) (owner login : String) (manifest value : Json) : IO Unit := do
  if cfg.peers.isEmpty || selfAddr.port == 0 then return
  let payload := Json.mkObj [
    ("action", toJson action),
    ("addr", toJson selfAddr.toString),
    ("host", toJson selfAddr.host),
    ("port", toJson selfAddr.port.toNat),
    ("path", toJson path),
    ("owner", toJson owner),
    ("login", toJson login),
    ("manifest", manifest),
    ("value", value)]
  let tasks ← cfg.peers.mapM fun peer =>
    IO.asTask (prio := .dedicated) do
      discard <| sendPeerRpc peer cfg.secret "presence" payload 1000
  for t in tasks do
    discard <| pure t.get

/-- Forward a `cap/<path>` invocation to the peer hosting the live connection-bound handler. -/
def forwardInvoke (cfg : Config) (targetPeer : PeerAddr) (goal : String)
    (path : List String) (args : Json) (callerId callerLogin : String) :
    IO (Except String Json) := do
  let payload := Json.mkObj [
    ("goal", toJson goal),
    ("path", toJson path),
    ("args", args),
    ("callerId", toJson callerId),
    ("callerLogin", toJson callerLogin)]
  match ← sendPeerRpc targetPeer cfg.secret "forward" payload 10000 with
  | none => return .error "handler_gone"
  | some val =>
    if (val.getObjValAs? Bool "ok").toOption == some true then
      return .ok ((val.getObjVal? "value").toOption.getD .null)
    else
      return .error ((val.getObjValAs? String "reason").toOption.getD "refused")

/-- Tell every peer this instance's place and reachable address, and learn theirs. -/
def announcePlace (cfg : Config) (selfPlace : String) (selfAddr : PeerAddr) :
    IO (List (String × PeerAddr)) := do
  if cfg.peers.isEmpty || selfAddr.port == 0 then return []
  let payload := Json.mkObj [
    ("place", toJson selfPlace),
    ("addr", toJson selfAddr.toString),
    ("host", toJson selfAddr.host),
    ("port", toJson selfAddr.port.toNat)]
  let tasks ← cfg.peers.mapM fun peer =>
    IO.asTask (prio := .dedicated) do
      let res ← sendPeerRpc peer cfg.secret "hello" payload 1000
      return (peer, res)
  let mut discovered : List (String × PeerAddr) := []
  for t in tasks do
    match t.get with
    | .ok (peer, some val) =>
      if let .ok pname := val.getObjValAs? String "place" then
        unless pname.isEmpty do
          let resolved := (peerAddrOfPayload val).getD peer
          discovered := (pname, resolved) :: discovered
    | _ => pure ()
  return discovered

/-- Have a peer evaluate a box. Returns BOTH the evaluated value and the replica's store
commit version (`commit`) so quorum boxes (`place: {"quorum": k}`) require agreement on a
consistent version as well as the returned value. -/
def remoteEval (cfg : Config) (targetPeer : PeerAddr)
    (callerId callerLogin : String) (callerAdmin : Bool) (authority : Json)
    (box : Json) (mode : String) :
    IO (Except String (Json × String)) := do
  let payload := Json.mkObj [
    ("callerId", toJson callerId),
    ("callerLogin", toJson callerLogin),
    ("callerAdmin", toJson callerAdmin),
    ("authority", authority),
    ("term", box),
    ("mode", toJson mode)]
  match ← sendPeerRpc targetPeer cfg.secret "eval_at" payload 10000 with
  | none => return .error "place_unreachable"
  | some val =>
    if (val.getObjValAs? Bool "ok").toOption == some true then
      let v := (val.getObjVal? "value").toOption.getD .null
      let commit := (val.getObjValAs? String "commit").toOption.getD Persist.emptyId
      return .ok (v, commit)
    else
      return .error ((val.getObjValAs? String "reason").toOption.getD "refused")

end Graphlang.Cluster
