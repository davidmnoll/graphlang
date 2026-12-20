import GraphlangServer.Persist
import GraphlangEngine.Socket
import Graphlang.Mesh.Group
import Graphlang.Mesh.Protocol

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

/-- Runtime cluster configuration read from environment variables. -/
structure Config where
  peers : List UInt16 := []
  quorum : Nat := 1
  secret : String := ""
  prepareTtlMs : Nat := 5000
  place : String := ""
  deriving Inhabited

private def parsePort (raw : String) : Option UInt16 := do
  let s := raw.trimAscii.toString
  if s.isEmpty then none
  else
    let portStr := match s.splitOn ":" with
      | [p] => p
      | [_, p] => p
      | _ => ""
    let n ← portStr.toNat?
    if n > 0 && n < 65536 then some n.toUInt16 else none

def Config.fromEnv : IO Config := do
  let rawPeers := (← IO.getEnv "GRAPHLANG_PEERS").getD ""
  let peers := (rawPeers.splitOn ",").filterMap parsePort
  let total := peers.length + 1
  let defaultQuorum := if peers.isEmpty then 1 else total / 2 + 1
  let quorum := ((← IO.getEnv "GRAPHLANG_QUORUM").bind String.toNat?).getD defaultQuorum
  let secret := (← IO.getEnv "GRAPHLANG_CLUSTER_SECRET").getD ""
  let prepareTtlMs := ((← IO.getEnv "GRAPHLANG_PREPARE_TTL_MS").bind String.toNat?).getD 5000
  let place := ((← IO.getEnv "GRAPHLANG_PLACE").getD "").trimAscii.toString
  return { peers, quorum := max 1 quorum, secret, prepareTtlMs := max 100 prepareTtlMs, place }

/-- Send one `cap/replicate` RPC envelope to a peer over TCP, returning `some answerValue` or
`none` if the peer is unreachable, refused, or timed out. -/
def sendPeerRpc (port : UInt16) (secret op : String) (payload : Json)
    (timeoutMs : Nat := 1500) : IO (Option Json) := do
  let task ← IO.asTask (prio := .dedicated) do
    try
      Async.block do
        let c ← TCP.Socket.Client.mk
        c.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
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

/-- Run `prepare` across all peers in parallel; returns `(preparedPorts, hadConflict)`. -/
def preparePeers (cfg : Config) (entry : ReplicationEntry) : IO (List UInt16 × Bool) := do
  if cfg.peers.isEmpty || cfg.quorum ≤ 1 then return ([], false)
  let payload := toJson entry
  let tasks ← cfg.peers.mapM fun port =>
    IO.asTask (prio := .dedicated) do
      let res ← sendPeerRpc port cfg.secret "prepare" payload 1500
      return (port, res)
  let mut prepared : List UInt16 := []
  let mut conflict := false
  for t in tasks do
    match t.get with
    | .ok (port, some val) =>
      if (val.getObjValAs? Bool "ok").toOption == some true then
        prepared := port :: prepared
      else if (val.getObjValAs? String "reason").toOption == some "conflict" then
        conflict := true
    | _ => pure ()
  return (prepared, conflict)

/-- Send `abort` to peers that prepared a rejected transaction (best-effort, parallel). -/
def abortPeers (cfg : Config) (ports : List UInt16) (sourceId : String) : IO Unit := do
  if ports.isEmpty then return
  let payload := Json.mkObj [("sourceId", toJson sourceId)]
  for port in ports do
    discard <| IO.asTask (prio := .dedicated) do
      discard <| sendPeerRpc port cfg.secret "abort" payload 1000

/-- Send `apply` to all peers in parallel, waiting for completion when `cfg.quorum > 1`. -/
def applyPeers (cfg : Config) (entry : ReplicationEntry) : IO Nat := do
  if cfg.peers.isEmpty then return 1
  let payload := toJson entry
  let tasks ← cfg.peers.mapM fun port =>
    IO.asTask (prio := .dedicated) do
      let res ← sendPeerRpc port cfg.secret "apply" payload 2000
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
def fetchCatchup (cfg : Config) (port : UInt16) (known : Array String) :
    IO (Option (Array ReplicationEntry × List String × List (String × String))) := do
  let payload := Json.mkObj [("known", toJson known)]
  match ← sendPeerRpc port cfg.secret "catchup" payload 2000 with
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
  let tasks ← cfg.peers.mapM fun port =>
    IO.asTask (prio := .dedicated) do
      discard <| sendPeerRpc port cfg.secret "meta" payload 1500
  for t in tasks do
    discard <| pure t.get

/-- Broadcast an ephemeral live capability announcement or withdrawal to all peers. -/
def broadcastPresence (cfg : Config) (action : String) (selfPort : UInt16)
    (path : List String) (owner login : String) (manifest value : Json) : IO Unit := do
  if cfg.peers.isEmpty || selfPort == 0 then return
  let payload := Json.mkObj [
    ("action", toJson action),
    ("port", toJson selfPort.toNat),
    ("path", toJson path),
    ("owner", toJson owner),
    ("login", toJson login),
    ("manifest", manifest),
    ("value", value)]
  let tasks ← cfg.peers.mapM fun port =>
    IO.asTask (prio := .dedicated) do
      discard <| sendPeerRpc port cfg.secret "presence" payload 1000
  for t in tasks do
    discard <| pure t.get

/-- Forward a `cap/<path>` invocation to the peer hosting the live connection-bound handler. -/
def forwardInvoke (cfg : Config) (targetPort : UInt16) (goal : String)
    (path : List String) (args : Json) (callerId callerLogin : String) :
    IO (Except String Json) := do
  let payload := Json.mkObj [
    ("goal", toJson goal),
    ("path", toJson path),
    ("args", args),
    ("callerId", toJson callerId),
    ("callerLogin", toJson callerLogin)]
  match ← sendPeerRpc targetPort cfg.secret "forward" payload 10000 with
  | none => return .error "handler_gone"
  | some val =>
    if (val.getObjValAs? Bool "ok").toOption == some true then
      return .ok ((val.getObjVal? "value").toOption.getD .null)
    else
      return .error ((val.getObjValAs? String "reason").toOption.getD "refused")

/-- Tell every peer this instance's place and port, and learn theirs. -/
def announcePlace (cfg : Config) (selfPlace : String) (selfPort : UInt16) :
    IO (List (String × UInt16)) := do
  if cfg.peers.isEmpty || selfPort == 0 then return []
  let payload := Json.mkObj [("place", toJson selfPlace), ("port", toJson selfPort.toNat)]
  let tasks ← cfg.peers.mapM fun port =>
    IO.asTask (prio := .dedicated) do
      let res ← sendPeerRpc port cfg.secret "hello" payload 1000
      return (port, res)
  let mut discovered : List (String × UInt16) := []
  for t in tasks do
    match t.get with
    | .ok (port, some val) =>
      if let .ok pname := val.getObjValAs? String "place" then
        unless pname.isEmpty do
          discovered := (pname, port) :: discovered
    | _ => pure ()
  return discovered

/-- Have a peer evaluate a box. The box and the caller's portable authority boundary
(`Mesh/Judge.AuthoritySpec`) go as nodes and the value comes back as one; nothing a
connection holds crosses, and authority never widens across hops. -/
def remoteEval (cfg : Config) (targetPort : UInt16)
    (callerId callerLogin : String) (callerAdmin : Bool) (authority : Json)
    (box : Json) (mode : String) :
    IO (Except String Json) := do
  let payload := Json.mkObj [
    ("callerId", toJson callerId),
    ("callerLogin", toJson callerLogin),
    ("callerAdmin", toJson callerAdmin),
    ("authority", authority),
    ("term", box),
    ("mode", toJson mode)]
  match ← sendPeerRpc targetPort cfg.secret "eval_at" payload 10000 with
  | none => return .error "place_unreachable"
  | some val =>
    if (val.getObjValAs? Bool "ok").toOption == some true then
      return .ok ((val.getObjVal? "value").toOption.getD .null)
    else
      return .error ((val.getObjValAs? String "reason").toOption.getD "refused")

end Graphlang.Cluster
