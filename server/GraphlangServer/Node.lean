import GraphlangServer.QueryStream
import GraphlangServer.QueryFrontends
import GraphlangServer.Service
import GraphlangServer.Eval
import GraphlangServer.DepCheck
import GraphlangServer.Judge
import GraphlangServer.Wire
import GraphlangServer.Cluster
import GraphlangServer.Persist
import GraphlangEngine.Rows
import GraphlangAccounts.Tokens
import Graphlang.Mesh.Protocol
import Graphlang.Mesh.Inclusion
import Graphlang.Mesh.Lookup
import Graphlang.Mesh.Goal
import Graphlang.Mesh.Linear
import Graphlang.Mesh.Ready
import Graphlang.Mesh.Role
import Graphlang.Mesh.Effect
import Graphlang.Mesh.Contract
import Graphlang.Mesh.Lease
import Graphlang.Mesh.Transaction
import Graphlang.Mesh.Compensation
import Graphlang.Mesh.Journal

/-!
# A graphlang instance

A server that speaks the protocol of `docs/protocol.md` over the engine. Every message is
an envelope, and what is done with it is decided by the receiver proved in
`Graphlang.Mesh.Protocol` (`receive`): the grant is checked, then the message is admitted to
its writer's chain for that path, and only a delivered message is acted on.

What version 0 of the instance does, and does not:

- `auth` is a session or grant token of the instance's account authority (`accounts/`), whose
  limits become the token's caveat (`Limits.caveat`), or a signed delegation chain
  (`docs/protocol.md` section 4): rooted in an account's Ed25519 key, each step signed by
  the key the step before delegated to, each adding a caveat, an id and optionally an
  expiry, with the message itself signed by the last key (`sig`). The chain's ids and
  caveats are the `chain` and `caveats` of the proved `Token`, and revoked ids are kept.
  Messages under a session token are not signed, so the instance listens on the loopback
  address only.
- Sessions: `cap/login` and `cap/register` are the only messages accepted without a token;
  `cap/session` says who a token is; `revoke/` ends it.
- `store/<scope>` queries, `commit/<scope>` commits, `node/<keys…>` fetches rows by walking
  keys down from a commit, `grant/` makes a narrower token.
- `sub/<scope>` subscribes: one answer now, then one for every commit made through this
  instance that touches the scope, until the subscriber sends `end` or disconnects.
- Capabilities: a proof on `manifest/<name…>` states a fact about `cap/<name…>`: its
  manifest, its value, or its withdrawal. With a manifest, the sending connection becomes
  the handler. A goal on `cap/<name…>` is passed to that connection, and the `answer`, `end`
  and `refuse` proofs it sends back are passed to the asker.
- Manifests: `mode: "linear"` means each invocation is answered exactly once
  (`Mesh.discharge`); `readOnly` refuses invocations; `requires` lists capabilities that must
  be ready for this one to be ready (`Mesh.readyWithin`), relative to this one or, with a
  leading `/`, absolute. A capability that is not ready refuses invocations and says what
  is missing. A goal on `manifest/<name…>` inspects; `sub/manifest/<prefix…>` follows changes.
  When a connection goes, the facts it handled are withdrawn.
- Roles (`Mesh/Role`): an administrator states a role at `manifest/role/<name>` with a value
  of `{grants, exports, obligations}`, and attaches an account to it at
  `manifest/attach/<scope>/<role>/<instance>/<login>`. Beyond administrators, a capability
  may be invoked by its owner, by anyone if its manifest's `grants` has `"*"`, and by
  accounts whose role grants its path or is named in its manifest. A fact may be stated
  under one's own login, where one's role exports, or below a capability one owns whose
  manifest `exports` it. The instance keeps `<scope>/role/<role>/<instance>/ready` itself.
- A capability is an effect (`Mesh/Effect`). A variable is one bound with the instance as
  its handler, by a manifest with `variable: true`: a goal on it answers its value, and a
  goal with `{"set": v}` replaces it (`Mesh.cell`). A name nothing is bound to has no
  handler; a goal on it is refused as `unbound`, the way a reference to an unbound variable
  is an error (`Mesh.Handler.invoke_unhandled`).
- Evaluation: a goal on `cap/eval` with `{"term": …}` evaluates the term as a node, by
  fos's evaluator, among the variables the asker can see. Each reference to a variable is
  taken to its value by the kernel's own rules (`Mesh.Data.ref_steps`). A reference to a
  name nothing is bound to is refused as `unbound`. A reference to a capability a
  connection answers for is asked of that connection, and the evaluation is continued with
  its answer in the reference's place.
- Contracts: a manifest's `inputs` and `outcomes` are telescopes of fields
  `[name, type, …names of earlier fields it is about]`. An invocation's arguments must
  inhabit the inputs or it is refused before reaching the handler, and an answer must
  inhabit the outcomes, given those arguments, or the asker is told the contract was broken
  (`Mesh.validate`).
- Pools: a variable whose manifest has `pool: true` holds an amount. Goals on it deposit,
  reserve (answering a lease), and consume or release a lease (`Mesh.Pool`). A reservation
  may carry `seconds`, after which it is released.
- A subscription given a cursor is first sent one answer for each commit since then that
  changed the scope.
- Transactions: a goal on `cap/transaction` names what it expects variables to hold and
  what it writes, to variables and optionally to the store. If everything expected is so,
  all of it is written in one commit; otherwise nothing is (`Mesh.Tx.run`). Capability
  messages are acted on one at a time, so nothing changes between the check and the write.
- Open transactions: `cap/transaction/open` answers an id. A transaction is a line of real
  commits starting at the commit it was opened at, which the current version does not move
  to until it closes. Store commits, variable writes and one-shot transactions that carry
  `"in": id` are made on that line, each checked and merged against the end of it when it
  is made, so a conflict is reported there and then. Reads that carry `"in"` are ordinary
  reads at the end of the line: every query, pointer read, graph walk and evaluation.
  `close` makes one commit of everything that differs between the line's start and its end
  (what `Mesh.Change.squash` describes), on the transaction it was opened in if there is
  one, and otherwise on the store. `abort` drops it and anything opened inside it. Open
  transactions are kept with what the instance keeps for itself.
- Effects in transactions: an invocation that carries `"in"` is journaled before its
  handler is asked, and a pool reservation that carries `"in"` belongs to the transaction.
  `close` settles each lease the way the transaction said (it must say, once) and drops the
  journal. `abort` releases the leases and reverses each effect by asking the capability
  its manifest names as `undo`; what cannot be reversed is declared at
  `cap/<login>/owed/<goal>`, with no handler, until it is discharged
  (`Mesh/Compensation`).
- Closing is a merge request. If what it closes into has moved on since the transaction
  was opened, that is merged into the transaction first: each change that merges cleanly
  is carried over, and each that conflicts is held. With anything held the close is refused
  as `conflict`, listing them, and the transaction cannot close until each is resolved
  (`cap/transaction/resolve`, taking `mine` or `theirs`).
- Nothing is visible by default. A capability can be inspected, listed, followed and read
  only by an account that may invoke it, may state it, is in the role instance it is under,
  or whose role lists it under `views`. To anyone else it does not exist, and readiness
  reports leave out requirements the asker cannot see.
- Groups are the account authority's (pudding's): a name and its members, changed only by
  the members' agreement. `cap/group/…` creates, proposes, approves, declines, leaves and
  lists. A group's name is a namespace its members may state capabilities under, as it is
  for pages. A role may be attached to a group in place of an account; every member then
  holds it for as long as they are members.
- What is known about a capability is nodes: its manifest and its value are written by
  `Mesh.Data.enc` and read by `Mesh/Read`. JSON is how they are written on the wire.
- Variables (which include roles and attachments) are kept in the store as their rows, in
  the scope `graphlang.facts`, and are there again after a restart.
- Everything kept is nodes at places, kept through the capability to persist (`Persist`)
  and nothing else. An instance holds two: one for what it serves (variables, and what is
  committed to scopes) and one for what it keeps for itself (chains, open transactions and
  their journals, delegations, the replication log). A record of the query languages is
  data, so a node; a query reads the records among the nodes it may see.
- Every message is answered on its connection by zero or more `answer` envelopes and then
  one `end` or `refuse`, each naming the message's hash as `goal`. A subscription stays
  open, and an invocation is answered when its handler answers.
- The chain head of a message that changes something is kept with what the message writes,
  so a message resent after a restart is still absorbed. Chains for reads and logins are
  kept in memory only.
-/

namespace Graphlang.Node
open Lean Graphlang.Mesh PuddingDB PuddingDB.Log
open Fos.Core.Finite (FNode)

def tags : List (String × Tag) :=
  [("store", .store), ("sub", .sub), ("commit", .commit), ("node", .node), ("cap", .cap),
   ("manifest", .manifest), ("grant", .grant), ("revoke", .revoke), ("answer", .answer),
   ("end", .finish), ("refuse", .refuse)]

def tagName (t : Tag) : String := ((tags.find? (·.2 == t)).map (·.1)).getD ""

/-- The account authority's name for the operation behind each tag. -/
def opName : Tag → String
  | .store | .sub => "query"
  | .commit => "commit"
  | .node => "read"
  | t => tagName t

def parsePath : List String → Path String
  | [] => []
  | s :: rest => (match tags.lookup s with | some t => .tag t | none => .key s) :: rest.map .key

def pathStrings (p : Path String) : List String :=
  p.map fun | .tag t => tagName t | .key k => k

def keysOf (p : Path String) : List String := p.filterMap fun | .key k => some k | .tag _ => none

def verbName : Verb → String | .goal => "goal" | .proof => "proof"

def hashOf (bytes : ByteArray) : String := "sha256:" ++ Persist.hexId (Merkle.sha256 bytes)

/-- The head of a chain nothing has been written to. -/
def genesis : String := hashOf .empty

private def hex4 (n : Nat) : String :=
  String.ofList ([n / 4096, n % 4096 / 256, n % 256 / 16, n % 16].map Nat.digitChar)

/-- A string as RFC 8785 writes it: the short escapes, `\u00xx` for other control
characters, everything else as itself. -/
def canonicalString (s : String) : String :=
  s.foldl (init := "\"") (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c == '\r' then acc ++ "\\r"
    else if c == '\t' then acc ++ "\\t"
    else if c.toNat == 8 then acc ++ "\\b"
    else if c.toNat == 12 then acc ++ "\\f"
    else if c.toNat < 32 then acc ++ "\\u" ++ hex4 c.toNat
    else acc.push c) ++ "\""

/-- The canonical form that is hashed: keys sorted by code point, no whitespace, strings as
`canonicalString`. Whole numbers are written plainly. This is RFC 8785 except that keys are
ordered by code point and not UTF-16 unit, and fractional numbers are written as Lean
writes them; bodies that need exact agreement across languages should avoid fractions. -/
partial def canonical : Lean.Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => canonicalString s
  | .arr xs => "[" ++ ",".intercalate (xs.toList.map canonical) ++ "]"
  | .obj kvs =>
    let fields := kvs.toList.toArray.qsort (fun a b => a.1 < b.1)
    "{" ++ ",".intercalate (fields.toList.map fun (k, v) => canonicalString k ++ ":" ++ canonical v) ++ "}"

/-- A message's identity: the hash of its canonical form, without `sig`. -/
def messageHash (path : List String) (verb : String) (body : Lean.Json) (prev : String) (auth : Lean.Json) : String :=
  hashOf (canonical (Lean.Json.mkObj [("v", (0 : Nat)), ("path", toJson path), ("verb", verb), ("body", body),
    ("prev", prev), ("auth", auth)])).toUTF8

abbrev Letter := Envelope String String Lean.Json
abbrev Chains := IO.Ref (Std.HashMap String (ChainState String))

/-- One connection: a number, and the queue of what is to be written to it. Only one task
writes to the socket, so answers and pushed messages never interleave inside a frame. -/
structure Conn where
  id : Nat
  out : Std.CloseableChannel Lean.Json

def Conn.push (c : Conn) (j : Lean.Json) : IO Unit := discard <| c.out.trySend j

/-- What is known about a capability: its manifest, its current value, who stated it, and
the connection that answers goals on it, if one does. The manifest and the value are nodes
(`Mesh/Data`), read by `Mesh/Read`. JSON is only how they are written on the wire. -/
structure Fact where
  path : List String
  manifest : FNode
  value : FNode
  owner : String
  login : String
  conn : Option Conn
  ready : Bool := false
  /-- If hosted on a cluster peer rather than a local connection, the peer's reachable address. -/
  remotePeer : Option Cluster.PeerAddr := none

def Fact.isOnline (f : Fact) : Bool := f.conn.isSome || f.remotePeer.isSome

/-- What its manifest says. -/
def Fact.says (f : Fact) : Read.Manifest := Read.Manifest.read f.manifest

/-- An invocation waiting for its handler. A linear one is closed by its first answer. -/
structure Pending where
  asker : Conn
  askerPath : List String
  handlerPath : Option (List String) := none
  handler : Nat
  linear : Bool
  closed : Bool := false
  /-- What the arguments bound, and the fields every answer must then inhabit. -/
  contract : Option (Graphlang.Mesh.Env × List Field) := none
  /-- Optional dependent modal outcome type (`MDep.check`) and call frame stack checked before
  any handler answer reaches the asker or resumes a continuation. -/
  depOutcome : Option (Option DepCheck.Spec × List Fos.Core.Finite.FNode) := none
  /-- The linear goals the asker has put on the stream, if it counts answers: one for each
  answer asked for, discharged by the answer passed on (`Credit`). -/
  credit : Option Graphlang.Mesh.Credit := none
  /-- Where the handler is told of more credit, and that the asker has had enough. -/
  handlerConn : Option Conn := none
  /-- The open transaction it was asked for in, whose journal has it. -/
  tx : Option String := none

/-- Someone following the facts under a prefix. Who they are is kept, so that each change
is shown to them only if they may see it then. -/
structure FactSub where
  id : String
  login : String
  admin : Bool
  permits : List String → Bool
  goal : String
  pre : List String
  conn : Conn
  path : List String

structure Sub where
  goal : String
  scope : String
  token : String
  conn : Conn
  path : List String
  chain : List String
  expires : List Nat

/-- A write an open transaction could not merge when it last tried to close: what it
would write, and what is there now. -/
structure Conflict where
  mine : Persist.Write
  theirs : Option FNode := none

def Conflict.scope (c : Conflict) : String := c.mine.place.scope
/-- The name written to, if the place is a name and not a member of the scope's set. -/
def Conflict.name (c : Conflict) : Option String := Read.str? c.mine.place.key

def Conflict.shown (c : Conflict) : Lean.Json :=
  Lean.Json.mkObj ([("scope", (c.scope : Lean.Json))] ++
    (match c.name with
      | some name => [("name", (name : Lean.Json)), ("theirs", (c.theirs.map Persist.heldJson).getD .null)]
      | none => []) ++ [("mine", Persist.wireOfWrites "" "" [c.mine])])

def Conflict.kept (c : Conflict) : FNode :=
  Read.obj ([("scope", Read.ofStr c.scope), ("key", c.mine.place.key)] ++
    (match c.mine.node with | some n => [("node", n)] | none => []) ++
    (match c.theirs with | some n => [("theirs", n)] | none => []))

def Conflict.ofKept (n : FNode) : Option Conflict := do
  some { mine := ⟨⟨← (Read.get n "scope").bind Read.str?, ← Read.get n "key"⟩, Read.get n "node"⟩
         theirs := Read.get n "theirs" }

/-- A transaction that is open: a line of commits from `base` to `tip`. -/
structure OpenTx where
  id : String
  owner : String
  /-- The transaction it was opened in, if any. Closing goes there. -/
  parent : Option String
  /-- The version it was opened at. -/
  base : String
  /-- The last commit made inside it, or the base if none has been. -/
  tip : String
  commits : Nat := 0
  /-- What could not be merged when it last tried to close. It cannot close until these are
  resolved. -/
  conflicts : List Conflict := []

def OpenTx.kept (t : OpenTx) : FNode :=
  Read.obj ([("id", Read.ofStr t.id), ("owner", Read.ofStr t.owner), ("base", Read.ofStr t.base),
    ("tip", Read.ofStr t.tip),
    ("commits", Read.ofNat t.commits), ("conflicts", Read.ofItems (t.conflicts.map Conflict.kept))] ++
    (match t.parent with | some parent => [("parent", Read.ofStr parent)] | none => []))

def OpenTx.ofKept (n : FNode) : Option OpenTx := do
  let text := fun (k : String) => (Read.get n k).bind Read.str?
  let count := fun (k : String) => (Read.get n k).bind Read.nat?
  return { id := ← text "id", owner := ← text "owner", parent := text "parent"
           base := ← text "base", tip := ← text "tip"
           commits := (count "commits").getD 0
           conflicts := (((Read.get n "conflicts").bind Read.items?).getD []).filterMap Conflict.ofKept }

structure QueryDemand where
  owner : Nat
  path : List String
  caller : String
  credits : Std.Mutex Nat
  wake : Std.Condvar

private def QueryDemand.spend (d : QueryDemand) (cancel : IO.Ref Bool) : IO Bool := do
  d.credits.atomicallyOnce d.wake (do return (← cancel.get) || (← get) != 0) do
    if ← cancel.get then return false
    modify (· - 1)
    return true

private def QueryDemand.grant (d : QueryDemand) (more : Nat) : IO Unit := do
  d.credits.atomically (m := IO) (modify (· + more))
  d.wake.notifyOne

structure Instance where
  root : System.FilePath
  chains : Chains
  chainSeqs : IO.Ref (Std.HashMap String Nat)
  /-- The capability to keep what the instance knows for itself (`Persist`). -/
  kept : Persist.Handler
  /-- The same capability, for what the instance serves: variables, and what is committed. -/
  store : Persist.Handler
  facts : IO.Ref (Std.HashMap String Fact)
  factSubs : IO.Ref (Array FactSub)
  pending : IO.Ref (Std.HashMap String Pending)
  /-- Linear invocations not yet answered, as `Mesh.discharge` keeps them. -/
  board : IO.Ref (Board String Unit)
  subs : IO.Ref (Array Sub)
  /-- Sessions the instance holds to act as an account whose delegation it has verified. -/
  sessions : IO.Ref (Std.HashMap String (String × Int))
  /-- Delegation steps that have been revoked, and who issued each first step. -/
  revoked : IO.Ref (List String)
  issued : IO.Ref (Std.HashMap String String)
  /-- Held while a capability message is acted on, so they are acted on one at a time. -/
  turn : Std.Mutex Unit
  /-- Transactions that have been opened and not yet closed or aborted. -/
  txs : IO.Ref (Std.HashMap String OpenTx)
  /-- Cluster replication config (`GRAPHLANG_PEERS`, `GRAPHLANG_QUORUM`, `GRAPHLANG_CLUSTER_SECRET`). -/
  cluster : Cluster.Config
  /-- Reachable address (`host:port`) this instance advertises (port 0 until `serve` binds). -/
  selfAddr : IO.Ref Cluster.PeerAddr
  /-- Spatial place name of this instance (`GRAPHLANG_PLACE`, or `node:<port>`). -/
  selfPlace : IO.Ref String
  /-- The reachable `host:port` of each peer, by its place name, as the peers have said. -/
  peerPlaces : IO.Ref (Std.HashMap String Cluster.PeerAddr)
  /-- Replication entries already applied on this node (for idempotency and catchup). -/
  replicated : IO.Ref (Std.HashSet String)
  replLog : IO.Ref (Array Cluster.ReplicationEntry)
  /-- In-flight 2-phase `prepare` locks (`factKey -> (sourceId, expiresAtMs)`). -/
  preparedLocks : IO.Ref (Std.HashMap String (String × Nat))
  /-- Separate lock for applying incoming peer replications (never deadlocks with `turn`). -/
  replTurn : Std.Mutex Unit
  /-- What each open transaction has done that an abort must reverse: the effects asked for
  in it and the leases reserved in it, newest first (`Mesh/Compensation`). -/
  journals : IO.Ref (Std.HashMap String (List Journal.Entry))
  /-- Held while a journal is changed and kept. Answers arrive off the turn. -/
  journalTurn : Std.Mutex Unit
  /-- Obligations being discharged now, so that none is discharged twice at once. -/
  discharging : IO.Ref (List String)
  /-- Last attempt timestamp (monotonic ms) per owed obligation, for per-obligation retry backoff. -/
  lastRetry : IO.Ref (Std.HashMap String Nat)
  /-- Cancellation flags for active streaming store queries and streaming `cap/eval` continuations. -/
  streamCancels : IO.Ref (Std.HashMap String (Nat × IO.Ref Bool))
  queryDemand : IO.Ref (Std.HashMap String QueryDemand)

/-! ### What the instance keeps for itself

Each of these is a node at a place, kept through `inst.kept` and nothing else. -/

def chainsScope := Persist.ownScope "chains"
def delegationsScope := Persist.ownScope "delegations"
def txsScope := Persist.ownScope "transactions"
def journalScope := Persist.ownScope "journals"

/-- How many hashes a chain remembers. An older resend is then reported as diverged and not
as a duplicate; neither changes anything. -/
def seenLimit := 64

/-- Reads and logins leave nothing that a resend could repeat or that is worth keeping. -/
def durablePath : List String → Bool
  | "store" :: _ | "node" :: _ | "sub" :: _ => false
  | "modules" :: "query" :: "store" :: _ | "modules" :: "subscribe" :: _ => false
  | ["cap", "login"] | ["cap", "register"] | ["cap", "session"] | ["cap", "ping"] | ["cap", "replicate"] => false
  | _ => true

def chainKey (writer : Nat) (path : List String) : String :=
  (if durablePath path then "d\n" else "m\n") ++ toString writer ++ "\n" ++ canonical (toJson path)

def chainKept (st : ChainState String) (seq : Nat) : FNode :=
  Read.obj [("head", Read.ofStr st.head), ("seen", Read.ofStrs st.seen), ("seq", Read.ofNat seq)]

def chainOfKept (n : FNode) : Option (ChainState String × Nat) := do
  let head ← (Read.get n "head").bind Read.str?
  let seen ← (Read.get n "seen").bind Read.strs?
  return (⟨head, seen⟩, ((Read.get n "seq").bind Read.nat?).getD 0)

/-- The chain head to be kept for the message being acted on. Whatever it writes, it writes
this with it, so that the message is not acted on twice if the instance stops in between. -/
structure ChainCommit where
  writes : List Persist.Write
  committed : IO.Ref Bool

def ChainCommit.none : IO ChainCommit := return ⟨[], ← IO.mkRef true⟩
def ChainCommit.mark (cc : ChainCommit) : IO Unit := cc.committed.set true

/-- Chains are kept with the instance's own state, and also in the served store when a
message's commit there carried its chain head. The later of the two stands. -/
def loadChains (store kept : Persist.Handler) :
    IO (Std.HashMap String (ChainState String) × Std.HashMap String Nat) := do
  let mut chains : Std.HashMap String (ChainState String) := {}
  let mut seqs : Std.HashMap String Nat := {}
  let served ← store.under chainsScope
  for (preferTie, found) in [(false, ← kept.under chainsScope), (true, served)] do
    for (k, n) in found do
      if let some (st, seq) := chainOfKept n then
        let take := match seqs[k]? with
          | none => true
          | some prevSeq => if preferTie then seq ≥ prevSeq else seq > prevSeq
        if take then
          chains := chains.insert k st
          seqs := seqs.insert k seq
  return (chains, seqs)

def loadTxs (kept : Persist.Handler) : IO (Std.HashMap String OpenTx) := do
  return (← kept.under txsScope).foldl (init := {}) fun m (_, n) =>
    match OpenTx.ofKept n with
    | some t => m.insert t.id t
    | none => m

def loadJournals (kept : Persist.Handler) : IO (Std.HashMap String (List Journal.Entry)) := do
  return (← kept.under journalScope).foldl (init := {}) fun m (tx, n) =>
    match Journal.decAll n with
    | some entries => m.insert tx entries
    | none => m

def loadDelegations (kept : Persist.Handler) : IO (List String × List (String × String)) := do
  let mut revoked : List String := []
  let mut issued : List (String × String) := []
  for (name, n) in ← kept.under delegationsScope do
    let some text := Read.str? n | continue
    if name.startsWith "revoked/" then
      unless revoked.contains text do revoked := text :: revoked
    else if name.startsWith "issued/" then
      issued := ((name.drop 7).toString, text) :: issued
  return (revoked, issued)

def Instance.new (root : System.FilePath) : IO Instance := do
  let kept ← Persist.graph (Persist.ownPath root)
  let store ← Persist.graph (Persist.storePath root)
  let (chains, seqs) ← loadChains store kept
  let (revoked, issued) ← loadDelegations kept
  let (replSeen, replEntries) ← Cluster.keptEntries kept
  let cluster ← Cluster.Config.fromEnv
  return ⟨root, ← IO.mkRef chains, ← IO.mkRef seqs, kept, store, ← IO.mkRef {}, ← IO.mkRef #[],
    ← IO.mkRef {}, ← IO.mkRef ⟨[], []⟩, ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef revoked,
    ← IO.mkRef (issued.foldl (fun m (k, v) => m.insert k v) {}), ← Std.Mutex.new (),
    ← IO.mkRef (← loadTxs kept), cluster, ← IO.mkRef ⟨"127.0.0.1", 0⟩, ← IO.mkRef cluster.place, ← IO.mkRef {},
    ← IO.mkRef replSeen, ← IO.mkRef replEntries,
    ← IO.mkRef {}, ← Std.Mutex.new (),
    ← IO.mkRef (← loadJournals kept), ← Std.Mutex.new (), ← IO.mkRef [], ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef {}⟩

/-! ### Rights -/

def reservedCaps : List String := ["login", "register", "session", "ping", "replicate", "group", "eval", "delegate", "transaction", "persist"]

/-- What an account may send, before its token's caveats. Which places a commit may change
is decided when the commit is made, from the transaction itself. A capability may be
invoked or declared as `mayInvoke` and `mayDeclare` say; those are worked out from roles
and manifests as they stand when the message arrives. -/
def baseRight (connect admin : Bool) (visible : String → Bool)
    (mayInvoke mayDeclare maySee : List String → Bool) : Right String → Bool
  | (.tag .store :: .key scope :: _, .goal) => connect && visible scope
  | (.tag .store :: _, .goal) => connect
  | (.tag .sub :: .key "manifest" :: _, .goal) => connect
  | (.tag .sub :: .key scope :: _, .goal) => connect && visible scope
  | (.tag .commit :: _, .goal) => connect
  | (.tag .node :: _, .goal) => connect && admin
  -- Reading a variable needs only sight of it; `act` asks for more before anything else.
  | (.tag .cap :: rest, .goal) => connect && (mayInvoke (keysOf rest) || maySee (keysOf rest))
  | (.tag .manifest :: rest, .proof) => connect && mayDeclare (keysOf rest)
  | (.tag .manifest :: _, .goal) => connect
  | (.tag .grant :: _, .proof) => connect
  | (.tag .revoke :: _, .proof) => connect
  | (.tag .answer :: _, .proof) => connect
  | (.tag .finish :: _, .proof) => connect
  | (.tag .refuse :: _, .proof) => connect
  | _ => false

/-- Without a token, only logging in and registering. -/
def anonymousRight : Right String → Bool
  | ([.tag .cap, .key "login"], .goal) => true
  | ([.tag .cap, .key "register"], .goal) => true
  | _ => false

/-- One run of the proved receiver, on the one chain the message belongs to. By
`receive_frame` no other chain changes, so only this one is read and written back. -/
def admitOne (base : Nat → Right String → Bool) (revoked : Nat → Bool) (hash : Letter → String)
    (st : ChainState String) (e : Letter) : ChainState String × Result :=
  let rc : Receiver String String := ⟨fun k => if k = e.key then st else ⟨genesis, []⟩⟩
  let r := receive base revoked hash rc e
  let st' := r.1.chains e.key
  (⟨st'.head, st'.seen.take seenLimit⟩, r.2)

/-! ### What the instance sends -/

/-- An envelope from the instance itself, on its own chain for that path. -/
def Instance.envelope (inst : Instance) (path : List String) (verb : String) (body : Lean.Json) :
    IO Lean.Json := do
  let key := "i\n" ++ canonical (toJson path)
  let prev ← inst.chains.modifyGet fun m =>
    let prev := ((m[key]?).map (·.head)).getD genesis
    (prev, m.insert key ⟨messageHash path verb body prev .null, []⟩)
  return Lean.Json.mkObj [("v", (0 : Nat)), ("path", toJson path), ("verb", verb), ("body", body),
    ("prev", prev), ("auth", .null)]

def Instance.answer (inst : Instance) (goalPath : List String) (goal : String) (value : Lean.Json) :
    IO Lean.Json :=
  inst.envelope ("answer" :: goalPath) "proof" (Lean.Json.mkObj [("goal", goal), ("value", value)])

def Instance.finish (inst : Instance) (goalPath : List String) (goal : String) : IO Lean.Json :=
  inst.envelope ("end" :: goalPath) "proof" (Lean.Json.mkObj [("goal", goal)])

/-- Exhaustive completion marker (`0 = ∅` written to the querier when a streaming query
or continuation search finishes exhaustively). -/
def Instance.finishExhausted (inst : Instance) (goalPath : List String) (goal : String) : IO Lean.Json :=
  inst.envelope ("end" :: goalPath) "proof"
    (Lean.Json.mkObj [("goal", goal), ("exhaustive", true), ("marker", Eval.show_ Fos.Core.Finite.fZero)])

def Instance.refusal (inst : Instance) (goalPath : List String) (goal : String) (reason : String)
    (detail : Lean.Json := .null) : IO Lean.Json :=
  inst.envelope ("refuse" :: goalPath) "proof"
    (Lean.Json.mkObj [("goal", goal), ("reason", reason), ("detail", detail)])

def Instance.refuse (inst : Instance) (goalPath : List String) (goal : String) (reason : String)
    (detail : Lean.Json := .null) : IO (Array Lean.Json) := do
  return #[← inst.refusal goalPath goal reason detail]

def Instance.done (inst : Instance) (goalPath : List String) (goal : String) (value : Lean.Json) :
    IO (Array Lean.Json) := do
  return #[← inst.answer goalPath goal value, ← inst.finish goalPath goal]

/-- Answer with what the account authority's service returned: one answer and an end, or a refusal. -/
def Instance.answered (inst : Instance) (goalPath : List String) (goal : String) (result : Lean.Json) :
    IO (Array Lean.Json) := do
  if let .ok code := result.getObjValAs? String "error" then
    return ← inst.refuse goalPath goal code ((result.getObjVal? "detail").toOption.getD .null)
  inst.done goalPath goal result

def metJson : Persist.Met → Lean.Json
  | .literal kind text => Lean.Json.mkObj [("kind", kindName kind), ("text", text)]
  | .node id => Lean.Json.mkObj [("@", "sha256:" ++ Persist.hexId id)]

/-- The rows at the end of a path of keys down from a version's own node: `state`, then a
scope, then a name in it, then keys of the node there; or `previous`, to the version
before. Each row is its value and its key. Text and whole numbers are written out and have
no rows shown; any other node is named by its identity. -/
def fetch (store : Persist.Handler) (down : List String) (from_ : Lean.Json) (branch : Option String := none) :
    IO (Except String Lean.Json) := do
  let id := (branch <|> (from_.getObjValAs? String "commit").toOption).getD (← store.head).id
  let some version ← store.find? id | return .error "unknown_commit"
  let some (here, rows) ← store.walk version (down.map Read.ofStr) | return .error "not_found"
  return .ok (Lean.Json.mkObj ([("commit", (id : Lean.Json)),
    ("rows", toJson (rows.map fun (value, key) => [metJson value, metJson key]))] ++
    (match here with | some met => [("node", metJson met)] | none => [])))

/-- Fields of a request body, passed to the service with the operation and token. -/
def serviceArgs (op token : String) (body : Lean.Json) (extra : List (String × Lean.Json) := []) : Lean.Json :=
  let fields := match body with
    | .obj kvs => kvs.toList.filter fun (k, _) =>
      !["op", "token", "within", "scope", "branch", "in"].contains k
    | _ => []
  Lean.Json.mkObj (fields ++ [("op", (op : Lean.Json)), ("token", (token : Lean.Json))] ++ extra)

/-! ### Subscriptions -/

/-- The versions after `from_` up to the head in which the scope changed, oldest first.
`none` if `from_` is not among the last thousand versions. -/
def changesSince (store : Persist.Handler) (head : Persist.Version) (scope from_ : String) :
    IO (Option (List String)) := do
  let mut next := some head
  let mut newer : List (String × Nat) := []
  for _ in [0:1000] do
    let some version := next | return none
    newer := (version.id, ← store.mark version scope) :: newer
    if version.id == from_ then
      -- `newer` is now oldest first, starting at the cursor.
      let pairs := newer.zip newer.tail
      return some (pairs.filterMap fun ((_, before), (id, after)) => if before != after then some id else none)
    if version.id == Persist.emptyId then return none
    next ← match ← store.info version with
      | some info => store.find? info.previous
      | none => pure none
  return none

/-- Tell every subscriber of a scope a commit touched, if its token may still read the scope. -/
def Instance.notify (inst : Instance) (id : String) (places : List Pudding.Auth.Place) : IO Unit := do
  let mut kept := #[]
  for sub in ← inst.subs.get do
    let names := places.filterMap fun p => if p.scope == sub.scope then some (p.name.getD "") else none
    if !places.any (·.scope == sub.scope) then
      kept := kept.push sub
      continue
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
    let revoked ← inst.revoked.get
    let allowed ← if sub.chain.any revoked.contains || sub.expires.any (· ≤ now) then pure false else do
      match ← Pudding.Auth.authenticate inst.root sub.token (database := true) with
      | none => pure false
      | some actor => Pudding.Auth.reading inst.root fun _ c => pure (c.visible actor.user.id actor.limits sub.scope)
    if allowed then
      sub.conn.push (← inst.answer sub.path sub.goal (Lean.Json.mkObj
        [("commit", id), ("scope", sub.scope), ("names", toJson (names.filter (· != "")))]))
      kept := kept.push sub
    else
      sub.conn.push (← inst.refusal sub.path sub.goal "forbidden")
  inst.subs.set kept

/-! ### Capability facts and readiness -/

def capKey (path : List String) : String := canonical (toJson path)

def segments (s : String) : List String := (s.splitOn "/").filter (· != "")

/-- What a capability requires: other capabilities, below it or, with a leading `/`, anywhere. -/
def Fact.requires (f : Fact) : List (List String) :=
  f.says.requires.map fun r =>
    if r.startsWith "/" then segments r else f.path ++ segments r

private def off (v : FNode) (k : String) : Bool := (Read.get v k).bind Read.bool? == some false

/-- A capability is switched off by `active`, `connected` or `ready` being false in its value. -/
def Fact.ok (f : Fact) : Bool := !(off f.value "active" || off f.value "connected" || off f.value "ready")

/-- Readiness, by the function proved sound in `Mesh/Ready`. -/
def readiness (facts : Std.HashMap String Fact) (key : String) : Bool :=
  readyWithin (fun k => (facts[k]?).map fun f => f.requires.map capKey)
    (fun k => (facts[k]?).any Fact.ok) (facts.size + 1) key

/-- A capability as one viewer is shown it. Requirements the viewer cannot see are counted
and not named. -/
def factJson (facts : Std.HashMap String Fact) (see : List String → Bool) (f : Fact) : Lean.Json :=
  let (shown, hidden) := f.requires.partition see
  let (satisfied, missing) := shown.partition fun r => readiness facts (capKey r)
  Lean.Json.mkObj [("path", toJson f.path), ("manifest", Eval.dataJson f.manifest),
    ("value", Eval.dataJson f.value), ("ready", f.ready), ("satisfied", toJson satisfied), ("missing", toJson missing),
    ("hidden", hidden.length), ("owner", f.login), ("online", f.isOnline)]

/-! ### Contracts (unified via `DepCheck.checkContract` / `MDep.check`) -/

def fieldsIn (manifest : FNode) (key : String) : Option (List Field) :=
  DepCheck.fieldsIn manifest key

/-! ### Pools -/

/-- A pool after a step of `Mesh.Pool`, with the reservations it still has. -/
def keep (p : Pool) (held : List Read.Held) : Read.Kept :=
  ⟨p.balance, p.spent, held.filter fun h => p.leases.any (·.1 == h.id)⟩

/-- What a pool's value holds, with reservations that have run out of time released. -/
def poolAt (now : Nat) (value : FNode) : Read.Kept :=
  let kept := Read.decKept value
  kept.held.foldl (init := kept) fun k h =>
    if h.expires.any (· ≤ now) then keep ((k.pool.settle false h.id).getD k.pool) k.held else k

/-- What is asked of a pool. -/
inductive PoolAsk where
  | deposit (amount : Nat)
  | reserve (amount : Nat) (seconds : Option Nat)
  /-- Consume or release a lease. None if what was given does not name one. -/
  | settle (consume : Bool) (lease : Option Nat)
  | set
  | look

/-- Read from the arguments, which are a node. -/
def PoolAsk.read (args : FNode) : PoolAsk :=
  let num := fun (k : String) => (Read.get args k).bind Read.nat?
  let lease := fun (k : String) => ((Read.get args k).bind Read.str?).bind String.toNat?
  if let some n := num "deposit" then .deposit n
  else if let some n := num "reserve" then .reserve n (num "seconds")
  else if (Read.get args "consume").isSome then .settle true (lease "consume")
  else if (Read.get args "release").isSome then .settle false (lease "release")
  else if (Read.get args "set").isSome then .set
  else .look

/-- One request to a pool. Returns the pool's new value and the answer, or a refusal. -/
def poolOp (now fresh : Nat) (value : FNode) (ask : PoolAsk) :
    Except (String × Lean.Json) (FNode × Lean.Json) := do
  let kept := poolAt now value
  let pool := kept.pool
  let summary := fun (p : Pool) => Lean.Json.mkObj [("balance", p.balance), ("held", p.held), ("spent", p.spent)]
  match ask with
  | .deposit n =>
    let p := pool.deposit n
    return (Canon.canon (Read.encKept (keep p kept.held)), summary p)
  | .reserve n seconds =>
    match pool.reserve fresh n with
    | .error available =>
      throw ("insufficient", Lean.Json.mkObj [("requested", n), ("available", available)])
    | .ok p =>
      let held := ⟨fresh, n, seconds.map (now + ·)⟩ :: kept.held
      return (Canon.canon (Read.encKept (keep p held)), Lean.Json.mkObj [("lease", toString fresh), ("amount", n)])
  | .settle consume lease =>
    let some id := lease | throw ("unknown_lease", .null)
    let some p := pool.settle consume id | throw ("unknown_lease", .null)
    return (Canon.canon (Read.encKept (keep p kept.held)), summary p)
  | .set => throw ("is_pool", .null)
  | .look => return (Canon.canon (Read.encKept kept), summary pool)

/-! ### Roles -/

def roleDefs (facts : Std.HashMap String Fact) (name : String) : Option Role.RoleDef :=
  (facts[capKey ["role", name]]?).map fun f =>
    let get := Read.names f.value
    ⟨get "grants", get "exports", get "obligations", get "views"⟩

/-- Each group's name and its members' logins. -/
abbrev Groups := List (String × List String)

/-- Attachments as stated, with one to a group spread over its members (`Role.spread`). -/
def attachments (groups : Groups) (facts : Std.HashMap String Fact) : List Role.Attachment :=
  Role.spread (fun name => List.lookup name groups) <| facts.toList.filterMap fun (_, f) =>
    match f.path with
    | ["attach", scope, role, inst, holder] => some ⟨holder, scope, role, inst⟩
    | _ => none

/-- Names only an administrator may state under (role definitions stay admin-only;
`attach/<scope>/<role>/<inst>/<holder>` may also be stated/tombstoned by any account holding
a role whose `exports` permit that `attach/...` path). -/
def adminOnly : List String := ["role"]

/-- Whether a manifest is well formed where the instance reads it: `mode`, `stream`,
`outcomeType` and `undo`. What is owed is stated by the instance only. -/
def validManifest (m : FNode) : Bool :=
  let absent := fun (k : String) => (Read.get m k).all (· == Read.null)
  let text := fun (n : FNode) (k : String) => (Read.get n k).bind Read.str?
  let modeOk := absent "mode" || [some "persistent", some "linear"].contains (text m "mode")
  let streamOk := absent "stream" || (Read.get m "stream").any fun s =>
    (text s "kind").any (!·.isEmpty) &&
      ((Read.get s "direction").all fun d =>
        d == Read.null || ["send", "recv", "both"].any (some · == Read.str? d))
  let outcomeOk := absent "outcomeType" ||
    (Read.get m "outcomeType").any fun spec => (DepCheck.Spec.read spec).isOk
  let undoOk := absent "undo" || ((Read.get m "undo").bind Read.strs?).any (!·.isEmpty)
  let spec := Read.Manifest.read m
  let exportOk := absent "module" || match text m "module" with
    | some kind => Module.Import.validExport kind (if spec.linear then .linear else .persistent)
        spec.var spec.readOnly spec.pool
    | _ => false
  modeOk && streamOk && outcomeOk && undoOk && exportOk && absent "owed"

/-- Who may send a goal to a capability. -/
def mayInvoke (groups : Groups) (facts : Std.HashMap String Fact) (admin : Bool) (id login : String)
    (path : List String) : Bool :=
  -- An account's namespaces: its login and the groups it is in.
  let spaces := login :: (groups.filter (·.2.contains login)).map (·.1)
  let fact := facts[capKey path]?
  let named := ((fact.map (·.says.grants)).getD []).map
    fun g => if g.startsWith "role:" then (g.drop 5).toString else g
  path == ["session"] || path == ["ping"] || path == ["eval"] || path == ["delegate"] || path.head? == some "transaction" || path.head? == some "group" || admin || path.head?.any spaces.contains ||
    fact.any (·.owner == id) || named.contains "*" ||
    Role.mayAsk (roleDefs facts) (attachments groups facts) named login path

/-- Who may state a fact about a capability. -/
def mayDeclare (groups : Groups) (facts : Std.HashMap String Fact) (admin : Bool) (id login : String)
    (path : List String) : Bool :=
  let spaces := login :: (groups.filter (·.2.contains login)).map (·.1)
  match path with
  | [] => false
  | top :: _ =>
    if reservedCaps.contains top then false
    else if admin then true
    else if adminOnly.contains top then false
    else if top == "attach" then
      Role.mayState (roleDefs facts) (attachments groups facts) login path
    else spaces.contains top || Role.mayState (roleDefs facts) (attachments groups facts) login path ||
      -- Below a capability one owns, where its manifest exports.
      (List.range path.length).any fun n => n > 0 &&
        (facts[capKey (path.take n)]?).any fun f => f.owner == id &&
          f.says.exports.any fun e =>
            Role.matchPath (Role.segments e) (path.drop n)

/-- Who may see a capability at all: whoever may invoke or state it, and whoever a role
shows it to (`Role.maySee`). -/
def maySee (groups : Groups) (facts : Std.HashMap String Fact) (admin : Bool) (id login : String)
    (path : List String) : Bool :=
  let named := (((facts[capKey path]?).map (·.says.grants)).getD []).map
    fun g => if g.startsWith "role:" then (g.drop 5).toString else g
  mayInvoke groups facts admin id login path || mayDeclare groups facts admin id login path ||
    Role.maySee (roleDefs facts) (attachments groups facts) named login path

/-- The readiness of each role instance, as facts the instance itself states. -/
def roleFacts (groups : Groups) (facts : Std.HashMap String Fact) : List Fact :=
  let atts := attachments groups facts
  ((atts.map fun a => (a.scope, a.role, a.inst)).eraseDups).map fun (scope, role, inst) =>
    let root := [scope, "role", role, inst]
    let members := (atts.filter fun a => a.scope == scope && a.role == role && a.inst == inst).map (·.account)
    let obligations := ((roleDefs facts role).map (·.obligations)).getD []
    let fulfils := fun (m o : String) => (facts[capKey (root ++ Role.segments o)]?).any (·.login == m)
    { path := root ++ ["ready"], owner := "instance", login := "instance", conn := none
      manifest := Canon.canon <| Read.obj [("readOnly", Read.ofBool true), ("variable", Read.ofBool true)]
      value := Canon.canon <| Read.obj [("ready", Read.ofBool (Role.roleReady members obligations fulfils)),
        ("members", Read.ofStrs members),
        ("missing", Read.ofStrs (obligations.filter fun o => !members.any (fulfils · o)))] }

def Instance.groups (inst : Instance) : IO Groups :=
  Pudding.Auth.reading inst.root fun _ c =>
    pure (c.groups.toList.map fun g => (g.name, g.members.toList.map c.loginOf))

/-! ### Facts in the store -/

def factsScope := Persist.ownScope "facts"

/-- Bound with the instance as its handler. -/
def Fact.variable (f : Fact) : Bool := f.says.var

/-- A variable the instance did not work out itself is kept: its handler, the instance, is
still there after a restart, so its value should be too. -/
def Fact.durable (f : Fact) : Bool := f.variable && f.owner != "instance"

/-- A fact as it is kept: one node. -/
def Fact.kept (f : Fact) : FNode :=
  Read.obj [("path", Read.ofStrs f.path), ("owner", Read.ofStr f.owner), ("login", Read.ofStr f.login),
    ("manifest", f.manifest), ("value", f.value)]

def Fact.ofKept (n : FNode) : Option Fact := do
  return { path := ← (Read.get n "path").bind Read.strs?
           owner := ← (Read.get n "owner").bind Read.str?
           login := ← (Read.get n "login").bind Read.str?
           conn := none
           manifest := Canon.canon (← Read.get n "manifest")
           value := Canon.canon (← Read.get n "value") }

def Fact.write (key : String) (f : Option Fact) : Persist.Write := ⟨⟨factsScope, Read.ofStr key⟩, f.map (·.kept)⟩

/-- Project a live capability `Fact` directly into a native Graphlang `FNode` (`Capability.mk`)
so `store/<scope>` queries (`type`, `sql`, `datalog` with `"includeLive": true`) join stored
disk cursors with live connected session capabilities without converting through `PuddingDB.Value`. -/
def factToNode (f : Fact) : FNode :=
  let says := f.says
  Canon.canon <| Read.obj [("Capability.mk", Read.obj [
    ("mode", Read.ofStr (if says.linear then "linear" else "persistent")),
    ("online", Read.ofBool f.isOnline),
    ("owner", Read.ofStr f.login),
    ("path", Read.ofStr ("/".intercalate f.path)),
    ("ready", Read.ofBool f.ready),
    ("scope", Read.ofStr (f.path.headD "")),
    ("streamDirection", Read.ofStr ((says.stream.map (·.2)).getD "")),
    ("streamKind", Read.ofStr ((says.stream.map (·.1)).getD "")),
    ("variable", Read.ofBool says.var)])]

/-- Whether what a peer expects a fact to hold is what it holds. What is expected comes over
the wire and is compared as a node. -/
def expected (facts : Std.HashMap String Fact) (ef : Cluster.ExpectFact) : Bool :=
  match facts[ef.key]?, ef.expected with
  | none, none => true
  | some f, some n => Canon.same f.value n
  | _, _ => false

/-- Keep a replicated entry, so that it is made once here and can be given to a peer that missed it. -/
def Instance.recordRepl (inst : Instance) (entry : Cluster.ReplicationEntry) : IO Unit := do
  let added ← inst.replicated.modifyGet fun s =>
    if s.contains entry.sourceId then (false, s) else (true, s.insert entry.sourceId)
  unless added do return
  let idx ← inst.replLog.modifyGet fun arr => (arr.size, arr.push entry)
  Cluster.keepEntry inst.kept idx entry

/-- Release any local 2-phase `prepare` locks held by `sourceId`. -/
def Instance.quorumUnlock (inst : Instance) (sourceId : String) : IO Unit :=
  inst.preparedLocks.modify fun m =>
    m.toList.foldl (fun acc (k, v) => if v.1 == sourceId then acc else acc.insert k v) {}

/-- Try to acquire TTL-bounded `prepare` locks for `entry.expectFacts` (reclaiming expired locks). -/
def Instance.tryAcquirePrepareLocks (inst : Instance) (entry : Cluster.ReplicationEntry) : IO Bool := do
  let now ← IO.monoMsNow
  let expires := now + inst.cluster.prepareTtlMs
  inst.preparedLocks.modifyGet fun m =>
    let live := m.toList.foldl (fun acc (k, v) => if v.2 > now then acc.insert k v else acc) {}
    let clash := entry.expectFacts.any fun ef =>
      match live[ef.key]? with
      | some (holder, _) => holder != entry.sourceId
      | none => false
    if clash then (false, live)
    else
      let m' := entry.expectFacts.foldl (fun acc ef => acc.insert ef.key (entry.sourceId, expires)) live
      (true, m')

/-- Phase 1 of 2-phase quorum replication (`Mesh.Group.group_quorum_agreement`):
atomically verifies `expectFacts` and acquires TTL-bounded local `preparedLocks` under `replTurn`,
then collects `prepare` acks from peers. Returns `.error "conflict"` or `.error "no_quorum"` without
modifying disk if quorum `k` cannot be reached. -/
def Instance.quorumPrepare (inst : Instance) (entry : Cluster.ReplicationEntry) :
    IO (Except String (List Cluster.PeerAddr)) := do
  if inst.cluster.peers.isEmpty || inst.cluster.quorum ≤ 1 then return .ok []
  -- Atomically check `expectFacts` + acquire `preparedLocks` locally (brief lock, no network I/O)
  let locked ← inst.replTurn.atomically (m := IO) do
    let facts ← inst.facts.get
    if entry.expectFacts.any (!expected facts ·) then return false
    inst.tryAcquirePrepareLocks entry
  unless locked do return .error "conflict"
  let (prepared, hadConflict) ← Cluster.preparePeers inst.cluster entry
  if 1 + prepared.length < inst.cluster.quorum then
    inst.replTurn.atomically (m := IO) (inst.quorumUnlock entry.sourceId)
    Cluster.abortPeers inst.cluster prepared entry.sourceId
    return .error (if hadConflict then "conflict" else "no_quorum")
  return .ok prepared

/-- Phase 2 of quorum replication: persist to local repl log, apply any local in-memory fact
updates atomically with lock release, and push `apply` to peers. -/
def Instance.quorumApply (inst : Instance) (entry : Cluster.ReplicationEntry)
    (localUpdate : IO Unit := pure ()) : IO Unit := do
  inst.replTurn.atomically (m := IO) do
    localUpdate
    inst.quorumUnlock entry.sourceId
  if inst.cluster.peers.isEmpty then return
  inst.recordRepl entry
  discard <| Cluster.applyPeers inst.cluster entry

/-- Write a fact to the store, or remove it, with the chain head (`cc.writes`) in the same commit
and replicating to quorum peers when clustered. Runs `localUpdate` atomically before releasing
the local `preparedLocks` so no concurrent peer `prepare` can observe stale `inst.facts`. -/
def Instance.save (inst : Instance) (key : String) (fact : Option Fact) (cc : ChainCommit)
    (sourceId : String) (prevVal : Option FNode := none)
    (localUpdate : IO Unit := pure ()) : IO (Except String Unit) := do
  let write := Fact.write key fact
  let wanted := write.node.map Canon.canon
  if (← inst.store.at? (← inst.store.head) factsScope key) == wanted then
    localUpdate
    return .ok ()
  let entry : Cluster.ReplicationEntry := {
    sourceId, author := Persist.projectName, message := "capability " ++ key,
    writes := [write], chain := cc.writes,
    expectFacts := #[⟨key, prevVal⟩] }
  let prepared ← match ← inst.quorumPrepare entry with
    | .ok ps => pure ps
    | .error reason => return .error reason
  let head ← inst.store.head
  if (← inst.store.at? head factsScope key) == wanted then
    inst.replTurn.atomically (m := IO) do
      localUpdate
      inst.quorumUnlock sourceId
    Cluster.abortPeers inst.cluster prepared sourceId
    return .ok ()
  -- Written onto the current version, whatever it is: variables are written one at a time.
  match ← inst.store.commit Persist.projectName { base := head.id, message := "capability " ++ key, writes := [] }
      none (write :: cc.writes) false with
  | .ok _ =>
    cc.mark
    inst.quorumApply entry localUpdate
    return .ok ()
  | .error _ =>
    inst.replTurn.atomically (m := IO) (inst.quorumUnlock sourceId)
    Cluster.abortPeers inst.cluster prepared sourceId
    throw (IO.userError "could not keep a capability fact")

def Instance.loadFacts (inst : Instance) : IO Unit := do
  let found := (← inst.store.under factsScope).filterMap fun (key, n) =>
    (Fact.ofKept n).map fun f => (key, f)
  inst.facts.modify fun m => found.foldl (fun m (k, f) => m.insert k f) m

/-- Work out readiness again, and tell whoever follows a prefix about each fact that was
touched, withdrawn, or whose readiness changed. -/
def Instance.refresh (inst : Instance) (touched : List String) (gone : List (List String)) : IO Unit := do
  let before ← inst.facts.get
  let synth := roleFacts (← inst.groups) before
  let stale := before.toList.filter fun (_, f) => f.owner == "instance" && !synth.any (·.path == f.path)
  let (stated, roleTouched) := synth.foldl (init := (stale.foldl (fun m (k, _) => m.erase k) before, [])) fun (m, t) f =>
    let k := capKey f.path
    if ((m[k]?).map (·.value)) == some f.value then (m, t) else (m.insert k f, k :: t)
  let touched := touched ++ roleTouched
  let gone := gone ++ stale.map (·.2.path)
  let facts := stated.fold (fun m k f => m.insert k { f with ready := readiness stated k }) {}
  inst.facts.set facts
  let changed := facts.toList.filter fun (k, f) =>
    touched.contains k || ((before[k]?).map (·.ready)) != some f.ready
  let groups ← inst.groups
  for sub in ← inst.factSubs.get do
    let see := fun p => maySee groups facts sub.admin sub.id sub.login p && sub.permits p
    -- What has gone is judged by how things stood while it was there.
    let saw := fun p => maySee groups before sub.admin sub.id sub.login p && sub.permits p
    for (_, f) in changed do
      if sub.pre.isPrefixOf f.path && see f.path then
        sub.conn.push (← inst.answer sub.path sub.goal
          (Lean.Json.mkObj [("path", toJson f.path), ("fact", factJson facts see f)]))
    for p in gone do
      if sub.pre.isPrefixOf p && saw p then
        sub.conn.push (← inst.answer sub.path sub.goal
          (Lean.Json.mkObj [("path", toJson p), ("fact", .null)]))

/-! ### Acting on a delivered message -/

structure Actor where
  principal : Pudding.Auth.Principal
  id : String
  login : String
  role : Lean.Json
  limits : Lean.Json
  admin : Bool
  /-- The ids of the delegation steps the message came under, if it was signed. -/
  chain : List String := []
  expires : List Nat := []
  /-- Unified portable authority boundary (`Limits` ∩ delegation caveats, `Mesh/Judge`),
  used for local checks, evaluation variable filtering, and spatial box hops. -/
  auth : Judge.Authority

/-- Whether the actor's authority boundary admits a goal on `p` (`A ≥ (p, .goal)`). -/
def Actor.permits (actor : Actor) (p : List String) : Bool :=
  actor.auth.permitsGoal parsePath opName p

/-! ### Open transactions -/

/-- The transaction a request names with `"in"`, if it names one. Only its owner may use it. -/
def Instance.txOf (inst : Instance) (actor : Actor) (body : Lean.Json) : IO (Except Unit (Option OpenTx)) := do
  match (body.getObjValAs? String "in").toOption with
  | none => return .ok none
  | some id =>
    match ((← inst.txs.get)[id]?).filter (·.owner == actor.id) with
    | some t => return .ok (some t)
    | none => return .error ()

/-- Make a commit at the end of an open transaction. It is checked and merged against the
end of the line as any commit is against the current version, so whatever is wrong with it
is known now. The transaction as it now stands is kept with the chain head (`cc.writes`). -/
def Instance.stage (inst : Instance) (t : OpenTx) (author : String) (tx : Persist.Transaction)
    (cc : ChainCommit) : IO (Except Persist.Rejection OpenTx) := do
  match ← inst.store.commit author tx (some t.tip) [] false with
  | .error e => return .error e
  | .ok tip =>
    let next := { t with tip := tip.id, commits := if tip.id == t.tip then t.commits else t.commits + 1 }
    inst.txs.modify (·.insert t.id next)
    inst.kept.keep ("tx stage " ++ t.id) (Persist.put txsScope t.id next.kept :: cc.writes)
    cc.mark
    return .ok next

def Instance.rejected (inst : Instance) (goalPath : List String) (goal : String) :
    Persist.Rejection → IO (Array Lean.Json)
  | .unknownBase => inst.refuse goalPath goal "unknown_base"
  | .invalid message => inst.refuse goalPath goal "invalid_transaction" message
  | .conflict head scopes => inst.refuse goalPath goal "conflict" (Lean.Json.mkObj [("head", head), ("scopes", toJson scopes)])

/-- A variable as an open transaction sees it: as it stands at the end of its line. -/
def Instance.txFact (inst : Instance) (t : OpenTx) (key : String) : IO (Option Fact) := do
  let some version ← inst.store.find? t.tip | return none
  return (← inst.store.at? version factsScope key).bind Fact.ofKept

/-! ### What a transaction does outside the store

An effect asked for with `"in"` is journaled before its handler is asked, and a lease
reserved with `"in"` is journaled when it is given. A close settles the leases and drops
the journal. An abort releases the leases and reverses the effects, and what it cannot
reverse it declares as owed (`Mesh/Compensation`). -/

def Instance.journalOf (inst : Instance) (tx : String) : IO (List Journal.Entry) :=
  return (← inst.journals.get).getD tx []

/-- Change an open transaction's journal and keep it. -/
def Instance.journal (inst : Instance) (tx : String) (change : List Journal.Entry → List Journal.Entry) : IO Unit :=
  inst.journalTurn.atomically (m := IO) do
    let entries := change ((← inst.journals.get).getD tx [])
    inst.journals.modify (·.insert tx entries)
    inst.kept.keep ("tx journal " ++ tx) [Persist.put journalScope tx (Journal.encAll entries)]

def Instance.journalDrop (inst : Instance) (txs : List String) : IO Unit :=
  inst.journalTurn.atomically (m := IO) do
    let held ← inst.journals.get
    let gone := txs.filter held.contains
    unless gone.isEmpty do
      inst.journals.modify fun m => gone.foldl (·.erase ·) m
      inst.kept.keep "tx journal end" (gone.map (Persist.drop journalScope))

/-- Return the open transaction id that owns `lease` on `pool`, if any. -/
def Instance.leaseOwnerTx (inst : Instance) (pool : List String) (lease : String) : IO (Option String) := do
  let openTxs ← inst.txs.get
  let js ← inst.journals.get
  for (txId, _) in openTxs.toList do
    for e in js.getD txId [] do
      if let .lease id p _ _ _ := e then
        if id == lease && p == pool then return some txId
  return none

/-- Whether a lease is still held in its pool. -/
def leaseHeld (facts : Std.HashMap String Fact) (now : Nat) (pool : List String) (lease : String) : Bool :=
  (facts[capKey pool]?).any fun f =>
    (poolAt now f.value).held.any fun h => toString h.id == lease

/-- An entry as it is said on the wire. -/
def entryJson (e : Journal.Entry) : Lean.Json := Eval.dataJson (Journal.enc e)

/-- Consume or release a lease, as the instance. Within the turn. -/
def Instance.settleLease (inst : Instance) (pool : List String) (lease : String) (consume : Bool)
    (sourceId : String) : IO (Except String Unit) := do
  let key := capKey pool
  let some fact := (← inst.facts.get)[key]? | return .error "unbound"
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
  match poolOp now 0 fact.value (.settle consume lease.toNat?) with
  | .error (reason, _) => return .error reason
  | .ok (value, _) =>
    let next := { fact with value }
    if next.durable then
      try
        match ← inst.save key (some next) (← ChainCommit.none) sourceId (some fact.value)
            (inst.facts.modify (·.insert key next)) with
        | .error reason => return .error reason
        | .ok () => pure ()
      catch e => return .error (toString e)
    else
      inst.facts.modify (·.insert key next)
    inst.refresh [key] []
    return .ok ()

def Fact.owed (f : Fact) : Bool := f.says.owed

/-- Obligations that could not be kept in the store when they arose, tried again at start. -/
def unsavedJournal := "unsaved"

/-- Declare what is still owed for a journaled entry: a capability under its asker's name
with no handler, which stays until it is discharged. Within the turn. -/
def Instance.owe (inst : Instance) (entry : Journal.Entry) (reason : String) : IO (List String) := do
  let path := [entry.asker.login, "owed", entry.goal]
  let key := capKey path
  let undo := match entry with
    | .effect _ _ _ (some undo) _ _ => Read.ofStrs undo
    | _ => Read.null
  let fact : Fact := {
    path, owner := entry.asker.id, login := entry.asker.login, conn := none
    manifest := Canon.canon <| Read.obj [("variable", Read.ofBool true), ("owed", Read.ofBool true),
      ("readOnly", Read.ofBool true), ("mode", Read.ofStr "linear"), ("undo", undo)]
    value := Canon.canon (Journal.owed entry reason) }
  let kept ← try
      pure ((← inst.save key (some fact) (← ChainCommit.none) (hashOf ("owe\n" ++ key).toUTF8) none
        (inst.facts.modify (·.insert key fact))) matches .ok ())
    catch _ => pure false
  unless kept do
    inst.facts.modify (·.insert key fact)
    inst.journal unsavedJournal (entry :: ·)
  inst.lastRetry.modify (·.insert key (← IO.monoMsNow))
  inst.refresh [key] []
  return path

/-! ### Signed delegation -/

def delegationSpace := "graphlang-delegation"
def messageSpace := "graphlang-message"

/-- What the signer of a step signs: the step, the root it descends from, and the step
before it, so a step cannot be moved to another chain or another place in this one. -/
def stepBytes (root prev : String) (step : Lean.Json) : ByteArray :=
  (canonical (Lean.Json.mkObj [("root", root), ("prev", prev),
    ("id", (step.getObjVal? "id").toOption.getD .null), ("to", (step.getObjVal? "to").toOption.getD .null),
    ("caveats", (step.getObjVal? "caveats").toOption.getD (Lean.Json.arr #[])),
    ("expires", (step.getObjVal? "expires").toOption.getD .null)])).toUTF8

abbrev Caveat := Graphlang.Mesh.Judge.Caveat

/-- A step's caveat as it is written in the step. An entry that names no path leaves nothing. -/
def caveatsOf (written : Lean.Json) : List Caveat :=
  ((fromJson? written : Except String (Array Lean.Json)).toOption.getD #[]).toList.filterMap fun c => do
    let path ← (c.getObjValAs? (List String) "path").toOption
    some ⟨path, (c.getObjValAs? (List String) "verbs").toOption⟩

/-- A message is admitted if one entry covers it. A step with no entries leaves nothing. -/
abbrev caveatAdmits := Graphlang.Mesh.Judge.caveatAdmits

/-- Check a delegation chain: each step signed by the key the one before delegated to, the
first by the root. Returns the root's account, each step's id and caveat, and the key the
message itself must be signed by. -/
def verifyChain (root : System.FilePath) (auth : Lean.Json) (now : Nat) :
    IO (Except String (Pudding.Auth.User × List (String × List Caveat) × String)) := do
  let .ok rootKey := auth.getObjValAs? String "root" | return .error "unauthorized"
  let .ok (steps : Array Lean.Json) := auth.getObjValAs? (Array Lean.Json) "steps" | return .error "unauthorized"
  if steps.isEmpty || steps.size > 16 then return .error "unauthorized"
  let some user ← Pudding.Auth.userOfKey root rootKey | return .error "unauthorized"
  let mut signer := rootKey
  let mut prev := ""
  let mut out := []
  for step in steps do
    let .ok id := step.getObjValAs? String "id" | return .error "unauthorized"
    let .ok to := step.getObjValAs? String "to" | return .error "unauthorized"
    let .ok sig := step.getObjValAs? String "sig" | return .error "unauthorized"
    let bytes := stepBytes rootKey prev step
    unless ← Pudding.Signing.verify signer delegationSpace bytes sig do return .error "bad_signature"
    if ((step.getObjValAs? Nat "expires").toOption.any (· ≤ now)) then return .error "expired"
    out := out ++ [(id, caveatsOf ((step.getObjVal? "caveats").toOption.getD (Lean.Json.arr #[])))]
    signer := to
    prev := hashOf bytes
  return .ok (user, out, signer)

/-- A session to act as an account with, made when needed and kept until it is nearly over. -/
def Instance.sessionToken (inst : Instance) (userId : String) : IO (Option String) := do
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  if let some (token, expires) := (← inst.sessions.get)[userId]? then
    if expires > now + 60 then return some token
  let some (token, expires) ← Pudding.Auth.sessionFor inst.root userId | return none
  inst.sessions.modify (·.insert userId (token, expires))
  return some token

/-- The account authority's groups, through the protocol. Each of these is pudding's own
operation, with pudding's rules about who must agree. -/
def Instance.group (inst : Instance) (actor : Actor) (goalPath : List String) (goal : String)
    (op : List String) (args : Lean.Json) : IO (Array Lean.Json) := do
  let root := inst.root
  let p := actor.principal
  let text := fun (k : String) => (args.getObjValAs? String k).toOption
  let finish := fun (r : Except String Lean.Json) => do
    match r with
    | .ok value =>
      -- Who is in a group decides who holds its roles and which role instances are ready.
      inst.refresh [] []
      inst.done goalPath goal value
    | .error message => inst.refuse goalPath goal "rejected" message
  match op with
  | ["create"] =>
    let some name := text "name" | inst.refuse goalPath goal "invalid_request"
    finish ((← Pudding.Auth.createGroup root p name).map fun g => Lean.Json.mkObj [("name", g.name)])
  | ["propose"] =>
    let some group := text "group" | inst.refuse goalPath goal "invalid_request"
    let names := fun (k : String) => (args.getObjValAs? (Array String) k).toOption.getD #[]
    let steps := (names "add").map (true, ·) ++ (names "remove").map (false, ·)
    finish ((← Pudding.Auth.propose root p group steps (text "fork")).map fun done =>
      Lean.Json.mkObj [("done", done)])
  | ["approve"] =>
    let some id := text "id" | inst.refuse goalPath goal "invalid_request"
    finish ((← Pudding.Auth.approve root p id).map fun g => Lean.Json.mkObj [("done", g.isSome)])
  | ["decline"] =>
    let some id := text "id" | inst.refuse goalPath goal "invalid_request"
    finish ((← Pudding.Auth.decline root p id).map fun _ => Lean.Json.mkObj [])
  | ["leave"] =>
    let some group := text "group" | inst.refuse goalPath goal "invalid_request"
    finish ((← Pudding.Auth.leave root p group).map fun _ => Lean.Json.mkObj [])
  | ["list"] =>
    let groups ← inst.groups
    let mut proposals := #[]
    for (proposal, _, waiting) in ← Pudding.Auth.openProposals root do
      let logins ← waiting.mapM (Pudding.Auth.loginOf root)
      proposals := proposals.push (Lean.Json.mkObj [("id", proposal.id), ("group", proposal.group),
        ("what", ← Pudding.Auth.describe' root proposal), ("waiting", toJson logins)])
    inst.done goalPath goal (Lean.Json.mkObj [
      ("groups", Lean.Json.arr (groups.map fun (name, members) =>
        Lean.Json.mkObj [("name", name), ("members", toJson members)]).toArray),
      ("proposals", Lean.Json.arr proposals)])
  | _ => inst.refuse goalPath goal "unsupported"

/-- Ask the connection that answers for a capability, checking inputs/outcomes contracts,
dependent modal `outcomeType` (`MDep.check` at `callFrames`), and enforcing `mode: "linear"`
(or linear continuation single-shot) discharge and clean `pending` cleanup on reply or timeout. -/
def Instance.ask (inst : Instance) (callerId callerLogin : String) (goal : String) (fact : Fact) (handler : Conn)
    (forceLinear : Bool := false) (callFrames : List Fos.Core.Finite.FNode := [])
    (callArgs : Lean.Json := .null) (tx : Option String := none) :
    IO (Except String Lean.Json) := do
  let bound ← match fieldsIn fact.manifest "inputs" with
    | none => pure (some [])
    | some inputs => pure (Judge.checkContract [] inputs (Eval.data callArgs))
  let some bound := bound | return .error "contract"
  let contract := (fieldsIn fact.manifest "outcomes").map fun outcomes => (bound, outcomes)
  let depOutcome := ((Read.get fact.manifest "outcomeType").filter (· != Read.null)).map fun spec =>
    let frames := if callFrames.isEmpty && !callArgs.isNull then
        match DepCheck.typedNodeOf callArgs with
        | .ok argNode => [argNode]
        | .error _ => []
      else callFrames
    ((DepCheck.Spec.read spec).toOption, frames)
  let linear := forceLinear || fact.says.linear
  let inbox : Conn := ⟨0, ← Std.CloseableChannel.new⟩
  let id := hashOf (goal ++ "\n" ++ capKey fact.path).toUTF8
  let path := "cap" :: fact.path
  if linear then inst.board.modify fun b => ⟨id :: b.pending, []⟩
  if let some t := tx then
    inst.journal t (.effect id fact.path (Eval.data callArgs) fact.says.undo none ⟨callerId, callerLogin⟩ :: ·)
  inst.pending.modify (·.insert id
    { asker := inbox, askerPath := path, handler := handler.id, linear, contract, depOutcome,
      handlerConn := some handler, tx })
  handler.push (← inst.envelope path "goal" (Lean.Json.mkObj
    [("goal", id), ("from", Lean.Json.mkObj [("id", callerId), ("login", callerLogin)]), ("args", callArgs)]))
  -- Thirty seconds, in steps: a handler that never answers must not hold an evaluation forever.
  for _ in [0:1500] do
    match ← inbox.out.tryRecv with
    | some reply =>
      let kind := ((reply.getObjValAs? (List String) "path").toOption.bind (·.head?)).getD ""
      let body := (reply.getObjVal? "body").toOption.getD .null
      inst.pending.modify (·.erase id)
      if linear then inst.board.modify fun b => ⟨b.pending.filter (· != id), []⟩
      if kind == "answer" then
        return .ok ((body.getObjVal? "value").toOption.getD .null)
      return .error ((body.getObjValAs? String "reason").toOption.getD "no_answer")
    | none => IO.sleep 20
  inst.pending.modify (·.erase id)
  if linear then inst.board.modify fun b => ⟨b.pending.filter (· != id), []⟩
  handler.push (← inst.finish path id)
  return .error "timeout"

/-- Ask a handler capability and stream every validated answer directly into `onAnswer`
as it arrives over time, returning `.ok ()` when the handler closes exhaustively (`end`),
or `.error reason` on refusal/contract error/timeout. When `forceLinear` or `fact.says.linear`
is set, the linear modality enforces single-shot discharge (`discharge .linear`). -/
def Instance.askStream (inst : Instance) (callerId callerLogin : String) (goal : String)
    (fact : Fact) (handler : Conn) (forceLinear : Bool := false)
    (callFrames : List Fos.Core.Finite.FNode := []) (callArgs : Lean.Json := .null)
    (tx : Option String := none) (cancelled : Option (IO.Ref Bool) := none)
    (onAnswer : Lean.Json → IO Bool) : IO (Except String Unit) := do
  let bound ← match fieldsIn fact.manifest "inputs" with
    | none => pure (some [])
    | some inputs => pure (Judge.checkContract [] inputs (Eval.data callArgs))
  let some bound := bound | return .error "contract"
  let contract := (fieldsIn fact.manifest "outcomes").map fun outcomes => (bound, outcomes)
  let depOutcome := ((Read.get fact.manifest "outcomeType").filter (· != Read.null)).map fun spec =>
    let frames := if callFrames.isEmpty && !callArgs.isNull then
        match DepCheck.typedNodeOf callArgs with
        | .ok argNode => [argNode]
        | .error _ => []
      else callFrames
    ((DepCheck.Spec.read spec).toOption, frames)
  let linear := forceLinear || fact.says.linear
  let inbox : Conn := ⟨0, ← Std.CloseableChannel.new⟩
  let id := hashOf (goal ++ "\nstream\n" ++ capKey fact.path).toUTF8
  let path := "cap" :: fact.path
  if linear then inst.board.modify fun b => ⟨id :: b.pending, []⟩
  if let some t := tx then
    inst.journal t (.effect id fact.path (Eval.data callArgs) fact.says.undo none ⟨callerId, callerLogin⟩ :: ·)
  inst.pending.modify (·.insert id
    { asker := inbox, askerPath := path, handler := handler.id, linear, contract, depOutcome,
      handlerConn := some handler, tx })
  handler.push (← inst.envelope path "goal" (Lean.Json.mkObj
    [("goal", id), ("from", Lean.Json.mkObj [("id", callerId), ("login", callerLogin)]), ("args", callArgs)]))
  let cleanup := do
    inst.pending.modify (·.erase id)
    if linear then inst.board.modify fun b => ⟨b.pending.filter (· != id), []⟩
  let mut idle := 0
  while idle < 1500 do
    if let some c := cancelled then
      if ← c.get then
        cleanup
        handler.push (← inst.finish path id)
        return .ok ()
    match ← inbox.out.tryRecv with
    | some reply =>
      idle := 0
      let kind := ((reply.getObjValAs? (List String) "path").toOption.bind (·.head?)).getD ""
      let body := (reply.getObjVal? "body").toOption.getD .null
      if kind == "answer" then
        let val := (body.getObjVal? "value").toOption.getD .null
        let keep ← onAnswer val
        if !keep then
          cleanup
          handler.push (← inst.finish path id)
          return .ok ()
      else if kind == "end" then
        cleanup
        return .ok ()
      else
        cleanup
        return .error ((body.getObjValAs? String "reason").toOption.getD "refused")
    | none =>
      idle := idle + 1
      IO.sleep 20
  cleanup
  handler.push (← inst.finish path id)
  return .error "timeout"

/-- Learn the peers' place names and reachable addresses, so a box at a place can be sent there. -/
def Instance.discoverPeers (inst : Instance) : IO Unit := do
  if inst.cluster.peers.isEmpty then return
  let selfPlace ← inst.selfPlace.get
  let selfAddr ← inst.selfAddr.get
  let found ← Cluster.announcePlace inst.cluster selfPlace selfAddr
  inst.peerPlaces.modify fun m =>
    found.foldl (fun acc (name, p) => acc.insert name p) m

/-- Try to pay what one obligation owes: ask the capability that reverses the effect, with
the effect as it was journaled, or settle the lease. If that succeeds the obligation is
withdrawn. Off the turn, since the answer comes back on another connection. -/
def Instance.repay (inst : Instance) (key : String) : IO (Except String Lean.Json) := do
  let claimed ← inst.discharging.modifyGet fun l => if l.contains key then (false, l) else (true, key :: l)
  unless claimed do return .error "discharging"
  try
    let some owed := ((← inst.facts.get)[key]?).filter Fact.owed | return .error "unbound"
    let some entry := Journal.dec owed.value | return .error "unreadable"
    let paid ← match entry with
      | .lease lease pool _ settle _ =>
        let done ← inst.turn.atomically (m := IO) <|
          inst.settleLease pool lease (settle == some true) (hashOf ("settle\n" ++ key).toUTF8)
        pure (match done with
          | .ok () | .error "unknown_lease" => .ok Lean.Json.null
          | .error reason => .error reason)
      | .effect _ _ _ none _ _ => pure (.error "no_undo")
      | .effect id _ _ (some undo) _ _ =>
        -- What reverses it is given the effect as it was journaled.
        let args := Lean.Json.mkObj [("undo", Eval.dataJson owed.value)]
        match (← inst.facts.get)[capKey undo]? with
        | none => pure (.error "handler_gone")
        | some h =>
          match h.conn, h.remotePeer with
          | some handler, _ =>
            inst.ask owed.owner owed.login ("undo\n" ++ id) h handler true [] args
          | none, some peer =>
            Cluster.forwardInvoke inst.cluster peer ("undo\n" ++ id) undo args owed.owner owed.login
          | none, none => pure (.error "handler_gone")
    match paid with
    | .error reason => return .error reason
    | .ok value =>
      inst.turn.atomically (m := IO) do
        try
          discard <| inst.save key none (← ChainCommit.none) (hashOf ("paid\n" ++ key).toUTF8)
            (some owed.value) (inst.facts.modify (·.erase key))
        catch _ => pure ()
        inst.refresh [] [owed.path]
      return .ok value
  finally
    inst.lastRetry.modify (·.insert key (← IO.monoMsNow))
    inst.discharging.modify (·.filter (· != key))

/-- Periodic background sweep: retry any owed obligations whose per-obligation cooldown
(`retryMs`) has elapsed and that are not already being discharged. -/
def Instance.retryOwedOnce (inst : Instance) (retryMs : Nat) : IO Unit := do
  let now ← IO.monoMsNow
  let busy ← inst.discharging.get
  let last ← inst.lastRetry.get
  let owedKeys := (← inst.facts.get).toList.filterMap fun (k, f) =>
    if f.owed && !busy.contains k && (now - last.getD k 0) ≥ retryMs then some k else none
  for k in owedKeys do
    inst.lastRetry.modify (·.insert k now)
    discard <| IO.asTask (prio := .dedicated) do
      try discard <| inst.repay k catch _ => pure ()

/-- At start: settle the leases of transactions that closed without getting to it, and
declare again what could not be kept. -/
def Instance.recoverJournals (inst : Instance) : IO Unit := do
  let open_ ← inst.txs.get
  for (tx, entries) in (← inst.journals.get).toList do
    if tx == unsavedJournal then
      inst.journalDrop [tx]
      for e in entries do
        discard <| inst.owe e "aborted"
    else unless open_.contains tx do
      for e in entries do
        if let .lease lease pool _ settle _ := e then
          match ← inst.settleLease pool lease (settle == some true)
              (hashOf ("settle\n" ++ tx ++ "\n" ++ lease).toUTF8) with
          | .ok () | .error "unknown_lease" => pure ()
          | .error reason => discard <| inst.owe e reason
      inst.journalDrop [tx]

mutual
/-- The value of one box on this instance, as a node, judged through the unified `Judge`
engine (`Authority` × modal/linear bounds × `Eval` × dependent types). With `pinned` (a box
of this place) it may ask connections answering here; a capability answered on another
instance is refused as `place_violation`. Without it (a mobile box) any connection-bound
capability is refused as `place_violation`. -/
partial def Instance.evalBox (inst : Instance)
    (auth : Judge.Authority)
    (goal : String) (pinned : Bool)
    (mode : Fos.Core.Finite.EvalMode) (spec : Box.Spec)
    (body : Fos.Core.Finite.FNode) (fuel : Nat)
    (overrideVars : Option (List (List String × Fos.Core.Finite.FNode)) := none) :
    ExceptT (String × String) IO Fos.Core.Finite.FNode := do
  let here : Box.Place := if pinned then .atPath [] else .mobile
  let termNode ← inst.resolveBoxes auth goal mode here fuel overrideVars body
  let lin := spec.linear
  let aff := spec.affine
  let facts ← inst.facts.get
  let groups ← inst.groups
  let see := fun p => maySee groups facts auth.admin auth.id auth.login p && auth.permitsGoal parsePath opName ("cap" :: p)
  let variables := match overrideVars with
    | some vs => vs
    | none =>
      facts.toList.filterMap fun (_, f) =>
        if f.variable && see f.path then some (f.path, f.value) else none
  let effFuel := if fuel == 0 then (Eval.refsIn termNode).length + 1 else fuel
  let rawLeft :=
    if mode == .opaqueLookup then
      match Eval.evaluateNamed .opaqueLookup variables [] [] termNode effFuel with
      | .terminated vs | .suspended vs | .budgetExhausted vs => vs.flatMap Eval.refsIn
      | .rejectedByConstraints => []
    else
      (Eval.evaluate variables termNode effFuel).flatMap Eval.refsIn
  let left := rawLeft.eraseDups
  let mut bound := variables
  let mut extraLin : List Fos.Core.Finite.FNode := []
  let mut ansFrames : List Fos.Core.Finite.FNode := []
  for p in left do
    if see p then
      if let some f := facts[capKey p]? then
        if f.conn.isSome || f.remotePeer.isSome then
          unless pinned do
            throw ("place_violation", s!"mobile/quorum box cannot invoke pinned handler '{"/".intercalate p}'")
          let some handler := f.conn
            | throw ("place_violation", s!"handler '{"/".intercalate p}' is pinned to another place")
          unless mayInvoke groups facts auth.admin auth.id auth.login f.path && auth.permitsGoal parsePath opName ("cap" :: f.path) do
            throw ("forbidden", "/".intercalate f.path)
          if f.says.readOnly then
            throw ("read_only", "/".intercalate f.path)
          unless f.ready do
            throw ("not_ready", "/".intercalate f.path)
          if let some inputs := fieldsIn f.manifest "inputs" then
            if (Judge.checkContract [] inputs Read.null).isNone then
              throw ("contract", "/".intercalate f.path)
          let name := Data.name f.path
          let isLin := f.says.linear || lin.contains name
          if isLin then
            if rawLeft.count f.path != 1 then
              throw ("rejected_by_constraints", "/".intercalate f.path)
            extraLin := name :: extraLin
          else if aff.contains name then
            if rawLeft.count f.path > 1 then
              throw ("rejected_by_constraints", "/".intercalate f.path)
          let contIsLin := !lin.isEmpty || !extraLin.isEmpty
          -- The variables are a transaction's: an effect asked for from inside a box is not journaled.
          if overrideVars.isSome then
            throw ("untracked_effect", "/".intercalate f.path)
          match ← inst.ask auth.id auth.login goal f handler contIsLin ansFrames with
          | .ok value =>
            if let .ok typedV := DepCheck.typedNodeOf value then
              ansFrames := typedV :: ansFrames
            match Eval.dataNode value with
            | .ok node => bound := (f.path, node) :: bound
            | .error msg => throw ("invalid_answer", msg)
          | .error reason =>
            throw (reason, "/".intercalate f.path)
  let allLin := (lin ++ extraLin).eraseDups
  match Judge.evaluate true mode bound allLin aff termNode effFuel none ansFrames with
  | .ok (some "terminated") (v :: _) _ => return v
  | .ok (some "suspended") (v :: _) _ => return Eval.quoteRefs v
  | .ok _ (v :: _) _ => return v
  | .ok _ [] _ => throw ("rejected_by_constraints", "")
  | .refused reason _ => throw (reason, "")

/-- Evaluate every box in a node, innermost first. Whether a box may sit where it does is
`Box.modeAllowed`, and what becomes of it is `Box.whereTo`: it stays and is evaluated here,
or the box itself is sent along its route with one hop taken off, or to every peer for a
value `k` agree on, or it is refused. -/
partial def Instance.resolveBoxes (inst : Instance)
    (auth : Judge.Authority)
    (goal : String) (outerMode : Fos.Core.Finite.EvalMode) (outerPlace : Box.Place)
    (fuel : Nat) (overrideVars : Option (List (List String × Fos.Core.Finite.FNode)))
    (n : Fos.Core.Finite.FNode) : ExceptT (String × String) IO Fos.Core.Finite.FNode :=
  Eval.overBoxes (n := n) fun spec body => do
    let mode := spec.mode.getD outerMode
    unless Box.modeAllowed outerMode mode do
      throw ("mode_escalation", "inner modal box cannot widen outer evaluation mode")
    let innerFuel := spec.fuel.getD fuel
    -- The box as it is sent on: its mode and fuel said outright, since they are not inherited there.
    let sent := fun (place : Box.Place) =>
      Eval.show_ (Box.box { spec with mode := some mode, place := some place, fuel := some innerFuel } body)
    -- A transaction is one instance's: elsewhere its writes are not seen and its journal is not kept.
    let leaves := do
      if overrideVars.isSome then
        throw (("transaction_is_local", "a box inside a transaction cannot leave this place") : String × String)
    match Box.whereTo outerPlace (spec.place.getD outerPlace) with
    | .refused => throw ("place_violation", "mobile box cannot nest a pinned or quorum place")
    | .stay place =>
      inst.evalBox auth goal (place != .mobile) mode spec body innerFuel overrideVars
    | .go [] =>
      inst.evalBox auth goal true mode spec body innerFuel overrideVars
    | .go (target :: rest) =>
      leaves
      let onward := Box.box { spec with mode := some mode, place := some (.atPath rest), fuel := some innerFuel } body
      if target == Data.encStr (← inst.selfPlace.get) then
        inst.resolveBoxes auth goal outerMode (.atPath []) fuel overrideVars onward
      else
        let some name := Eval.strOf? target | throw ("invalid_term", "a place name is text")
        let mut peerOpt := (← inst.peerPlaces.get)[name]?
        if peerOpt.isNone then
          inst.discoverPeers
          peerOpt := (← inst.peerPlaces.get)[name]?
        let some peer := peerOpt | throw ("unknown_place", s!"unknown cluster place '{name}'")
        match ← Cluster.remoteEval inst.cluster peer auth.id auth.login auth.admin
            (Eval.show_ auth.toNode) (sent (.atPath rest)) (Eval.evalModeName outerMode) with
        | .ok (v, _) =>
          match Eval.nodeOf v with
          | .ok node => pure node
          | .error msg => throw ("invalid_answer", msg)
        | .error reason => throw (reason, s!"remote place '{name}' failed: {reason}")
    | .agree k =>
      leaves
      let localCommit := (← inst.store.head).id
      let mine ← ExceptT.lift (ε := String × String)
        (inst.evalBox auth goal false mode spec body innerFuel overrideVars).run
      let asked := sent .mobile
      let tasks ← inst.cluster.peers.mapM fun peer =>
        IO.asTask (prio := .dedicated) do
          Cluster.remoteEval inst.cluster peer auth.id auth.login auth.admin
            (Eval.show_ auth.toNode) asked (Eval.evalModeName outerMode)
      -- Version-aware quorum: `k` replicas must agree on BOTH the evaluated value AND
      -- the exact store commit version from which it was read.
      let mut versioned : List (Fos.Core.Finite.FNode × String) := []
      let mut violations : Nat := 0
      match mine with
      | .ok v => versioned := (v, localCommit) :: versioned
      | .error (r, _) => if r == "place_violation" then violations := violations + 1
      for t in tasks do
        match t.get with
        | .ok (.ok (v, commit)) =>
          if let .ok node := Eval.nodeOf v then versioned := (node, commit) :: versioned
        | .ok (.error r) => if r == "place_violation" then violations := violations + 1
        | .error _ => pure ()
      match versioned.find? fun pair => versioned.count pair ≥ k with
      | some (v, _) => pure v
      | none =>
        if versioned.isEmpty && violations > 0 then
          throw ("place_violation", "quorum box cannot invoke pinned handlers")
        else
          let rawVals := versioned.map Prod.fst
          if rawVals.any fun v => rawVals.count v ≥ k then
            throw ("no_quorum", s!"quorum({k}) failed: replicas disagreed on commit version")
          else
            throw ("no_quorum", s!"quorum({k}) not reached")
end

/-- Evaluate a term among the variables the asker can see, optionally under a `mode`, with
`linear` and `affine` paths, and with boxes. Where the term refers to a capability a
connection answers for, the asker's right to it, its readiness, its contract and how many
times it is used are checked before the connection is asked. -/
def Instance.eval (inst : Instance) (conn : Conn) (actor : Actor) (goalPath : List String)
    (goal : String) (args : Lean.Json) : IO (Array Lean.Json) := do
  let rawTerm := (args.getObjVal? "term").toOption.getD .null
  let modeOpt ← match args.getObjVal? "mode" with
    | .error _ => pure none
    | .ok (.str s) =>
      match Eval.parseEvalMode s with
      | .ok m => pure (some m)
      | .error msg => return ← inst.refuse goalPath goal "invalid_request" msg
    | .ok _ => return ← inst.refuse goalPath goal "invalid_request" "mode must be a string"
  let reqLinear : List (List String) ← match args.getObjVal? "linear" with
    | .error _ => pure []
    | .ok j =>
      match fromJson? (α := List (List String)) j with
      | .ok ps => pure ps
      | .error _ => return ← inst.refuse goalPath goal "invalid_request" "linear must be a list of paths"
  let reqAffine : List (List String) ← match args.getObjVal? "affine" with
    | .error _ => pure []
    | .ok j =>
      match fromJson? (α := List (List String)) j with
      | .ok ps => pure ps
      | .error _ => return ← inst.refuse goalPath goal "invalid_request" "affine must be a list of paths"
  let expectedTypeOpt : Option DepCheck.Spec ← match args.getObjVal? "expectedType" with
    | .error _ | .ok .null => pure none
    | .ok spec =>
      match DepCheck.Spec.read (Eval.data spec) with
      | .ok spec => pure (some spec)
      | .error _ => return ← inst.refuse goalPath goal "invalid_request" "invalid expectedType spec"
  let written ← match Eval.nodeOf rawTerm with
    | .ok term => pure term
    | .error message => return ← inst.refuse goalPath goal "invalid_term" message
  let facts ← inst.facts.get
  let groups ← inst.groups
  let see := fun p => maySee groups facts actor.admin actor.id actor.login p && actor.permits ("cap" :: p)
  -- Inside an open transaction, demand-fetch only referenced variables via O(log₁₆ N) cursor lookups
  -- instead of scanning the entire facts scope.
  let within ← match ← inst.txOf actor args with
    | .ok within => pure within
    | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
  let mut inTx : List (String × FNode) := []
  if let some t := within then
    if let some version ← inst.store.find? t.tip then
      let mut visited : Std.HashSet String := {}
      let mut frontier : List (List String) := (Eval.refsIn written ++ reqLinear ++ reqAffine).eraseDups
      let mut remaining := 64
      while !frontier.isEmpty && remaining > 0 do
        remaining := remaining - 1
        let mut next : List (List String) := []
        for p in frontier do
          let k := capKey p
          unless visited.contains k do
            visited := visited.insert k
            if let some n ← inst.store.at? version factsScope k then
              if let some f := Fact.ofKept n then
                inTx := (k, f.value) :: inTx
                for r in Eval.refsIn f.value do
                  unless visited.contains (capKey r) do next := r :: next
        frontier := next
  let variables := facts.toList.filterMap fun (key, f) =>
    if f.variable && see f.path then some (f.path, (inTx.lookup key).getD f.value) else none
  let boxed := Eval.hasBox written
  let streamMode := (args.getObjValAs? Bool "stream").toOption == some true
  let outerMode := modeOpt.getD .structural
  let boxFuel := (args.getObjValAs? Nat "fuel").toOption.getD Eval.maxFuel
  let runAfterBoxes (term : Fos.Core.Finite.FNode) : IO (Array Lean.Json) := do
    let fuel := (args.getObjValAs? Nat "fuel").toOption.getD ((Eval.refsIn term).length + 1)
    let useModal := boxed || modeOpt.isSome || !reqLinear.isEmpty || !reqAffine.isEmpty
    let evalOnce := fun (bound : List (List String × Fos.Core.Finite.FNode))
        (extraLinear : List (List String)) (ansFrames : List Fos.Core.Finite.FNode) =>
      let allLinear := ((reqLinear ++ extraLinear).eraseDups).map Data.name
      let allAffine := reqAffine.map Data.name
      let mode := modeOpt.getD .structural
      Judge.evaluate useModal mode bound allLinear allAffine term fuel expectedTypeOpt ansFrames
    let finish := fun (bound : List (List String × Fos.Core.Finite.FNode))
        (extraLinear : List (List String)) (ansFrames : List Fos.Core.Finite.FNode) => do
      match evalOnce bound extraLinear ansFrames with
      | .ok none values _ =>
        inst.done goalPath goal (Lean.Json.mkObj [("values", Lean.Json.arr (values.map Eval.show_).toArray)])
      | .ok (some status) values unbound =>
        let fields := [("status", (status : Lean.Json)), ("values", Lean.Json.arr (values.map Eval.show_).toArray)] ++
          (if status == "suspended" then [("unbound", toJson unbound)] else [])
        inst.done goalPath goal (Lean.Json.mkObj fields)
      | .refused reason detail =>
        inst.refuse goalPath goal reason detail
    -- In opaque mode, do not descend into subterms to trigger handlers unless the whole term is a ref.
    let rawLeft :=
      if modeOpt == some .opaqueLookup then
        match Eval.evaluateModal .opaqueLookup variables [] [] term fuel with
        | .terminated vs | .suspended vs | .budgetExhausted vs => vs.flatMap Eval.refsIn
        | .rejectedByConstraints => []
      else
        (Eval.evaluate variables term fuel).flatMap Eval.refsIn
    let left := rawLeft.eraseDups
    -- What the asker cannot see is, to them, not bound.
    let handled := left.filterMap fun p =>
      if see p then (facts[capKey p]?).bind fun f => f.conn.map fun c => (f, c) else none
    if handled.isEmpty || handled.length != left.length then
      if streamMode then
        match evalOnce variables [] [] with
        | .ok _ values _ =>
          let mut outs : Array Lean.Json := Array.mkEmpty (values.length + 1)
          for v in values do
            outs := outs.push (← inst.answer goalPath goal (Eval.show_ v))
          outs := outs.push (← inst.finishExhausted goalPath goal)
          return outs
        | .refused reason detail => return ← inst.refuse goalPath goal reason detail
      return ← finish variables [] []
    let mut linearHandlers : List (List String) := []
    for (f, _) in handled do
      unless mayInvoke groups facts actor.admin actor.id actor.login f.path && actor.permits ("cap" :: f.path) do
        return ← inst.refuse goalPath goal "forbidden" (toJson f.path)
      if f.says.readOnly then
        return ← inst.refuse goalPath goal "read_only" (toJson f.path)
      unless f.ready do return ← inst.refuse goalPath goal "not_ready" (factJson facts see f)
      -- Check input contract before invoking any effect handler.
      if let some inputs := fieldsIn f.manifest "inputs" then
        if (Judge.checkContract [] inputs Read.null).isNone then
          return ← inst.refuse goalPath goal "contract" (toJson f.path)
      -- A linear effect handler may be referenced at most once in the term (no silent duplication).
      let isLin := f.says.linear || reqLinear.contains f.path
      if isLin then
        if rawLeft.count f.path != 1 then
          return ← inst.refuse goalPath goal "rejected_by_constraints" (toJson f.path)
        linearHandlers := f.path :: linearHandlers
      else if reqAffine.contains f.path then
        if rawLeft.count f.path > 1 then
          return ← inst.refuse goalPath goal "rejected_by_constraints" (toJson f.path)
    -- If the continuation captures any linear variable or handler, handlers must resume it exact once.
    let contIsLinear := !reqLinear.isEmpty || !linearHandlers.isEmpty
    -- Streaming continuation mode: each validated answer from the handler immediately resumes
    -- the continuation and writes each produced result directly to the querier over time,
    -- terminating with the exhaustive `0 = ∅` marker (`end`) once the handler exhausts.
    if streamMode then
      let cancelRef ← IO.mkRef false
      inst.streamCancels.modify (·.insert goal (conn.id, cancelRef))
      discard <| IO.asTask (prio := .dedicated) do
        try
          let mut bound := variables
          let mut ansRows : List (Fos.Core.Finite.FNode × Fos.Core.Finite.FNode) := []
          let mut ansFrames : List Fos.Core.Finite.FNode := []
          let mut failed : Option (Array Lean.Json) := none
          let leading := handled.dropLast
          for (f, handler) in leading do
            match ← inst.ask actor.id actor.login goal f handler contIsLinear ansFrames .null (within.map (·.id)) with
            | .ok value =>
              if let .ok typedV := DepCheck.typedNodeOf value then
                ansFrames := typedV :: ansFrames
                ansRows := (typedV, Read.ofStr ("/".intercalate f.path)) :: ansRows
              match Eval.dataNode value with
              | .ok node => bound := (f.path, node) :: bound
              | .error message =>
                failed := some (← inst.refuse goalPath goal "invalid_answer" message)
                break
            | .error reason =>
              failed := some (← inst.refuse goalPath goal reason (toJson f.path))
              break
          if let some outs := failed then
            for out in outs do conn.push out
          else if let some (lastF, lastHandler) := handled.getLast? then
            let errRef ← IO.mkRef (none : Option (String × Lean.Json))
            let streamRes ← inst.askStream actor.id actor.login goal lastF lastHandler contIsLinear
                ansFrames .null (within.map (·.id)) (some cancelRef) fun value => do
              if ← cancelRef.get then return false
              let mut frames' := ansFrames
              let mut rows' := ansRows
              if let .ok typedV := DepCheck.typedNodeOf value then
                frames' := typedV :: frames'
                rows' := (typedV, Read.ofStr ("/".intercalate lastF.path)) :: rows'
              match Eval.dataNode value with
              | .error message =>
                errRef.set (some ("invalid_answer", (message : Lean.Json)))
                return false
              | .ok node =>
                let bound' := (lastF.path, node) :: bound
                let finalFrames := if rows'.isEmpty then frames' else Fos.Core.Finite.ofFRows rows' :: frames'
                match evalOnce bound' linearHandlers finalFrames with
                | .ok _ values _ =>
                  for v in values do
                    if ← cancelRef.get then return false
                    conn.push (← inst.answer goalPath goal (Eval.show_ v))
                  return true
                | .refused reason detail =>
                  errRef.set (some (reason, detail))
                  return false
            match ← errRef.get, streamRes with
            | some (reason, detail), _ =>
              conn.push (← inst.refusal goalPath goal reason detail)
            | none, .error reason =>
              conn.push (← inst.refusal goalPath goal reason (toJson lastF.path))
            | none, .ok () =>
              unless ← cancelRef.get do
                conn.push (← inst.finishExhausted goalPath goal)
        finally
          inst.streamCancels.modify (·.erase goal)
      return #[]
    -- Non-streaming default: await handler answer(s) and return one batched `{"values": [...]}`.
    discard <| IO.asTask (prio := .dedicated) do
      let mut bound := variables
      let mut ansRows : List (Fos.Core.Finite.FNode × Fos.Core.Finite.FNode) := []
      let mut ansFrames : List Fos.Core.Finite.FNode := []
      let mut failed : Option (Array Lean.Json) := none
      for (f, handler) in handled do
        match ← inst.ask actor.id actor.login goal f handler contIsLinear ansFrames .null (within.map (·.id)) with
        | .ok value =>
          -- Push the typed handler answer onto the continuation frame stack (`v :: fs`).
          if let .ok typedV := DepCheck.typedNodeOf value then
            ansFrames := typedV :: ansFrames
            ansRows := (typedV, Read.ofStr ("/".intercalate f.path)) :: ansRows
          match Eval.dataNode value with
          | .ok node => bound := (f.path, node) :: bound
          | .error message =>
            failed := some (← inst.refuse goalPath goal "invalid_answer" message)
            break
        | .error reason =>
          failed := some (← inst.refuse goalPath goal reason (toJson f.path))
          break
      let finalFrames :=
        if ansRows.isEmpty then ansFrames
        else Fos.Core.Finite.ofFRows ansRows :: ansFrames
      for out in ← (match failed with | some out => pure out | none => finish bound linearHandlers finalFrames) do
        conn.push out
    return #[]
  if boxed then
    -- A box may ask another instance, or a handler on this very connection, so it is
    -- evaluated off the turn and off this connection's reader.
    let varOverride := if within.isSome then some variables else none
    discard <| IO.asTask (prio := .dedicated) do
      match ← (inst.resolveBoxes actor.auth goal outerMode (.atPath []) boxFuel varOverride written).run with
      | .error (reason, detail) =>
        let outs ← inst.refuse goalPath goal reason (if detail.isEmpty then .null else toJson detail)
        for out in outs do conn.push out
      | .ok resolved =>
        let outs ← runAfterBoxes resolved
        for out in outs do conn.push out
    return #[]
  else
    runAfterBoxes written

private def cursorJson (c : Persist.Cursor) : Lean.Json :=
  let base := [("hash", (Persist.hexId c.hash : Lean.Json))]
  match c.link with
  | .at offset => Lean.Json.mkObj (("offset", (offset : Lean.Json)) :: base)
  | .atom a => Lean.Json.mkObj (("inline", (a.text : Lean.Json)) :: ("kind", (a.kind.toByte.toNat : Lean.Json)) :: base)

private def cursorOfJson (j : Lean.Json) : Option Persist.Cursor := do
  let hash ← (j.getObjValAs? String "hash").toOption.bind Persist.hashOfId
  if let some offset := (j.getObjValAs? Nat "offset").toOption then
    some ⟨.at offset, hash⟩
  else if let some txt := (j.getObjValAs? String "inline").toOption then
    let kind := ((j.getObjValAs? Nat "kind").toOption.bind fun b => Merkle.Kind.ofByte? b.toUInt8).getD .str
    some ⟨.atom ⟨kind, txt⟩, hash⟩
  else none

/-- The capability to persist, asked by name (`cap/persist`): what the instance keeps its
own state with (or the data store when `"target": "store"`). Supports high-level `held`/`under`/`keep`
and direct cursor-based lazy streaming (`cursor`, `locate`, `readAt`, `slice`, `lookup`, `eval`)
without whole-file scans. Only an administrator may ask, and the instance's own scopes are not
written via `keep`. -/
def Instance.persist (inst : Instance) (actor : Actor) (goalPath : List String) (goal : String)
    (args : Lean.Json) (cc : ChainCommit) : IO (Array Lean.Json) := do
  unless actor.admin do return ← inst.refuse goalPath goal "forbidden"
  let handler := if (args.getObjValAs? String "target").toOption == some "store" then inst.store else inst.kept
  if let .ok [scope, key] := args.getObjValAs? (List String) "cursor" then
    let v ← match (args.getObjValAs? String "commit").toOption with
      | some id => do
        let some found ← handler.find? id | return ← inst.refuse goalPath goal "unknown_commit"
        pure found
      | none => handler.head
    let cur ← handler.cursorOf v ⟨scope, Read.ofStr key⟩
    return ← inst.done goalPath goal (Lean.Json.mkObj [("cursor", (cur.map cursorJson).getD .null)])
  if let .ok hex := args.getObjValAs? String "locate" then
    let some h := Persist.hashOfId hex | return ← inst.refuse goalPath goal "invalid_request"
    let cur ← handler.locate h
    return ← inst.done goalPath goal (Lean.Json.mkObj [("cursor", (cur.map cursorJson).getD .null)])
  if let .ok cj := args.getObjVal? "readAt" then
    let some cur := cursorOfJson cj | return ← inst.refuse goalPath goal "invalid_request"
    match ← handler.readAt cur with
    | none => return ← inst.done goalPath goal (Lean.Json.mkObj [("entry", .null)])
    | some (.atom k len inl) =>
      return ← inst.done goalPath goal (Lean.Json.mkObj [
        ("kind", (k.toByte.toNat : Lean.Json)), ("byteLength", (len : Lean.Json)),
        ("inline", (inl.map toJson).getD .null)])
    | some (.node edges) =>
      return ← inst.done goalPath goal (Lean.Json.mkObj [
        ("edges", Lean.Json.arr (edges.map fun (k, v) =>
          Lean.Json.mkObj [("key", cursorJson k), ("value", cursorJson v)]).toArray)])
  if let .ok sj := args.getObjVal? "slice" then
    let some cur := cursorOfJson sj | return ← inst.refuse goalPath goal "invalid_request"
    let start := (sj.getObjValAs? Nat "start").toOption.getD 0
    let len := (sj.getObjValAs? Nat "len").toOption.getD 4096
    match ← handler.readSlice cur start len with
    | none => return ← inst.done goalPath goal (Lean.Json.mkObj [("slice", .null)])
    | some (k, total, txt) =>
      return ← inst.done goalPath goal (Lean.Json.mkObj [
        ("kind", (k.toByte.toNat : Lean.Json)), ("totalBytes", (total : Lean.Json)),
        ("start", (start : Lean.Json)), ("text", (txt : Lean.Json))])
  if let .ok lj := args.getObjVal? "lookup" then
    let some cur := cursorOfJson lj | return ← inst.refuse goalPath goal "invalid_request"
    let keyHash ← match (lj.getObjValAs? String "keyHash").toOption.bind Persist.hashOfId with
      | some h => pure h
      | none =>
        match (lj.getObjValAs? String "key").toOption with
        | some s => pure (Cid.cidStr s)
        | none => return ← inst.refuse goalPath goal "invalid_request"
    let child ← handler.lookupAt cur keyHash
    return ← inst.done goalPath goal (Lean.Json.mkObj [("cursor", (child.map cursorJson).getD .null)])
  if let .ok ej := args.getObjVal? "eval" then
    let .ok scope := ej.getObjValAs? String "scope" | return ← inst.refuse goalPath goal "invalid_request"
    let .ok term := Eval.nodeOf ((ej.getObjVal? "term").toOption.getD .null)
      | return ← inst.refuse goalPath goal "invalid_term"
    let mode := ((ej.getObjValAs? String "mode").toOption.bind fun m => (Eval.parseEvalMode m).toOption).getD .structural
    let lin := ((ej.getObjValAs? (List (List String)) "linear").toOption.getD []).map Data.name
    let aff := ((ej.getObjValAs? (List (List String)) "affine").toOption.getD []).map Data.name
    let fuel := (ej.getObjValAs? Nat "fuel").toOption.getD 16
    let bindings : List (List String × String) :=
      match (ej.getObjValAs? (List (List String × String)) "bindings").toOption with
      | some bs => bs
      | none => (Eval.refsIn term).eraseDups.map fun p => (p, "/".intercalate p)
    let v ← handler.head
    match ← handler.evalCursor v scope bindings mode lin aff term fuel with
    | .terminated vs =>
      return ← inst.done goalPath goal (Lean.Json.mkObj [("status", "terminated"), ("values", Lean.Json.arr (vs.map Eval.show_).toArray)])
    | .suspended vs =>
      return ← inst.done goalPath goal (Lean.Json.mkObj [("status", "suspended"), ("values", Lean.Json.arr (vs.map Eval.show_).toArray)])
    | .budgetExhausted vs =>
      return ← inst.done goalPath goal (Lean.Json.mkObj [("status", "budget_exhausted"), ("values", Lean.Json.arr (vs.map Eval.show_).toArray)])
    | .rejectedByConstraints =>
      return ← inst.refuse goalPath goal "rejected_by_constraints"
  if let .ok [scope, key] := args.getObjValAs? (List String) "held" then
    return ← inst.done goalPath goal (Lean.Json.mkObj
      [("node", ((← handler.at? (← handler.head) scope key).map Eval.show_).getD .null)])
  if let .ok scope := args.getObjValAs? String "under" then
    return ← inst.done goalPath goal (Lean.Json.mkObj
      [("keys", toJson ((← handler.under scope).map (·.1)))])
  let .ok (items : List Lean.Json) := args.getObjValAs? (List Lean.Json) "keep"
    | inst.refuse goalPath goal "invalid_request"
  let mut writes : List Persist.Write := []
  for item in items do
    let (.ok scope, .ok key) := (item.getObjValAs? String "scope", item.getObjValAs? String "key")
      | return ← inst.refuse goalPath goal "invalid_request"
    if Persist.isOwnScope scope then return ← inst.refuse goalPath goal "forbidden" "the instance's own scope"
    match item.getObjVal? "node" with
    | .error _ => writes := writes ++ [Persist.drop scope key]
    | .ok written =>
      match Eval.nodeOf written with
      | .ok n => writes := writes ++ [Persist.put scope key n]
      | .error reason => return ← inst.refuse goalPath goal "invalid_request" reason
  inst.kept.keep ("persist " ++ goal) (writes ++ cc.writes)
  cc.mark
  inst.done goalPath goal (Lean.Json.mkObj [("kept", writes.length)])

/-- All of it, or none of it: what is expected of variables is checked, and if it holds,
every write, to variables and to the store, goes into one commit, with the chain head (`cc.writes`). -/
def Instance.transaction (inst : Instance) (actor : Actor) (goalPath : List String) (goal : String)
    (args : Lean.Json) (cc : ChainCommit) : IO (Array Lean.Json) := do
  let root := inst.root
  let facts ← inst.facts.get
  let groups ← inst.groups
  let see := fun p => maySee groups facts actor.admin actor.id actor.login p && actor.permits ("cap" :: p)
  let items := fun (k : String) => ((args.getObjValAs? (Array Lean.Json) k).toOption.getD #[]).toList
  let pathOf := fun (j : Lean.Json) => (j.getObjValAs? (List String) "path").toOption
  let valueOf := fun (j : Lean.Json) => (j.getObjVal? "value").toOption.getD .null
  let mut expect : List (String × Option FNode) := []
  for e in items "expect" do
    let some p := pathOf e | return ← inst.refuse goalPath goal "invalid_request"
    -- What the asker cannot see is not bound, to them; expecting otherwise simply fails.
    let unbound := (e.getObjValAs? Bool "unbound").toOption == some true
    expect := expect ++ [(if see p then capKey p else "\n", if unbound then none else some (Eval.data (valueOf e)))]
  let mut sets : List (Fact × FNode) := []
  for w in items "set" do
    let some p := pathOf w | return ← inst.refuse goalPath goal "invalid_request"
    let allowed := mayInvoke groups facts actor.admin actor.id actor.login p && actor.permits ("cap" :: p) &&
      (actor.admin || !p.head?.any adminOnly.contains)
    unless allowed do return ← inst.refuse goalPath goal "forbidden" (toJson p)
    let some f := (facts[capKey p]?).filter Fact.variable | return ← inst.refuse goalPath goal "unbound" (toJson p)
    if f.says.readOnly then
      return ← inst.refuse goalPath goal "read_only" (toJson p)
    if f.says.pool then
      return ← inst.refuse goalPath goal "is_pool" (toJson p)
    sets := sets ++ [(f, Eval.data (valueOf w))]
  -- Inside an open transaction, what has been written there is what is seen.
  let within ← match ← inst.txOf actor args with
    | .ok within => pure within
    | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
  -- Read what the transaction mentions as its line has it.
  let mut seen : List (String × FNode) := []
  if let some t := within then
    for key in expect.map (·.1) ++ sets.map (fun (f, _) => capKey f.path) do
      if let some f ← inst.txFact t key then seen := (key, f.value) :: seen
  let state := fun (k : String) => ((facts[k]?).filter Fact.variable).map fun f =>
    (seen.lookup k).getD f.value
  let tx : Tx String FNode := ⟨expect, sets.map fun (f, v) => (capKey f.path, v)⟩
  unless (tx.run state).2 do
    -- Say which expectations failed, with what is there now, so the asker can try again.
    let failed := (items "expect").filterMap fun e => do
      let p ← pathOf e
      let now := if see p then state (capKey p) else none
      let wanted := if (e.getObjValAs? Bool "unbound").toOption == some true then none else some (Eval.data (valueOf e))
      if now == wanted then none
      else some (Lean.Json.mkObj ([("path", toJson p)] ++
        (((facts[capKey p]?).filter fun f => f.variable && see p).map fun f => [("value", Eval.dataJson f.value)]).getD
          [("unbound", (true : Lean.Json))]))
    return ← inst.refuse goalPath goal "conflict" (Lean.Json.arr failed.toArray)
  if let some t := within then
    -- One commit at the end of the transaction's line; nothing outside it changes.
    let varWrites := sets.map fun (f, v) => Fact.write (capKey f.path) (some { f with value := v })
    let mut stx : Persist.Transaction := { base := t.tip, message := "transaction", writes := [] }
    if let some store := (args.getObjVal? "store").toOption then
      let .ok given := (store.getObjVal? "transaction").bind Persist.txOfWire
        | return ← inst.refuse goalPath goal "invalid_transaction"
      let places := Pudding.Auth.placesOf given.writes
      let allowed ← Pudding.Auth.reading root fun _ c =>
        pure (c.commitTo? actor.id actor.principal.limits places).isSome
      unless allowed && places.all (fun pl => actor.permits ["commit", pl.scope]) do
        return ← inst.refuse goalPath goal "forbidden"
      stx := given
    match ← inst.stage t actor.id { stx with writes := stx.writes ++ varWrites } cc with
    | .error e => return ← inst.rejected goalPath goal e
    | .ok next => return ← inst.done goalPath goal (Lean.Json.mkObj [("in", next.id), ("commit", next.tip)])
  let varWrites := sets.map fun (f, v) => Fact.write (capKey f.path) (some { f with value := v })
  let expectFacts : Array Cluster.ExpectFact := (sets.map fun (f, _) =>
    (⟨capKey f.path, some f.value⟩ : Cluster.ExpectFact)).toArray
  let head ← inst.store.head
  -- Variables were checked above, within the turn, so they are written whatever the merge.
  let (result, places, replEntryOpt, preparedPorts) ← match (args.getObjVal? "store").toOption with
    | none =>
      if varWrites.isEmpty then pure (.ok head, [], none, [])
      else
        let entry : Cluster.ReplicationEntry := {
          sourceId := goal, author := Persist.projectName, message := "transaction",
          writes := varWrites, chain := cc.writes, expectFacts }
        match ← inst.quorumPrepare entry with
        | .error reason => return ← inst.refuse goalPath goal reason
        | .ok prepared =>
          pure (← inst.store.commit Persist.projectName { base := head.id, message := "transaction", writes := [] }
            none (varWrites ++ cc.writes) false, [], some entry, prepared)
    | some store =>
      let .ok stx := (store.getObjVal? "transaction").bind Persist.txOfWire
        | return ← inst.refuse goalPath goal "invalid_transaction"
      let places := Pudding.Auth.placesOf stx.writes
      unless places.all fun pl => actor.permits ["commit", pl.scope] do
        return ← inst.refuse goalPath goal "forbidden"
      let entry : Cluster.ReplicationEntry := {
        sourceId := goal, author := actor.login, message := stx.message,
        writes := stx.writes ++ varWrites, chain := cc.writes, expectFacts }
      let prepared ← match ← inst.quorumPrepare entry with
        | .error reason => return ← inst.refuse goalPath goal reason
        | .ok ps => pure ps
      let result ← Pudding.Auth.reading root fun _ c => do
        match c.commitTo? actor.id actor.principal.limits places with
        | none => return none
        | some permission =>
          return some (← inst.store.commit permission.user stx none (varWrites ++ cc.writes) false)
      let some result := result
        | do
            inst.quorumUnlock goal
            Cluster.abortPeers inst.cluster prepared goal
            return ← inst.refuse goalPath goal "forbidden"
      pure (result, places, some entry, prepared)
  match result with
  | .error .unknownBase =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster preparedPorts goal
    inst.refuse goalPath goal "unknown_base"
  | .error (.invalid message) =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster preparedPorts goal
    inst.refuse goalPath goal "invalid_transaction" message
  | .error (.conflict h scopes) =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster preparedPorts goal
    inst.refuse goalPath goal "conflict" (Lean.Json.mkObj [("head", h), ("scopes", toJson scopes)])
  | .ok version =>
    let id := version.id
    let updateFacts : IO Unit :=
      inst.facts.modify fun m => sets.foldl (fun m (f, v) => m.insert (capKey f.path) { f with value := v }) m
    if let some entry := replEntryOpt then
      cc.mark
      inst.quorumApply entry updateFacts
    else
      updateFacts
    inst.refresh (sets.map fun (f, _) => capKey f.path) []
    unless places.isEmpty do inst.notify id places
    inst.done goalPath goal (Lean.Json.mkObj [("commit", id)])

/-- Open, close or abort a transaction. -/
def Instance.transact (inst : Instance) (conn : Conn) (actor : Actor) (goalPath : List String) (goal : String)
    (op : String) (args : Lean.Json) (cc : ChainCommit) : IO (Array Lean.Json) := do
  let root := inst.root
  if op == "open" then
    let within ← match ← inst.txOf actor args with
      | .ok within => pure within
      | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
    if ((← inst.txs.get).toList.filter (·.2.owner == actor.id)).length ≥ 64 then
      return ← inst.refuse goalPath goal "too_many_transactions"
    -- Inside another, it starts where that one stands; otherwise at the current version.
    let base ← match within with
      | some outer => pure outer.tip
      | none => pure (← inst.store.head).id
    let t : OpenTx := { id := goal, owner := actor.id, parent := within.map (·.id), base, tip := base }
    inst.txs.modify (·.insert t.id t)
    inst.kept.keep ("tx open " ++ t.id) (Persist.put txsScope t.id t.kept :: cc.writes)
    cc.mark
    return ← inst.done goalPath goal (Lean.Json.mkObj [("id", t.id), ("base", base)])
  let .ok id := args.getObjValAs? String "id" | inst.refuse goalPath goal "invalid_request"
  let some t := ((← inst.txs.get)[id]?).filter (·.owner == actor.id) | inst.refuse goalPath goal "unknown_transaction"
  let inside := (← inst.txs.get).toList.filter (·.2.parent == some id)
  if op == "abort" then
    -- It goes, with everything opened inside it.
    let mut gone := [id]
    for _ in [0:64] do
      gone := gone ++ ((← inst.txs.get).toList.filterMap fun (k, x) =>
        if x.parent.any gone.contains && !gone.contains k then some k else none)
    -- What was done outside the store is reversed, newest first: what was opened inside
    -- comes before what it was opened in. A lease goes back to its pool. Every effect is
    -- declared as owed before the transaction is forgotten, so none is lost if the instance
    -- stops here, and then each is tried.
    let mut entries : List Journal.Entry := []
    for k in gone.reverse do entries := entries ++ (← inst.journalOf k)
    let mut owed : List (Journal.Entry × List String) := []
    for e in entries do
      match e with
      | .lease lease pool amount _ asker =>
        match ← inst.settleLease pool lease false (hashOf (goal ++ "\nrelease\n" ++ lease).toUTF8) with
        | .ok () | .error "unknown_lease" => pure ()
        | .error reason => discard <| inst.owe (.lease lease pool amount (some false) asker) reason
      | .effect .. => owed := owed ++ [(e, ← inst.owe e "aborted")]
    inst.journalDrop gone
    inst.txs.modify fun m => gone.foldl (·.erase ·) m
    inst.kept.keep ("tx abort " ++ id) (gone.map (Persist.drop txsScope) ++ cc.writes)
    cc.mark
    let report := fun (attempts : List (Lean.Json × Bool)) =>
      let sorted := Graphlang.Mesh.unwind attempts
      Lean.Json.mkObj [("aborted", id), ("undone", Lean.Json.arr sorted.undone.toArray),
        ("owed", Lean.Json.arr sorted.owed.toArray)]
    if owed.isEmpty then return ← inst.done goalPath goal (report [])
    discard <| IO.asTask (prio := .dedicated) do
      let mut attempts : List (Lean.Json × Bool) := []
      for (e, path) in owed do
        let (ok, reason) ← try
            match ← inst.repay (capKey path) with
            | .ok _ => pure (true, "")
            | .error reason => pure (false, reason)
          catch err => pure (false, toString err)
        let did := match e with | .effect _ did .. => toJson did | .lease .. => Lean.Json.null
        attempts := attempts ++ [(Lean.Json.mkObj ([("goal", (e.goal : Lean.Json)), ("path", did)] ++
          (if ok then [] else [("owed", toJson path), ("reason", (reason : Lean.Json))])), ok)]
      for out in ← inst.done goalPath goal (report attempts) do conn.push out
    return #[]
  if op == "resolve" then
    -- Settle one held conflict: keep what is there now, or put mine on top of it.
    let .ok scope := args.getObjValAs? String "scope" | return ← inst.refuse goalPath goal "invalid_request"
    let name := (args.getObjValAs? String "name").toOption
    let isIt := fun (c : Conflict) => c.scope == scope && c.name == name
    let some held := t.conflicts.find? isIt | return ← inst.refuse goalPath goal "no_such_conflict"
    let mut t := t
    match (args.getObjValAs? String "take").toOption with
    | some "theirs" => pure ()
    | some "mine" =>
      match ← inst.store.commit actor.id { base := t.tip, message := "resolve " ++ scope, writes := [held.mine] }
          (some t.tip) [] false with
      | .error e => return ← inst.rejected goalPath goal e
      | .ok tip =>
        t := { t with tip := tip.id, commits := if tip.id == t.tip then t.commits else t.commits + 1 }
    | _ => return ← inst.refuse goalPath goal "invalid_request"
    t := { t with conflicts := t.conflicts.filter (!isIt ·) }
    inst.txs.modify (·.insert id t)
    inst.kept.keep ("tx resolve " ++ id) (Persist.put txsScope id t.kept :: cc.writes)
    cc.mark
    return ← inst.done goalPath goal (Lean.Json.mkObj [("left", toJson (t.conflicts.map Conflict.shown))])
  unless op == "close" do return ← inst.refuse goalPath goal "unsupported"
  unless inside.isEmpty do return ← inst.refuse goalPath goal "open_inside" (toJson (inside.map (·.1)))
  unless t.conflicts.isEmpty do
    return ← inst.refuse goalPath goal "unresolved" (toJson (t.conflicts.map Conflict.shown))
  -- What it holds of a pool is settled exactly once: it says which way before it closes.
  let journaled ← inst.journalOf id
  let leases := journaled.filterMap fun
    | .lease lease pool _ settle _ => some (lease, pool, settle)
    | .effect .. => none
  let shown := fun (which : List (String × List String × Option Bool)) =>
    toJson ((journaled.filter fun e => e.isLease && which.any (·.1 == e.goal)).map entryJson)
  let unsettled := leases.filter (·.2.2.isNone)
  unless unsettled.isEmpty do
    return ← inst.refuse goalPath goal "unsettled" (shown unsettled)
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
  let facts ← inst.facts.get
  let lapsed := leases.filter fun (lease, pool, settle) => settle == some true && !leaseHeld facts now pool lease
  unless lapsed.isEmpty do
    return ← inst.refuse goalPath goal "lease_expired" (shown lapsed)
  let message := (args.getObjValAs? String "message").toOption.getD "transaction"
  let store := inst.store
  -- What it closes into: the transaction it was opened in, or the store.
  let parent ← match t.parent with
    | some parentId =>
      let some parent := (← inst.txs.get)[parentId]? | return ← inst.refuse goalPath goal "unknown_transaction"
      pure (some parent)
    | none => pure none
  let target ← match parent with
    | some p => pure p.tip
    | none => pure (← store.head).id
  let mut t := t
  if target != t.base then
    -- It has moved on since this was opened. Merge that in: start again from where it stands
    -- now, carry over what merges cleanly, and hold what does not.
    let (some start, some finish, some theirs) := (← store.find? t.base, ← store.find? t.tip, ← store.find? target)
      | return ← inst.refuse goalPath goal "unknown_transaction"
    let mut clean : List Persist.Write := []
    let mut held : List Conflict := []
    for w in ← store.net start finish do
      match ← store.commit actor.id { base := t.base, message, writes := [w] } (some target) [] true with
      | .ok _ => clean := clean ++ [w]
      | .error _ => held := held ++ [{ mine := w, theirs := ← store.held theirs w.place }]
    let tip ← match ← store.commit actor.id { base := t.base, message, writes := clean } (some target) [] false with
      | .ok moved => pure moved.id
      | .error e => return ← inst.rejected goalPath goal e
    t := { t with base := target, tip, conflicts := held }
    inst.txs.modify (·.insert id t)
    unless held.isEmpty do
      inst.kept.keep ("tx conflict " ++ id) (Persist.put txsScope id t.kept :: cc.writes)
      cc.mark
      return ← inst.refuse goalPath goal "conflict" (toJson (held.map Conflict.shown))
  -- Everything that differs between where it starts and where it stands, as one commit.
  let (some start, some finish) := (← store.find? t.base, ← store.find? t.tip)
    | inst.refuse goalPath goal "unknown_transaction"
  let squashed : Persist.Transaction := { base := t.base, message, writes := ← store.net start finish }
  if let some parent := parent then
    match ← store.commit actor.id squashed (some parent.tip) [] false with
    | .error e => return ← inst.rejected goalPath goal e
    | .ok tip =>
      let next := { parent with tip := tip.id, commits := if tip.id == parent.tip then parent.commits else parent.commits + 1 }
      inst.txs.modify fun m => (m.insert parent.id next).erase id
      inst.kept.keep ("tx close-into " ++ id)
        ([Persist.put txsScope parent.id next.kept, Persist.drop txsScope id] ++ cc.writes)
      cc.mark
      -- What it did outside the store is now the outer transaction's to reverse or settle.
      unless journaled.isEmpty do
        inst.journal parent.id (journaled ++ ·)
        inst.journalDrop [id]
      return ← inst.done goalPath goal (Lean.Json.mkObj [("into", parent.id), ("commit", next.tip), ("squashed", t.commits)])
  -- The outermost. Variables were checked when they were written; the rest is the account's to commit.
  let places := (Pudding.Auth.placesOf squashed.writes).filter fun (p : Pudding.Auth.Place) => p.scope != factsScope
  let replEntry : Cluster.ReplicationEntry := {
    sourceId := goal, author := if places.isEmpty then Persist.projectName else actor.login,
    message := squashed.message, writes := squashed.writes, chain := cc.writes }
  let prepared ← match ← inst.quorumPrepare replEntry with
    | .error reason => return ← inst.refuse goalPath goal reason
    | .ok ps => pure ps
  let result ← if places.isEmpty then
      pure (some (← store.commit Persist.projectName squashed none cc.writes false))
    else Pudding.Auth.reading root fun _ c => do
      match c.commitTo? actor.id actor.principal.limits places with
      | none => return none
      | some permission => return some (← store.commit permission.user squashed none cc.writes false)
  match result with
  | none =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster prepared goal
    inst.refuse goalPath goal "forbidden"
  | some (.error e) =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster prepared goal
    inst.rejected goalPath goal e
  | some (.ok landed) =>
    let commit := landed.id
    cc.mark
    inst.quorumApply replEntry
    inst.txs.modify (·.erase id)
    inst.kept.keep ("tx close " ++ id) [Persist.drop txsScope id]
    -- Its leases are settled the way it said. One that cannot be is owed.
    for e in journaled do
      if let .lease lease pool _ settle _ := e then
        match ← inst.settleLease pool lease (settle == some true)
            (hashOf ("settle\n" ++ id ++ "\n" ++ lease).toUTF8) with
        | .ok () => pure ()
        | .error reason => discard <| inst.owe e reason
    inst.journalDrop [id]
    -- Variables the transaction wrote now hold what it wrote.
    let mut touched := []
    for w in squashed.writes do
      if w.place.scope == factsScope then
        if let (some name, some f) := (Read.str? w.place.key, w.node.bind Fact.ofKept) then
          let conn := ((← inst.facts.get)[name]?).bind (·.conn)
          inst.facts.modify (·.insert name { f with conn })
          touched := name :: touched
    inst.refresh touched []
    unless places.isEmpty do inst.notify commit places
    inst.done goalPath goal (Lean.Json.mkObj [("commit", commit), ("squashed", t.commits)])

/-- All module destinations are fixed by the plan and must remain visible
to the caller at each boundary. -/
private def Instance.modulesAllowed (inst : Instance) (actor : Actor) (token : String)
    (sources : List Module.Import) : IO Bool := do
  unless Lookup.permittedAll sources (fun path => actor.auth.admits opName (path, .goal)) do return false
  let revoked ← inst.revoked.get
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
  if actor.chain.any revoked.contains || actor.expires.any (· ≤ now) then return false
  let some user ← Pudding.Auth.authenticate inst.root token (database := true) | return false
  unless user.user.id == actor.id do return false
  let facts ← inst.facts.get
  let groups ← inst.groups
  let canAsk := mayInvoke groups facts (user.user.role == .admin) actor.id actor.login
  Pudding.Auth.reading inst.root fun _ c => do
    let visible := fun scope => !Persist.isOwnScope scope && c.visible actor.id user.limits scope
    return c.mayConnect actor.id && sources.all fun source => match source with
      | .query scope => visible scope
      | .handler owner rest .persistent => !reservedCaps.contains owner && canAsk (owner :: rest)
      | _ => false

private def Instance.lookupHandler (inst : Instance) (path : List String) : IO (Option (Fact × Conn)) := do
  let some f := (← inst.facts.get)[capKey path]? | return none
  let some handler := f.conn | return none
  let kind := ((Read.get f.manifest "module").bind Read.str?).getD ""
  unless f.ready && !f.variable && !f.says.readOnly &&
      Module.Import.exported .persistent kind (if f.says.linear then .linear else .persistent) do
    return none
  return some (f, handler)

private def Instance.readProvider (inst : Instance) (actor : Actor) (goal : String)
    (fact : Fact) (handler : Conn) (request : Lean.Json) (cancel : IO.Ref Bool) :
    IO (Except String Lean.Json) := do
  let answer ← IO.mkRef (none : Option Lean.Json)
  let duplicate ← IO.mkRef false
  let result ← inst.askStream actor.id actor.login goal fact handler false [] request none (some cancel)
    fun value => do
      if (← answer.get).isSome then
        duplicate.set true
        return false
      answer.set (some value)
      return true
  if let .error reason := result then return .error reason
  if (← cancel.get) || (← duplicate.get) then return .error "invalid_answer"
  let some response ← answer.get | return .error "invalid_answer"
  return .ok response

private def Instance.runModuleQuery (inst : Instance) (actor : Actor) (token goal : String)
    (plan : ModuleQuery.Plan) (cancel : IO.Ref Bool)
    (stream : Option (Conn × QueryDemand × Option RuleStream.Table)) : IO (Except String Lean.Json) := do
  let sources := plan.steps.map (·.endpoint)
  let allowed := inst.modulesAllowed actor token sources
  unless ← allowed do return .error "forbidden"
  let mut providers := []
  for step in plan.steps do
    if let .handler owner rest .persistent := step.endpoint then
      let path := owner :: rest
      let some (_, handler) ← inst.lookupHandler path | return .error "unbound"
      providers := (step, path, handler.id) :: providers
  if plan.mode == .explain then return .ok (Lean.Json.mkObj [("plan", plan.explain)])
  let check : ModuleQuery.Flow Unit := do
    if ← cancel.get then throw "cancelled"
    unless ← allowed do throw "forbidden"
    for (_,path,id) in providers do
      let some (_,handler) ← inst.lookupHandler path | throw "unbound"
      unless handler.id == id do throw "handler_gone"
  let version ← inst.store.head
  let seq ← IO.mkRef 0
  let revisions ← IO.mkRef ([] : List (String × Lean.Json))
  let remote : ModuleQuery.Remote := fun step request => do
    check
    let some (_,path,id) := providers.find? (fun entry => entry.1.alias == step.alias)
      | throw "unbound"
    let some (fact,handler) ← inst.lookupHandler path | throw "unbound"
    unless handler.id == id do throw "handler_gone"
    let n ← seq.modifyGet fun n => (n,n+1)
    let page ← ExceptT.mk (inst.readProvider actor (goal ++ "/" ++ toString n) fact handler request cancel)
    check
    let .ok id := page.getObjValAs? String "id" | throw "invalid_answer"
    revisions.modify fun ids => if (ids.lookup step.alias).isSome then ids else (step.alias,.str id) :: ids
    return page
  let rows ← IO.mkRef (#[] : Array Lean.Json)
  let emit : ModuleQuery.Emit := fun value => do
    if let some (conn,demand,_) := stream then
      check
      conn.push (← inst.answer demand.path goal value)
      unless ← demand.spend cancel do throw "cancelled"
      check
    else rows.modify (·.push value)
  let run : ModuleQuery.Flow Unit := do
    check
    if let some (conn,demand,_) := stream then
      -- The open acknowledgment pins the snapshot without forcing any source.
      conn.push (← inst.answer demand.path goal (Lean.Json.mkObj [("ready",true),("commit",version.id)]))
      unless ← demand.spend cancel do throw "cancelled"
      check
    plan.drive inst.store version remote cancel.get emit (stream.bind (·.2.2)) stream.isSome
    check
  if let .error reason ← run.run then return .error reason
  if stream.isSome then return .ok .null
  let ids ← revisions.get
  let values := Lean.Json.arr (← rows.get)
  if let .lookup := plan.output then
    let revision := (ids.lookup "input").getD (.str version.id)
    return .ok (Lean.Json.mkObj [("rows",values), ("sourceId",revision), ("commit",version.id)])
  let analysis := if plan.mode == .analyze then [("plan", plan.explain)] else []
  return .ok (Lean.Json.mkObj ([("rows", values), ("commit", Lean.Json.str version.id),
    ("sourceIds", Lean.Json.mkObj ids)] ++ analysis))

def Instance.act (inst : Instance) (conn : Conn) (actor : Actor) (token goal : String) (e : Letter)
    (cc : ChainCommit) (goalPath : List String) : IO (Array Lean.Json) := do
  let root := inst.root
  if let (.tag .manifest :: rest, .goal) := (e.path, e.verb) then
    -- Inspect one capability, or with `list` everything under a prefix.
    let facts ← inst.facts.get
    let groups ← inst.groups
    let see := fun p => maySee groups facts actor.admin actor.id actor.login p && actor.permits ("manifest" :: p)
    let pre := keysOf rest
    if (e.body.getObjValAs? Bool "list").toOption == some true then
      let found := facts.toList.filterMap fun (_, f) =>
        if pre.isPrefixOf f.path && see f.path then some (factJson facts see f) else none
      return ← inst.done goalPath goal (Lean.Json.mkObj [("facts", Lean.Json.arr found.toArray)])
    -- What the asker may not see is, to them, not there.
    let some f := (facts[capKey pre]?).filter (see ·.path) | return ← inst.refuse goalPath goal "not_found"
    return ← inst.done goalPath goal (factJson facts see f)
  match Op.decode (e.path, e.verb, e.body) with
  | some (.query scope q) =>
    -- What a scope's names refer to, in name order. The scope is the one on the path.
    -- Inside an open transaction, a read is an ordinary read at the end of its line.
    let branch ← match ← inst.txOf actor q with
      | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
      | .ok (some t) => pure [("branch", (t.tip : Lean.Json))]
      | .ok none => pure []
    let scopeKeys := keysOf scope
    let includeLive := (q.getObjValAs? Bool "includeLive").toOption == some true
    let lang := (q.getObjValAs? String "language").toOption
    if let (.ok about, .ok more) := (q.getObjValAs? String "goal", q.getObjValAs? Nat "credit") then
      let some demand := (← inst.queryDemand.get)[about]? | return ← inst.refuse goalPath goal "unknown_goal"
      unless demand.owner == conn.id && demand.path == goalPath && demand.caller == actor.id do
        return ← inst.refuse goalPath goal "forbidden"
      demand.grant more
      return #[← inst.finish goalPath goal]
    if lang == some "lookup" || (q.getObjVal? "modules").isOk then
      let [scopeName] := scopeKeys | return ← inst.refuse goalPath goal "invalid_query"
      unless branch.isEmpty && !(q.getObjVal? "commit").isOk && !(q.getObjVal? "branch").isOk &&
          !includeLive do
        return ← inst.refuse goalPath goal "invalid_query"
      let parsed := ModuleQuery.plan scopeName q
      if let .error msg := parsed then return ← inst.refuse goalPath goal "invalid_query" msg
      let .ok plan := parsed | return ← inst.refuse goalPath goal "invalid_query"
      let streaming := (q.getObjValAs? Bool "stream").toOption == some true
      let mut cursor := none
      if streaming then
        unless plan.mode == .execute && (q.getObjValAs? Nat "credit").toOption == some 0 do
          return ← inst.refuse goalPath goal "invalid_query" "Open an execute stream with zero credit"
        let mut rules := none
        if let .fixpoint rel := plan.output then
          let depth := (q.getObjValAs? Nat "depth").toOption
          if (q.getObjVal? "depth").isOk && depth.isNone then return ← inst.refuse goalPath goal "invalid_query"
          match RuleStream.start rel.program depth with
          | .error reason => return ← inst.refuse goalPath goal "invalid_query" reason
          | .ok t => rules := some t
        let demand : QueryDemand := ⟨conn.id, goalPath, actor.id, ← Std.Mutex.new 0, ← Std.Condvar.new⟩
        inst.queryDemand.modify (·.insert goal demand)
        cursor := some (conn,demand,rules)
      -- The browser may answer on this same connection. Release its reader first.
      let cancel ← IO.mkRef false
      inst.streamCancels.modify (·.insert goal (conn.id, cancel))
      discard <| IO.asTask (prio := .dedicated) do
        try
          let result ← inst.runModuleQuery actor token goal plan cancel cursor
          unless ← cancel.get do
            match result with
            | .ok value =>
              if streaming then conn.push (← inst.finishExhausted goalPath goal)
              else for frame in ← inst.done goalPath goal value do conn.push frame
            | .error reason => conn.push (← inst.refusal goalPath goal reason)
        catch _ =>
          unless ← cancel.get do conn.push (← inst.refusal goalPath goal "query_failed")
        finally
          if streaming then inst.queryDemand.modify (·.erase goal)
          inst.streamCancels.modify (·.erase goal)
      return #[]
    let visibleLiveFacts : IO (List (Fact × Lean.Json)) := do
      let facts ← inst.facts.get
      let groups ← inst.groups
      let see := fun p => maySee groups facts actor.admin actor.id actor.login p && actor.permits ("manifest" :: p)
      let pre := scopeKeys ++ ((q.getObjValAs? (List String) "prefixPath").toOption.getD [])
      let preStr := (q.getObjValAs? String "prefix").toOption.getD ""
      let onlineOnly := (q.getObjValAs? Bool "online").toOption
      let wantStream := (q.getObjValAs? String "streamKind").toOption
      pure <| facts.toList.filterMap fun (_, f) =>
        let pathStr := "/".intercalate f.path
        let relStr := "/".intercalate (f.path.drop scopeKeys.length)
        let matchesScope := pre.isPrefixOf f.path
        let matchesPrefix := preStr.isEmpty || pathStr.startsWith preStr || relStr.startsWith preStr
        let matchesOnline := onlineOnly.all (· == f.isOnline)
        let matchesStream := wantStream.all fun k =>
          f.says.stream.map (·.1) == some k
        if matchesScope && matchesPrefix && matchesOnline && matchesStream && see f.path then
          some (f, factJson facts see f)
        else none
    if lang == some "facts" then
      let found ← visibleLiveFacts
      return ← inst.done goalPath goal (Lean.Json.mkObj [("facts", Lean.Json.arr (found.map (·.2)).toArray)])
    if lang == some "pointers" then
      let s :: _ := scopeKeys | return ← inst.refuse goalPath goal "invalid_request"
      let res ← Service.handle inst.store root (serviceArgs "pointers" token q ([("scope", (s : Lean.Json))] ++ branch))
      if includeLive then
        let found ← visibleLiveFacts
        let res := match res with
          | .obj _ => res.setObjVal! "live" (Lean.Json.arr (found.map (·.2)).toArray)
          | other => other
        return ← inst.answered goalPath goal res
      return ← inst.answered goalPath goal res
    let extraNodes : Array FNode ← if includeLive then
        let found ← visibleLiveFacts
        pure (found.map fun (f, _) => factToNode f).toArray
      else pure #[]
    let withinScope := scopeKeys.head?
    -- Streaming store query (`"stream": true`): push each matching row directly to the
    -- querier as disk cursors are visited, and write the exhaustive `0 = ∅` marker (`end`)
    -- when the search completes.
    if (q.getObjValAs? Bool "stream").toOption == some true &&
        (lang == some "type" || lang == some "sql" || lang == some "datalog") then
      let head ← inst.store.head
      let branchId := (branch.lookup "branch").bind fun j => (j.getStr?).toOption
      let reqCommit := (q.getObjValAs? String "commit").toOption
      let targetId := (branchId <|> reqCommit).getD head.id
      let some version ← inst.store.find? targetId
        | return ← inst.refuse goalPath goal "unknown_commit"
      let rules ← Service.rulesOf inst.store version
      if rules.isEmpty then
        let baseVisible ← Pudding.Auth.reading root fun _ c =>
          pure (c.visible actor.principal.user.id actor.principal.limits)
        let visible := fun s => baseVisible s && withinScope.all (· == s) &&
          (s != Persist.ownScope "chains" || withinScope == some (Persist.ownScope "chains"))
        let aliases : PuddingDB.Query.Aliases ← match q.getObjVal? "aliases" with
          | .ok value =>
            match (fromJson? value : Except String PuddingDB.Query.Aliases) with
            | .ok a => pure a
            | .error e => return ← inst.refuse goalPath goal "invalid_query" e
          | .error _ => pure []
        let .ok spec := q.getObjVal? "spec"
          | return ← inst.refuse goalPath goal "invalid_query" "missing spec"
        let cancelRef ← IO.mkRef false
        let runStream : (Lean.Json → IO Bool) → IO (Except String Unit) ← match lang with
          | some "type" =>
            match (fromJson? spec : Except String PuddingDB.Schema) with
            | .error e => return ← inst.refuse goalPath goal "invalid_query" e
            | .ok schema => pure fun emit => do
              Graphlang.NodeQuery.streamType inst.store version visible extraNodes schema emit cancelRef.get
              return .ok ()
          | some "sql" =>
            let plan := spec.getStr? >>= fun sql =>
              PuddingDB.Query.plan sql ((q.getObjVal? "params").toOption.getD .null) aliases
            match plan with
            | .error e => return ← inst.refuse goalPath goal "invalid_query" e
            | .ok p => pure fun emit =>
              Graphlang.NodeQuery.streamSql inst.store version visible extraNodes p emit cancelRef.get
          | some "datalog" =>
            match (fromJson? spec : Except String PuddingDB.Datalog.Program) with
            | .error e => return ← inst.refuse goalPath goal "invalid_query" e
            | .ok prog =>
              let lim := if actor.principal.user.role == .admin then none else some 5000000
              pure fun emit =>
                Graphlang.NodeQuery.streamDatalog inst.store version visible extraNodes prog aliases lim emit cancelRef.get
          | _ => return ← inst.refuse goalPath goal "invalid_query" "unsupported language"
        inst.streamCancels.modify (·.insert goal (conn.id, cancelRef))
        discard <| IO.asTask (prio := .dedicated) do
          try
            let res ← runStream fun rowJson => do
              if ← cancelRef.get then return false
              conn.push (← inst.answer goalPath goal rowJson)
              return true
            match res with
            | .ok () =>
              unless ← cancelRef.get do
                conn.push (← inst.finishExhausted goalPath goal)
            | .error e =>
              conn.push (← inst.refusal goalPath goal "invalid_query" e)
          finally
            inst.streamCancels.modify (·.erase goal)
        return #[]
    let within := match scopeKeys with | s :: _ => [("within", (s : Lean.Json))] | [] => []
    inst.answered goalPath goal (← Service.handle inst.store root (serviceArgs "query" token q (within ++ branch)) [] #[] extraNodes)
  | some (.commit scope diff) =>
    let .ok tx := (diff.getObjVal? "transaction").bind Persist.txOfWire
      | inst.refuse goalPath goal "invalid_transaction"
    let places := Pudding.Auth.placesOf tx.writes
    if let s :: _ := keysOf scope then
      unless places.all (·.scope == s) do
        return ← inst.refuse goalPath goal "outside_scope"
    match ← inst.txOf actor diff with
    | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
    | .ok (some t) =>
      -- A commit inside an open transaction goes on the end of its line, checked as any commit is.
      let allowed ← Pudding.Auth.reading root fun _ c =>
        pure (c.commitTo? actor.id actor.principal.limits places).isSome
      unless allowed do return ← inst.refuse goalPath goal "forbidden"
      match ← inst.stage t actor.id tx cc with
      | .error e => return ← inst.rejected goalPath goal e
      | .ok next =>
        return ← inst.done goalPath goal (Lean.Json.mkObj
          [("in", next.id), ("id", next.tip), ("commits", ((next.commits : Nat) : Lean.Json))])
    | .ok none => pure ()
    let replEntry : Cluster.ReplicationEntry := {
      sourceId := goal, author := actor.login, message := tx.message,
      writes := tx.writes, chain := cc.writes }
    let prepared ← match ← inst.quorumPrepare replEntry with
      | .error reason => return ← inst.refuse goalPath goal reason
      | .ok ps => pure ps
    let result ← Service.handle inst.store root (serviceArgs "commit" token diff) cc.writes
    if let .ok id := result.getObjValAs? String "id" then
      cc.mark
      inst.quorumApply replEntry
      inst.notify id places
    else
      inst.quorumUnlock goal
      Cluster.abortPeers inst.cluster prepared goal
    inst.answered goalPath goal result
  | some (.subscribe pre cursor) =>
    let scope :: rest := keysOf pre | inst.refuse goalPath goal "invalid_request"
    if scope == "manifest" then
      -- Follow capability facts under a prefix: what is there now, then each change.
      let permits := fun p => actor.permits ("sub" :: "manifest" :: p)
      inst.factSubs.modify (·.push ⟨actor.id, actor.login, actor.admin, permits, goal, rest, conn, goalPath⟩)
      let facts ← inst.facts.get
      let groups ← inst.groups
      let see := fun p => maySee groups facts actor.admin actor.id actor.login p && permits p
      let found := facts.toList.filterMap fun (_, f) =>
        if rest.isPrefixOf f.path && see f.path then some (factJson facts see f) else none
      return #[← inst.answer goalPath goal (Lean.Json.mkObj [("facts", Lean.Json.arr found.toArray)])]
    let head ← inst.store.head
    inst.subs.modify (·.push ⟨goal, scope, token, conn, goalPath, actor.chain, actor.expires⟩)
    -- From a cursor: one answer for each commit since then that changed the scope, oldest
    -- first. If the cursor is not in this history, or is too far back, only `behind` says so.
    let mut replayed := #[]
    let mut behind := false
    if let .ok from_ := cursor.getObjValAs? String "cursor" then
      if from_ != head.id then
        match ← changesSince inst.store head scope from_ with
        | some ids =>
          for id in ids do
            replayed := replayed.push (← inst.answer goalPath goal (Lean.Json.mkObj
              [("commit", id), ("scope", scope), ("replay", true)]))
        | none => behind := true
    return replayed.push (← inst.answer goalPath goal (Lean.Json.mkObj
      [("commit", head.id), ("scope", scope), ("behind", behind)]))
  | some (.fetch down from_) =>
    let branch ← match ← inst.txOf actor from_ with
      | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
      | .ok within => pure (within.map (·.tip))
    match ← fetch inst.store (keysOf down) from_ branch with
    | .ok value => inst.answered goalPath goal value
    | .error reason => inst.refuse goalPath goal reason
  | some (.grant _ limits) =>
    -- A session grant is not narrowed by a chain's caveats, so a chain may not ask for one.
    unless actor.chain.isEmpty do return ← inst.refuse goalPath goal "extend_it_yourself"
    inst.answered goalPath goal (← Service.handle inst.store root (serviceArgs "grant" token limits))
  | some (.revoke _ which) =>
    match (which.getObjValAs? String "id").toOption with
    | some id =>
      -- A delegation step is revoked by whoever holds a chain it is in, or by the account
      -- that issued it. Everything delegated from it ends with it (`Token.revoke_cascades`).
      unless actor.chain.contains id || (actor.chain.isEmpty && (← inst.issued.get)[id]? == some actor.id) do
        return ← inst.refuse goalPath goal "forbidden"
      inst.revoked.modify fun r => if r.contains id then r else id :: r
      inst.kept.keep ("revoke " ++ id) (Persist.put delegationsScope ("revoked/" ++ id) (Read.ofStr id) :: cc.writes)
      cc.mark
      Cluster.broadcastMeta inst.cluster "revoke" id actor.id
      inst.done goalPath goal (Lean.Json.mkObj [("revoked", id)])
    | none =>
      unless actor.chain.isEmpty do return ← inst.refuse goalPath goal "invalid_request"
      inst.answered goalPath goal (← Service.handle inst.store root (serviceArgs "revoke" token .null))
  | some (.declare cap body) =>
    let path := keysOf cap
    let key := capKey path
    let existing := (← inst.facts.get)[key]?
    -- Scoped role attachments (`attach/...`) may be updated or tombstoned by any account
    -- authorized by `mayDeclare` (e.g., a station editor swapping cue senders live).
    let isScopedAttach := path.head? == some "attach"
    if existing.any (fun f => f.owner != actor.id && !actor.admin && !isScopedAttach) then
      return ← inst.refuse goalPath goal "taken"
    -- What is owed goes when it is discharged. Only an administrator may write it off.
    if existing.any Fact.owed && !(actor.admin && (body.getObjValAs? Bool "tombstone").toOption == some true) then
      return ← inst.refuse goalPath goal "owed"
    if (body.getObjValAs? Bool "tombstone").toOption == some true then
      if existing.any Fact.durable then
        match ← inst.save key none cc goal (existing.map (·.value)) (inst.facts.modify (·.erase key)) with
        | .error reason => return ← inst.refuse goalPath goal reason
        | .ok () => pure ()
      else
        inst.facts.modify (·.erase key)
      if existing.any (·.conn.isSome) then
        Cluster.broadcastPresence inst.cluster "del" (← inst.selfAddr.get) path actor.id actor.login .null .null
      inst.refresh [] (if existing.isSome then [path] else [])
      return ← inst.done goalPath goal (Lean.Json.mkObj [("withdrawn", toJson path)])
    -- A new proof replaces what it states and leaves the rest (`Mode.persistent`).
    let stated := (body.getObjVal? "manifest").toOption.map Eval.data
    -- A value can only be stated of something that is bound.
    if stated.isNone && existing.isNone then return ← inst.refuse goalPath goal "unbound"
    let manifest := stated.getD ((existing.map (·.manifest)).getD (Canon.canon <| Read.obj []))
    unless validManifest manifest do
      return ← inst.refuse goalPath goal "invalid_manifest"
    let isVariable := (Read.Manifest.read manifest).var
    let fact : Fact := {
      path, owner := actor.id, login := actor.login, manifest
      value := ((body.getObjVal? "value").toOption.map Eval.data).getD ((existing.map (·.value)).getD Read.null)
      -- Stating a manifest binds the name: to the instance if it is a variable, and
      -- otherwise to this connection, which then answers goals here.
      conn := if isVariable then none else if stated.isSome then some conn else existing.bind (·.conn) }
    if fact.durable then
      match ← inst.save key (some fact) cc goal (existing.map (·.value)) (inst.facts.modify (·.insert key fact)) with
      | .error reason => return ← inst.refuse goalPath goal reason
      | .ok () => pure ()
    else if existing.any Fact.durable then
      match ← inst.save key none cc goal (existing.map (·.value)) (inst.facts.modify (·.insert key fact)) with
      | .error reason => return ← inst.refuse goalPath goal reason
      | .ok () => pure ()
    else
      inst.facts.modify (·.insert key fact)
    inst.refresh [key] []
    if fact.conn.isSome then
      Cluster.broadcastPresence inst.cluster "put" (← inst.selfAddr.get) fact.path fact.owner fact.login
        (Eval.dataJson fact.manifest) (Eval.dataJson fact.value)
      -- Whatever is owed a reversal by this capability can now have it.
      let waiting := (← inst.facts.get).toList.filter fun (_, f) =>
        f.owed && f.says.undo == some path
      unless waiting.isEmpty do
        discard <| IO.asTask (prio := .dedicated) do
          for (k, _) in waiting do
            try discard <| inst.repay k catch _ => pure ()
    inst.done goalPath goal (Lean.Json.mkObj [("declared", toJson path)])
  | some (.invoke cap args) =>
    if keysOf cap == ["session"] then
      return ← inst.done goalPath goal (Lean.Json.mkObj
        [("id", actor.id), ("login", actor.login), ("role", actor.role), ("limits", actor.limits)])
    if keysOf cap == ["ping"] then
      return ← inst.done goalPath goal (Lean.Json.mkObj [("ok", true)])
    if keysOf cap == ["eval"] then
      return ← inst.eval conn actor goalPath goal args
    if keysOf cap == ["transaction"] then
      return ← inst.transaction actor goalPath goal args cc
    if let ["transaction", op] := keysOf cap then
      return ← inst.transact conn actor goalPath goal op args cc
    if keysOf cap == ["persist"] then
      return ← inst.persist actor goalPath goal args cc
    if keysOf cap == ["delegate"] then
      -- The first step of a chain: the account's own key delegates to the key given. Whoever
      -- holds a chain extends it themselves, with the key it was delegated to.
      unless actor.chain.isEmpty do return ← inst.refuse goalPath goal "extend_it_yourself"
      let .ok to := args.getObjValAs? String "to" | return ← inst.refuse goalPath goal "invalid_request"
      let some (rootKey, _) ← Pudding.Auth.keyOf root actor.login | return ← inst.refuse goalPath goal "no_key"
      let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
      let step := Lean.Json.mkObj ([("id", (goal : Lean.Json)), ("to", (to : Lean.Json)),
        ("caveats", (args.getObjVal? "caveats").toOption.getD (Lean.Json.arr #[]))] ++
        ((args.getObjValAs? Nat "seconds").toOption.map fun n => [("expires", ((now + n : Nat) : Lean.Json))]).getD [])
      let some sig ← Pudding.Auth.signAs root actor.id delegationSpace (stepBytes rootKey "" step)
        | return ← inst.refuse goalPath goal "no_key"
      inst.issued.modify (·.insert goal actor.id)
      inst.kept.keep ("delegate " ++ goal) (Persist.put delegationsScope ("issued/" ++ goal) (Read.ofStr actor.id) :: cc.writes)
      cc.mark
      Cluster.broadcastMeta inst.cluster "issue" goal actor.id
      return ← inst.done goalPath goal (Lean.Json.mkObj
        [("root", rootKey), ("steps", Lean.Json.arr #[step.setObjVal! "sig" sig])])
    if let "group" :: op := keysOf cap then
      return ← inst.group actor goalPath goal op args
    let facts ← inst.facts.get
    let groups ← inst.groups
    let path := keysOf cap
    let key := capKey path
    let see := maySee groups facts actor.admin actor.id actor.login
    let canInvoke := mayInvoke groups facts actor.admin actor.id actor.login path
    -- Nothing is bound here: a reference error, for whoever is allowed to know that.
    let some fact := facts[key]? | inst.refuse goalPath goal (if canInvoke then "unbound" else "forbidden")
    if let some (.handler _ _ expected) := Module.Import.decode goalPath then
      let kind := ((Read.get fact.manifest "module").bind Read.str?).getD ""
      let actual := if fact.says.linear then Mode.linear else Mode.persistent
      unless Module.Import.exported expected kind actual do
        return ← inst.refuse goalPath goal "not_exported"
      -- Variable reads have no arguments. Never interpret set, lease or settlement
      -- operations as part of a query export.
      if fact.variable && (!fact.says.readOnly || fact.says.pool || !args.isNull) then
        return ← inst.refuse goalPath goal "invalid_query"
    let readOnly := fact.says.readOnly
    let some handler := fact.conn
      | if let some targetPeer := fact.remotePeer then
          -- Answered on another instance: checked here, then passed to the peer that holds
          -- the connection.
          unless canInvoke do return ← inst.refuse goalPath goal "forbidden"
          if readOnly then return ← inst.refuse goalPath goal "read_only"
          unless fact.ready do return ← inst.refuse goalPath goal "not_ready" (factJson facts see fact)
          if let some inputs := fieldsIn fact.manifest "inputs" then
            if (Judge.checkContract [] inputs (Eval.data args)).isNone then
              return ← inst.refuse goalPath goal "contract" "the arguments do not fit the inputs"
          let within ← match ← inst.txOf actor args with
            | .ok within => pure within
            | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
          if let some t := within then
            inst.journal t.id (.effect goal path (Eval.data args) fact.says.undo none ⟨actor.id, actor.login⟩ :: ·)
          match ← Cluster.forwardInvoke inst.cluster targetPeer goal path args actor.id actor.login with
          | .ok val =>
            if let some t := within then inst.journal t.id (Journal.answer goal (Eval.data val))
            return ← inst.done goalPath goal val
          -- Whether it happened over there is not known, so it stays journaled.
          | .error reason => return ← inst.refuse goalPath goal reason
        unless fact.variable do return ← inst.refuse goalPath goal "unbound"
        -- A variable: the instance is its handler.
        if fact.owed && (args.getObjValAs? Bool "discharge").toOption == some true then
          unless canInvoke do return ← inst.refuse goalPath goal "forbidden"
          discard <| IO.asTask (prio := .dedicated) do
            let outs ← try
                match ← inst.repay key with
                | .ok value => inst.done goalPath goal (Lean.Json.mkObj [("discharged", toJson path), ("answer", value)])
                | .error reason => inst.refuse goalPath goal reason
              catch err => inst.refuse goalPath goal "failed" (toString err)
            for out in outs do conn.push out
          return #[]
        if fact.says.pool then
          let reading := args.isNull || args == Lean.Json.mkObj []
          unless reading || canInvoke do return ← inst.refuse goalPath goal "forbidden"
          let within ← match ← inst.txOf actor args with
            | .ok within => pure within
            | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
          if let some t := within then
            -- A lease reserved in a transaction is settled when the transaction closes. Until
            -- then it only says which way.
            for verb in ["consume", "release"] do
              if let some lease := (args.getObjValAs? String verb).toOption then
                let found := (← inst.journalOf t.id).findSome? fun
                  | .lease id pool _ settle _ => if id == lease && pool == path then some settle else none
                  | .effect .. => none
                let some settled := found | return ← inst.refuse goalPath goal "unknown_lease"
                if settled.isSome then return ← inst.refuse goalPath goal "settled"
                inst.journal t.id (Journal.settle lease path (verb == "consume"))
                return ← inst.done goalPath goal (Lean.Json.mkObj [("lease", lease), ("settles", verb), ("at", "close")])
          else
            -- Transaction-locked leases: a lease reserved inside an open transaction cannot
            -- be settled from outside that transaction.
            for verb in ["consume", "release"] do
              if let some lease := (args.getObjValAs? String verb).toOption then
                if let some ownerTx ← inst.leaseOwnerTx path lease then
                  return ← inst.refuse goalPath goal "lease_locked" ownerTx
          let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
          -- A lease is named by part of the goal's hash, small enough to be written as a literal.
          match poolOp now (Merkle.sha256 goal.toUTF8 % 2 ^ 63) fact.value (PoolAsk.read (Eval.data args)) with
          | .error (reason, detail) => return ← inst.refuse goalPath goal reason detail
          | .ok (value, answer) =>
            unless value == fact.value do
              let next := { fact with value }
              if next.durable then
                match ← inst.save key (some next) cc goal (some fact.value) (inst.facts.modify (·.insert key next)) with
                | .error reason => return ← inst.refuse goalPath goal reason
                | .ok () => pure ()
              else
                inst.facts.modify (·.insert key next)
              inst.refresh [key] []
            if let (some t, .ok lease, .ok amount) :=
                (within, answer.getObjValAs? String "lease", answer.getObjValAs? Nat "amount") then
              inst.journal t.id (.lease lease path amount none ⟨actor.id, actor.login⟩ :: ·)
            return ← inst.done goalPath goal answer
        let within ← match ← inst.txOf actor args with
          | .ok within => pure within
          | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
        let current ← match within with
          | some t => pure (((← inst.txFact t key).map (·.value)).getD fact.value)
          | none => pure fact.value
        match (args.getObjVal? "set").toOption with
        | none => return ← inst.done goalPath goal (Eval.dataJson ((cell .get current).2.headD Read.null))
        | some stated =>
          let v := Eval.data stated
          unless canInvoke && (actor.admin || !path.head?.any adminOnly.contains) do
            return ← inst.refuse goalPath goal "forbidden"
          if readOnly then return ← inst.refuse goalPath goal "read_only"
          if let some t := within then
            -- Inside an open transaction the write is a commit on its line.
            let written : Fact := { fact with value := (cell (.set v) current).1 }
            let stx : Persist.Transaction :=
              { base := t.tip, message := "set " ++ "/".intercalate path, writes := [Fact.write key (some written)] }
            match ← inst.stage t actor.id stx cc with
            | .error e => return ← inst.rejected goalPath goal e
            | .ok _ => return ← inst.done goalPath goal stated
          let next := { fact with value := (cell (.set v) fact.value).1 }
          if next.durable then
            match ← inst.save key (some next) cc goal (some fact.value) (inst.facts.modify (·.insert key next)) with
            | .error reason => return ← inst.refuse goalPath goal reason
            | .ok () => pure ()
          else
            inst.facts.modify (·.insert key next)
          inst.refresh [key] []
          return ← inst.done goalPath goal (Eval.dataJson next.value)
    unless canInvoke do return ← inst.refuse goalPath goal "forbidden"
    -- More credit for an invocation this connection has open: the handler may send that many more.
    if let (.ok about, .ok more) := (args.getObjValAs? String "goal", args.getObjValAs? Nat "credit") then
      if let some p := (← inst.pending.get)[about]? then
        if p.asker.id == conn.id && p.handler == handler.id then
          inst.pending.modify (·.insert about { p with credit := p.credit.map (·.grant more) })
          handler.push (← inst.envelope (pathStrings e.path) "goal" (Lean.Json.mkObj
            [("goal", about), ("credit", more), ("more", true)]))
          return #[← inst.finish goalPath goal]
    if readOnly then return ← inst.refuse goalPath goal "read_only"
    unless fact.ready do
      return ← inst.refuse goalPath goal "not_ready" (factJson facts see fact)
    -- The arguments must inhabit the manifest's inputs before the handler is troubled.
    let bound ← match fieldsIn fact.manifest "inputs" with
      | none => pure (some [])
      | some inputs => pure (Judge.checkContract [] inputs (Eval.data args))
    let some bound := bound | inst.refuse goalPath goal "contract" "the arguments do not fit the inputs"
    let contract := (fieldsIn fact.manifest "outcomes").map fun outcomes => (bound, outcomes)
    let depOutcome := ((Read.get fact.manifest "outcomeType").filter (· != Read.null)).map fun spec =>
      let callFrames := match DepCheck.typedNodeOf args with
        | .ok argNode => [argNode]
        | .error _ => []
      ((DepCheck.Spec.read spec).toOption, callFrames)
    let within ← match ← inst.txOf actor args with
      | .ok within => pure within
      | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
    let linear := fact.says.linear
    if linear then inst.board.modify fun b => ⟨goal :: b.pending, []⟩
    -- Inside a transaction it is journaled before the handler hears of it.
    if let some t := within then
      inst.journal t.id (.effect goal path (Eval.data args) fact.says.undo none ⟨actor.id, actor.login⟩ :: ·)
    -- An asker that names a credit gets at most that many answers until it grants more.
    let credit := if linear then none else (args.getObjValAs? Nat "credit").toOption
    inst.pending.modify (·.insert goal
      { asker := conn, askerPath := goalPath, handlerPath := some (pathStrings e.path),
        handler := handler.id, linear, contract, depOutcome,
        credit := credit.map fun n => Graphlang.Mesh.Credit.grant n {}, handlerConn := some handler,
        tx := within.map (·.id) })
    -- The handler sees who is asking, and never the asker's token.
    handler.push (← inst.envelope (pathStrings e.path) "goal" (Lean.Json.mkObj
      ([("goal", (goal : Lean.Json)), ("from", Lean.Json.mkObj [("id", actor.id), ("login", actor.login)]),
        ("args", args)] ++ (credit.map fun n => [("credit", (n : Lean.Json))]).getD [])))
    return #[]
  | some (.answer _ body) =>
    let .ok about := body.getObjValAs? String "goal" | inst.refuse goalPath goal "invalid_request"
    let some p := (← inst.pending.get)[about]? | inst.refuse goalPath goal "unknown_goal"
    unless p.handler == conn.id do return ← inst.refuse goalPath goal "unknown_goal"
    let value := (body.getObjVal? "value").toOption.getD .null
    -- Whatever it answered, it did something: the journal keeps the first answer.
    if let some tx := p.tx then
      inst.journal tx (Journal.answer about (Eval.data value))
    -- An answer must inhabit the outcomes, given what the arguments bound.
    if let some (bound, outcomes) := p.contract then
      unless (Judge.checkContract bound outcomes (Eval.data value)).isSome do
        inst.pending.modify (·.erase about)
        inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
        unless p.closed do
          p.asker.push (← inst.refusal p.askerPath about "contract_broken" "the answer does not fit the outcomes")
        return ← inst.refuse goalPath goal "contract_broken"
    -- An `outcomeType` is checked (`MDep.check`) before the answer goes anywhere.
    if let some (spec, callFrames) := p.depOutcome then
      let depOk := match spec, DepCheck.typedNodeOf value with
        | some spec, .ok answer => Judge.checkType spec callFrames answer
        | _, _ => false
      unless depOk do
        inst.pending.modify (·.erase about)
        inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
        unless p.closed do
          p.asker.push (← inst.refusal p.askerPath about "type_error" "the handler answer failed dependent type check")
        return ← inst.refuse goalPath goal "type_error"
    if p.linear then
      -- A linear goal is discharged once: its first answer is also its last.
      let next ← inst.board.modifyGet fun b =>
        match discharge .linear b about () with
        | some b' => (true, ⟨b'.pending, []⟩)
        | none => (false, b)
      unless next do return ← inst.refuse goalPath goal "discharged"
      inst.pending.modify (·.insert about { p with closed := true })
      p.asker.push (← inst.answer p.askerPath about value)
      p.asker.push (← inst.finish p.askerPath about)
      return #[← inst.finish goalPath goal]
    -- Nothing is passed on that was not asked for.
    let credit ← match p.credit with
      | none => pure none
      | some c =>
        match c.pass with
        | none => return ← inst.refuse goalPath goal "no_credit"
        | some c => pure (some c)
    inst.pending.modify (·.insert about { p with credit })
    p.asker.push (← inst.answer p.askerPath about value)
    return #[← inst.finish goalPath goal]
  | some (.finish _ body) =>
    let .ok about := body.getObjValAs? String "goal" | inst.refuse goalPath goal "invalid_request"
    if let some (ownerConn, cancelRef) := (← inst.streamCancels.get)[about]? then
      if ownerConn == conn.id then
        cancelRef.set true
        if let some d := (← inst.queryDemand.get)[about]? then d.grant 0
        inst.streamCancels.modify (·.erase about)
        return #[← inst.finish goalPath goal]
    if let some p := (← inst.pending.get)[about]? then
      if p.asker.id == conn.id && p.handler != conn.id then
        -- The asker has had enough. The handler is told, and nothing more is passed on.
        inst.pending.modify (·.erase about)
        inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
        if let some h := p.handlerConn then h.push (← inst.finish (p.handlerPath.getD p.askerPath) about)
        return #[← inst.finish goalPath goal]
      unless p.handler == conn.id do return ← inst.refuse goalPath goal "unknown_goal"
      inst.pending.modify (·.erase about)
      inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
      unless p.closed do p.asker.push (← inst.finish p.askerPath about)
      return #[← inst.finish goalPath goal]
    -- Otherwise it is a subscriber ending its own subscription.
    let factSubs ← inst.factSubs.get
    if factSubs.any (fun s => s.goal == about && s.conn.id == conn.id) then
      inst.factSubs.set (factSubs.filter fun s => !(s.goal == about && s.conn.id == conn.id))
      return #[← inst.finish goalPath goal]
    let subs ← inst.subs.get
    unless subs.any (fun s => s.goal == about && s.conn.id == conn.id) do
      return ← inst.refuse goalPath goal "unknown_goal"
    inst.subs.set (subs.filter fun s => !(s.goal == about && s.conn.id == conn.id))
    return #[← inst.finish goalPath goal]
  | some (.refuse _ body) =>
    let .ok about := body.getObjValAs? String "goal" | inst.refuse goalPath goal "invalid_request"
    let some p := (← inst.pending.get)[about]? | inst.refuse goalPath goal "unknown_goal"
    unless p.handler == conn.id do return ← inst.refuse goalPath goal "unknown_goal"
    inst.pending.modify (·.erase about)
    inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
    if let some tx := p.tx then inst.journal tx (Journal.refuse about)
    unless p.closed do
      p.asker.push (← inst.refusal p.askerPath about ((body.getObjValAs? String "reason").toOption.getD "refused")
        ((body.getObjVal? "detail").toOption.getD .null))
    return #[← inst.finish goalPath goal]
  | none => inst.refuse goalPath goal "unsupported"

/-- Logging in and registering: the only messages accepted without a token. -/
def Instance.anonymous (inst : Instance) (path : List String) (goal : String) (body : Lean.Json) :
    IO (Array Lean.Json) := do
  let .ok name := body.getObjValAs? String "login" | inst.refuse path goal "invalid_request"
  let .ok password := body.getObjValAs? String "password" | inst.refuse path goal "invalid_request"
  if path == ["cap", "login"] then
    match ← Pudding.Auth.login inst.root name password with
    | .success _ token => inst.done path goal (Lean.Json.mkObj [("token", token)])
    | .denied => inst.refuse path goal "unauthorized"
    | .throttled => inst.refuse path goal "throttled"
  else
    match ← Pudding.Auth.register inst.root name password with
    | .ok user => inst.done path goal (Lean.Json.mkObj [("login", user.login)])
    | .error e => inst.refuse path goal "rejected" e.message

/-- Admit a message to its chain through the proved receiver. -/
def Instance.admit (inst : Instance) (base : Right String → Bool) (writer : Nat)
    (caveats : List (Right String → Bool)) (path : List String) (verb : Verb) (body : Lean.Json)
    (prev goal : String) (chain : List String := []) (via : Option Module.Import := none) : IO (Result × Letter × String × ChainState String × Nat) := do
  let number := fun (id : String) => Merkle.sha256 id.toUTF8
  let e : Letter := ⟨parsePath path, verb, body, prev, ⟨writer, chain.map number, caveats⟩⟩
  -- Keep signatures, retries and response chains on the original wire path.
  -- Admission and execution both see the same resolved native right.
  let e := match via with
    | some i => i.route e
    | none => e
  let key := chainKey writer path
  let dead := (← inst.revoked.get).map number
  let (result, st) ← inst.chains.modifyGet fun m =>
    let (st, result) := admitOne (fun _ => base) dead.contains (fun _ => goal) (m.getD key ⟨genesis, []⟩) e
    ((result, st), m.insert key st)
  let seq ← inst.chainSeqs.modifyGet fun m =>
    let cur := m.getD key 0
    if result == .delivered then
      let next := cur + 1
      (next, m.insert key next)
    else (cur, m)
  return (result, e, key, st, seq)

/-- Apply an incoming `ReplicationEntry` from a peer atomically to local disk, update
in-memory durable facts & chains BEFORE releasing `preparedLocks`, and fan out to live
`sub/<scope>` & `sub/manifest/` subscribers. -/
def Instance.applyIncomingRepl (inst : Instance) (entry : Cluster.ReplicationEntry) :
    IO (Except String String) :=
  inst.replTurn.atomically (m := IO) do
    try
      if (← inst.replicated.get).contains entry.sourceId then
        return .ok "duplicate"
      let head ← inst.store.head
      -- It was merged where it was made; here it is written as it stands.
      match ← inst.store.commit entry.author { base := head.id, message := entry.message, writes := [] }
          none (entry.writes ++ entry.chain) false with
      | .error e =>
        return .error s!"replication publish failed: {(toJson e).compress}"
      | .ok landed =>
        let commitId := landed.id
        inst.recordRepl entry
        -- The facts in memory follow before the lock is released.
        let mut touched : List String := []
        let mut gone : List (List String) := []
        for w in entry.writes do
          if w.place.scope == factsScope then
            let some name := Read.str? w.place.key | continue
            match w.node with
            | some n =>
              if let some f := Fact.ofKept n then
                let conn := ((← inst.facts.get)[name]?).bind (·.conn)
                inst.facts.modify (·.insert name { f with conn })
                touched := name :: touched
            | none =>
              if let some old := (← inst.facts.get)[name]? then
                inst.facts.modify (·.erase name)
                gone := old.path :: gone
        -- And the chains, so a message resent to this instance is a duplicate here too.
        for w in entry.chain do
          if w.place.scope == chainsScope then
            if let (some name, some (st, seq)) := (Read.str? w.place.key, w.node.bind chainOfKept) then
              let curSeq := ((← inst.chainSeqs.get)[name]?).getD 0
              if seq ≥ curSeq then
                inst.chains.modify (·.insert name st)
                inst.chainSeqs.modify (·.insert name seq)
        unless touched.isEmpty && gone.isEmpty do
          inst.refresh touched gone
        -- Subscribers here hear of it as they would of a commit made here.
        let userPlaces := (Pudding.Auth.placesOf entry.writes).filter fun (p : Pudding.Auth.Place) => p.scope != factsScope
        unless userPlaces.isEmpty do
          inst.notify commitId userPlaces
        return .ok commitId
    finally
      inst.quorumUnlock entry.sourceId

/-- Handle peer-to-peer `cap/replicate` RPCs (`prepare`, `abort`, `apply`, `catchup`),
authenticated by `GRAPHLANG_CLUSTER_SECRET`. -/
def Instance.handleReplicate (inst : Instance) (path : List String) (goal : String)
    (body : Lean.Json) : IO (Array Lean.Json) := do
  let secret := (body.getObjValAs? String "secret").toOption.getD ""
  unless !inst.cluster.secret.isEmpty && secret == inst.cluster.secret do
    return ← inst.refuse path goal "forbidden"
  let op := (body.getObjValAs? String "op").toOption.getD ""
  let payload := (body.getObjVal? "payload").toOption.getD .null
  match op with
  | "prepare" =>
    let .ok (entry : Cluster.ReplicationEntry) := fromJson? payload
      | return ← inst.refuse path goal "invalid_request"
    let verdict ← inst.replTurn.atomically (m := IO) do
      if (← inst.replicated.get).contains entry.sourceId then
        return "duplicate"
      let facts ← inst.facts.get
      let mismatch := entry.expectFacts.any (!expected facts ·)
      if mismatch then return "conflict"
      let locked ← inst.tryAcquirePrepareLocks entry
      return if locked then "ok" else "conflict"
    if verdict == "duplicate" then
      inst.done path goal (Lean.Json.mkObj [("ok", true), ("duplicate", true)])
    else if verdict == "ok" then
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else
      inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", "conflict")])
  | "abort" =>
    let sourceId := (payload.getObjValAs? String "sourceId").toOption.getD ""
    inst.replTurn.atomically (m := IO) (inst.quorumUnlock sourceId)
    inst.done path goal (Lean.Json.mkObj [("ok", true)])
  | "apply" =>
    let .ok (entry : Cluster.ReplicationEntry) := fromJson? payload
      | return ← inst.refuse path goal "invalid_request"
    match ← inst.applyIncomingRepl entry with
    | .ok cid => inst.done path goal (Lean.Json.mkObj [("ok", true), ("commit", cid)])
    | .error msg => inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", msg)])
  | "meta" =>
    let kind := (payload.getObjValAs? String "kind").toOption.getD ""
    let id := (payload.getObjValAs? String "id").toOption.getD ""
    let owner := (payload.getObjValAs? String "owner").toOption.getD ""
    if kind == "revoke" && !id.isEmpty then
      inst.revoked.modify fun r => if r.contains id then r else id :: r
      inst.kept.keep ("repl revoke " ++ id) [Persist.put delegationsScope ("revoked/" ++ id) (Read.ofStr id)]
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else if kind == "issue" && !id.isEmpty then
      inst.issued.modify (·.insert id owner)
      inst.kept.keep ("repl issue " ++ id) [Persist.put delegationsScope ("issued/" ++ id) (Read.ofStr owner)]
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else
      inst.done path goal (Lean.Json.mkObj [("ok", false)])
  | "presence" =>
    let action := (payload.getObjValAs? String "action").toOption.getD ""
    let peerAddrOpt := Cluster.peerAddrOfPayload payload
    let fpath := (payload.getObjValAs? (List String) "path").toOption.getD []
    let key := capKey fpath
    if action == "put" && peerAddrOpt.isSome && !fpath.isEmpty then
      let f : Fact := {
        path := fpath
        owner := (payload.getObjValAs? String "owner").toOption.getD ""
        login := (payload.getObjValAs? String "login").toOption.getD ""
        manifest := Eval.data ((payload.getObjVal? "manifest").toOption.getD (Lean.Json.mkObj []))
        value := Eval.data ((payload.getObjVal? "value").toOption.getD .null)
        conn := none
        remotePeer := peerAddrOpt }
      inst.facts.modify (·.insert key f)
      inst.refresh [key] []
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else if action == "del" && !fpath.isEmpty then
      let removed ← inst.facts.modifyGet fun m =>
        match m[key]? with
        | some old =>
          if old.remotePeer == peerAddrOpt then (true, m.erase key) else (false, m)
        | none => (false, m)
      if removed then inst.refresh [] [fpath]
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else
      inst.done path goal (Lean.Json.mkObj [("ok", false)])
  | "forward" =>
    let fgoal := (payload.getObjValAs? String "goal").toOption.getD goal
    let fpath := (payload.getObjValAs? (List String) "path").toOption.getD []
    let fargs := (payload.getObjVal? "args").toOption.getD .null
    let callerId := (payload.getObjValAs? String "callerId").toOption.getD ""
    let callerLogin := (payload.getObjValAs? String "callerLogin").toOption.getD ""
    let key := capKey fpath
    let some fact := (← inst.facts.get)[key]?
      | return ← inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", "unbound")])
    let some handler := fact.conn
      | return ← inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", "handler_gone")])
    match ← inst.ask callerId callerLogin fgoal fact handler false [] fargs with
    | .ok val => inst.done path goal (Lean.Json.mkObj [("ok", true), ("value", val)])
    | .error reason => inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", reason)])
  | "hello" =>
    let peerPlace := (payload.getObjValAs? String "place").toOption.getD ""
    if let some peerAddr := Cluster.peerAddrOfPayload payload then
      if !peerPlace.isEmpty then
        inst.peerPlaces.modify (·.insert peerPlace peerAddr)
    let selfPlace ← inst.selfPlace.get
    let selfAddr ← inst.selfAddr.get
    inst.done path goal (Lean.Json.mkObj [
      ("ok", true), ("place", selfPlace),
      ("addr", selfAddr.toString), ("host", selfAddr.host), ("port", selfAddr.port.toNat)])
  | "eval_at" =>
    -- A box sent here by a peer. It says its own place, mode and fuel.
    let callerId := (payload.getObjValAs? String "callerId").toOption.getD ""
    let callerLogin := (payload.getObjValAs? String "callerLogin").toOption.getD ""
    let callerAdmin := (payload.getObjValAs? Bool "callerAdmin").toOption.getD false
    let mode := ((payload.getObjValAs? String "mode").toOption.bind fun m => (Eval.parseEvalMode m).toOption).getD .structural
    let .ok node := Eval.nodeOf ((payload.getObjVal? "term").toOption.getD .null)
      | return ← inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", "invalid_term")])
    -- Decode the portable authority boundary (`Mesh/Judge.spatial_transport_no_widening`),
    -- failing closed (`denyAll`) if omitted or malformed so spatial hops never widen rights.
    let remoteAuth :=
      match (payload.getObjVal? "authority").toOption.bind fun j => (Eval.nodeOf j).toOption with
      | some authNode =>
        (Judge.Authority.ofNode callerId callerLogin callerAdmin authNode).getD
          (Judge.Authority.denyAll callerId callerLogin callerAdmin)
      | none => Judge.Authority.denyAll callerId callerLogin callerAdmin
    let commitId := (← inst.store.head).id
    match ← (inst.resolveBoxes remoteAuth goal mode (.atPath []) Eval.maxFuel none node).run with
    | .ok value =>
      inst.done path goal (Lean.Json.mkObj [("ok", true), ("value", Eval.show_ value), ("commit", commitId)])
    | .error (reason, _) => inst.done path goal (Lean.Json.mkObj [("ok", false), ("reason", reason)])
  | "catchup" =>
    let known := (payload.getObjValAs? (Array String) "known").toOption.getD #[]
    let knownSet := Std.HashSet.ofArray known
    let missed := (← inst.replLog.get).filter fun e => !knownSet.contains e.sourceId
    inst.done path goal (Lean.Json.mkObj [
      ("entries", toJson missed),
      ("revoked", toJson (← inst.revoked.get)),
      ("issued", toJson (← inst.issued.get).toList)])
  | _ => inst.refuse path goal "unsupported"

/-- Catch up any missed replicated commits and delegation/revocation state from peers on startup. -/
def Instance.catchUpFromPeers (inst : Instance) : IO Unit := do
  if inst.cluster.peers.isEmpty then return
  for port in inst.cluster.peers do
    let known := (← inst.replicated.get).toArray
    if let some (entries, revoked, issued) ← Cluster.fetchCatchup inst.cluster port known then
      for entry in entries do
        discard <| inst.applyIncomingRepl entry
      let mut writes : List Persist.Write := []
      for id in revoked do
        let added ← inst.revoked.modifyGet fun r =>
          if r.contains id then (false, r) else (true, id :: r)
        if added then
          writes := Persist.put delegationsScope ("revoked/" ++ id) (Read.ofStr id) :: writes
      for (id, owner) in issued do
        let added ← inst.issued.modifyGet fun m =>
          if m.contains id then (false, m) else (true, m.insert id owner)
        if added then
          writes := Persist.put delegationsScope ("issued/" ++ id) (Read.ofStr owner) :: writes
      inst.kept.keep "catchup delegations" writes

/-- Receive one envelope and return the envelopes that answer it on its own connection. -/
def Instance.handleFrame (inst : Instance) (conn : Conn) (j : Lean.Json) : IO (Array Lean.Json) := do
  let root := inst.root
  let parsed : Except String (List String × Verb × Lean.Json × String × Lean.Json) := do
    unless (← j.getObjValAs? Nat "v") == 0 do throw "version"
    let verb ← match ← j.getObjValAs? String "verb" with
      | "goal" => pure Verb.goal
      | "proof" => pure Verb.proof
      | _ => throw "verb"
    return (← j.getObjValAs? (List String) "path", verb, (j.getObjVal? "body").toOption.getD .null,
      ← j.getObjValAs? String "prev", (j.getObjVal? "auth").toOption.getD .null)
  let .ok (path, verb, body, prev, auth) := parsed | inst.refuse [] "" "invalid_envelope"
  let goal := messageHash path (verbName verb) body prev auth
  if path == ["cap", "replicate"] && verb == .goal then
    return ← inst.handleReplicate path goal body
  let via := Module.Import.decode path
  if path.head? == some "modules" then
    let some i := via | return ← inst.refuse path goal "invalid_envelope"
    unless verb == .goal do return ← inst.refuse path goal "invalid_envelope"
    if let .handler owner _ _ := i then
      if reservedCaps.contains owner then return ← inst.refuse path goal "forbidden"
  let settle (result : Result) (key : String) (st : ChainState String) (seq : Nat)
      (act : ChainCommit → IO (Array Lean.Json)) : IO (Array Lean.Json) := do
    match result with
    | .refused => inst.refuse path goal "forbidden"
    | .diverged =>
      let head := (((← inst.chains.get)[key]?).map (·.head)).getD genesis
      inst.refuse path goal "diverged" (Lean.Json.mkObj [("head", head)])
    | .duplicate =>
      let head := (((← inst.chains.get)[key]?).map (·.head)).getD goal
      return #[← inst.envelope ("end" :: path) "proof" (Lean.Json.mkObj [("goal", goal), ("duplicate", true), ("head", head)])]
    | .delivered =>
      let cc : ChainCommit ← if durablePath path then
          pure ⟨[Persist.put chainsScope key (chainKept st seq)], ← IO.mkRef false⟩
        else
          ChainCommit.none
      -- Capability messages are acted on one at a time. Store commits have their own lock.
      let out ← if path.head? == some "cap" || path.head? == some "manifest" ||
          via.any (fun i => i.target.head? == some (.tag .cap)) then
        inst.turn.atomically (m := IO) (act cc) else act cc
      if durablePath path && !(← cc.committed.get) then
        inst.kept.keep ("chain " ++ key) cc.writes
      return out
  if auth.isNull then
    -- The writer of a login is the login name, so each name has its own chain.
    let name := (body.getObjValAs? String "login").toOption.getD ""
    let writer := Merkle.sha256 ("login:" ++ name.toLower).toUTF8
    let (result, _, key, st, seq) ← inst.admit anonymousRight writer [] path verb body prev goal
    return ← settle (if result == .refused then .refused else result) key st seq fun _ => inst.anonymous path goal body
  -- A signed delegation chain, or a session token.
  let mut steps : List (String × List Caveat) := []
  let mut token := ""
  if let .ok text := auth.getStr? then token := text
  else
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
    match ← verifyChain root auth now with
    | .error reason => return ← inst.refuse path goal reason
    | .ok (user, verified, signer) =>
      let .ok sig := j.getObjValAs? String "sig" | return ← inst.refuse path goal "unsigned"
      unless ← Pudding.Signing.verify signer messageSpace goal.toUTF8 sig do
        return ← inst.refuse path goal "bad_signature"
      let some session ← inst.sessionToken user.id | return ← inst.refuse path goal "unauthorized"
      steps := verified
      token := session
  let some principal ← Pudding.Auth.authenticate root token (database := true)
    | inst.refuse path goal "unauthorized"
  let (connect, visible) ← Pudding.Auth.reading root fun _ c =>
    pure (c.mayConnect principal.user.id, c.visible principal.user.id {})
  let admin := principal.user.role == .admin
  let authority := Judge.Authority.ofLimits principal.user.id principal.user.login admin principal.limits (steps.map (·.2))
  let caveats := authority.caveatPreds opName
  let actor : Actor := {
    principal := principal
    id := principal.user.id
    login := principal.user.login
    role := toJson principal.user.role
    limits := toJson principal.limits
    admin := admin
    chain := steps.map (·.1)
    expires := ((auth.getObjValAs? (Array Lean.Json) "steps").toOption.getD #[]).toList.filterMap
      fun step => (step.getObjValAs? Nat "expires").toOption
    auth := authority }
  -- The writer is the account. Its number is the hash of its id.
  let facts ← inst.facts.get
  let groups ← inst.groups
  let id := principal.user.id
  let login := principal.user.login
  let (result, e, key, st, seq) ← inst.admit
    (baseRight connect admin visible (mayInvoke groups facts admin id login)
      (mayDeclare groups facts admin id login) (maySee groups facts admin id login))
    (Merkle.sha256 principal.user.id.toUTF8) caveats path verb body prev goal (steps.map (·.1)) via
  settle result key st seq (inst.act conn actor token goal e · path)

/-- A connection has gone: its capabilities and subscriptions go with it, and whoever was
waiting on it is told. -/
def Instance.closed (inst : Instance) (conn : Conn) : IO Unit := do
  let mine := (← inst.facts.get).toList.filter fun (_, f) => f.conn.any (·.id == conn.id)
  inst.facts.modify fun m => mine.foldl (fun m (k, _) => m.erase k) m
  inst.subs.modify (·.filter (·.conn.id != conn.id))
  inst.factSubs.modify (·.filter (·.conn.id != conn.id))
  let activeStreams ← inst.streamCancels.get
  for (g, (ownerConn, cancelRef)) in activeStreams.toList do
    if ownerConn == conn.id then
      cancelRef.set true
      if let some d := (← inst.queryDemand.get)[g]? then d.grant 0
      inst.streamCancels.modify (·.erase g)
  unless mine.isEmpty do
    let selfAddr ← inst.selfAddr.get
    for (_, f) in mine do
      Cluster.broadcastPresence inst.cluster "del" selfAddr f.path f.owner f.login .null .null
    inst.refresh [] (mine.map (·.2.path))
  let waiting := (← inst.pending.get).toList
  for (goal, p) in waiting do
    if p.handler == conn.id && !p.closed then
      p.asker.push (← inst.refusal p.askerPath goal "handler_gone")
    -- An asker that has gone has had enough: its handlers stop computing for it.
    if p.asker.id == conn.id && p.handler != conn.id then
      if let some h := p.handlerConn then h.push (← inst.finish (p.handlerPath.getD p.askerPath) goal)
    if p.handler == conn.id || p.asker.id == conn.id then
      inst.pending.modify (·.erase goal)

open Std Async in
/-- Listen on the loopback address. A connection carries any number of envelopes in both
directions and stays open until it is closed or a frame is malformed. It may be plain TCP
with length-prefixed envelopes, or a WebSocket with one envelope per text message
(`Wire`); its first bytes say which. -/
def serve (port : UInt16) (root : System.FilePath) : IO Unit := Async.block do
  let idleMs := ((← IO.getEnv "GRAPHLANG_IDLE_MS").bind String.toNat?).getD 0
  let pingMs := ((← IO.getEnv "GRAPHLANG_PING_MS").bind String.toNat?).getD (if idleMs > 0 then max 100 (idleMs / 2) else 0)
  let retryMs := ((← IO.getEnv "GRAPHLANG_RETRY_MS").bind String.toNat?).getD 2000
  let inst ← Instance.new root
  let bindAddr ← Cluster.PeerAddr.resolve ⟨inst.cluster.bindHost, port⟩
  let listener ← TCP.Socket.Server.mk
  listener.bind bindAddr
  listener.listen 64
  let slots ← Semaphore.new 256
  inst.selfAddr.set (inst.cluster.selfAddr port)
  let placeName := if inst.cluster.place.isEmpty then s!"node:{port}" else inst.cluster.place
  inst.selfPlace.set placeName
  inst.loadFacts
  inst.refresh [] []
  inst.recoverJournals
  if retryMs > 0 then
    discard <| IO.asTask (prio := .dedicated) do
      let tick := max 50 (min retryMs 200)
      repeat
        IO.sleep tick.toUInt32
        try inst.retryOwedOnce retryMs catch _ => pure ()
  unless inst.cluster.peers.isEmpty do
    discard <| IO.asTask (prio := .dedicated) do
      inst.discoverPeers
      inst.catchUpFromPeers
      IO.sleep 400
      inst.discoverPeers
      inst.catchUpFromPeers
  let next ← IO.mkRef 0
  IO.println s!"instance listening on {← listener.getSockName}"
  (← IO.getStdout).flush
  repeat
    await (← slots.acquire)
    let client ← listener.accept
    let conn : Conn := ⟨← next.modifyGet fun n => (n, n + 1), ← Std.CloseableChannel.new⟩
    background (prio := .dedicated) do
      try
        let reader ← Wire.Reader.new client
        let (framing, first) ← reader.open
        background (prio := .dedicated) do
          try
            repeat
              let some j ← await (← conn.out.recv) | break
              Wire.write client framing j
          catch _ => pure ()
        let mut header := first
        repeat
          let request ← reader.next framing header idleMs pingMs
          header := none
          for out in ← inst.handleFrame conn request do
            conn.push out
      catch e =>
        -- A connection that simply ended is not worth a line; anything else is.
        let said := toString e
        unless said == "closed" || said == "idle timeout" || (said.splitOn "connection").length > 1 do
          IO.eprintln s!"a connection was dropped: {e}"
      finally
        inst.closed conn
        discard <| (conn.out.close).toBaseIO
        slots.release

end Graphlang.Node
