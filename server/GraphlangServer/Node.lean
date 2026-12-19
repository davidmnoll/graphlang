import GraphlangServer.Service
import GraphlangServer.Eval
import GraphlangServer.DepCheck
import GraphlangServer.Wire
import GraphlangServer.Cluster
import GraphlangEngine.Rows
import GraphlangAccounts.Tokens
import Graphlang.Mesh.Protocol
import Graphlang.Mesh.Goal
import Graphlang.Mesh.Linear
import Graphlang.Mesh.Ready
import Graphlang.Mesh.Role
import Graphlang.Mesh.Effect
import Graphlang.Mesh.Contract
import Graphlang.Mesh.Lease
import Graphlang.Mesh.Transaction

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
  transactions are kept in `.graphlang/transactions.json`.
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
- Variables (which include roles and attachments) are kept in the store, in the scope `graphlang.facts`, and are there again after a restart.
- Every message is answered on its connection by zero or more `answer` envelopes and then
  one `end` or `refuse`, each naming the message's hash as `goal`. A subscription stays
  open, and an invocation is answered when its handler answers.
- Chains for messages that change something are written to `.graphlang/chains.json` once
  the message has been acted on, so a message resent after a restart is still absorbed. If
  the instance stops between acting and writing, the message can be acted on twice.
  Chains for reads and logins are kept in memory only.
-/

namespace Graphlang.Node
open Lean Graphlang.Mesh PuddingDB PuddingDB.Log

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

def hashOf (bytes : ByteArray) : String := "sha256:" ++ History.hexId (Merkle.sha256 bytes)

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
the connection that answers goals on it, if one does. -/
structure Fact where
  path : List String
  manifest : Lean.Json
  value : Lean.Json
  owner : String
  login : String
  conn : Option Conn
  ready : Bool := false
  /-- If hosted on a cluster peer rather than a local connection, the peer's TCP port. -/
  remotePort : Option UInt16 := none

def Fact.isOnline (f : Fact) : Bool := f.conn.isSome || f.remotePort.isSome

/-- An invocation waiting for its handler. A linear one is closed by its first answer. -/
structure Pending where
  asker : Conn
  askerPath : List String
  handler : Nat
  linear : Bool
  closed : Bool := false
  /-- What the arguments bound, and the fields every answer must then inhabit. -/
  contract : Option (Graphlang.Mesh.Env × List Field) := none
  /-- Optional dependent modal outcome type (`MDep.check`) and call frame stack checked before
  any handler answer reaches the asker or resumes a continuation. -/
  depOutcome : Option (Lean.Json × List Fos.Core.Finite.FNode) := none
  /-- The linear goals the asker has put on the stream, if it counts answers: one for each
  answer asked for, discharged by the answer passed on (`Credit`). -/
  credit : Option Graphlang.Mesh.Credit := none
  /-- Where the handler is told of more credit, and that the asker has had enough. -/
  handlerConn : Option Conn := none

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

/-- A transaction that is open: a line of commits from `base` to `tip`. -/
structure OpenTx where
  id : String
  owner : String
  /-- The transaction it was opened in, if any. Closing goes there. -/
  parent : Option String
  /-- The commit it was opened at: its id and its offset in the log (0 for the empty version). -/
  base : String
  baseAt : Nat
  /-- The last commit made inside it, or the base if none has been. -/
  tip : String
  tipAt : Nat
  commits : Nat := 0
  /-- What could not be merged when it last tried to close. It cannot close until these are
  resolved. Each has `scope`, for a pointer `name`, `mine`, and what is there now in `theirs`. -/
  conflicts : List Lean.Json := []
  deriving Lean.ToJson, Lean.FromJson

structure Instance where
  root : System.FilePath
  chains : Chains
  chainSeqs : IO.Ref (Std.HashMap String Nat)
  disk : Std.Mutex Unit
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
  /-- Port this instance is listening on (0 until `serve` binds). -/
  selfPort : IO.Ref UInt16
  /-- Spatial place name of this instance (`GRAPHLANG_PLACE`, or `node:<port>`). -/
  selfPlace : IO.Ref String
  /-- Discovered `(placeName -> peerPort)` map across the cluster (`ModalSystem.PlaceMode`). -/
  peerPlaces : IO.Ref (Std.HashMap String UInt16)
  /-- Replication entries already applied on this node (for idempotency and catchup). -/
  replicated : IO.Ref (Std.HashSet String)
  replLog : IO.Ref (Array Cluster.ReplicationEntry)
  /-- In-flight 2-phase `prepare` locks (`factKey -> (sourceId, expiresAtMs)`). -/
  preparedLocks : IO.Ref (Std.HashMap String (String × Nat))
  /-- Separate lock for applying incoming peer replications (never deadlocks with `turn`). -/
  replTurn : Std.Mutex Unit

/-! ### Instance metadata in the sorted-set Merkle store (no `.graphlang/*.json` sidecars) -/

def chainsScope := "graphlang.chains"
def delegationsScope := "graphlang.delegations"
def txsScope := "graphlang.transactions"
def replScope := "graphlang.repl"

/-- Internal Pudding store for non-head-advancing instance metadata (`delegations`, `transactions`,
and chain heads for non-committing durable messages). Main-store commits atomically bundle their
chain-head update into `root`'s own `Repo.commit`. -/
def metaRoot (root : System.FilePath) : System.FilePath := root / ".pudding" / "meta"

-- Legacy read-only fallback paths for migrating pre-existing directories.
def chainsFile (root : System.FilePath) := root / ".graphlang" / "chains.json"
def delegationsFile (root : System.FilePath) := root / ".graphlang" / "delegations.json"
def txsFile (root : System.FilePath) := root / ".graphlang" / "transactions.json"

/-- How many hashes a chain remembers. An older resend is then reported as diverged and not
as a duplicate; neither changes anything. -/
def seenLimit := 64

/-- Reads and logins leave nothing that a resend could repeat or that is worth keeping. -/
def durablePath : List String → Bool
  | "store" :: _ | "node" :: _ | "sub" :: _ => false
  | ["cap", "login"] | ["cap", "register"] | ["cap", "session"] | ["cap", "ping"] | ["cap", "replicate"] => false
  | _ => true

def chainKey (writer : Nat) (path : List String) : String :=
  (if durablePath path then "d\n" else "m\n") ++ toString writer ++ "\n" ++ canonical (toJson path)

def chainStored (st : ChainState String) (seq : Nat) : Value :=
  Value.make "Graphlang.Chain.mk" #[
    ("head", .str st.head),
    ("seen", .seq (st.seen.map .str).toArray),
    ("seq", .int seq)]

def chainOfStored : Value → Option (ChainState String × Nat)
  | .ctor "Graphlang.Chain.mk" fields => do
    let head ← match fields.find? (·.1 == "head") with | some (_, .str s) => some s | _ => none
    let seen ← match fields.find? (·.1 == "seen") with
      | some (_, .seq items) => items.toList.mapM fun | .str s => some s | _ => none
      | _ => none
    let seq := match fields.find? (·.1 == "seq") with
      | some (_, .int n) => n.toNat
      | _ => 0
    return (⟨head, seen⟩, seq)
  | _ => none

def txStored (t : OpenTx) : Value :=
  Value.make "Graphlang.OpenTx.mk" #[("json", .str (toJson t).compress)]

def txOfStored : Value → Option OpenTx
  | .ctor "Graphlang.OpenTx.mk" fields => do
    let text ← match fields.find? (·.1 == "json") with | some (_, .str s) => some s | _ => none
    let j ← (Lean.Json.parse text).toOption
    (fromJson? j : Except String OpenTx).toOption
  | _ => none

def replStored (e : Cluster.ReplicationEntry) : Value :=
  Value.make "Graphlang.Repl.mk" #[("json", .str (toJson e).compress)]

def replOfStored : Value → Option Cluster.ReplicationEntry
  | .ctor "Graphlang.Repl.mk" fields => do
    let text ← match fields.find? (·.1 == "json") with | some (_, .str s) => some s | _ => none
    let j ← (Lean.Json.parse text).toOption
    (fromJson? j : Except String Cluster.ReplicationEntry).toOption
  | _ => none

private def padSeq (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (10 - min 10 s.length) '0') ++ s

def loadRepl (root : System.FilePath) :
    IO (Std.HashSet String × Array Cluster.ReplicationEntry) := do
  let head ← History.Version.current (metaRoot root)
  let mut seen : Std.HashSet String := {}
  let mut entries : Array Cluster.ReplicationEntry := #[]
  for (_, target) in ← head.pointersUnder replScope "" do
    if let some e := replOfStored target.value then
      seen := seen.insert e.sourceId
      entries := entries.push e
  return (seen, entries)

/-- Atomic chain-head write obligation for the currently executing durable message.
Every main-store or meta-store commit appends `moves` to its own `Repo.commit` and marks
`committed := true`, closing the crash-before-persist double-execution window. -/
structure ChainCommit where
  moves : Array Repo.Move
  committed : IO.Ref Bool

def ChainCommit.none : IO ChainCommit := return ⟨#[], ← IO.mkRef true⟩
def ChainCommit.mark (cc : ChainCommit) : IO Unit := cc.committed.set true

def loadChains (root : System.FilePath) :
    IO (Std.HashMap String (ChainState String) × Std.HashMap String Nat) := do
  let mut chains : Std.HashMap String (ChainState String) := {}
  let mut seqs : Std.HashMap String Nat := {}
  let loadFrom := fun (r : System.FilePath) (preferTie : Bool)
      (cs : Std.HashMap String (ChainState String)) (sq : Std.HashMap String Nat) => do
    let mut cs := cs
    let mut sq := sq
    let head ← History.Version.current r
    for (k, target) in ← head.pointersUnder chainsScope "" do
      if let some (st, seq) := chainOfStored target.value then
        let take := match sq[k]? with
          | none => true
          | some prevSeq => if preferTie then seq ≥ prevSeq else seq > prevSeq
        if take then
          cs := cs.insert k st
          sq := sq.insert k seq
    pure (cs, sq)
  (chains, seqs) ← loadFrom (metaRoot root) false chains seqs
  (chains, seqs) ← loadFrom root true chains seqs
  if chains.isEmpty && (← (chainsFile root).pathExists) then
    let .ok j := Lean.Json.parse (← IO.FS.readFile (chainsFile root))
      | throw (IO.userError s!"{chainsFile root} is not JSON; move it aside to start with empty chains")
    let .ok (entries : List (String × String × List String)) := fromJson? j
      | throw (IO.userError s!"{chainsFile root} is not a chain table; move it aside to start with empty chains")
    for (k, head, seen) in entries do
      chains := chains.insert k ⟨head, seen⟩
      seqs := seqs.insert k 0
  return (chains, seqs)

def loadTxs (root : System.FilePath) : IO (Std.HashMap String OpenTx) := do
  let head ← History.Version.current (metaRoot root)
  let mut txs : Std.HashMap String OpenTx := {}
  for (_, target) in ← head.pointersUnder txsScope "" do
    if let some t := txOfStored target.value then
      txs := txs.insert t.id t
  if txs.isEmpty && (← (txsFile root).pathExists) then
    let found := (Lean.Json.parse (← IO.FS.readFile (txsFile root)) >>= fromJson? : Except String (List OpenTx))
    for t in found.toOption.getD [] do
      txs := txs.insert t.id t
  return txs

def loadDelegations (root : System.FilePath) : IO (List String × List (String × String)) := do
  let head ← History.Version.current (metaRoot root)
  let mut revoked : List String := []
  let mut issued : List (String × String) := []
  for (name, target) in ← head.pointersUnder delegationsScope "" do
    if name.startsWith "revoked/" then
      if let .str id := target.value then
        unless revoked.contains id do revoked := id :: revoked
    else if name.startsWith "issued/" then
      if let .str owner := target.value then
        issued := ((name.drop 7).toString, owner) :: issued
  if revoked.isEmpty && issued.isEmpty && (← (delegationsFile root).pathExists) then
    let j := (Lean.Json.parse (← IO.FS.readFile (delegationsFile root))).toOption.getD .null
    return ((j.getObjValAs? (List String) "revoked").toOption.getD [],
      (j.getObjValAs? (List (String × String)) "issued").toOption.getD [])
  return (revoked, issued)

def Instance.new (root : System.FilePath) : IO Instance := do
  let (chains, seqs) ← loadChains root
  let (revoked, issued) ← loadDelegations root
  let (replSeen, replEntries) ← loadRepl root
  let cluster ← Cluster.Config.fromEnv
  return ⟨root, ← IO.mkRef chains, ← IO.mkRef seqs, ← Std.Mutex.new (), ← IO.mkRef {}, ← IO.mkRef #[],
    ← IO.mkRef {}, ← IO.mkRef ⟨[], []⟩, ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef revoked,
    ← IO.mkRef (issued.foldl (fun m (k, v) => m.insert k v) {}), ← Std.Mutex.new (),
    ← IO.mkRef (← loadTxs root), cluster, ← IO.mkRef 0, ← IO.mkRef cluster.place, ← IO.mkRef {},
    ← IO.mkRef replSeen, ← IO.mkRef replEntries,
    ← IO.mkRef {}, ← Std.Mutex.new ()⟩

/-- Atomically commit metadata pointer moves (delegations, open transactions, or chain heads)
into the internal sorted-set Merkle store `metaRoot`. -/
def Instance.publishMeta (inst : Instance) (msg : String) (moves : Array Repo.Move) : IO Unit :=
  inst.disk.atomically (m := IO) do
    if moves.isEmpty then return
    let target := metaRoot inst.root
    for _ in [0:5] do
      let head ← History.Version.current target
      let tx : History.Transaction := { base := head.id, message := msg, changes := #[], moves := some #[] }
      match ← History.publish target "graphlang" tx moves with
      | .ok _ => return
      | .error (.invalid message) => throw (IO.userError s!"could not persist instance metadata: {message}")
      | .error _ => continue
    throw (IO.userError "could not persist instance metadata: the store kept changing")

/-! ### Rights -/

def reservedCaps : List String := ["login", "register", "session", "ping", "replicate", "group", "eval", "delegate", "transaction"]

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

def linkJson (log : Log) (link : Link) : IO Lean.Json := do
  match ← log.atom? link with
  | some a => return Lean.Json.mkObj [("kind", kindName a.kind), ("text", a.text)]
  | none => return Lean.Json.mkObj [("@", "sha256:" ++ History.hexId (← log.hash link))]

/-- The rows at the end of a path of keys down from a commit. -/
def fetch (root : System.FilePath) (down : List String) (from_ : Lean.Json) (branch : Option Nat := none) :
    IO (Except String Lean.Json) := do
  let head ← History.Version.current root
  let id := (from_.getObjValAs? String "commit").toOption.getD head.id
  -- `branch` is the end of an open transaction's line, which the current version does not descend from.
  let found ← match branch with
    | some offset => head.at? offset
    | none => head.find? id
  let some version := found | return .error "unknown_commit"
  let id := version.id
  let (some log, some commit) := (version.log, version.commit) | return .ok (Lean.Json.mkObj [("commit", id), ("rows", Lean.Json.arr #[])])
  match ← log.walk commit.link down with
  | .error e => return .error e
  | .ok none => return .error "not_found"
  | .ok (some link) =>
    let rows ← (← log.rows link).mapM fun (child, name) => do
      return Lean.Json.arr #[← linkJson log child, ← linkJson log name]
    return .ok (Lean.Json.mkObj [("commit", id), ("rows", Lean.Json.arr rows.toArray)])

/-- Fields of a request body, passed to the service with the operation and token. -/
def serviceArgs (op token : String) (body : Lean.Json) (extra : List (String × Lean.Json) := []) : Lean.Json :=
  let fields := match body with
    | .obj kvs => kvs.toList.filter fun (k, _) =>
      !["op", "token", "within", "scope", "branch", "in"].contains k
    | _ => []
  Lean.Json.mkObj (fields ++ [("op", (op : Lean.Json)), ("token", (token : Lean.Json))] ++ extra)

/-! ### Subscriptions -/

/-- What identifies a scope's contents in one commit: the hashes of its members and of its
pointers. -/
def scopeMark (log : Log) (commit : Repo.Commit) (scope : String) : IO (List Merkle.Hash) := do
  let mut out := []
  for key in ["members:" ++ scope, "pointers:" ++ scope] do
    for link in ← log.under commit.state.link key do
      out := (← log.hash link) :: out
  return out

/-- The commits after `from_` up to the head in which the scope changed, oldest first.
`none` if `from_` is not among the last thousand commits. -/
def changesSince (head : History.Version) (scope from_ : String) : IO (Option (List String)) := do
  let some log := head.log | return none
  let mut next := head.commit
  let mut newer : List (String × List Merkle.Hash) := []
  for _ in [0:1000] do
    let mark ← match next with
      | some commit => scopeMark log commit scope
      | none => pure []
    let id := (next.map fun c => History.hexId c.hash).getD History.emptyId
    newer := (id, mark) :: newer
    if id == from_ then
      -- `newer` is now oldest first, starting at the cursor.
      let pairs := newer.zip newer.tail
      return some (pairs.filterMap fun ((_, before), (id, after)) => if before != after then some id else none)
    let some commit := next | return none
    next ← commit.previous.mapM (Repo.getCommit log)
  return none

/-- Tell every subscriber of a scope a commit touched, if its token may still read the scope. -/
def Instance.notify (inst : Instance) (id : String) (places : List Pudding.Auth.Place) : IO Unit := do
  let mut kept := #[]
  for sub in ← inst.subs.get do
    let names := places.filterMap fun p => if p.scope == sub.scope then some (p.name.getD "") else none
    if !places.any (·.scope == sub.scope) then
      kept := kept.push sub
      continue
    let allowed ← do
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
  ((f.manifest.getObjValAs? (List String) "requires").toOption.getD []).map fun r =>
    if r.startsWith "/" then segments r else f.path ++ segments r

private def off (v : Lean.Json) (k : String) : Bool := (v.getObjValAs? Bool k).toOption == some false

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
  Lean.Json.mkObj [("path", toJson f.path), ("manifest", f.manifest), ("value", f.value),
    ("ready", f.ready), ("satisfied", toJson satisfied), ("missing", toJson missing),
    ("hidden", hidden.length), ("owner", f.login), ("online", f.isOnline)]

/-! ### Contracts (unified via `DepCheck.checkContract` / `MDep.check`) -/

def fieldsIn (manifest : Lean.Json) (key : String) : Option (List Field) :=
  DepCheck.fieldsIn manifest key

/-! ### Pools -/

structure Held where
  id : Nat
  amount : Nat
  expires : Option Nat

def poolOf (value : Lean.Json) : Pool × List Held :=
  let held := ((value.getObjValAs? (Array Lean.Json) "leases").toOption.getD #[]).toList.filterMap fun l => do
    let id ← ((l.getObjValAs? String "id").toOption.bind String.toNat?)
    some (⟨id, ← (l.getObjValAs? Nat "amount").toOption, (l.getObjValAs? Nat "until").toOption⟩ : Held)
  ({ balance := (value.getObjValAs? Nat "balance").toOption.getD 0
     leases := held.map fun h => (h.id, h.amount)
     spent := (value.getObjValAs? Nat "spent").toOption.getD 0 }, held)

def poolJson (p : Pool) (held : List Held) : Lean.Json :=
  Lean.Json.mkObj [("balance", p.balance), ("spent", p.spent),
    ("leases", Lean.Json.arr (held.filter (fun h => p.leases.any (·.1 == h.id))
      |>.map (fun h => Lean.Json.mkObj ([("id", (toString h.id : Lean.Json)), ("amount", (h.amount : Lean.Json))] ++
        (h.expires.map fun u => [("until", (u : Lean.Json))]).getD []))).toArray)]

/-- One request to a pool. Returns the pool's new value and the answer, or a refusal. -/
def poolOp (now fresh : Nat) (value args : Lean.Json) : Except (String × Lean.Json) (Lean.Json × Lean.Json) := do
  let (pool, held) := poolOf value
  -- A reservation that has run out of time is released first.
  let (pool, held) := held.foldl (init := (pool, held)) fun (p, hs) h =>
    if h.expires.any (· ≤ now) then ((p.settle false h.id).getD p, hs.filter (·.id != h.id)) else (p, hs)
  let summary := fun (p : Pool) => Lean.Json.mkObj [("balance", p.balance), ("held", p.held), ("spent", p.spent)]
  let num := fun (k : String) => (args.getObjValAs? Nat k).toOption
  let lease := fun (k : String) => (args.getObjValAs? String k).toOption.bind String.toNat?
  if let some n := num "deposit" then
    let p := pool.deposit n
    return (poolJson p held, summary p)
  if let some n := num "reserve" then
    match pool.reserve fresh n with
    | .error available =>
      throw ("insufficient", Lean.Json.mkObj [("requested", n), ("available", available)])
    | .ok p =>
      let held := ⟨fresh, n, (num "seconds").map (now + ·)⟩ :: held
      return (poolJson p held, Lean.Json.mkObj [("lease", toString fresh), ("amount", n)])
  for (key, consume) in [("consume", true), ("release", false)] do
    if (args.getObjVal? key).toOption.isSome then
      let some id := lease key | throw ("unknown_lease", .null)
      let some p := pool.settle consume id | throw ("unknown_lease", .null)
      return (poolJson p held, summary p)
  if (args.getObjVal? "set").toOption.isSome then throw ("is_pool", .null)
  return (poolJson pool held, summary pool)

/-! ### Roles -/

def roleDefs (facts : Std.HashMap String Fact) (name : String) : Option Role.RoleDef :=
  (facts[capKey ["role", name]]?).map fun f =>
    let get := fun k => (f.value.getObjValAs? (List String) k).toOption.getD []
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

/-- Validate optional `mode` and `stream` fields on a capability manifest before binding it. -/
def validManifest (m : Lean.Json) : Bool :=
  let modeOk := match m.getObjVal? "mode" with
    | .error _ => true
    | .ok .null => true
    | .ok (.str s) => s == "persistent" || s == "linear"
    | .ok _ => false
  let streamOk := match m.getObjVal? "stream" with
    | .error _ => true
    | .ok .null => true
    | .ok s@(.obj _) =>
      let kindOk := match s.getObjValAs? String "kind" with
        | .ok k => !k.isEmpty
        | .error _ => false
      let dirOk := match s.getObjVal? "direction" with
        | .error _ => true
        | .ok .null => true
        | .ok (.str d) => d == "send" || d == "recv" || d == "both"
        | .ok _ => false
      kindOk && dirOk
    | .ok _ => false
  let outcomeOk := match m.getObjVal? "outcomeType" with
    | .error _ => true
    | .ok .null => true
    | .ok spec => DepCheck.validTypeSpec spec
  modeOk && streamOk && outcomeOk

/-- Who may send a goal to a capability. -/
def mayInvoke (groups : Groups) (facts : Std.HashMap String Fact) (admin : Bool) (id login : String)
    (path : List String) : Bool :=
  -- An account's namespaces: its login and the groups it is in.
  let spaces := login :: (groups.filter (·.2.contains login)).map (·.1)
  let fact := facts[capKey path]?
  let named := ((fact.bind fun f => (f.manifest.getObjValAs? (List String) "grants").toOption).getD []).map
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
          ((f.manifest.getObjValAs? (List String) "exports").toOption.getD []).any fun e =>
            Role.matchPath (Role.segments e) (path.drop n)

/-- Who may see a capability at all: whoever may invoke or state it, and whoever a role
shows it to (`Role.maySee`). -/
def maySee (groups : Groups) (facts : Std.HashMap String Fact) (admin : Bool) (id login : String)
    (path : List String) : Bool :=
  let named := (((facts[capKey path]?).bind fun f => (f.manifest.getObjValAs? (List String) "grants").toOption).getD []).map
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
      manifest := Lean.Json.mkObj [("readOnly", true), ("variable", true)]
      value := Lean.Json.mkObj [("ready", Role.roleReady members obligations fulfils), ("members", toJson members),
        ("missing", toJson (obligations.filter fun o => !members.any (fulfils · o)))] }

def Instance.groups (inst : Instance) : IO Groups :=
  Pudding.Auth.reading inst.root fun _ c =>
    pure (c.groups.toList.map fun g => (g.name, g.members.toList.map c.loginOf))

/-! ### Facts in the store -/

def factsScope := "graphlang.facts"

/-- Bound with the instance as its handler. -/
def Fact.variable (f : Fact) : Bool := (f.manifest.getObjValAs? Bool "variable").toOption == some true

/-- A variable the instance did not work out itself is kept: its handler, the instance, is
still there after a restart, so its value should be too. -/
def Fact.durable (f : Fact) : Bool := f.variable && f.owner != "instance"

def Fact.stored (f : Fact) : Value :=
  .ctor "Graphlang.Fact.mk" #[("json", .str (canonical (Lean.Json.mkObj
    [("path", toJson f.path), ("manifest", f.manifest), ("value", f.value), ("owner", f.owner),
     ("login", f.login)])))]

def Fact.ofStored : Value → Option Fact
  | .ctor "Graphlang.Fact.mk" #[("json", .str text)] => do
    let j ← (Lean.Json.parse text).toOption
    let path ← (j.getObjValAs? (List String) "path").toOption
    let owner ← (j.getObjValAs? String "owner").toOption
    let login ← (j.getObjValAs? String "login").toOption
    return { path, owner, login, conn := none
             manifest := (j.getObjVal? "manifest").toOption.getD (Lean.Json.mkObj [])
             value := (j.getObjVal? "value").toOption.getD .null }
  | _ => none

/-- Project a live capability `Fact` into a canonical `PuddingDB.Value` (`Capability.mk`) so
`store/<scope>` queries (`type`, `sql`, `datalog` with `"includeLive": true`) can join stored
objects with live connected session capabilities via `View.extend`. -/
def factToValue (f : Fact) : Value :=
  let stream := (f.manifest.getObjVal? "stream").toOption
  let streamKind := (stream.bind fun s => (s.getObjValAs? String "kind").toOption).getD ""
  let streamDir := (stream.bind fun s => (s.getObjValAs? String "direction").toOption).getD ""
  let mode := (f.manifest.getObjValAs? String "mode").toOption.getD "persistent"
  let boolVal (b : Bool) : Value := .ctor (if b then "Bool.true" else "Bool.false") #[]
  Value.make "Capability.mk" #[
    ("mode", .str mode),
    ("online", boolVal f.isOnline),
    ("owner", .str f.login),
    ("path", .str ("/".intercalate f.path)),
    ("ready", boolVal f.ready),
    ("scope", .str (f.path.headD "")),
    ("streamDirection", .str streamDir),
    ("streamKind", .str streamKind),
    ("variable", boolVal f.variable)]

/-- Record a replicated entry durably in `metaRoot` for idempotency & peer catchup. -/
def Instance.recordRepl (inst : Instance) (entry : Cluster.ReplicationEntry) : IO Unit := do
  let added ← inst.replicated.modifyGet fun s =>
    if s.contains entry.sourceId then (false, s) else (true, s.insert entry.sourceId)
  unless added do return
  let idx ← inst.replLog.modifyGet fun arr => (arr.size, arr.push entry)
  inst.publishMeta ("repl " ++ padSeq idx) #[⟨replScope, padSeq idx, some { value := replStored entry }⟩]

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
    IO (Except String (List UInt16)) := do
  if inst.cluster.peers.isEmpty || inst.cluster.quorum ≤ 1 then return .ok []
  -- Atomically check `expectFacts` + acquire `preparedLocks` locally (brief lock, no network I/O)
  let locked ← inst.replTurn.atomically (m := IO) do
    let facts ← inst.facts.get
    let mismatch := entry.expectFacts.any fun ef =>
      (facts[ef.key]?.map fun f => canonical f.value) != (ef.expected.map canonical)
    if mismatch then return false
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

/-- Write a fact to the store, or remove it, bundling `cc.moves` atomically in the same commit
and replicating to quorum peers when clustered. Runs `localUpdate` atomically before releasing
the local `preparedLocks` so no concurrent peer `prepare` can observe stale `inst.facts`. -/
def Instance.save (inst : Instance) (key : String) (fact : Option Fact) (cc : ChainCommit)
    (sourceId : String) (prevVal : Option Lean.Json := none)
    (localUpdate : IO Unit := pure ()) : IO (Except String Unit) := do
  let head0 ← History.Version.current inst.root
  let existing0 ← head0.pointer? factsScope key
  let target := fact.map fun f => ({ value := f.stored } : Repo.Target)
  if existing0.map (·.value) == target.map (·.value) then
    localUpdate
    return .ok ()
  let move : Repo.Move := ⟨factsScope, key, target⟩
  let entry : Cluster.ReplicationEntry := {
    sourceId, author := "graphlang", message := "capability " ++ key,
    changes := #[], moves := #[move], chainMoves := cc.moves,
    expectFacts := #[⟨key, prevVal⟩] }
  let prepared ← match ← inst.quorumPrepare entry with
    | .ok ps => pure ps
    | .error reason => return .error reason
  for _ in [0:5] do
    let head ← History.Version.current inst.root
    let existing ← head.pointer? factsScope key
    if existing.map (·.value) == target.map (·.value) then
      inst.replTurn.atomically (m := IO) do
        localUpdate
        inst.quorumUnlock sourceId
      Cluster.abortPeers inst.cluster prepared sourceId
      return .ok ()
    let tx : History.Transaction :=
      { base := head.id, message := "capability " ++ key, changes := #[], moves := some #[move] }
    match ← History.publish inst.root "graphlang" tx cc.moves with
    | .ok _ =>
      cc.mark
      inst.quorumApply entry localUpdate
      return .ok ()
    | .error (.invalid message) =>
      inst.replTurn.atomically (m := IO) (inst.quorumUnlock sourceId)
      Cluster.abortPeers inst.cluster prepared sourceId
      throw (IO.userError s!"could not keep a capability fact: {message}")
    | .error _ => continue
  inst.replTurn.atomically (m := IO) (inst.quorumUnlock sourceId)
  Cluster.abortPeers inst.cluster prepared sourceId
  throw (IO.userError "could not keep a capability fact: the store kept changing")

def Instance.loadFacts (inst : Instance) : IO Unit := do
  let head ← History.Version.current inst.root
  let found := (← head.pointersUnder factsScope "").filterMap fun (key, target) =>
    (Fact.ofStored target.value).map fun f => (key, f)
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
  /-- What the token's caveats admit, for a goal on a path written with its tag. A message
  that reads many things at once (a list, a feed, an evaluation) is held to this for each. -/
  permits : List String → Bool := fun _ => true

/-! ### Open transactions -/

/-- Where a version's commit sits in the log, or 0 for the empty version. -/
def offsetOf (v : History.Version) : Nat :=
  match v.commit with
  | some c => (match c.link with | .at offset => offset | _ => 0)
  | none => 0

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
is known now. Persists the updated `OpenTx` and `cc.moves` atomically in `metaRoot`. -/
def Instance.stage (inst : Instance) (t : OpenTx) (author : String) (tx : History.Transaction)
    (cc : ChainCommit) : IO (Except History.Rejection OpenTx) := do
  match ← History.stage inst.root author tx t.tipAt with
  | .error e => return .error e
  | .ok (tip, tipAt) =>
    let next := { t with tip, tipAt, commits := if tipAt == t.tipAt then t.commits else t.commits + 1 }
    inst.txs.modify (·.insert t.id next)
    inst.publishMeta ("tx stage " ++ t.id) (#[⟨txsScope, t.id, some { value := txStored next }⟩] ++ cc.moves)
    cc.mark
    return .ok next

def Instance.rejected (inst : Instance) (goalPath : List String) (goal : String) :
    History.Rejection → IO (Array Lean.Json)
  | .unknownBase => inst.refuse goalPath goal "unknown_base"
  | .invalid message => inst.refuse goalPath goal "invalid_transaction" message
  | .conflict head scopes => inst.refuse goalPath goal "conflict" (Lean.Json.mkObj [("head", head), ("scopes", toJson scopes)])

/-- A variable as an open transaction sees it: as it stands at the end of its line. -/
def Instance.txFact (inst : Instance) (t : OpenTx) (key : String) : IO (Option Fact) := do
  let head ← History.Version.current inst.root
  let some version ← head.at? t.tipAt | return none
  return (← version.pointer? factsScope key).bind fun target => Fact.ofStored target.value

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

def matchCaveat : List String → List String → Bool
  | [], [] => true
  | ["**"], _ => true
  | p :: ps, s :: ss => (p == "*" || Role.glob p.toList s.toList) && matchCaveat ps ss
  | _, _ => false

/-- A step's caveat: the paths and verbs it leaves. A message is admitted if one entry
covers it. A step with no entries leaves nothing. -/
def caveatAdmits (caveats : Lean.Json) (r : Right String) : Bool :=
  ((fromJson? caveats : Except String (Array Lean.Json)).toOption.getD #[]).any fun c =>
    ((c.getObjValAs? (List String) "path").toOption.any fun p => matchCaveat p (pathStrings r.1)) &&
      (match (c.getObjValAs? (List String) "verbs").toOption with
        | some verbs => verbs.contains (verbName r.2)
        | none => true)

/-- Check a delegation chain: each step signed by the key the one before delegated to, the
first by the root. Returns the root's account, each step's id and caveat, and the key the
message itself must be signed by. -/
def verifyChain (root : System.FilePath) (auth : Lean.Json) (now : Nat) :
    IO (Except String (Pudding.Auth.User × List (String × Lean.Json) × String)) := do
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
    out := out ++ [(id, (step.getObjVal? "caveats").toOption.getD (Lean.Json.arr #[]))]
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
    (callArgs : Lean.Json := .null) :
    IO (Except String Lean.Json) := do
  let bound ← match fieldsIn fact.manifest "inputs" with
    | none => pure (some [])
    | some inputs => pure (DepCheck.checkContract [] inputs callArgs)
  let some bound := bound | return .error "contract"
  let contract := (fieldsIn fact.manifest "outcomes").map fun outcomes => (bound, outcomes)
  let depOutcome := match fact.manifest.getObjVal? "outcomeType" with
    | .ok .null | .error _ => none
    | .ok spec =>
      let frames := if callFrames.isEmpty && !callArgs.isNull then
          match DepCheck.typedNodeOf callArgs with
          | .ok argNode => [argNode]
          | .error _ => []
        else callFrames
      some (spec, frames)
  let linear := forceLinear || (fact.manifest.getObjValAs? String "mode").toOption == some "linear"
  let inbox : Conn := ⟨0, ← Std.CloseableChannel.new⟩
  let id := hashOf (goal ++ "\n" ++ capKey fact.path).toUTF8
  let path := "cap" :: fact.path
  if linear then inst.board.modify fun b => ⟨id :: b.pending, []⟩
  inst.pending.modify (·.insert id
    { asker := inbox, askerPath := path, handler := handler.id, linear, contract, depOutcome,
      handlerConn := some handler })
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

/-- Exchange `(place, port)` identity with configured peers so spatial boxes (`place: {"at": ...}`)
can route directly to named cluster nodes. -/
def Instance.discoverPeers (inst : Instance) : IO Unit := do
  if inst.cluster.peers.isEmpty then return
  let selfPlace ← inst.selfPlace.get
  let selfPort ← inst.selfPort.get
  let found ← Cluster.announcePlace inst.cluster selfPlace selfPort
  inst.peerPlaces.modify fun m =>
    found.foldl (fun acc (name, p) => acc.insert name p) m

mutual
/-- Evaluate one spatial modal box locally on this instance. Enforces `ModalSystem.PlaceMode`:
- When `allowPinnedHandlers = false` (`.mobile` or `.quorum`), referencing any live pinned handler
  fails with `place_violation` (and nested boxes cannot widen out of `.mobile`).
- When `allowPinnedHandlers = true` (`.local_` or `.atPlace self`), local connection-bound handlers
  may be invoked (checking permissions, readiness, contracts, and linearity), while handlers pinned
  to a *different* cluster node fail with `place_violation` (`PlaceMode.distinct_places_isolated`). -/
partial def Instance.evalBoxLocally (inst : Instance)
    (callerId callerLogin : String) (callerAdmin : Bool) (permits : List String → Bool)
    (goal : String) (allowPinnedHandlers : Bool)
    (mode : Fos.Core.Finite.EvalMode) (lin aff : List (List String))
    (termJson : Lean.Json) (fuel : Nat)
    (overrideVars : Option (List (List String × Fos.Core.Finite.FNode)) := none) :
    IO (Except (String × String) Lean.Json) := do
  let outerPlace : Eval.PlaceSpec := if allowPinnedHandlers then .local_ else .mobile
  let resolvedJson ←
    if Eval.hasBox termJson then
      match ← inst.resolveSpatialBoxes callerId callerLogin callerAdmin permits goal mode outerPlace fuel overrideVars termJson with
      | .ok j => pure j
      | .error e => return .error e
    else pure termJson
  let termNode ← match Eval.nodeOf resolvedJson with
    | .ok n => pure n
    | .error msg => return .error ("invalid_term", msg)
  let facts ← inst.facts.get
  let groups ← inst.groups
  let see := fun p => maySee groups facts callerAdmin callerId callerLogin p && permits ("cap" :: p)
  let variables := match overrideVars with
    | some vs => vs
    | none =>
      facts.toList.filterMap fun (_, f) =>
        if f.variable && see f.path then
          (Eval.dataNode f.value).toOption.map fun v => (f.path, v)
        else none
  let effFuel := if fuel == 0 then (Eval.refsIn termNode).length + 1 else fuel
  let rawLeft :=
    if mode == .opaqueLookup then
      match Eval.evaluateModal .opaqueLookup variables [] [] termNode effFuel with
      | .terminated vs | .suspended vs | .budgetExhausted vs => vs.flatMap Eval.refsIn
      | .rejectedByConstraints => []
    else
      (Eval.evaluate variables termNode effFuel).flatMap Eval.refsIn
  let left := rawLeft.eraseDups
  let mut bound := variables
  let mut extraLin : List (List String) := []
  let mut ansFrames : List Fos.Core.Finite.FNode := []
  for p in left do
    if see p then
      if let some f := facts[capKey p]? then
        if f.conn.isSome || f.remotePort.isSome then
          unless allowPinnedHandlers do
            return .error ("place_violation", s!"mobile/quorum box cannot invoke pinned handler '{"/".intercalate p}'")
          let some handler := f.conn
            | return .error ("place_violation", s!"handler '{"/".intercalate p}' is pinned to another place")
          unless mayInvoke groups facts callerAdmin callerId callerLogin f.path && permits ("cap" :: f.path) do
            return .error ("forbidden", "/".intercalate f.path)
          if (f.manifest.getObjValAs? Bool "readOnly").toOption == some true then
            return .error ("read_only", "/".intercalate f.path)
          unless f.ready do
            return .error ("not_ready", "/".intercalate f.path)
          if let some inputs := fieldsIn f.manifest "inputs" then
            if (DepCheck.checkContract [] inputs .null).isNone then
              return .error ("contract", "/".intercalate f.path)
          let isLin := (f.manifest.getObjValAs? String "mode").toOption == some "linear" || lin.contains f.path
          if isLin then
            if rawLeft.count f.path != 1 then
              return .error ("rejected_by_constraints", "/".intercalate f.path)
            extraLin := f.path :: extraLin
          else if aff.contains f.path then
            if rawLeft.count f.path > 1 then
              return .error ("rejected_by_constraints", "/".intercalate f.path)
          let contIsLin := !lin.isEmpty || !extraLin.isEmpty
          match ← inst.ask callerId callerLogin goal f handler contIsLin ansFrames with
          | .ok value =>
            if let .ok typedV := DepCheck.typedNodeOf value then
              ansFrames := typedV :: ansFrames
            match Eval.dataNode value with
            | .ok node => bound := (f.path, node) :: bound
            | .error msg => return .error ("invalid_answer", msg)
          | .error reason =>
            return .error (reason, "/".intercalate f.path)
  let allLin := (lin ++ extraLin).eraseDups
  match Eval.evaluateModal mode bound allLin aff termNode effFuel with
  | .terminated (v :: _) => return .ok (Eval.show_ v)
  | .suspended (v :: _) =>
    if mode == .opaqueLookup then return .ok (Eval.show_ v)
    else return .error ("unbound", "")
  | .budgetExhausted _ => return .error ("out_of_fuel", "")
  | .rejectedByConstraints | .terminated [] | .suspended [] =>
    return .error ("rejected_by_constraints", "")

/-- Resolve all nested `{"box": {"mode": ..., "place": ..., "linear": ..., "affine": ..., "term": ...}}`
subtrees bottom-up across the live cluster, enforcing `ModalSystem.spatialMode_box_discipline`:
- `place: "mobile"` — pure portable evaluation (forbids pinned handlers and nested pinned/quorum places).
- `place: "local"` — current node (default).
- `place: {"at": "<name>"}` — executes on the named cluster peer (`Cluster.remoteEval`) and returns a mobile value.
- `place: {"quorum": k}` — evaluates across this node and peers in parallel, succeeding iff `≥ k` replicas agree. -/
partial def Instance.resolveSpatialBoxes (inst : Instance)
    (callerId callerLogin : String) (callerAdmin : Bool) (permits : List String → Bool)
    (goal : String) (outerMode : Fos.Core.Finite.EvalMode) (outerPlace : Eval.PlaceSpec)
    (fuel : Nat) (overrideVars : Option (List (List String × Fos.Core.Finite.FNode))) :
    Lean.Json → IO (Except (String × String) Lean.Json)
  | .arr xs => do
    let mut out : Array Lean.Json := #[]
    for x in xs do
      match ← inst.resolveSpatialBoxes callerId callerLogin callerAdmin permits goal outerMode outerPlace fuel overrideVars x with
      | .ok v => out := out.push v
      | .error e => return .error e
    return .ok (.arr out)
  | j@(.obj kvs) =>
    match kvs.toList with
    | [("quote", _)] | [("ref", _)] => return .ok j
    | [("box", boxSpec)] => do
      let innerMode ← match boxSpec.getObjVal? "mode" with
        | .error _ | .ok .null => pure outerMode
        | .ok (.str s) =>
          match Eval.parseEvalMode s with
          | .ok m => pure m
          | .error msg => return .error ("invalid_term", msg)
        | .ok _ => return .error ("invalid_term", "box mode must be a string")
      unless Eval.allowBoxMode outerMode innerMode do
        return .error ("mode_escalation", "inner modal box cannot widen outer evaluation mode")
      let innerPlace ← match boxSpec.getObjVal? "place" with
        | .error _ | .ok .null => pure outerPlace
        | .ok pj =>
          match Eval.parsePlaceSpec pj with
          | .ok ps => pure ps
          | .error msg => return .error ("invalid_term", msg)
      if outerPlace == .mobile && innerPlace != .mobile then
        return .error ("place_violation", "mobile box cannot nest a pinned or quorum place")
      let innerLin : List (List String) ← match boxSpec.getObjVal? "linear" with
        | .error _ | .ok .null => pure []
        | .ok lv =>
          match fromJson? (α := List (List String)) lv with
          | .ok ps => pure ps
          | .error _ => return .error ("invalid_term", "box linear must be a list of paths")
      let innerAff : List (List String) ← match boxSpec.getObjVal? "affine" with
        | .error _ | .ok .null => pure []
        | .ok av =>
          match fromJson? (α := List (List String)) av with
          | .ok ps => pure ps
          | .error _ => return .error ("invalid_term", "box affine must be a list of paths")
      let innerTerm := (boxSpec.getObjVal? "term").toOption.getD .null
      let innerFuel := (boxSpec.getObjValAs? Nat "fuel").toOption.getD fuel
      let res ← match innerPlace with
        | .mobile =>
          inst.evalBoxLocally callerId callerLogin callerAdmin permits goal false innerMode innerLin innerAff innerTerm innerFuel overrideVars
        | .local_ =>
          inst.evalBoxLocally callerId callerLogin callerAdmin permits goal true innerMode innerLin innerAff innerTerm innerFuel overrideVars
        | .atPlace target => do
          let selfPlace ← inst.selfPlace.get
          if target == selfPlace then
            inst.evalBoxLocally callerId callerLogin callerAdmin permits goal true innerMode innerLin innerAff innerTerm innerFuel overrideVars
          else
            let mut portOpt := (← inst.peerPlaces.get)[target]?
            if portOpt.isNone then
              inst.discoverPeers
              portOpt := (← inst.peerPlaces.get)[target]?
            match portOpt with
            | none => pure (.error ("unknown_place", s!"unknown cluster place '{target}'"))
            | some peerPort =>
              match ← Cluster.remoteEval inst.cluster peerPort callerId callerLogin callerAdmin true
                  innerTerm (Eval.evalModeName innerMode) innerLin innerAff innerFuel with
              | .ok v => pure (.ok v)
              | .error reason => pure (.error (reason, s!"remote place '{target}' failed: {reason}"))
        | .quorum k => do
          let localRes ← inst.evalBoxLocally callerId callerLogin callerAdmin permits goal false innerMode innerLin innerAff innerTerm innerFuel overrideVars
          let peerTasks ← inst.cluster.peers.mapM fun peerPort =>
            IO.asTask (prio := .dedicated) do
              Cluster.remoteEval inst.cluster peerPort callerId callerLogin callerAdmin false
                innerTerm (Eval.evalModeName innerMode) innerLin innerAff innerFuel
          let mut okValues : List Lean.Json := []
          let mut placeViolations : Nat := 0
          match localRes with
          | .ok v => okValues := v :: okValues
          | .error (r, _) => if r == "place_violation" then placeViolations := placeViolations + 1
          for t in peerTasks do
            match t.get with
            | .ok (.ok v) => okValues := v :: okValues
            | .ok (.error r) => if r == "place_violation" then placeViolations := placeViolations + 1
            | .error _ => pure ()
          -- Count agreeing canonical JSON outputs across replicas.
          let mut counts : Std.HashMap String (Lean.Json × Nat) := {}
          for v in okValues do
            let ck := canonical v
            let n := (counts[ck]?.map (·.2)).getD 0
            counts := counts.insert ck (v, n + 1)
          let winner := counts.toList.find? fun (_, (_, n)) => n ≥ k
          match winner with
          | some (_, (v, _)) => pure (.ok v)
          | none =>
            if okValues.isEmpty && placeViolations > 0 then
              pure (.error ("place_violation", "quorum box cannot invoke pinned handlers"))
            else
              pure (.error ("no_quorum", s!"quorum({k}) not reached"))
      match res with
      | .ok v => return .ok (Lean.Json.mkObj [("quote", v)])
      | .error e => return .error e
    | fields => do
      let mut out : List (String × Lean.Json) := []
      for (k, v) in fields do
        match ← inst.resolveSpatialBoxes callerId callerLogin callerAdmin permits goal outerMode outerPlace fuel overrideVars v with
        | .ok v' => out := out ++ [(k, v')]
        | .error e => return .error e
      return .ok (Lean.Json.mkObj out)
  | other => return .ok other
end

/-- Evaluate a term among the variables the asker can see. Supports optional `mode`
(`opaque` / `structural` / `workspace`), `linear`, `affine`, and spatial modal boxes
(`place: "mobile" | "local" | {"at": "<place>"} | {"quorum": k}`). Where the term refers
to a capability a connection answers for, contracts, readiness, permissions, and linear
multiplicity are checked BEFORE invoking the handler. -/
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
  let expectedTypeOpt : Option Lean.Json ← match args.getObjVal? "expectedType" with
    | .error _ | .ok .null => pure none
    | .ok spec =>
      if DepCheck.validTypeSpec spec then pure (some spec)
      else return ← inst.refuse goalPath goal "invalid_request" "invalid expectedType spec"
  let facts ← inst.facts.get
  let groups ← inst.groups
  let see := fun p => maySee groups facts actor.admin actor.id actor.login p && actor.permits ("cap" :: p)
  -- Inside an open transaction, variables are as its line has them.
  let within ← match ← inst.txOf actor args with
    | .ok within => pure within
    | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
  let mut inTx : List (String × Lean.Json) := []
  if let some t := within then
    if let some version ← (← History.Version.current inst.root).at? t.tipAt then
      for (key, target) in ← version.pointersUnder factsScope "" do
        if let some f := Fact.ofStored target.value then inTx := (key, f.value) :: inTx
  let variables := facts.toList.filterMap fun (key, f) =>
    if f.variable && see f.path then
      (Eval.dataNode ((inTx.lookup key).getD f.value)).toOption.map fun v => (f.path, v)
    else none
  let boxed := Eval.hasBox rawTerm
  let outerMode := modeOpt.getD .structural
  let boxFuel := (args.getObjValAs? Nat "fuel").toOption.getD Eval.maxFuel
  let runAfterBoxes (resolvedTermJson : Lean.Json) : IO (Array Lean.Json) := do
    let term ← match Eval.nodeOf resolvedTermJson with
      | .ok term => pure term
      | .error message => return ← inst.refuse goalPath goal "invalid_term" message
    let fuel := (args.getObjValAs? Nat "fuel").toOption.getD ((Eval.refsIn term).length + 1)
    let useModal := boxed || modeOpt.isSome || !reqLinear.isEmpty || !reqAffine.isEmpty
    let checkExpected := fun (values : List Fos.Core.Finite.FNode) (frames : List Fos.Core.Finite.FNode) =>
      match expectedTypeOpt with
      | none => true
      | some spec =>
        values.all fun v =>
          match DepCheck.checkValue spec frames (Eval.show_ v) with
          | .ok true => true
          | _ => false
    let finish := fun (bound : List (List String × Fos.Core.Finite.FNode))
        (extraLinear : List (List String)) (ansFrames : List Fos.Core.Finite.FNode) => do
      let allLinear := (reqLinear ++ extraLinear).eraseDups
      if useModal || !allLinear.isEmpty then
        let mode := modeOpt.getD .structural
        match Eval.evaluateModal mode bound allLinear reqAffine term fuel with
        | .terminated values =>
          unless checkExpected values ansFrames do
            return ← inst.refuse goalPath goal "type_error" "continuation result failed dependent type check"
          inst.done goalPath goal (Lean.Json.mkObj
            [("status", "terminated"), ("values", Lean.Json.arr (values.map Eval.show_).toArray)])
        | .suspended values =>
          let left := (values.flatMap Eval.refsIn).eraseDups
          if mode == .opaqueLookup then
            unless checkExpected values ansFrames do
              return ← inst.refuse goalPath goal "type_error" "continuation result failed dependent type check"
            inst.done goalPath goal (Lean.Json.mkObj
              [("status", "suspended"), ("values", Lean.Json.arr (values.map Eval.show_).toArray),
               ("unbound", toJson left)])
          else
            inst.refuse goalPath goal "unbound" (toJson left)
        | .budgetExhausted _ => inst.refuse goalPath goal "out_of_fuel"
        | .rejectedByConstraints => inst.refuse goalPath goal "rejected_by_constraints"
      else
        let values := Eval.evaluate bound term fuel
        if values.isEmpty then return ← inst.refuse goalPath goal "out_of_fuel"
        let left := (values.flatMap Eval.refsIn).eraseDups
        unless left.isEmpty do return ← inst.refuse goalPath goal "unbound" (toJson left)
        unless checkExpected values ansFrames do
          return ← inst.refuse goalPath goal "type_error" "continuation result failed dependent type check"
        inst.done goalPath goal (Lean.Json.mkObj [("values", Lean.Json.arr (values.map Eval.show_).toArray)])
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
    if handled.isEmpty || handled.length != left.length then return ← finish variables [] []
    let mut linearHandlers : List (List String) := []
    for (f, _) in handled do
      unless mayInvoke groups facts actor.admin actor.id actor.login f.path && actor.permits ("cap" :: f.path) do
        return ← inst.refuse goalPath goal "forbidden" (toJson f.path)
      if (f.manifest.getObjValAs? Bool "readOnly").toOption == some true then
        return ← inst.refuse goalPath goal "read_only" (toJson f.path)
      unless f.ready do return ← inst.refuse goalPath goal "not_ready" (factJson facts see f)
      -- Check input contract before invoking any effect handler.
      if let some inputs := fieldsIn f.manifest "inputs" then
        if (DepCheck.checkContract [] inputs .null).isNone then
          return ← inst.refuse goalPath goal "contract" (toJson f.path)
      -- A linear effect handler may be referenced at most once in the term (no silent duplication).
      let isLin := (f.manifest.getObjValAs? String "mode").toOption == some "linear" || reqLinear.contains f.path
      if isLin then
        if rawLeft.count f.path != 1 then
          return ← inst.refuse goalPath goal "rejected_by_constraints" (toJson f.path)
        linearHandlers := f.path :: linearHandlers
      else if reqAffine.contains f.path then
        if rawLeft.count f.path > 1 then
          return ← inst.refuse goalPath goal "rejected_by_constraints" (toJson f.path)
    -- If the continuation captures any linear variable or handler, handlers must resume it exact once.
    let contIsLinear := !reqLinear.isEmpty || !linearHandlers.isEmpty
    -- The answers come back on other connections, possibly this one, so the wait must not
    -- hold this connection's reader. What follows runs when they have arrived.
    discard <| IO.asTask (prio := .dedicated) do
      let mut bound := variables
      let mut ansRows : List (Fos.Core.Finite.FNode × Fos.Core.Finite.FNode) := []
      let mut ansFrames : List Fos.Core.Finite.FNode := []
      let mut failed : Option (Array Lean.Json) := none
      for (f, handler) in handled do
        match ← inst.ask actor.id actor.login goal f handler contIsLinear ansFrames with
        | .ok value =>
          -- Push the typed handler answer onto the continuation frame stack (`v :: fs`).
          if let .ok typedV := DepCheck.typedNodeOf value then
            ansFrames := typedV :: ansFrames
            ansRows := (typedV, Data.enc (.str ("/".intercalate f.path))) :: ansRows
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
    -- Spatial boxes may perform remote RPCs or call handlers on this connection; run off `turn` & reader loop!
    let varOverride := if within.isSome then some variables else none
    discard <| IO.asTask (prio := .dedicated) do
      match ← inst.resolveSpatialBoxes actor.id actor.login actor.admin actor.permits goal outerMode .local_ boxFuel varOverride rawTerm with
      | .error (reason, detail) =>
        let outs ← inst.refuse goalPath goal reason (if detail.isEmpty then .null else toJson detail)
        for out in outs do conn.push out
      | .ok resolvedJson =>
        let outs ← runAfterBoxes resolvedJson
        for out in outs do conn.push out
    return #[]
  else
    runAfterBoxes rawTerm

/-- All of it, or none of it: what is expected of variables is checked, and if it holds,
every write, to variables and to the store, goes into one commit (atomically with `cc.moves`). -/
def Instance.transaction (inst : Instance) (actor : Actor) (goalPath : List String) (goal : String)
    (args : Lean.Json) (cc : ChainCommit) : IO (Array Lean.Json) := do
  let root := inst.root
  let facts ← inst.facts.get
  let groups ← inst.groups
  let see := fun p => maySee groups facts actor.admin actor.id actor.login p && actor.permits ("cap" :: p)
  let items := fun (k : String) => ((args.getObjValAs? (Array Lean.Json) k).toOption.getD #[]).toList
  let pathOf := fun (j : Lean.Json) => (j.getObjValAs? (List String) "path").toOption
  let valueOf := fun (j : Lean.Json) => (j.getObjVal? "value").toOption.getD .null
  let mut expect : List (String × Option String) := []
  for e in items "expect" do
    let some p := pathOf e | return ← inst.refuse goalPath goal "invalid_request"
    -- What the asker cannot see is not bound, to them; expecting otherwise simply fails.
    let unbound := (e.getObjValAs? Bool "unbound").toOption == some true
    expect := expect ++ [(if see p then capKey p else "\n", if unbound then none else some (canonical (valueOf e)))]
  let mut sets : List (Fact × Lean.Json) := []
  for w in items "set" do
    let some p := pathOf w | return ← inst.refuse goalPath goal "invalid_request"
    let allowed := mayInvoke groups facts actor.admin actor.id actor.login p && actor.permits ("cap" :: p) &&
      (actor.admin || !p.head?.any adminOnly.contains)
    unless allowed do return ← inst.refuse goalPath goal "forbidden" (toJson p)
    let some f := (facts[capKey p]?).filter Fact.variable | return ← inst.refuse goalPath goal "unbound" (toJson p)
    if (f.manifest.getObjValAs? Bool "readOnly").toOption == some true then
      return ← inst.refuse goalPath goal "read_only" (toJson p)
    if (f.manifest.getObjValAs? Bool "pool").toOption == some true then
      return ← inst.refuse goalPath goal "is_pool" (toJson p)
    sets := sets ++ [(f, valueOf w)]
  -- Inside an open transaction, what has been written there is what is seen.
  let within ← match ← inst.txOf actor args with
    | .ok within => pure within
    | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
  -- Read what the transaction mentions as its line has it.
  let mut seen : List (String × Lean.Json) := []
  if let some t := within then
    for key in expect.map (·.1) ++ sets.map (fun (f, _) => capKey f.path) do
      if let some f ← inst.txFact t key then seen := (key, f.value) :: seen
  let state := fun (k : String) => ((facts[k]?).filter Fact.variable).map fun f =>
    canonical ((seen.lookup k).getD f.value)
  let tx : Tx String String := ⟨expect, sets.map fun (f, v) => (capKey f.path, canonical v)⟩
  unless (tx.run state).2 do
    -- Say which expectations failed, with what is there now, so the asker can try again.
    let failed := (items "expect").filterMap fun e => do
      let p ← pathOf e
      let now := if see p then state (capKey p) else none
      let wanted := if (e.getObjValAs? Bool "unbound").toOption == some true then none else some (canonical (valueOf e))
      if now == wanted then none
      else some (Lean.Json.mkObj ([("path", toJson p)] ++
        (((facts[capKey p]?).filter fun f => f.variable && see p).map fun f => [("value", f.value)]).getD
          [("unbound", (true : Lean.Json))]))
    return ← inst.refuse goalPath goal "conflict" (Lean.Json.arr failed.toArray)
  if let some t := within then
    -- One commit at the end of the transaction's line; nothing outside it changes.
    let varMoves : Array Repo.Move := (sets.map fun (f, v) =>
      (⟨factsScope, capKey f.path, some { value := ({ f with value := v } : Fact).stored }⟩ : Repo.Move)).toArray
    let mut stx : History.Transaction := { base := t.tip, message := "transaction", changes := #[], moves := some #[] }
    if let some store := (args.getObjVal? "store").toOption then
      let .ok (given : History.Transaction) := store.getObjValAs? History.Transaction "transaction"
        | return ← inst.refuse goalPath goal "invalid_transaction"
      let places := Pudding.Auth.placesOf given
      let allowed ← Pudding.Auth.reading root fun _ c =>
        pure (c.commitTo? actor.id actor.principal.limits places).isSome
      unless allowed && places.all (fun pl => actor.permits ["commit", pl.scope]) do
        return ← inst.refuse goalPath goal "forbidden"
      stx := given
    match ← inst.stage t actor.id { stx with moves := some ((stx.moves.getD #[]) ++ varMoves) } cc with
    | .error e => return ← inst.rejected goalPath goal e
    | .ok next => return ← inst.done goalPath goal (Lean.Json.mkObj [("in", next.id), ("commit", next.tip)])
  let moves : Array Repo.Move := (sets.map fun (f, v) =>
    (⟨factsScope, capKey f.path, some { value := ({ f with value := v } : Fact).stored }⟩ : Repo.Move)).toArray
  let expectFacts : Array Cluster.ExpectFact := (sets.map fun (f, _) =>
    (⟨capKey f.path, some f.value⟩ : Cluster.ExpectFact)).toArray
  let head ← History.Version.current root
  let (result, places, replEntryOpt, preparedPorts) ← match (args.getObjVal? "store").toOption with
    | none =>
      if moves.isEmpty then pure (.ok head.id, [], none, [])
      else
        let entry : Cluster.ReplicationEntry := {
          sourceId := goal, author := "graphlang", message := "transaction",
          changes := #[], moves, chainMoves := cc.moves, expectFacts }
        match ← inst.quorumPrepare entry with
        | .error reason => return ← inst.refuse goalPath goal reason
        | .ok prepared =>
          pure (← History.publish root "graphlang"
            { base := head.id, message := "transaction", changes := #[], moves := some moves } cc.moves,
            [], some entry, prepared)
    | some store =>
      let .ok (stx : History.Transaction) := store.getObjValAs? History.Transaction "transaction"
        | return ← inst.refuse goalPath goal "invalid_transaction"
      let places := Pudding.Auth.placesOf stx
      unless places.all fun pl => actor.permits ["commit", pl.scope] do
        return ← inst.refuse goalPath goal "forbidden"
      let entry : Cluster.ReplicationEntry := {
        sourceId := goal, author := actor.login, message := stx.message,
        changes := stx.changes, moves := (stx.moves.getD #[]) ++ moves,
        chainMoves := cc.moves, expectFacts }
      let prepared ← match ← inst.quorumPrepare entry with
        | .error reason => return ← inst.refuse goalPath goal reason
        | .ok ps => pure ps
      let result ← Pudding.Auth.reading root fun _ c => do
        match c.commitTo? actor.id actor.principal.limits places with
        | none => return none
        | some permission =>
          return some (← History.publish root permission.user { stx with moves := some ((stx.moves.getD #[]) ++ moves) } cc.moves)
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
  | .ok id =>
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
def Instance.transact (inst : Instance) (actor : Actor) (goalPath : List String) (goal : String)
    (op : String) (args : Lean.Json) (cc : ChainCommit) : IO (Array Lean.Json) := do
  let root := inst.root
  if op == "open" then
    let within ← match ← inst.txOf actor args with
      | .ok within => pure within
      | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
    if ((← inst.txs.get).toList.filter (·.2.owner == actor.id)).length ≥ 64 then
      return ← inst.refuse goalPath goal "too_many_transactions"
    -- Inside another, it starts where that one stands; otherwise at the current version.
    let (base, baseAt) ← match within with
      | some outer => pure (outer.tip, outer.tipAt)
      | none =>
        let head ← History.Version.current root
        pure (head.id, offsetOf head)
    let t : OpenTx := { id := goal, owner := actor.id, parent := within.map (·.id), base, baseAt, tip := base, tipAt := baseAt }
    inst.txs.modify (·.insert t.id t)
    inst.publishMeta ("tx open " ++ t.id) (#[⟨txsScope, t.id, some { value := txStored t }⟩] ++ cc.moves)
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
    inst.txs.modify fun m => gone.foldl (·.erase ·) m
    let erases : Array Repo.Move := gone.toArray.map fun k => ⟨txsScope, k, none⟩
    inst.publishMeta ("tx abort " ++ id) (erases ++ cc.moves)
    cc.mark
    return ← inst.done goalPath goal (Lean.Json.mkObj [("aborted", id)])
  if op == "resolve" then
    -- Settle one held conflict: keep what is there now, or put mine on top of it.
    let .ok scope := args.getObjValAs? String "scope" | return ← inst.refuse goalPath goal "invalid_request"
    let name := (args.getObjVal? "name").toOption.getD .null
    let isIt := fun (c : Lean.Json) =>
      (c.getObjValAs? String "scope").toOption == some scope && (c.getObjVal? "name").toOption.getD .null == name
    let some held := t.conflicts.find? isIt | return ← inst.refuse goalPath goal "no_such_conflict"
    let mut t := t
    match (args.getObjValAs? String "take").toOption with
    | some "theirs" => pure ()
    | some "mine" =>
      let .ok (mine : History.Transaction) := held.getObjValAs? History.Transaction "mine"
        | return ← inst.refuse goalPath goal "invalid_request"
      match ← History.stage root actor.id { mine with base := t.tip, message := "resolve " ++ scope } t.tipAt with
      | .error e => return ← inst.rejected goalPath goal e
      | .ok (tip, tipAt) =>
        t := { t with tip, tipAt, commits := if tipAt == t.tipAt then t.commits else t.commits + 1 }
    | _ => return ← inst.refuse goalPath goal "invalid_request"
    t := { t with conflicts := t.conflicts.filter (!isIt ·) }
    inst.txs.modify (·.insert id t)
    inst.publishMeta ("tx resolve " ++ id) (#[⟨txsScope, id, some { value := txStored t }⟩] ++ cc.moves)
    cc.mark
    return ← inst.done goalPath goal (Lean.Json.mkObj [("left", Lean.Json.arr t.conflicts.toArray)])
  unless op == "close" do return ← inst.refuse goalPath goal "unsupported"
  unless inside.isEmpty do return ← inst.refuse goalPath goal "open_inside" (toJson (inside.map (·.1)))
  unless t.conflicts.isEmpty do
    return ← inst.refuse goalPath goal "unresolved" (Lean.Json.arr t.conflicts.toArray)
  let message := (args.getObjValAs? String "message").toOption.getD "transaction"
  let head ← History.Version.current root
  -- What it closes into: the transaction it was opened in, or the store.
  let parent ← match t.parent with
    | some parentId =>
      let some parent := (← inst.txs.get)[parentId]? | return ← inst.refuse goalPath goal "unknown_transaction"
      pure (some parent)
    | none => pure none
  let (target, targetAt) := match parent with
    | some p => (p.tip, p.tipAt)
    | none => (head.id, offsetOf head)
  let mut t := t
  if targetAt != t.baseAt then
    -- It has moved on since this was opened. Merge that in: start again from where it stands
    -- now, carry over what merges cleanly, and hold what does not.
    let (some start, some finish, some theirs) := (← head.at? t.baseAt, ← head.at? t.tipAt, ← head.at? targetAt)
      | return ← inst.refuse goalPath goal "unknown_transaction"
    let mine ← History.net start finish t.base message
    let items : List History.Transaction :=
      (mine.changes.toList.map fun c => { mine with changes := #[c], moves := some #[] }) ++
      ((mine.moves.getD #[]).toList.map fun m => { mine with changes := #[], moves := some #[m] })
    let mut clean : History.Transaction := { mine with changes := #[], moves := some #[] }
    let mut held : List Lean.Json := []
    for item in items do
      match ← History.check root item targetAt with
      | .ok _ => clean := { clean with changes := clean.changes ++ item.changes, moves := some ((clean.moves.getD #[]) ++ (item.moves.getD #[])) }
      | .error _ =>
        let described ← match item.changes[0]?, (item.moves.getD #[])[0]? with
          | some c, _ => pure [("scope", (c.scope : Lean.Json))]
          | _, some m => pure [("scope", (m.scope : Lean.Json)), ("name", (m.name : Lean.Json)),
              ("theirs", toJson (← theirs.pointer? m.scope m.name))]
          | _, _ => pure []
        held := held ++ [Lean.Json.mkObj (described ++ [("mine", toJson item)])]
    let (tip, tipAt) ← match ← History.stage root actor.id clean targetAt with
      | .ok moved => pure moved
      | .error e => return ← inst.rejected goalPath goal e
    t := { t with base := target, baseAt := targetAt, tip, tipAt, conflicts := held }
    inst.txs.modify (·.insert id t)
    unless held.isEmpty do
      inst.publishMeta ("tx conflict " ++ id) (#[⟨txsScope, id, some { value := txStored t }⟩] ++ cc.moves)
      cc.mark
      return ← inst.refuse goalPath goal "conflict" (Lean.Json.arr held.toArray)
  -- Everything that differs between where it starts and where it stands, as one commit.
  -- The store is opened again: a merge just above may have added to it.
  let head ← History.Version.current root
  let (some start, some finish) := (← head.at? t.baseAt, ← head.at? t.tipAt)
    | inst.refuse goalPath goal "unknown_transaction"
  let squashed ← History.net start finish t.base message
  if let some parent := parent then
    match ← History.stage root actor.id squashed parent.tipAt with
    | .error e => return ← inst.rejected goalPath goal e
    | .ok (tip, tipAt) =>
      let next := { parent with tip, tipAt, commits := if tipAt == parent.tipAt then parent.commits else parent.commits + 1 }
      inst.txs.modify fun m => (m.insert parent.id next).erase id
      inst.publishMeta ("tx close-into " ++ id)
        (#[⟨txsScope, parent.id, some { value := txStored next }⟩, ⟨txsScope, id, none⟩] ++ cc.moves)
      cc.mark
      return ← inst.done goalPath goal (Lean.Json.mkObj [("into", parent.id), ("commit", next.tip), ("squashed", t.commits)])
  -- The outermost. Variables were checked when they were written; the rest is the account's to commit.
  let places := (Pudding.Auth.placesOf squashed).filter fun (p : Pudding.Auth.Place) => p.scope != factsScope
  let replEntry : Cluster.ReplicationEntry := {
    sourceId := goal, author := if places.isEmpty then "graphlang" else actor.login,
    message := squashed.message, changes := squashed.changes,
    moves := squashed.moves.getD #[], chainMoves := cc.moves }
  let prepared ← match ← inst.quorumPrepare replEntry with
    | .error reason => return ← inst.refuse goalPath goal reason
    | .ok ps => pure ps
  let result ← if places.isEmpty then
      pure (some (← History.publish root "graphlang" squashed cc.moves))
    else Pudding.Auth.reading root fun _ c => do
      match c.commitTo? actor.id actor.principal.limits places with
      | none => return none
      | some permission => return some (← History.publish root permission.user squashed cc.moves)
  match result with
  | none =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster prepared goal
    inst.refuse goalPath goal "forbidden"
  | some (.error e) =>
    inst.quorumUnlock goal; Cluster.abortPeers inst.cluster prepared goal
    inst.rejected goalPath goal e
  | some (.ok commit) =>
    cc.mark
    inst.quorumApply replEntry
    inst.txs.modify (·.erase id)
    inst.publishMeta ("tx close " ++ id) #[⟨txsScope, id, none⟩]
    -- Variables the transaction wrote now hold what it wrote.
    let mut touched := []
    for m in squashed.moves.getD #[] do
      if m.scope == factsScope then
        if let some f := m.target.bind fun target => Fact.ofStored target.value then
          let conn := ((← inst.facts.get)[m.name]?).bind (·.conn)
          inst.facts.modify (·.insert m.name { f with conn })
          touched := m.name :: touched
    inst.refresh touched []
    unless places.isEmpty do inst.notify commit places
    inst.done goalPath goal (Lean.Json.mkObj [("commit", commit), ("squashed", t.commits)])

def Instance.act (inst : Instance) (conn : Conn) (actor : Actor) (token goal : String) (e : Letter)
    (cc : ChainCommit) : IO (Array Lean.Json) := do
  let root := inst.root
  let goalPath := pathStrings e.path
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
      | .ok (some t) => pure [("branch", ((t.tipAt : Nat) : Lean.Json))]
      | .ok none => pure []
    let scopeKeys := keysOf scope
    let includeLive := (q.getObjValAs? Bool "includeLive").toOption == some true
    let lang := (q.getObjValAs? String "language").toOption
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
          ((f.manifest.getObjVal? "stream").toOption.bind fun s => (s.getObjValAs? String "kind").toOption) == some k
        if matchesScope && matchesPrefix && matchesOnline && matchesStream && see f.path then
          some (f, factJson facts see f)
        else none
    if lang == some "facts" then
      let found ← visibleLiveFacts
      return ← inst.done goalPath goal (Lean.Json.mkObj [("facts", Lean.Json.arr (found.map (·.2)).toArray)])
    if lang == some "pointers" then
      let s :: _ := scopeKeys | return ← inst.refuse goalPath goal "invalid_request"
      let res ← Service.handle root (serviceArgs "pointers" token q ([("scope", (s : Lean.Json))] ++ branch))
      if includeLive then
        let found ← visibleLiveFacts
        let res := match res with
          | .obj _ => res.setObjVal! "live" (Lean.Json.arr (found.map (·.2)).toArray)
          | other => other
        return ← inst.answered goalPath goal res
      return ← inst.answered goalPath goal res
    let extraValues : Array Value ← if includeLive then
        let found ← visibleLiveFacts
        pure (found.map fun (f, _) => factToValue f).toArray
      else pure #[]
    let within := match scopeKeys with | s :: _ => [("within", (s : Lean.Json))] | [] => []
    inst.answered goalPath goal (← Service.handle root (serviceArgs "query" token q (within ++ branch)) #[] extraValues)
  | some (.commit scope diff) =>
    let .ok tx := diff.getObjValAs? History.Transaction "transaction"
      | inst.refuse goalPath goal "invalid_transaction"
    let places := Pudding.Auth.placesOf tx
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
      changes := tx.changes, moves := tx.moves.getD #[], chainMoves := cc.moves }
    let prepared ← match ← inst.quorumPrepare replEntry with
      | .error reason => return ← inst.refuse goalPath goal reason
      | .ok ps => pure ps
    let result ← Service.handle root (serviceArgs "commit" token diff) cc.moves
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
    let head ← History.Version.current root
    inst.subs.modify (·.push ⟨goal, scope, token, conn, goalPath⟩)
    -- From a cursor: one answer for each commit since then that changed the scope, oldest
    -- first. If the cursor is not in this history, or is too far back, only `behind` says so.
    let mut replayed := #[]
    let mut behind := false
    if let .ok from_ := cursor.getObjValAs? String "cursor" then
      if from_ != head.id then
        match ← changesSince head scope from_ with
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
      | .ok within => pure (within.map (·.tipAt))
    match ← fetch root (keysOf down) from_ branch with
    | .ok value => inst.answered goalPath goal value
    | .error reason => inst.refuse goalPath goal reason
  | some (.grant _ limits) =>
    -- A session grant is not narrowed by a chain's caveats, so a chain may not ask for one.
    unless actor.chain.isEmpty do return ← inst.refuse goalPath goal "extend_it_yourself"
    inst.answered goalPath goal (← Service.handle root (serviceArgs "grant" token limits))
  | some (.revoke _ which) =>
    match (which.getObjValAs? String "id").toOption with
    | some id =>
      -- A delegation step is revoked by whoever holds a chain it is in, or by the account
      -- that issued it. Everything delegated from it ends with it (`Token.revoke_cascades`).
      unless actor.chain.contains id || (actor.chain.isEmpty && (← inst.issued.get)[id]? == some actor.id) do
        return ← inst.refuse goalPath goal "forbidden"
      inst.revoked.modify fun r => if r.contains id then r else id :: r
      inst.publishMeta ("revoke " ++ id) (#[⟨delegationsScope, "revoked/" ++ id, some { value := .str id }⟩] ++ cc.moves)
      cc.mark
      Cluster.broadcastMeta inst.cluster "revoke" id actor.id
      inst.done goalPath goal (Lean.Json.mkObj [("revoked", id)])
    | none =>
      unless actor.chain.isEmpty do return ← inst.refuse goalPath goal "invalid_request"
      inst.answered goalPath goal (← Service.handle root (serviceArgs "revoke" token .null))
  | some (.declare cap body) =>
    let path := keysOf cap
    let key := capKey path
    let existing := (← inst.facts.get)[key]?
    -- Scoped role attachments (`attach/...`) may be updated or tombstoned by any account
    -- authorized by `mayDeclare` (e.g., a station editor swapping cue senders live).
    let isScopedAttach := path.head? == some "attach"
    if existing.any (fun f => f.owner != actor.id && !actor.admin && !isScopedAttach) then
      return ← inst.refuse goalPath goal "taken"
    if (body.getObjValAs? Bool "tombstone").toOption == some true then
      if existing.any Fact.durable then
        match ← inst.save key none cc goal (existing.map (·.value)) (inst.facts.modify (·.erase key)) with
        | .error reason => return ← inst.refuse goalPath goal reason
        | .ok () => pure ()
      else
        inst.facts.modify (·.erase key)
      if existing.any (·.conn.isSome) then
        Cluster.broadcastPresence inst.cluster "del" (← inst.selfPort.get) path actor.id actor.login .null .null
      inst.refresh [] (if existing.isSome then [path] else [])
      return ← inst.done goalPath goal (Lean.Json.mkObj [("withdrawn", toJson path)])
    -- A new proof replaces what it states and leaves the rest (`Mode.persistent`).
    let stated := (body.getObjVal? "manifest").toOption
    -- A value can only be stated of something that is bound.
    if stated.isNone && existing.isNone then return ← inst.refuse goalPath goal "unbound"
    let manifest := stated.getD ((existing.map (·.manifest)).getD (Lean.Json.mkObj []))
    unless validManifest manifest do
      return ← inst.refuse goalPath goal "invalid_manifest"
    let isVariable := (manifest.getObjValAs? Bool "variable").toOption == some true
    let fact : Fact := {
      path, owner := actor.id, login := actor.login, manifest
      value := (body.getObjVal? "value").toOption.getD ((existing.map (·.value)).getD .null)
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
      Cluster.broadcastPresence inst.cluster "put" (← inst.selfPort.get) fact.path fact.owner fact.login fact.manifest fact.value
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
      return ← inst.transact actor goalPath goal op args cc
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
      inst.publishMeta ("delegate " ++ goal) (#[⟨delegationsScope, "issued/" ++ goal, some { value := .str actor.id }⟩] ++ cc.moves)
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
    let readOnly := (fact.manifest.getObjValAs? Bool "readOnly").toOption == some true
    let some handler := fact.conn
      | if let some targetPort := fact.remotePort then
          -- Cross-node ephemeral capability: check local authorization, readiness & input contracts,
          -- then forward the invocation to the peer holding the live handler connection!
          unless canInvoke do return ← inst.refuse goalPath goal "forbidden"
          if readOnly then return ← inst.refuse goalPath goal "read_only"
          unless fact.ready do return ← inst.refuse goalPath goal "not_ready" (factJson facts see fact)
          if let some inputs := fieldsIn fact.manifest "inputs" then
            if (DepCheck.checkContract [] inputs args).isNone then
              return ← inst.refuse goalPath goal "contract" "the arguments do not fit the inputs"
          match ← Cluster.forwardInvoke inst.cluster targetPort goal path args actor.id actor.login with
          | .ok val => return ← inst.done goalPath goal val
          | .error reason => return ← inst.refuse goalPath goal reason
        unless fact.variable do return ← inst.refuse goalPath goal "unbound"
        -- A variable: the instance is its handler.
        if (fact.manifest.getObjValAs? Bool "pool").toOption == some true then
          let reading := args.isNull || args == Lean.Json.mkObj []
          unless reading || canInvoke do return ← inst.refuse goalPath goal "forbidden"
          let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
          match poolOp now (Merkle.sha256 goal.toUTF8) fact.value args with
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
            return ← inst.done goalPath goal answer
        let within ← match ← inst.txOf actor args with
          | .ok within => pure within
          | .error _ => return ← inst.refuse goalPath goal "unknown_transaction"
        let current ← match within with
          | some t => pure (((← inst.txFact t key).map (·.value)).getD fact.value)
          | none => pure fact.value
        match (args.getObjVal? "set").toOption with
        | none => return ← inst.done goalPath goal ((cell .get current).2.headD .null)
        | some v =>
          unless canInvoke && (actor.admin || !path.head?.any adminOnly.contains) do
            return ← inst.refuse goalPath goal "forbidden"
          if readOnly then return ← inst.refuse goalPath goal "read_only"
          if let some t := within then
            -- Inside an open transaction the write is a commit on its line.
            let written : Fact := { fact with value := (cell (.set v) current).1 }
            let move : Repo.Move := ⟨factsScope, key, some { value := written.stored }⟩
            let stx : History.Transaction :=
              { base := t.tip, message := "set " ++ "/".intercalate path, changes := #[], moves := some #[move] }
            match ← inst.stage t actor.id stx cc with
            | .error e => return ← inst.rejected goalPath goal e
            | .ok _ => return ← inst.done goalPath goal v
          let next := { fact with value := (cell (.set v) fact.value).1 }
          if next.durable then
            match ← inst.save key (some next) cc goal (some fact.value) (inst.facts.modify (·.insert key next)) with
            | .error reason => return ← inst.refuse goalPath goal reason
            | .ok () => pure ()
          else
            inst.facts.modify (·.insert key next)
          inst.refresh [key] []
          return ← inst.done goalPath goal next.value
    unless canInvoke do return ← inst.refuse goalPath goal "forbidden"
    -- More credit for an invocation this connection has open: the handler may send that many more.
    if let (.ok about, .ok more) := (args.getObjValAs? String "goal", args.getObjValAs? Nat "credit") then
      if let some p := (← inst.pending.get)[about]? then
        if p.asker.id == conn.id && p.handler == handler.id then
          inst.pending.modify (·.insert about { p with credit := p.credit.map (·.grant more) })
          handler.push (← inst.envelope goalPath "goal" (Lean.Json.mkObj
            [("goal", about), ("credit", more), ("more", true)]))
          return #[← inst.finish goalPath goal]
    if readOnly then return ← inst.refuse goalPath goal "read_only"
    unless fact.ready do
      return ← inst.refuse goalPath goal "not_ready" (factJson facts see fact)
    -- The arguments must inhabit the manifest's inputs before the handler is troubled.
    let bound ← match fieldsIn fact.manifest "inputs" with
      | none => pure (some [])
      | some inputs => pure (DepCheck.checkContract [] inputs args)
    let some bound := bound | inst.refuse goalPath goal "contract" "the arguments do not fit the inputs"
    let contract := (fieldsIn fact.manifest "outcomes").map fun outcomes => (bound, outcomes)
    let depOutcome := match fact.manifest.getObjVal? "outcomeType" with
      | .ok .null | .error _ => none
      | .ok spec =>
        let callFrames := match DepCheck.typedNodeOf args with
          | .ok argNode => [argNode]
          | .error _ => []
        some (spec, callFrames)
    let linear := (fact.manifest.getObjValAs? String "mode").toOption == some "linear"
    if linear then inst.board.modify fun b => ⟨goal :: b.pending, []⟩
    -- An asker that names a credit gets at most that many answers until it grants more.
    let credit := if linear then none else (args.getObjValAs? Nat "credit").toOption
    inst.pending.modify (·.insert goal
      { asker := conn, askerPath := goalPath, handler := handler.id, linear, contract, depOutcome,
        credit := credit.map fun n => Graphlang.Mesh.Credit.grant n {}, handlerConn := some handler })
    -- The handler sees who is asking, and never the asker's token.
    handler.push (← inst.envelope goalPath "goal" (Lean.Json.mkObj
      ([("goal", (goal : Lean.Json)), ("from", Lean.Json.mkObj [("id", actor.id), ("login", actor.login)]),
        ("args", args)] ++ (credit.map fun n => [("credit", (n : Lean.Json))]).getD [])))
    return #[]
  | some (.answer _ body) =>
    let .ok about := body.getObjValAs? String "goal" | inst.refuse goalPath goal "invalid_request"
    let some p := (← inst.pending.get)[about]? | inst.refuse goalPath goal "unknown_goal"
    unless p.handler == conn.id do return ← inst.refuse goalPath goal "unknown_goal"
    let value := (body.getObjVal? "value").toOption.getD .null
    -- An answer must inhabit the outcomes, given what the arguments bound.
    if let some (bound, outcomes) := p.contract then
      unless (DepCheck.checkContract bound outcomes value).isSome do
        inst.pending.modify (·.erase about)
        inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
        unless p.closed do
          p.asker.push (← inst.refusal p.askerPath about "contract_broken" "the answer does not fit the outcomes")
        return ← inst.refuse goalPath goal "contract_broken"
    -- And if a dependent modal `outcomeType` was declared, run `MDep.check` BEFORE forwarding
    -- the answer to the asker or resuming any continuation.
    if let some (spec, callFrames) := p.depOutcome then
      let depOk := match DepCheck.checkValue spec callFrames value with
        | .ok true => true
        | _ => false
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
    if let some p := (← inst.pending.get)[about]? then
      if p.asker.id == conn.id && p.handler != conn.id then
        -- The asker has had enough. The handler is told, and nothing more is passed on.
        inst.pending.modify (·.erase about)
        inst.board.modify fun b => ⟨b.pending.filter (· != about), []⟩
        if let some h := p.handlerConn then h.push (← inst.finish p.askerPath about)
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
    (prev goal : String) (chain : List String := []) : IO (Result × Letter × String × ChainState String × Nat) := do
  let number := fun (id : String) => Merkle.sha256 id.toUTF8
  let e : Letter := ⟨parsePath path, verb, body, prev, ⟨writer, chain.map number, caveats⟩⟩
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
      let head ← History.Version.current inst.root
      let tx : History.Transaction := {
        base := head.id, message := entry.message,
        changes := entry.changes, moves := some entry.moves }
      match ← History.publish inst.root entry.author tx entry.chainMoves with
      | .error e =>
        return .error s!"replication publish failed: {repr e}"
      | .ok commitId =>
        inst.recordRepl entry
        -- Sync in-memory durable facts (variables, pools, roles, attachments) BEFORE releasing lock!
        let mut touched : List String := []
        let mut gone : List (List String) := []
        for m in entry.moves do
          if m.scope == factsScope then
            match m.target with
            | some target =>
              if let some f := Fact.ofStored target.value then
                let conn := ((← inst.facts.get)[m.name]?).bind (·.conn)
                inst.facts.modify (·.insert m.name { f with conn })
                touched := m.name :: touched
            | none =>
              if let some old := (← inst.facts.get)[m.name]? then
                inst.facts.modify (·.erase m.name)
                gone := old.path :: gone
        -- Sync in-memory chain states so failover retries are absorbed as `duplicate`!
        for m in entry.chainMoves do
          if m.scope == chainsScope then
            if let some target := m.target then
              if let some (st, seq) := chainOfStored target.value then
                let curSeq := ((← inst.chainSeqs.get)[m.name]?).getD 0
                if seq ≥ curSeq then
                  inst.chains.modify (·.insert m.name st)
                  inst.chainSeqs.modify (·.insert m.name seq)
        unless touched.isEmpty && gone.isEmpty do
          inst.refresh touched gone
        -- Cross-instance live subscription fanout for user scopes!
        let userPlaces := (Pudding.Auth.placesOf tx).filter fun (p : Pudding.Auth.Place) => p.scope != factsScope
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
      let mismatch := entry.expectFacts.any fun ef =>
        (facts[ef.key]?.map fun f => canonical f.value) != (ef.expected.map canonical)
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
      inst.publishMeta ("repl revoke " ++ id) #[⟨delegationsScope, "revoked/" ++ id, some { value := .str id }⟩]
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else if kind == "issue" && !id.isEmpty then
      inst.issued.modify (·.insert id owner)
      inst.publishMeta ("repl issue " ++ id) #[⟨delegationsScope, "issued/" ++ id, some { value := .str owner }⟩]
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else
      inst.done path goal (Lean.Json.mkObj [("ok", false)])
  | "presence" =>
    let action := (payload.getObjValAs? String "action").toOption.getD ""
    let peerPort := ((payload.getObjValAs? Nat "port").toOption.getD 0).toUInt16
    let fpath := (payload.getObjValAs? (List String) "path").toOption.getD []
    let key := capKey fpath
    if action == "put" && peerPort != 0 && !fpath.isEmpty then
      let f : Fact := {
        path := fpath
        owner := (payload.getObjValAs? String "owner").toOption.getD ""
        login := (payload.getObjValAs? String "login").toOption.getD ""
        manifest := (payload.getObjVal? "manifest").toOption.getD (Lean.Json.mkObj [])
        value := (payload.getObjVal? "value").toOption.getD .null
        conn := none
        remotePort := some peerPort }
      inst.facts.modify (·.insert key f)
      inst.refresh [key] []
      inst.done path goal (Lean.Json.mkObj [("ok", true)])
    else if action == "del" && !fpath.isEmpty then
      let removed ← inst.facts.modifyGet fun m =>
        match m[key]? with
        | some old =>
          if old.remotePort == some peerPort then (true, m.erase key) else (false, m)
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
    let peerPort := ((payload.getObjValAs? Nat "port").toOption.getD 0).toUInt16
    if !peerPlace.isEmpty && peerPort != 0 then
      inst.peerPlaces.modify (·.insert peerPlace peerPort)
    let selfPlace ← inst.selfPlace.get
    let selfPort ← inst.selfPort.get
    inst.done path goal (Lean.Json.mkObj [("ok", true), ("place", selfPlace), ("port", selfPort.toNat)])
  | "eval_at" =>
    let callerId := (payload.getObjValAs? String "callerId").toOption.getD ""
    let callerLogin := (payload.getObjValAs? String "callerLogin").toOption.getD ""
    let callerAdmin := (payload.getObjValAs? Bool "callerAdmin").toOption.getD false
    let allowPinned := (payload.getObjValAs? Bool "allowPinned").toOption.getD false
    let termJson := (payload.getObjVal? "term").toOption.getD .null
    let modeStr := (payload.getObjValAs? String "mode").toOption.getD "structural"
    let mode := (Eval.parseEvalMode modeStr).toOption.getD .structural
    let lin := (payload.getObjValAs? (List (List String)) "linear").toOption.getD []
    let aff := (payload.getObjValAs? (List (List String)) "affine").toOption.getD []
    let fuel := (payload.getObjValAs? Nat "fuel").toOption.getD Eval.maxFuel
    match ← inst.evalBoxLocally callerId callerLogin callerAdmin (fun _ => true) goal allowPinned mode lin aff termJson fuel none with
    | .ok val => inst.done path goal (Lean.Json.mkObj [("ok", true), ("value", val)])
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
      let mut metaMoves : Array Repo.Move := #[]
      for id in revoked do
        let added ← inst.revoked.modifyGet fun r =>
          if r.contains id then (false, r) else (true, id :: r)
        if added then
          metaMoves := metaMoves.push ⟨delegationsScope, "revoked/" ++ id, some { value := .str id }⟩
      for (id, owner) in issued do
        let added ← inst.issued.modifyGet fun m =>
          if m.contains id then (false, m) else (true, m.insert id owner)
        if added then
          metaMoves := metaMoves.push ⟨delegationsScope, "issued/" ++ id, some { value := .str owner }⟩
      unless metaMoves.isEmpty do
        inst.publishMeta "catchup delegations" metaMoves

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
          pure ⟨#[⟨chainsScope, key, some { value := chainStored st seq }⟩], ← IO.mkRef false⟩
        else
          ChainCommit.none
      -- Capability messages are acted on one at a time. Store commits have their own lock.
      let out ← if path.head? == some "cap" || path.head? == some "manifest" then
        inst.turn.atomically (m := IO) (act cc) else act cc
      if durablePath path && !(← cc.committed.get) then
        inst.publishMeta ("chain " ++ key) cc.moves
      return out
  if auth.isNull then
    -- The writer of a login is the login name, so each name has its own chain.
    let name := (body.getObjValAs? String "login").toOption.getD ""
    let writer := Merkle.sha256 ("login:" ++ name.toLower).toUTF8
    let (result, _, key, st, seq) ← inst.admit anonymousRight writer [] path verb body prev goal
    return ← settle (if result == .refused then .refused else result) key st seq fun _ => inst.anonymous path goal body
  -- A signed delegation chain, or a session token.
  let mut steps : List (String × Lean.Json) := []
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
  let caveats := Pudding.Auth.Limits.caveat opName principal.limits :: steps.map fun s => caveatAdmits s.2
  let actor : Actor := {
    principal := principal
    id := principal.user.id
    login := principal.user.login
    role := toJson principal.user.role
    limits := toJson principal.limits
    admin := admin
    chain := steps.map (·.1)
    permits := fun p => caveats.all fun c => c (parsePath p, .goal) }
  -- The writer is the account. Its number is the hash of its id.
  let facts ← inst.facts.get
  let groups ← inst.groups
  let id := principal.user.id
  let login := principal.user.login
  let (result, e, key, st, seq) ← inst.admit
    (baseRight connect admin visible (mayInvoke groups facts admin id login)
      (mayDeclare groups facts admin id login) (maySee groups facts admin id login))
    (Merkle.sha256 principal.user.id.toUTF8) caveats path verb body prev goal (steps.map (·.1))
  settle result key st seq (inst.act conn actor token goal e)

/-- A connection has gone: its capabilities and subscriptions go with it, and whoever was
waiting on it is told. -/
def Instance.closed (inst : Instance) (conn : Conn) : IO Unit := do
  let mine := (← inst.facts.get).toList.filter fun (_, f) => f.conn.any (·.id == conn.id)
  inst.facts.modify fun m => mine.foldl (fun m (k, _) => m.erase k) m
  inst.subs.modify (·.filter (·.conn.id != conn.id))
  inst.factSubs.modify (·.filter (·.conn.id != conn.id))
  unless mine.isEmpty do
    let selfPort ← inst.selfPort.get
    for (_, f) in mine do
      Cluster.broadcastPresence inst.cluster "del" selfPort f.path f.owner f.login .null .null
    inst.refresh [] (mine.map (·.2.path))
  let waiting := (← inst.pending.get).toList
  for (goal, p) in waiting do
    if p.handler == conn.id && !p.closed then
      p.asker.push (← inst.refusal p.askerPath goal "handler_gone")
    -- An asker that has gone has had enough: its handlers stop computing for it.
    if p.asker.id == conn.id && p.handler != conn.id then
      if let some h := p.handlerConn then h.push (← inst.finish p.askerPath goal)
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
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  listener.listen 64
  let slots ← Semaphore.new 256
  let inst ← Instance.new root
  inst.selfPort.set port
  let placeName := if inst.cluster.place.isEmpty then s!"node:{port}" else inst.cluster.place
  inst.selfPlace.set placeName
  inst.loadFacts
  inst.refresh [] []
  unless inst.cluster.peers.isEmpty do
    discard <| IO.asTask (prio := .dedicated) do
      inst.discoverPeers
      inst.catchUpFromPeers
      IO.sleep 400
      inst.discoverPeers
      inst.catchUpFromPeers
  let next ← IO.mkRef 0
  IO.println s!"graphlang instance listening on {← listener.getSockName}"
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
          IO.eprintln s!"graphlang: a connection was dropped: {e}"
      finally
        inst.closed conn
        discard <| (conn.out.close).toBaseIO
        slots.release

end Graphlang.Node
