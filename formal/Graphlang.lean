import GraphlangWasm
import Std.Data.HashMap
import Std.Sync.Mutex

namespace Graphlang
open Fos.Core.Finite Mesh

abbrev Cursor := IO (Option (Nat × Nat × Nat))

/-- A handle is local to the store. Looking at a node never reads its children. -/
structure Store where
  addressRows : List (Nat × Nat) → IO Nat
  range : Nat → Nat → Nat → IO Cursor
  putRows : List (Nat × Nat) → IO Nat
  head : Nat → IO (Option Nat)
  compareExchange : Nat → Option Nat → Nat → IO Bool
  /-- Raw stores are immutable. A read view can follow a binding to its observed CID. -/
  resolveNode : Nat → IO Nat := pure
  /-- An explicitly mounted format may supply a local handle for a foreign CID. -/
  importAddress : String → Nat → IO Nat := fun v _ => throw (IO.userError (Store.missingVersion v))

namespace Store

def resolveAddress (s : Store) (text : String) : IO Nat :=
  resolveCid text s.importAddress (fun e => throw (IO.userError e))

@[extern "graphlang_sha256"] private opaque digest (bytes : @& ByteArray) : IO ByteArray
@[extern "graphlang_sync"] private opaque sync (path : @& String) (full : Bool) : IO Unit

@[extern "graphlang_read_record"] private opaque readRecord
    (file : @& IO.FS.Handle) (index : UInt64) : IO ByteArray

private def letters := dictionary digest (fun x => do x)

private def findBlock (fd : IO.FS.Handle) (size root : Nat) :=
  locate digest (fun i => readRecord fd i.toUInt64) (size/128) root
    (throw (IO.userError "damaged pack index"))

def blockSpan (path : System.FilePath) (root : Nat) : IO (Nat × Nat) := do
  let file := path / "graph.pack"
  let fd ← IO.FS.Handle.mk file .read
  let some (start,count) ← findBlock fd (← file.metadata).byteSize.toNat root
    | throw (IO.userError s!"unknown node {root}")
  return (start*128,count*128)

private def cursor (root count lower upper : Nat) (read : Nat → IO ByteArray) : IO Cursor := do
  let bad := IO.userError s!"damaged node {root}"
  let empty ← emptyHash digest
  let work ← IO.mkRef [Store.Task.subtree 0 count root]
  return do
    let step ← advance digest read (throw bad) empty lower upper (← work.get) letters
    work.set (step.map Prod.snd |>.getD [])
    return step.map Prod.fst

private def openTree (file : System.FilePath) (root lower upper : Nat) : IO Cursor := do
  let fd ← IO.FS.Handle.mk file .read
  let some (start,count) ← findBlock fd (← file.metadata).byteSize.toNat root
    | throw (IO.userError s!"unknown node {root}")
  cursor root count lower upper (fun i => readRecord fd (start+i).toUInt64)

def access (s : Store) : Stdlib.Access IO Nat Cursor where
  openRows h key := s.range h (key.getD 0) (key.map (·+1) |>.getD (2^256))
  next cur := do return (← cur).map (·,cur)
  make := s.putRows
  hit := Stdlib.Access.lookup

def getRows (s : Store) := s.access.rows

private def read? (file : System.FilePath) : IO (Option ByteArray) := do
  try return some (← (← IO.FS.Handle.mk file .read).read (headSize+1).toUSize)
  catch e => if let .noFileOrDirectory .. := e then return none else throw e

private def locked (path : System.FilePath) (action : IO α) : IO α := do
  unless ← path.pathExists do
    IO.FS.createDirAll path
    sync (path.parent.getD ".").toString true
  IO.FS.withFile (path / "lock") .append fun lock => do
    lock.lock
    try action finally lock.unlock

/-- Write the complete file before switching the directory entry. A pending
    file after interrupted publication is never a root. Caller holds the lock. -/
private def publish (path file : System.FilePath) (bytes : ByteArray) (full : Bool) : IO Unit := do
  let tmp := path / "pending"
  if ← tmp.pathExists then IO.FS.removeFile tmp
  IO.FS.withFile tmp .writeNew fun h => h.write bytes *> h.flush
  sync tmp.toString full
  IO.FS.rename tmp file
  sync path.toString full

-- Adjacent byte records reuse the same small alphabet. Cache positive
-- membership only while the append lock sees the same pack tip.
private initialize alphabetTip : IO.Ref (System.FilePath × Nat × ByteArray × Std.HashSet Nat)
  ← IO.mkRef ((⟨""⟩ : System.FilePath),0,ByteArray.empty,∅)

/-- Each immutable node appends to the same pack. With syncOnPublish the
    head is the durability boundary, including appends from other writers. -/
def directory (path : System.FilePath) (syncOnPublish : Bool := false) : Store :=
  let pack := path / "graph.pack"
  let ref := fun (key : Nat) => path / s!"ref-{cid key}"
  let verify := fun h => do
    let cur ← openTree pack h 0 (2^256)
    while (← cur).isSome do pure ()
  let readHead := fun (key : Nat) => do
    let some bytes ← read? (ref key) | return none
    let some root ← decodeHead digest key bytes | throw (IO.userError "damaged root or wrong reference namespace")
    discard (← openTree pack root 0 (2^256))
    return some root
  { addressRows := fun rows => Prod.fst <$> tree digest rows letters false
    range := openTree pack
    putRows := fun rows => do
      let (h,bytes) ← tree digest rows letters
      locked path do
        let fresh := !(← pack.pathExists)
        IO.FS.withFile pack .append fun out => do
          let size := (← pack.metadata).byteSize.toNat
          let fd ← IO.FS.Handle.mk pack .read
          let find := findBlock fd size
          if (← find h).isSome then
            verify h
          else
            let packed := rows.length > 1 && bytes.size < rows.length * 128
            let mut known : Std.HashSet Nat := ∅
            if packed && size ≥ 128 && size % 128 == 0 then
              let (file,limit,footer,children) ← alphabetTip.get
              if file == pack && limit == size then
                if (← readRecord fd (size/128-1).toUInt64) == footer then known := children
            for (l,r) in rows do
              for child in [l,r] do
                if known.contains child then continue
                unless child < 2^256 && (← find child).isSome do
                  throw (IO.userError s!"unknown child {child}")
                if packed then known := known.insert child
            let delta ← appendBlock digest (fun i => readRecord fd i.toUInt64) size h bytes
              (throw (IO.userError "damaged pack index"))
            out.write delta
            out.flush
            if packed then
              alphabetTip.set (pack,size+delta.size,delta.extract (delta.size-128) delta.size,known)
          if !syncOnPublish && (fresh || size != (← pack.metadata).byteSize.toNat) then
            sync pack.toString true
          if fresh then sync path.toString true
      return h
    head := readHead
    compareExchange := fun key expected next => locked path do
      unless (← readHead key) == expected do return false
      verify key
      verify next
      sync pack.toString true
      publish path (ref key) (← encodeHead digest key next) true
      return true }

def flushPack (path : System.FilePath) : IO Unit := do
  let pack := path / "graph.pack"
  if ← pack.pathExists then sync pack.toString true

partial def exportRows (s : Store) (root : Nat) : IO String := do
  let table ← IO.mkRef (∅ : Std.HashMap Nat Nat)
  let lines ← IO.mkRef (#[] : Array String)
  let rec visit (h : Nat) : IO Nat := do
    if let some i := (← table.get)[h]? then return i
    let mut pairs := #[]
    let next ← s.range h 0 (2^256)
    while let some (_,l,r) ← next do
      pairs := pairs.push s!"{← visit l}:{← visit r}"
    let i := (← lines.get).size
    lines.modify (·.push (if pairs.isEmpty then "-" else String.intercalate " " pairs.toList))
    table.modify (·.insert h i)
    return i
  discard (visit root)
  return String.intercalate "\n" (← lines.get).toList

private def snapshot? (file : System.FilePath) (make : List (Nat × Nat) → IO Nat) :
    IO (Option Nat) := do
  let text ← try IO.FS.readFile file catch e =>
    if let .noFileOrDirectory .. := e then return none else throw e
  let some root ← unpack make text | throw (IO.userError "invalid project row pack")
  return some root

/-- Git owns the public snapshot. Private heads and session state stay in the store. -/
def readSnapshot (root : System.FilePath) : IO (Option Nat) := do
  let path := root / ".graphlang"
  let s := directory path true
  let file := root / "graphlang.rows"
  let some h ← snapshot? file s.addressRows | return none
  if ← (path / "graph.pack").pathExists then
    let fd ← IO.FS.Handle.mk (path / "graph.pack") .read
    if (← findBlock fd (← (path / "graph.pack").metadata).byteSize.toNat h).isSome then return some h
  let result ← snapshot? file s.putRows
  flushPack path
  return result

def writeSnapshot (root : System.FilePath) (expected : Option Nat) (next : Nat) : IO Bool := do
  let path := root / ".graphlang"
  let s := directory path
  let file := root / "graphlang.rows"
  let bytes := ((← s.exportRows next) ++ "\n").toUTF8
  locked path do
    unless (← snapshot? file s.addressRows) == expected do return false
    publish path file bytes true
    sync root.toString true
    return true

/-- The supplied SQL connection owns the database credentials. Only the
    block and conditional head operations are exposed to graph consumers. -/
def postgres (sql : String → IO String) : IO Store := do
  unless (← sql Postgres.init) == "ok" do throw (IO.userError "PostgreSQL initialization failed")
  let bytes := fun query => do
    let some b := bytesOf? (← sql query) | throw (IO.userError "invalid PostgreSQL response")
    pure b
  let range := fun h lo hi => do
    let some size := (← sql (Postgres.size h)).toNat? | throw (IO.userError s!"unknown node {h}")
    unless size % 128 == 0 do throw (IO.userError s!"damaged node {h}")
    cursor h (size/128) lo hi (fun i => bytes (Postgres.read h i))
  let verify := fun h => do
    let cur ← range h 0 (2^256)
    while (← cur).isSome do pure ()
  return {
    addressRows := fun rows => Prod.fst <$> tree digest rows letters false
    range
    putRows := fun rows => do
      let (h,block) ← tree digest rows letters
      let q := Postgres.put h block rows
      let mut result ← sql q
      -- ON CONFLICT may have waited for a concurrent insert not yet
      -- visible in this statement's snapshot. Recheck the immutable bytes.
      if result == "check" then result ← sql q
      unless result == "ok" do throw (IO.userError "unknown child or damaged node")
      return h
    head := fun k => do
      let record ← bytes (Postgres.head k)
      if record.isEmpty then return none
      let some h ← decodeHead digest k record | throw (IO.userError "damaged root or wrong reference namespace")
      discard (← range h 0 (2^256))
      return some h
    compareExchange := fun k expected next => do
      verify k
      verify next
      let old ← expected.mapM (encodeHead digest k)
      match ← sql (Postgres.publish k old next (← encodeHead digest k next)) with
      | "+" => return true
      | "-" => return false
      | _ => throw (IO.userError "invalid PostgreSQL publication response") }

/-- One noninteractive session. Connection settings come from libpq's
    PG* environment or service file, never command line credentials. -/
def withPostgres (run : Store → IO α) : IO α := do
  let child ← IO.Process.spawn { cmd := "psql", args := #["-X","-qAtw","-v","ON_ERROR_STOP=1"], stdin := .piped, stdout := .piped }
  let lock ← Std.Mutex.new ()
  let query : String → IO String := fun q => lock.atomically do
    child.stdin.putStrLn (q ++ ";")
    child.stdin.flush
    let line ← child.stdout.getLine
    if line.isEmpty then throw (IO.userError "PostgreSQL connection closed")
    return line.trimAscii.toString
  try run (← Store.postgres query)
  finally
    try
      child.stdin.putStrLn "\\q"
      child.stdin.flush
    catch _ => pure ()
    discard child.wait

def default : Store := directory ".graphlang"

mutual
  def put (s : Store) : FNode → IO Nat
    | .mk rs => do s.putRows (← putChildren s rs)
  private def putChildren (s : Store) : FRowList → IO (List (Nat × Nat))
    | .nil => pure []
    | .cons l r rest => do return (← s.put l, ← s.put r) :: (← putChildren s rest)
end

/-- Follow the same bottom-up traversal without acquiring write authority. -/
def address (s : Store) (node : FNode) : IO Nat :=
  put { s with putRows := s.addressRows } node

/-- Only the requested root is expanded. Reuse shared children within a read. -/
partial def get (s : Store) (root : Nat) : IO FNode := do
  let cache ← IO.mkRef (∅ : Std.HashMap Nat (Option FNode))
  let rec visit (h : Nat) : IO FNode := do
    match (← cache.get)[h]? with
    | some (some n) => return n
    | some none => throw (IO.userError s!"cyclic stored node {h}")
    | none =>
      cache.modify (·.insert h none)
      let rows ← (← s.getRows h).mapM fun (l,r) => do return (← visit l, ← visit r)
      let n := ofFRows (Rows.canon Canon.rowOrder rows)
      cache.modify (·.insert h (some n))
      return n
  visit root

def publisher (s : Store) (grant : Nat) (expected : Option Nat) : IO (Nat → Nat → IO Bool) := do
  return fun branch root => do
    unless (← s.access.fibre grant branch).contains root do return false
    s.compareExchange branch expected root

/-- A shallow native view. Children stay in the store until requested. -/
inductive Value where
  | str (text : String)
  | int (number : Int)
  | seq (items : Array Nat)
  | ctor (name : String) (fields : Array (String × Nat))
  deriving Inhabited

private def invalid {α : Type} (why : String) : IO α :=
  throw (IO.userError s!"damaged graph value: {why}")

private def orderedItems (rows : List (Nat × Nat)) : IO (Array Nat) := do
  let some items := (← letters (max 8 rows.length)).ordered? rows | invalid "missing or duplicate position"
  return items

private def octets (items : Array Nat) : IO ByteArray := do
  let some bytes := (← letters 8).octets? items | invalid "expected a byte"
  return bytes

def readSymbol (s : Store) (h : Nat) : IO String := do
  let some text := String.fromUTF8? (← octets (← orderedItems (← s.getRows h))) | invalid "invalid UTF-8"
  return text

/-- A query may construct intermediate rows without writing to any source. -/
private partial def staging (s : Store) : IO (Store × (Nat → IO Unit)) := do
  let cache ← IO.mkRef (∅ : Std.HashMap Nat (Array (Nat × Nat)))
  let rec retain (h : Nat) : IO Unit := do
    let some rows := (← cache.get)[h]? | return
    cache.modify (·.erase h)
    for (l,r) in rows do
      retain l
      retain r
    unless (← s.putRows rows.toList) == h do invalid "staged address mismatch"
  let view := { s with
    compareExchange := fun _ _ _ => throw (IO.userError "read-only graph")
    putRows := fun rows => do
      let h ← s.addressRows rows
      let sorted := (rows.mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)).eraseDups
      cache.modify (·.insert h sorted.toArray)
      return h
    range := fun h lo hi => do
      let some rows := (← cache.get)[h]? | s.range h lo hi
      let mut start := 0
      let mut stop := rows.size
      while start < stop do
        let mid := (start + stop) / 2
        if rows[mid]!.2 < lo then start := mid + 1 else stop := mid
      let pos ← IO.mkRef start
      return do
        repeat
          let i ← pos.get
          let some (l,r) := rows[i]? | return none
          if r ≥ hi then return none
          pos.set (i+1)
          if r ≥ lo then return some (i,l,r)
        return none }
  return (view,retain)

def scratch (s : Store) : IO Store := do return (← s.staging).1

def symbol (s : Store) := Wasm.symbol s.access s.put

/-- A callable graph carries the capability key and plan, never the handler. -/
def capability (s : Store) (key : Nat) (plan : Option Nat := none) : IO Nat := do
  let plan ← match plan with
    | some h => pure h
    | none => s.putRows []
  s.putRows [(← Wasm.record s.access s.put [plan],key)]

private def optionalAnswer (s : Store) (request : Nat)
    (handler : Option (Nat → Nat → Nat → IO (Option Nat)) := none)
    (onMissing : Option (Nat → IO Unit) := none) (put : FNode → IO Nat := s.put) : IO (Option Nat) := do
  let found ← IO.mkRef none
  discard <| Wasm.invoke s.access put request (fun v => do
    if (← found.get).isSome then throw (IO.userError "expected a functional graph query")
    found.set (some v)
    return true) handler onMissing
  found.get

/-- For partial functions such as lenses. Use Wasm.query to stream alternatives. -/
def query? (s : Store) (scope : Nat) (name : String) (input : Nat)
    (handler : Option (Nat → Nat → Nat → IO (Option Nat)) := none)
    (onMissing : Option (Nat → IO Unit) := none) : IO (Option Nat) := do
  let program ← Wasm.resolve s.access s.put scope name
  optionalAnswer s (← s.putRows [(input,program)]) handler onMissing

def named (s : Store) (fields : List (String × Nat)) : IO Nat := do
  s.putRows (← fields.mapM fun (name,v) => do return (v,← s.symbol name))

/-- A replica handle pins its library and device capabilities, never a mutable snapshot. -/
structure Group where
  store : Store
  lib : Nat
  term : Nat
  sdk : Nat
  actions : Nat
  author : Nat
  handler : Store → Nat → Nat → Nat → IO (Option Nat)

def group (s : Store) (lib term author : Nat)
    (handler : Store → Nat → Nat → Nat → IO (Option Nat) :=
      fun _ _ _ _ => throw (IO.userError "missing device capability")) : IO Group := do
  let resolve := Wasm.resolve s.access s.put
  let sdk ← resolve (← resolve (← resolve lib "group") "replica") "sdk"
  return ⟨s,lib,term,sdk,← resolve sdk "actions",author,handler⟩

/-- Publish only the reachable edit and receipt. Competing journal writes
    re-run the graph with the new scope and the original observed head. -/
def Group.call (g : Group) (operation : String) (input : Nat) : IO Nat := do
  let store := g.store
  let journal ← store.symbol "graphlang.rewrites"
  let command ← Wasm.resolve store.access store.put g.actions operation
  repeat
    let (s,retain) ← store.staging
    let run := fun name arg => do
      let some result ← s.query? g.lib name arg | invalid s!"missing {name} result"
      return result
    let tip ← store.head journal
    let scope ← match tip with
      | some head => run "state" head
      | none => s.putRows []
    let found ← IO.mkRef none
    discard <| Wasm.groupStep s.access s.put command g.term scope g.author input
      (fun v => do
        if (← found.get).isSome then invalid "ambiguous group result"
        found.set (some v)
        return true)
      (fun msg => throw (IO.userError msg)) (g.handler s)
    let some edit ← found.get | invalid "unresolved group command"
    let receipt ← Wasm.resolve s.access s.put edit "receipt"
    let mut fields := [("node",scope)]
    for name in ["before","after"] do
      match ← s.access.fibre edit (← s.symbol name) with
      | [] => pure ()
      | [v] => fields := (name,v)::fields
      | _ => invalid "ambiguous group edit"
    if fields.length > 1 then
      let state ← run "change" (← s.named fields)
      if state != scope then
        let version ← run "commit" (← s.named (("state",state)::(tip.toList.map ("previous",·))))
        retain version
        retain receipt
        unless ← store.compareExchange journal tip version do continue
    retain receipt
    return receipt
  throw (IO.userError "group publication interrupted")

def Group.read (g : Group) : IO Nat := do g.call "read" (← g.store.putRows [])

def Group.submit (g : Group) (operation : String) (snapshot : Nat)
    (fields : List (String × Nat)) : IO Nat := do
  let s := g.store
  let atVersion := Wasm.resolve s.access s.put snapshot
  g.call operation (← s.named (("head",← atVersion "head")::("root",← atVersion "root")::fields))

def Group.propose (g : Group) (snapshot state : Nat) := g.submit "propose" snapshot [("state",state)]
def Group.approve (g : Group) (snapshot change : Nat) := g.submit "approve" snapshot [("change",change)]
def Group.refuse (g : Group) (snapshot change : Nat) := g.submit "refuse" snapshot [("change",change)]
def Group.revoke (g : Group) (snapshot change : Nat) := g.submit "revoke" snapshot [("change",change)]
def Group.choose (g : Group) (snapshot option : Nat) := g.submit "choose" snapshot [("option",option)]
def Group.kick (g : Group) (snapshot author : Nat) := g.submit "kick" snapshot [("author",author)]
def Group.consensus (g : Group) (snapshot decision : Nat) := g.submit "consensus" snapshot [("decision",decision)]
def Group.invite (g : Group) (snapshot member author : Nat) (endpoint : Option Nat := none) :=
  g.submit "invite" snapshot ([("member",member),("author",author)] ++ endpoint.toList.map ("endpoint",·))
def Group.create (g : Group) (member state : Nat) (here : Option Nat := none) : IO Nat := do
  g.call "create" (← g.store.named ([("member",member),("author",g.author),("state",state)] ++ here.toList.map ("here",·)))
def Group.join (g : Group) (member root snapshot : Nat) : IO Nat := do
  g.call "join" (← g.store.named [("member",member),("author",g.author),("root",root),("snapshot",snapshot)])
def Group.commit (g : Group) (tx : Nat) (destination prior : Option Nat := none) : IO Nat := do
  g.call "commit" (← g.store.named ([("tx",tx)] ++ destination.toList.map ("destination",·) ++ prior.toList.map ("prior",·)))
def Group.record (g : Group) (envelope : Nat) := g.call "record" envelope
def Group.evidence (g : Group) : IO Cursor := do
  g.store.range (← g.call "evidence" (← g.store.putRows [])) 0 (2^256)

def Group.branch (g : Group) (root : Nat) : IO Nat := do
  g.call "branch" (← g.store.named [("root",root)])
def Group.add (g : Group) (snapshot key value : Nat) :=
  g.submit "add" snapshot [("key",key),("value",value)]
def Group.prepare (g : Group) (snapshot id result types values : Nat) : IO Nat := do
  let get := Wasm.resolve g.store.access g.store.put snapshot
  g.store.named [("group",g.term),("id",id),("root",← get "root"),("head",← get "head"),
    ("types",types),("values",values),("result",result)]

/-- For two locally accessible stores. Each missing block is checked before
    insertion. A network provider must separately authenticate possession. -/
partial def copyFrom (s source : Store) (h : Nat) : IO Nat := do
  try
    discard <| s.range h 0 0
    return h
  catch e =>
    unless (match e with | .noFileOrDirectory .. => true | _ => false) || e.toString.startsWith "unknown node " do throw e
  let rows ← source.getRows h
  unless (← s.addressRows rows) == h do invalid "unverified source rows"
  for (v,k) in rows do
    discard (s.copyFrom source v)
    discard (s.copyFrom source k)
  s.putRows rows

/-- A local transport can call this on a journal notification. Only signed
    records enter the destination. Retry causal gaps after a predecessor lands. -/
def Group.syncFrom (g peer : Group) : IO Nat := do
  unless g.term == peer.term do invalid "different groups"
  let s := g.store
  let localView ← g.read
  let remoteView ← peer.read
  let permitted := fun (a : Group) (snapshot : Nat) (b : Group) (other : Nat) => do
    let q ← a.store.scratch
    let here ← Wasm.resolve q.access q.put snapshot "here"
    let target ← Wasm.resolve b.store.access b.store.put other "here"
    let some routes ← q.query? a.sdk "relay" (← q.named [("device",here),("snapshot",snapshot)])
      | invalid "unavailable group route"
    if (← q.access.fibre routes target).isEmpty then invalid "missing group grant"
  permitted g localView peer remoteView
  permitted peer remoteView g localView
  let log ← Wasm.resolve s.access s.put localView "evidence"
  let other ← Wasm.resolve peer.store.access peer.store.put remoteView "evidence"
  let q ← s.scratch
  let remote ← q.putRows (← peer.store.getRows other)
  let edits ← IO.mkRef []
  discard <| Wasm.query q.access q.put g.sdk "diff" (← q.named [("local",log),("remote",remote)]) fun row => do
    if !(← q.access.fibre row (← q.symbol "before")).isEmpty then
      let envelope ← Wasm.resolve q.access q.put row "key"
      edits.modify (envelope :: ·)
    return true
  let mut pending ← edits.get
  while !pending.isEmpty do
    let mut blocked := []
    for envelope in pending do
      discard (s.copyFrom peer.store envelope)
      try discard (g.record envelope)
      catch e =>
        if e.toString != "unresolved group application" then throw e
        blocked := envelope :: blocked
    if blocked.length == pending.length then break
    pending := blocked
  g.read

/-- The device owns the private key. Only public keys and signatures are graph values.
    Applications can supply their own signing and verification handlers to Store.group. -/
def deviceGroup (s : Store) (lib term : Nat) (key : Option System.FilePath := none) : IO Group := do
  let resolve := Wasm.resolve s.access s.put
  let replica ← resolve (← resolve lib "group") "replica"
  let sign ← resolve replica "sign"
  let verify ← resolve replica "verify"
  let openssl := fun args => do
    let result ← IO.Process.output { cmd := "openssl", args, stdin := .null }
    unless result.exitCode == 0 do throw (IO.userError "Ed25519 operation failed")
  let some header := bytesOf? "302a300506032b6570032100" | invalid "Ed25519 header"
  let author ← match key with
    | none => s.putRows []
    | some path => IO.FS.withTempDir fun dir => do
      let pub := dir / "public.der"
      openssl #["pkey","-in",path.toString,"-pubout","-outform","DER","-out",pub.toString]
      let data ← IO.FS.readBinFile pub
      unless data.size == header.size+32 && data.extract 0 header.size == header do invalid "expected an Ed25519 key"
      Wasm.byteRecord s.access s.put (data.extract header.size data.size)
  s.group lib term author fun view cap _ input => IO.FS.withTempDir fun dir => do
    let field := Wasm.resolve view.access view.put input
    let message ← if cap == sign then pure input else field "message"
    let file := dir / "message"
    let sig := dir / "signature"
    IO.FS.writeBinFile file ("graphlang signed node\x00" ++ cid message).toUTF8
    let args := #["pkeyutl","-rawin","-in",file.toString]
    if cap == sign then
      let some path := key | throw (IO.userError "missing device signing key")
      openssl (args ++ #["-sign","-inkey",path.toString,"-out",sig.toString])
      return some (← Wasm.byteRecord view.access view.put (← IO.FS.readBinFile sig))
    unless cap == verify do throw (IO.userError "missing group capability")
    let bytes := fun fieldName => do octets (← orderedItems (← view.getRows (← field fieldName)))
    let publicKey ← bytes "author"
    let signature ← bytes "signature"
    unless publicKey.size == 32 && signature.size == 64 do invalid "invalid ballot"
    let pub := dir / "public.der"
    IO.FS.writeBinFile pub (header ++ publicKey)
    IO.FS.writeBinFile sig signature
    openssl (args ++ #["-verify","-pubin","-keyform","DER","-inkey",pub.toString,"-sigfile",sig.toString])
    return some message

/-- Authenticated principal resolved by Graphlang's on-graph `stdlib.directory` programs. -/
structure Identity where
  user : String
  client : String
  app : Option String := none
  deriving Repr, BEq

/-- Native bearer credential (`gl1.<hexUser>.<hexClient>.<hexApp>.<64hexSecret>`),
    byte-for-byte compatible with `graphlang-wasm.mjs`. -/
structure Credential where
  identity : Identity
  token : String
  deriving Repr, BEq

/-- Native Lean handle onto Graphlang's on-graph `stdlib.directory` programs.
    Only fast crypto (`sha256`, `argon2id`, `/dev/urandom`) runs as host capabilities;
    all account, credential, app membership and revocation rules live on the graph. -/
structure Directory where
  store : Store
  lib : Nat
  branch : String := "graphlang.directory"

def directoryAuth (s : Store) (lib : Nat) (branch : String := "graphlang.directory") : Directory :=
  ⟨s,lib,branch⟩

namespace Directory

private def sha256Hex (text : String) : IO String := do
  return hex (← digest text.toUTF8)

private def randomHex (nBytes : Nat) : IO String := do
  let h ← IO.FS.Handle.mk (System.FilePath.mk "/dev/urandom") .read
  let bytes ← h.read nBytes.toUSize
  unless bytes.size == nBytes do throw (IO.userError "short random read")
  return hex bytes

/-- Argon2id (`m=19456, t=2, p=1, len=32`) via OpenSSL KDF, byte-for-byte identical to
    Node's `crypto.argon2('argon2id', ...)` in `graphlang-wasm.mjs`. -/
private def argon2idHex (password salt : String) : IO String := do
  if password.isEmpty || password.length > 1024 then
    throw (IO.userError "Account request denied")
  let passHex := hex password.toUTF8
  let saltHex := hex salt.toUTF8
  let result ← IO.Process.output {
    cmd := "openssl"
    args := #["kdf","-keylen","32",
      s!"-kdfopt",s!"hexpass:{passHex}",
      s!"-kdfopt",s!"hexsalt:{saltHex}",
      "-kdfopt","memcost:19456","-kdfopt","iter:2","-kdfopt","lanes:1",
      "ARGON2ID"]
    stdin := .null }
  unless result.exitCode == 0 do
    throw (IO.userError s!"Argon2id KDF failed: {result.stderr.trimAscii.toString}")
  let clean := (result.stdout.trimAscii.toString.replace ":" "").toLower
  unless clean.length == 64 do throw (IO.userError "invalid Argon2id digest")
  return clean

private def normalizeUsername (raw : String) : IO String := do
  let name := raw.trimAscii.toString.toLower
  let chars := name.toList
  let validFirst := fun (c : Char) => (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')
  let validRest := fun (c : Char) => validFirst c || c == '_' || c == '.' || c == '+' || c == '@' || c == '-'
  match chars with
  | [] => throw (IO.userError "Account request denied")
  | c :: rest =>
    unless validFirst c && rest.all validRest && chars.length ≤ 254 do
      throw (IO.userError "Account request denied")
    return name

private def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

def encodeCredential (id : Identity) (secretHex : String) : IO String := do
  if id.client.isEmpty || id.client.length > 256 || id.client.any (fun c => c == '\x00' || c == '\r' || c == '\n') then
    throw (IO.userError "Expected a client identifier")
  unless isHex64 secretHex do throw (IO.userError "invalid credential secret")
  let enc := fun (s : String) => hex s.toUTF8
  return String.intercalate "." ["gl1", enc id.user, enc id.client, enc (id.app.getD ""), secretHex]

def decodeCredential? (token : String) : Option Identity := do
  let [pfx, uHex, cHex, aHex, secret] := token.splitOn "." | none
  guard ((pfx == "gl1" || pfx == "glv1") && isHex64 secret)
  let uBytes ← bytesOf? uHex
  let cBytes ← bytesOf? cHex
  let aBytes ← bytesOf? aHex
  let user ← String.fromUTF8? uBytes
  let client ← String.fromUTF8? cBytes
  let appStr ← String.fromUTF8? aBytes
  guard (!user.isEmpty && !client.isEmpty)
  return ⟨user, client, if appStr.isEmpty then none else some appStr⟩

private def programs (d : Directory) (s : Store) : IO Nat :=
  Wasm.resolve s.access s.put d.lib "directory"

def root (d : Directory) : IO Nat := do
  let branchKey ← d.store.symbol d.branch
  match ← d.store.head branchKey with
  | some h => return h
  | none => d.store.putRows []

private def read (d : Directory) (op : String) (buildFields : Store → IO (List (String × Nat))) : IO (Option Nat) := do
  let (s, _) ← d.store.staging
  let scope ← d.programs s
  let branchKey ← s.symbol d.branch
  let rootNode ← match ← d.store.head branchKey with
    | some h => pure h
    | none => s.putRows []
  let arg ← s.named [("scope", rootNode), ("input", ← s.named (← buildFields s))]
  s.query? scope op arg

private def edit (d : Directory) (fn : Store → IO Nat) (buildInput : Store → IO Nat)
    (actorUser : Option String := none) : IO Nat := do
  let branchKey ← d.store.symbol d.branch
  repeat
    let (s, retain) ← d.store.staging
    let prior ← d.store.head branchKey
    let node ← match prior with | some h => pure h | none => s.putRows []
    let prog ← fn s
    let input ← buildInput s
    let mut args := [("scope", node), ("input", input)]
    if let some u := actorUser then
      args := ("actor", ← s.named [("user", ← s.symbol u)]) :: args
    let some effect ← optionalAnswer s (← s.putRows [(← s.named args, prog)])
      | throw (IO.userError "Account request denied")
    let optField := fun name => do
      match ← s.access.fibre effect (← s.symbol name) with
      | [] => pure none
      | [v] => pure (some v)
      | _ => throw (IO.userError "Account request denied")
    let before ← optField "before"
    let after ← optField "after"
    if before.isNone && after.isNone then throw (IO.userError "Account request denied")
    let mut changeArgs := [("node", node)]
    if let some b := before then changeArgs := ("before", b) :: changeArgs
    if let some a := after then changeArgs := ("after", a) :: changeArgs
    let some next ← s.query? d.lib "change" (← s.named changeArgs)
      | throw (IO.userError "Account request denied")
    if next == node then return node
    retain next
    if ← d.store.compareExchange branchKey prior next then return next
  return 0

/-- Register a new account on the graph (`stdlib.directory.register`). Returns the user id `gl_<sha256>`. -/
def register (d : Directory) (username password : String) : IO String := do
  let name ← normalizeUsername username
  if password.length < 15 then throw (IO.userError "Password must be at least 15 characters")
  let saltStr ← randomHex 16
  let saltCid ← cid <$> d.store.symbol saltStr
  let user := "gl_" ++ (← sha256Hex saltCid)
  let verifierHex ← argon2idHex password saltCid
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← d.programs s) "register")
    (fun s => do s.named [
      ("username", ← s.symbol name),
      ("salt", ← s.symbol saltStr),
      ("user", ← s.symbol user),
      ("verifier", ← s.symbol verifierHex)])
  return user

/-- Verify username + password against `stdlib.directory.login`. Returns `(userId, accountNode)`. -/
def login (d : Directory) (username password : String) : IO (String × Nat) := do
  let name ← normalizeUsername username
  let some saltNode ← d.read "salt" (fun s => do pure [("username", ← s.symbol name)])
    | throw (IO.userError "Account request denied")
  let saltCid := cid saltNode
  let user := "gl_" ++ (← sha256Hex saltCid)
  let verifierHex ← argon2idHex password saltCid
  let some current ← d.read "login" (fun s => do pure [
    ("username", ← s.symbol name),
    ("salt", saltNode),
    ("user", ← s.symbol user),
    ("verifier", ← s.symbol verifierHex)])
    | throw (IO.userError "Account request denied")
  return (user, current)

/-- Issue a native Graphlang bearer credential (`gl1.`) via `stdlib.directory.issue`. -/
def issue (d : Directory) (user client : String) (current : Nat) : IO Credential := do
  let id : Identity := ⟨user, client, none⟩
  let token ← encodeCredential id (← randomHex 32)
  let verifierHex ← sha256Hex token
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← d.programs s) "issue")
    (fun s => do s.named [
      ("current", current),
      ("client", ← s.symbol client),
      ("verifier", ← s.symbol verifierHex)])
    (some user)
  return ⟨id, token⟩

/-- Add a client credential or app-scoped credential via `stdlib.directory.ports`. -/
def addClient (d : Directory) (user client : String) (app : Option String := none) : IO Credential := do
  let id : Identity := ⟨user, client, app⟩
  let token ← encodeCredential id (← randomHex 32)
  let verifierHex ← sha256Hex token
  let epoch ← randomHex 16
  let op := if app.isSome then "authorizeApp" else "addClient"
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") op)
    (fun s => do
      let mut fields := [("epoch", ← s.symbol epoch), ("client", ← s.symbol client), ("verifier", ← s.symbol verifierHex)]
      if let some a := app then fields := ("app", ← s.symbol a) :: fields
      s.named fields)
    (some user)
  return ⟨id, token⟩

/-- Authenticate a `gl1.` bearer token purely on-graph via `stdlib.directory.authenticate` / `authenticateApp`. -/
def authenticate (d : Directory) (token : String) : IO (Option Identity) := do
  let some id := decodeCredential? token | return none
  let verifierHex ← sha256Hex token
  let op := if id.app.isSome then "authenticateApp" else "authenticate"
  match ← d.read op (fun s => do
    let mut fields := [
      ("user", ← s.symbol id.user),
      ("client", ← s.symbol id.client),
      ("verifier", ← s.symbol verifierHex)]
    if let some a := id.app then
      fields := ("app", ← s.symbol a) :: fields
    return fields) with
  | some _ => return some id
  | none => return none

/-- Revoke a credential on-graph via `stdlib.directory.ports.revokeCredential`. -/
def revoke (d : Directory) (user token : String) : IO Unit := do
  let verifierHex ← sha256Hex token
  let epoch ← randomHex 16
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") "revokeCredential")
    (fun s => do s.named [("epoch", ← s.symbol epoch), ("verifier", ← s.symbol verifierHex)])
    (some user)

/-- Rotate an account's password via `stdlib.directory.rotate`. -/
def rotatePassword (d : Directory) (username currentPassword newPassword : String) : IO String := do
  if newPassword.length < 15 then throw (IO.userError "Password must be at least 15 characters")
  let (user, current) ← d.login username currentPassword
  let name ← normalizeUsername username
  let some saltNode ← d.read "salt" (fun s => do pure [("username", ← s.symbol name)])
    | throw (IO.userError "Account request denied")
  let verifierHex ← argon2idHex newPassword (cid saltNode)
  let generation ← randomHex 16
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← d.programs s) "rotate")
    (fun s => do s.named [
      ("user", ← s.symbol user),
      ("current", current),
      ("username", ← s.symbol name),
      ("salt", saltNode),
      ("verifier", ← s.symbol verifierHex),
      ("generation", ← s.symbol generation)])
  return user

/-- Delete an account via `stdlib.directory.delete`. -/
def deleteAccount (d : Directory) (username password : String) : IO Unit := do
  let (user, current) ← d.login username password
  let name ← normalizeUsername username
  let some saltNode ← d.read "salt" (fun s => do pure [("username", ← s.symbol name)])
    | throw (IO.userError "Account request denied")
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← d.programs s) "delete")
    (fun s => do s.named [
      ("user", ← s.symbol user),
      ("current", current),
      ("username", ← s.symbol name),
      ("salt", saltNode)])

/-- Create an app, grant/revoke app membership, and check membership on-graph. -/
def createApp (d : Directory) (ownerUser appId appName : String) : IO Unit := do
  let epoch ← randomHex 16
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") "createApp")
    (fun s => do s.named [("epoch", ← s.symbol epoch), ("app", ← s.symbol appId), ("name", ← s.symbol appName)])
    (some ownerUser)

def grantApp (d : Directory) (ownerUser appId targetUser : String) : IO Unit := do
  let epoch ← randomHex 16
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") "grantApp")
    (fun s => do s.named [("epoch", ← s.symbol epoch), ("app", ← s.symbol appId), ("user", ← s.symbol targetUser)])
    (some ownerUser)

def revokeApp (d : Directory) (ownerUser appId targetUser : String) : IO Unit := do
  let epoch ← randomHex 16
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") "revokeApp")
    (fun s => do s.named [("epoch", ← s.symbol epoch), ("app", ← s.symbol appId), ("user", ← s.symbol targetUser)])
    (some ownerUser)

def hasMembership (d : Directory) (user appId : String) : IO Bool := do
  return (← d.read "membership" (fun s => do pure [("user", ← s.symbol user), ("app", ← s.symbol appId)])).isSome

end Directory

def importKey (s : Store) (lib : Nat) (alias : String) (origin : Option String := none) : IO Nat := do
  let role ← s.symbol alias
  let some parent := origin | return role
  let args ← s.putRows [(← s.symbol parent,← s.symbol "parent"),(role,← s.symbol "role")]
  let some key ← s.query? lib "subpeer" args | invalid "missing scoped import key"
  return key

def importNode (s : Store) (lib : Nat) (alias : String) (target : String ⊕ Nat)
    (origin : Option String := none) : IO Nat := do
  let resolve := Wasm.resolve s.access s.put
  let imports ← resolve lib "imports"
  let (mode,value) := match target with
    | .inl branch => ("live",branch)
    | .inr h => ("pinned",cid h)
  let payload ← s.putRows [(← s.importKey lib alias origin,← s.symbol "store"),(← s.symbol value,← s.symbol "target")]
  let some node ← s.query? imports mode payload
    | throw (IO.userError "missing import constructor")
  return node

/-- Resolve imports on demand. A view fixes a live head on first observation.
    Only the trusted catalog supplies locations, never the importing document. -/
def withImports (s : Store) (lib catalog : Nat)
    (mount : String → IO Store := fun path => pure (directory path)) : IO Store := do
  let owners ← IO.mkRef (∅ : Std.HashMap Nat Store)
  -- Cache completed functional lookups for this snapshot only. Never pull
  -- ahead of the caller or retain a multi-row stream.
  let answers ← IO.mkRef (∅ : Std.HashMap (Nat × Nat × Nat) (Option (Nat × Nat × Nat)))
  let routed := { s with range := fun h lo hi => do
    let key := (h,lo,hi)
    if let some answer := (← answers.get)[key]? then
      let pending ← IO.mkRef answer
      return pending.swap none
    let owner := (← owners.get)[h]?
    let next ← (owner.getD s).range h lo hi
    let first ← IO.mkRef (some (none : Option (Nat × Nat × Nat)))
    return do
      let some row ← next | do
        if let some answer ← first.get then answers.modify (·.insert key answer)
        return none
      if let some source := owner then
        owners.modify fun m => (m.insert row.2.1 source).insert row.2.2 source
      match ← first.get with
      | some none => first.set (some (some row))
      | some (some _) => first.set none
      | none => pure ()
      return some row }
  let q ← routed.scratch
  let resolve := Wasm.resolve q.access q.put
  let imports ← resolve lib "imports"
  let program ← resolve imports "resolve"
  let bindings ← q.symbol "imports"
  let headKey ← resolve imports "readHead"
  let cidKey ← resolve imports "readCid"
  let scope ← q.symbol "scope"
  let node ← q.symbol "node"
  let fixed ← IO.mkRef (∅ : Std.HashMap Nat Nat)
  let mounts ← IO.mkRef (∅ : Std.HashMap String Store)
  -- Structural constants belong to the snapshot. Resolver intermediates
  -- are private to one observation and never enter the document store.
  let constants ← IO.mkRef ([] : List (FNode × Nat))
  let put := fun n => do
    if let some h := (← constants.get).lookup n then return h
    let h ← q.put n
    constants.modify ((n,h) :: ·)
    return h
  let handle := fun (frame : Store) cap _ args => do
    let resolve := Wasm.resolve frame.access put
    let path ← s.readSymbol (← resolve args "location")
    unless cap == headKey || cap == cidKey do throw (IO.userError "unmounted import capability")
    let source ← match (← mounts.get)[path]? with
      | some source => pure source
      | none => do
        let source ← mount path
        mounts.modify (·.insert path source)
        pure source
    let target ← resolve args "target"
    let root ← if cap == headKey then do
        let some h ← source.head target | throw (IO.userError "missing import head")
        pure h
      else do
        let h ← source.resolveAddress (← q.readSymbol target)
        discard <| source.range h 0 1
        pure h
    owners.modify (·.insert root source)
    pure (some root)
  let follow := fun (h : Nat) => do
    if let some target := (← fixed.get)[h]? then return target
    let frame ← q.scratch
    let mut here := h
    let mut seen : Std.HashSet Nat := ∅
    repeat
      if seen.contains here then throw (IO.userError "cyclic import")
      seen := seen.insert here
      if let some target := (← fixed.get)[here]? then
        here := target
        break
      let input ← frame.putRows [(catalog,scope),(here,node),(imports,bindings)]
      let some target ← optionalAnswer frame (← frame.putRows [(input,program)]) (some (handle frame)) none put | break
      here := target
    -- A failed read or a cycle must never become a negative cache entry.
    fixed.modify fun cache => seen.fold (fun m k => m.insert k here) cache
    return here
  return { q with
    resolveNode := follow
    range := fun h lo hi => do q.range (← follow h) lo hi }

structure Constructors where
  string : Nat
  blob : Nat
  integer : Nat
  list : Nat
  named : Nat
  layout : Wasm.PageLayout Nat
  blobLayout : Wasm.PageLayout Nat

def constructors (s : Store) (lib : Nat) (symbol : String → IO Nat) : IO Constructors := do
  let field := fun node name => do
    let [h] ← s.access.fibre node (← symbol name) | invalid s!"expected {name}"
    pure h
  let typeOf := fun name => do field (← field lib name) "type"
  let layout := fun name => do
    let some spec ← Wasm.pageLayout? s.access (fun i => s.address (fIndex i)) (← field (← field lib name) "layout")
      | invalid "invalid page layout"
    pure spec
  let data ← field lib "data"
  return ⟨← typeOf "string", ← typeOf "blob", ← typeOf "int", ← typeOf "list", ← field data "namedType",
    ← layout "data", ← layout "blob"⟩

structure Codec where
  store : Store
  types : Constructors
  index : Nat → IO Nat
  symbol : String → IO Nat

namespace Codec

def record (c : Codec) (xs : Array Nat) : IO Nat := do
  let mut rows := []
  for v in xs, i in [:xs.size] do rows := (v, ← c.index i) :: rows
  c.store.putRows rows

private def paged (c : Codec) (xs : Array Nat) : IO Nat := do
  c.types.layout.pack c.store.putRows c.index c.record xs

private def encodeBytes (c : Codec) (kind : Nat) (bytes : ByteArray) : IO Nat := do
  let put := c.store.putRows
  let layout := c.types.layout
  let keys ← (Array.range (max 8 (min bytes.size layout.width))).mapM c.index
  let bits := (keys.extract 0 8).toList
  let codes ← IO.mkRef (Array.replicate 256 (none : Option Nat))
  let root ← layout.packFrom put c.index c.record bytes.size fun start stop => do
    let mut rows := []
    let mut known ← codes.get
    for i in [start:stop] do
      let b := bytes[i]!
      let v ← match known[b.toNat]! with
        | some v => pure v
        | none => put (byteRows bits keys[0]! keys[1]! b)
      if known[b.toNat]!.isNone then known := known.set! b.toNat (some v)
      rows := (v,keys[i-start]!) :: rows
    codes.set known
    put rows
  put [(kind,root)]

private def blobCodec (c : Codec) : Codec :=
  { c with types := { c.types with layout := c.types.blobLayout } }

def encodeBlob (c : Codec) (bytes : ByteArray) := c.blobCodec.encodeBytes c.types.blob bytes

def encode (c : Codec) (value : Value) : IO Nat := do
  let t := c.types
  let put := c.store.putRows
  match value with
  | .str text =>
    c.encodeBytes t.string text.toUTF8
  | .seq xs => put [(t.list, ← c.paged xs)]
  | .int n =>
    let neg := n < 0
    let m := if neg then n.natAbs - 1 else n.natAbs
    let z ← c.index 0
    let u ← c.index 1
    let bits := (Array.range (if m == 0 then 0 else m.log2+1)).map fun i =>
      if m.testBit i != decide neg then u else z
    put [(t.integer, ← c.record #[← c.record bits, if neg then u else z])]
  | .ctor name fields =>
    let mut rows := []
    let mut seen : Std.HashSet String := ∅
    for (key,v) in fields do
      if seen.contains key then invalid "duplicate argument"
      seen := seen.insert key
      rows := (v, ← c.symbol key) :: rows
    put [(← put [(t.named, ← c.symbol name)], ← put rows)]

private def foldPages (c : Codec) (h : Nat) (init : α)
    (step : α → Array Nat → IO α) : IO α :=
  c.types.layout.foldPages c.store.access c.index orderedItems invalid h init step

private def readBytes (c : Codec) (h : Nat) : IO ByteArray :=
  c.foldPages h ByteArray.empty fun out items => do return out ++ (← octets items)

def decodeBlob (c : Codec) (h : Nat) : IO ByteArray := do
  let some (kind,v) ← c.store.access.singleton? h | invalid "expected one typed row"
  unless kind == c.types.blob do invalid "expected a blob"
  c.blobCodec.readBytes v

def decode (c : Codec) (h : Nat) : IO Value := do
  let t := c.types
  let s := c.store
  let some (kind,v) ← s.access.singleton? h | invalid "expected one typed row"
  if kind == t.string then
    let some text := String.fromUTF8? (← c.readBytes v) | invalid "invalid UTF-8"
    return .str text
  if kind == t.list then return .seq (← c.foldPages v #[] fun out items => pure (out ++ items))
  if kind == t.integer then
    let some n ← Wasm.integer? (fun h => do orderedItems (← s.getRows h)) (← c.index 0) (← c.index 1) v true
      | invalid "invalid integer"
    return .int n
  let some (family,name) ← s.access.singleton? kind | invalid "unknown constructor"
  unless family == t.named do invalid "unknown constructor"
  let mut args := #[]
  for (arg,key) in ← s.getRows v do args := args.push (← s.readSymbol key,arg)
  args := args.qsort fun a b => a.1 < b.1
  for i in [1:args.size] do
    if args[i-1]!.1 == args[i]!.1 then invalid "duplicate argument"
  return .ctor (← s.readSymbol name) args

end Codec

end Store
end Graphlang
