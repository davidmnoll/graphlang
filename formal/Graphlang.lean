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
def scratch (s : Store) : IO Store := do
  let cache ← IO.mkRef (∅ : Std.HashMap Nat (Array (Nat × Nat)))
  return { s with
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

def symbol (s : Store) := Wasm.symbol s.access s.put

/-- A callable graph carries the capability key and plan, never the handler. -/
def capability (s : Store) (key : Nat) (plan : Option Nat := none) : IO Nat := do
  let plan ← match plan with
    | some h => pure h
    | none => s.putRows []
  s.putRows [(← Wasm.record s.access s.put [plan],key)]

private def optionalAnswer (s : Store) (request : Nat)
    (handler : Option (Nat → Nat → Nat → IO (Option Nat)) := none) : IO (Option Nat) := do
  let found ← IO.mkRef none
  discard <| Wasm.invoke s.access s.put request (fun v => do
    if (← found.get).isSome then throw (IO.userError "expected a functional graph query")
    found.set (some v)
    return true) handler
  found.get

/-- For partial functions such as lenses. Use Wasm.query to stream alternatives. -/
def query? (s : Store) (scope : Nat) (name : String) (input : Nat)
    (handler : Option (Nat → Nat → Nat → IO (Option Nat)) := none) : IO (Option Nat) := do
  let program ← Wasm.resolve s.access s.put scope name
  optionalAnswer s (← s.putRows [(input,program)]) handler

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
  -- Index the keys of this view's dispatch relation once. Only a matching
  -- constructor can have an import rule, and the graph selects that rule.
  let rules ← resolve imports "rules"
  let constructors := Std.HashSet.ofList ((← q.getRows rules).map Prod.snd)
  let bindings ← q.symbol "imports"
  let headKey ← resolve imports "readHead"
  let cidKey ← resolve imports "readCid"
  let scope ← q.symbol "scope"
  let node ← q.symbol "node"
  let fixed ← IO.mkRef (∅ : Std.HashMap Nat Nat)
  let mounts ← IO.mkRef (∅ : Std.HashMap String Store)
  let handle := fun cap _ args => do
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
    let mut here := h
    let mut stream : Option Cursor := none
    let mut seen : Std.HashSet Nat := ∅
    repeat
      if seen.contains here then throw (IO.userError "cyclic import")
      seen := seen.insert here
      if let some target := (← fixed.get)[here]? then
        here := target
        break
      let cursor ← q.range here 0 (2^256)
      let some first ← cursor | do
        stream := some (pure none)
        break
      unless constructors.contains first.2.1 do
        -- A full scan can resume the original cursor after the constructor probe.
        let pending ← IO.mkRef (some first)
        stream := some (do
          let some row ← pending.get | cursor
          pending.set none
          return some row)
        break
      if (← cursor).isSome then break
      let input ← q.putRows [(catalog,scope),(here,node),(imports,bindings)]
      let some target ← optionalAnswer q (← q.putRows [(input,program)]) (some handle) | break
      here := target
    -- A failed read or a cycle must never become a negative cache entry.
    fixed.modify fun cache => seen.fold (fun m k => m.insert k here) cache
    return (here,stream)
  return { q with
    resolveNode := fun h => do
      if let some known := (← fixed.get)[h]? then return known
      return (← follow h).1
    putRows := fun rows => do
      let h ← q.putRows rows
      unless rows.any (fun row => constructors.contains row.1) do fixed.modify (·.insert h h)
      return h
    range := fun h lo hi => do
      if let some target := (← fixed.get)[h]? then return ← q.range target lo hi
      let (target,stream) ← follow h
      if lo == 0 && hi == 2^256 then
        if let some cursor := stream then return cursor
      q.range target lo hi }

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
    (step : α → Array Nat → IO α) : IO α := do
  let t := c.types.layout
  let mut pending := [(h,none)]
  let mut out := init
  repeat
    let some (leaf,rest) ← t.next? c.store.access c.index pending | invalid "invalid page structure"
    let rows ← c.store.getRows leaf
    if rows.length > t.width || (leaf != h && rows.isEmpty) then invalid "invalid leaf size"
    unless rest.isEmpty || rows.length == t.width do invalid "short interior page"
    out ← step out (← orderedItems rows)
    if rest.isEmpty then return out
    pending := rest
  return out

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
    let #[bits,sign] ← orderedItems (← s.getRows v) | invalid "expected bits and extension"
    let xs ← orderedItems (← s.getRows bits)
    let z ← c.index 0
    let u ← c.index 1
    if (sign != z && sign != u) || xs.back? == some sign then invalid "invalid sign extension"
    let mut n : Int := if sign == u then -1 else 0
    for b in xs.reverse do
      unless b == z || b == u do invalid "expected a bit"
      n := 2*n + if b == u then 1 else 0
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
