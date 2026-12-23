import Graphlang.Mesh.Canon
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
            for (l,r) in rows do
              for child in [l,r] do
                unless child < 2^256 && (← find child).isSome do
                  throw (IO.userError s!"unknown child {child}")
            out.write (← appendBlock digest (fun i => readRecord fd i.toUInt64) size h bytes
              (throw (IO.userError "damaged pack index")))
            out.flush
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
  let dict ← letters (max 8 rows.length)
  let mut byKey : Std.HashMap Nat Nat := ∅
  for (v,k) in rows do byKey := byKey.insert k v
  let mut result := #[]
  for i in [:rows.length] do
    let some v := byKey[dict.keys[i]!.1]? | invalid "missing or duplicate position"
    result := result.push v
  return result

private def utf8 (items : Array Nat) : IO String := do
  let dict ← letters 8
  let mut bytes := ByteArray.emptyWithCapacity items.size
  for v in items do
    let some b := dict.codes.get? v | invalid "expected a byte"
    bytes := bytes.push b
  let some text := String.fromUTF8? bytes | invalid "invalid UTF-8"
  return text

def readSymbol (s : Store) (h : Nat) : IO String := do
  utf8 (← orderedItems (← s.getRows h))

structure Constructors where
  string : Nat
  integer : Nat
  list : Nat
  named : Nat
  pages : Nat
  height : Nat
  width : Nat

def constructors (s : Store) (lib : Nat) (symbol : String → IO Nat) : IO Constructors := do
  let field := fun node name => do
    let [h] ← s.access.fibre node (← symbol name) | invalid s!"expected {name}"
    pure h
  let typeOf := fun name => do field (← field lib name) "type"
  let data ← field lib "data"
  let some width := (← letters 8).codes.get? (← field data "width") | invalid "expected a page width"
  unless width > 1 do invalid "invalid page width"
  return ⟨← typeOf "string", ← typeOf "int", ← typeOf "list", ← field data "namedType",
    ← symbol "pages", ← symbol "height", width.toNat⟩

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
  let t := c.types
  let mut level := xs
  let mut depth := 0
  repeat
    let mut next := #[]
    for i in [:(level.size - 1) / t.width + 1] do
      let start := i*t.width
      let r ← c.record (level.extract start (start+t.width))
      if depth == 0 then next := next.push r
      else next := next.push (← c.store.putRows [(r,t.pages),(← c.index depth,t.height)])
    if next.size == 1 then return next[0]!
    level := next
    depth := depth + 1
  invalid "empty level"

def encode (c : Codec) (value : Value) : IO Nat := do
  let t := c.types
  let put := c.store.putRows
  match value with
  | .str text =>
    let keys ← (List.range 8).mapM c.index
    let mut known : Std.HashMap UInt8 Nat := ∅
    let mut xs := #[]
    for b in text.toUTF8.data do
      if let some v := known[b]? then xs := xs.push v
      else
        let v ← put (byteRows keys keys[0]! keys[1]! b)
        known := known.insert b v
        xs := xs.push v
    put [(t.string, ← c.paged xs)]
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

private partial def unpackPages (c : Codec) (h : Nat) (root : Bool) : IO (Array Nat × Nat) := do
  let t := c.types
  let rows ← c.store.getRows h
  let [pages] := c.store.access.hit rows t.pages | do
    if rows.length > t.width || (!root && rows.isEmpty) then invalid "invalid leaf size"
    return (← orderedItems rows, 0)
  let [height] := c.store.access.hit rows t.height | invalid "missing page height"
  unless rows.length == 2 do invalid "unexpected page fields"
  let children ← orderedItems (← c.store.getRows pages)
  unless children.size ≥ (if root then 2 else 1) && children.size ≤ t.width do invalid "page size"
  let mut out := #[]
  let mut depth := 0
  for child in children, i in [:children.size] do
    let (xs,d) ← c.unpackPages child false
    depth := d + 1
    unless height == (← c.index depth) do invalid "page height"
    if i+1 < children.size && xs.size != t.width ^ depth then invalid "short interior page"
    out := out ++ xs
  return (out, depth)

def decode (c : Codec) (h : Nat) : IO Value := do
  let t := c.types
  let s := c.store
  let some (kind,v) ← s.access.singleton? h | invalid "expected one typed row"
  if kind == t.string then return .str (← utf8 (← c.unpackPages v true).1)
  if kind == t.list then return .seq (← c.unpackPages v true).1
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
