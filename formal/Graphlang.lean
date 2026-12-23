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

namespace Store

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
  try return some (← (← IO.FS.Handle.mk file .read).read 97)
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
  let ref := fun (key : Nat) => path / s!"ref-{key}"
  let verify := fun h => do
    let cur ← openTree pack h 0 (2^256)
    while (← cur).isSome do pure ()
  let readHead := fun (key : Nat) => do
    let some bytes ← read? (ref key) | return none
    let some root ← decodeHead digest key bytes | throw (IO.userError "damaged root")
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
      let some h ← decodeHead digest k record | throw (IO.userError "damaged root")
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

end Store
end Graphlang
