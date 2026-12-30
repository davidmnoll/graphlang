import GraphlangWasm
import Std.Data.HashMap
import Std.Sync.Mutex
import Std.Time.DateTime.Timestamp

namespace Graphlang
open Fos.Core.Finite Mesh

abbrev Cursor := IO (Option (Nat × Nat × Nat))

/-- Immutable read-only snapshot of a staged store for lock-free parallel workers. -/
structure FrozenRead where
  loaded : Option (Nat → Option Nat → IO (Option (List (Nat × Nat))))
  range : Nat → Nat → Nat → IO Cursor
  interned : List (Nat × Nat) → IO (Option Nat)

/-- A handle is local to the store. Looking at a node never reads its children. -/
structure Store where
  addressRows : List (Nat × Nat) → IO Nat
  range : Nat → Nat → Nat → IO Cursor
  putRows : List (Nat × Nat) → IO Nat
  head : Nat → IO (Option Nat)
  compareExchange : Nat → Option Nat → Nat → IO Bool
  /-- Optional atomic read dependencies for publication on a mutable store. -/
  guardedExchange : Option (List (Nat × Option Nat) → Nat → Option Nat → Nat → IO Bool) := none
  /-- In-memory rows in the same order as the corresponding range cursor. -/
  loaded : Option (Nat → Option Nat → IO (Option (List (Nat × Nat)))) := none
  /-- Scratch views can reuse an already interned row set in their own ancestry. -/
  interned : List (Nat × Nat) → IO (Option Nat) := fun _ => pure none
  /-- Raw stores are immutable. A read view can follow a binding to its observed CID. -/
  resolveNode : Nat → IO Nat := pure
  /-- An explicitly mounted format may supply a local handle for a foreign CID. -/
  importAddress : String → Nat → IO Nat := fun v _ => throw (IO.userError (Store.missingVersion v))
  /-- Additional restrictions for this session, inherited by scratch views. -/
  restrictions : List Nat := []
  /-- Produce a lock-free immutable read snapshot for parallel worker tasks. -/
  freeze : Option (IO FrozenRead) := none

namespace Store

def resolveAddress (s : Store) (text : String) : IO Nat :=
  resolveCid text s.importAddress (fun e => throw (IO.userError e))

@[extern "graphlang_sha256"] private opaque digest (bytes : @& ByteArray) : IO ByteArray
@[extern "graphlang_sync"] private opaque sync (path : @& String) (full : Bool) : IO Unit

@[extern "graphlang_read_record"] private opaque readRecord
    (file : @& IO.FS.Handle) (index : UInt64) : IO ByteArray

def digestHex (bytes : ByteArray) : IO String := do return hex (← digest bytes)

private def letters := dictionary digest (fun x => do x)

private def findBlock (fd : IO.FS.Handle) (size root : Nat) :=
  locate digest (fun i => readRecord fd i.toUInt64) (size/128) root
    (throw (IO.userError "damaged pack index"))

private structure PackHandle where
  fd : IO.FS.Handle
  size : Nat
  modified : IO.FS.SystemTime
  footer : ByteArray
  offsets : Std.HashMap Nat (Nat × Nat) := ∅

private initialize packHandles : Std.Mutex (Std.HashMap System.FilePath PackHandle) ← Std.Mutex.new ∅

/-- Reuse an open read-only pack descriptor and cached (start, count) offsets.
    Detects appends via the last-record footer and reopens cleanly if replaced. -/
private def locateInPack (file : System.FilePath) (root : Nat) : IO (IO.FS.Handle × Nat × Nat) := do
  let info ← file.metadata
  let size := info.byteSize.toNat
  let mtime := info.modified
  let (fd, hit) ← packHandles.atomically do
    let map ← get
    if let some h := map[file]? then
      if h.size == size && h.modified == mtime then
        return (some h.fd, h.offsets[root]?)
      if size > h.size && h.size ≥ 128 && h.size % 128 == 0 && size % 128 == 0 then
        let stillSame ← try
          pure ((← readRecord h.fd (h.size / 128 - 1).toUInt64) == h.footer)
        catch _ => pure false
        if stillSame then
          let footer ← readRecord h.fd (size / 128 - 1).toUInt64
          let updated := { h with size, modified := mtime, footer }
          set (map.insert file updated)
          return (some h.fd, h.offsets[root]?)
    return (none, none)
  if let (some handle, some (start, count)) := (fd, hit) then
    return (handle, start, count)
  let handle ← match fd with
    | some h => pure h
    | none => IO.FS.Handle.mk file .read
  let some (start, count) ← findBlock handle size root
    | throw (IO.userError s!"unknown node {root}")
  let footer ← if size ≥ 128 && size % 128 == 0 then
      readRecord handle (size / 128 - 1).toUInt64
    else pure ByteArray.empty
  packHandles.atomically do
    let mut map ← get
    let cur := match map[file]? with
      | some h => if h.size == size && h.modified == mtime then h else ⟨handle, size, mtime, footer, ∅⟩
      | none => ⟨handle, size, mtime, footer, ∅⟩
    let offsets := if cur.offsets.size ≥ 4096 then ∅ else cur.offsets
    if map.size ≥ 16 && !map.contains file then map := ∅
    set (map.insert file { cur with offsets := offsets.insert root (start, count) })
  return (handle, start, count)

def blockSpan (path : System.FilePath) (root : Nat) : IO (Nat × Nat) := do
  let (_, start, count) ← locateInPack (path / "graph.pack") root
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
  let (fd, start, count) ← locateInPack file root
  cursor root count lower upper (fun i => readRecord fd (start+i).toUInt64)

def access (s : Store) : Stdlib.Access IO Nat Cursor where
  openRows h key := s.range h (key.getD 0) (key.map (·+1) |>.getD (2^256))
  next cur := do return (← cur).map (·,cur)
  make := s.putRows
  loaded := s.loaded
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
    discard (locateInPack pack root)
    return some root
  let exchange := fun (guards : List (Nat × Option Nat)) key expected next => locked path do
    unless (← readHead key) == expected do return false
    for (dependency,prior) in guards do
      unless (← readHead dependency) == prior do return false
    verify key
    verify next
    sync pack.toString true
    publish path (ref key) (← encodeHead digest key next) true
    return true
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
          if let some (start,count) ← find h then
            let cur ← cursor h count 0 (2^256) (fun i => readRecord fd (start+i).toUInt64)
            while (← cur).isSome do pure ()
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
    compareExchange := exchange []
    guardedExchange := some exchange }

def flushPack (path : System.FilePath) : IO Unit := do
  let pack := path / "graph.pack"
  if ← pack.pathExists then sync pack.toString true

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

private initialize modalityKeys : Nat × Nat × Nat × Nat × Nat ← do
  let s := directory ".graphlang"
  let key := Wasm.symbol {s.access with make := s.addressRows} s.address
  return (← key "graphlang.private",← key "modality",← key "transfer",← key "persist",← s.address fOne)

private initialize forbiddenCache : Std.Mutex (Std.HashMap (Nat × List Nat) (Option (Std.HashSet Nat)))
  ← Std.Mutex.new ∅

def modalityHead (s : Store) : IO (Option Nat) := s.head modalityKeys.1

private def modalityAllowed (s : Store) (operation root : Nat) : IO Bool := do
  let (_,key,_,_,one) := modalityKeys
  let scopes := (← s.modalityHead).toList ++ s.restrictions
  if scopes.isEmpty then
    return ← Wasm.transferableWithForbidden s.access key operation one ∅ root
  let cacheKey := (operation, scopes)
  let cached ← forbiddenCache.atomically do return (← get)[cacheKey]?
  let forbidden? ← match cached with
    | some entry => pure entry
    | none => do
      let computed ← Wasm.forbiddenSet s.access key operation one (Wasm.encodingAtom (← letters 8)) scopes
      forbiddenCache.atomically do
        let mut m ← get
        if m.size ≥ 64 then m := ∅
        set (m.insert cacheKey computed)
      pure computed
  let some forbidden := forbidden? | return false
  Wasm.transferableWithForbidden s.access key operation one forbidden root

def transferable (s : Store) (root : Nat) : IO Bool :=
  s.modalityAllowed modalityKeys.2.2.1 root

def persistable (s : Store) (root : Nat) : IO Bool :=
  s.modalityAllowed modalityKeys.2.2.2.1 root

def checkTransfer (s : Store) (root : Nat) : IO Unit := do
  unless ← s.transferable root do throw (IO.userError "private graph")

/-- Visit only unknown descendants. Both wire encodings use the same child
    order. The explicit stack also handles long structural index chains. -/
def postorder (s : Store) (root : Nat) (known : Std.HashMap Nat Nat := ∅)
    (limit : Option (Nat × Nat) := none) :
    IO (Std.HashMap Nat Nat × Array (Array (Nat × Nat)) × Nat) := do
  s.checkTransfer root
  let mut ids := known
  let mut records : Array (Array (Nat × Nat)) := #[]
  let mut edges := 0
  let mut stack : List (Nat × Option (List (Nat × Nat))) := [(root,none)]
  while let (h,ready) :: rest := stack do
    stack := rest
    if ids.contains h then continue
    if ← IO.checkCanceled then throw (IO.userError "cancelled graph export")
    match ready with
    | none =>
      let rows ← s.getRows h
      edges := edges + rows.length
      if limit.any (fun bounds => edges > bounds.2) then throw (IO.userError "too many edges")
      stack := (h,some rows) :: stack
      for (v,k) in rows.reverse do
        if !ids.contains k then stack := (k,none) :: stack
        if !ids.contains v then stack := (v,none) :: stack
    | some rows =>
      if limit.any (fun bounds => records.size ≥ bounds.1) then throw (IO.userError "too many nodes")
      records := records.push (rows.toArray.map fun (v,k) => (ids[v]!,ids[k]!))
      ids := ids.insert h ids.size
  return (ids,records,edges)

def exportRows (s : Store) (root : Nat) : IO String := do
  let (_,records,_) ← s.postorder root
  return String.intercalate "\n" (records.toList.map fun pairs =>
    if pairs.isEmpty then "-" else String.intercalate " " (pairs.toList.map fun (v,k) => s!"{v}:{k}"))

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

def publisher (s : Store) (grant : Nat) (expected : Option Nat)
    (guards : List (Nat × Option Nat) := []) : IO (Nat → Nat → IO Bool) := do
  return fun branch root => do
    unless (← s.access.fibre grant branch).contains root do return false
    if guards.isEmpty then return ← s.compareExchange branch expected root
    let some exchange := s.guardedExchange | throw (IO.userError "atomic read dependencies unavailable")
    exchange guards branch expected root

/-- A shallow native view. Children stay in the store until requested. -/
abbrev Value := Wasm.ValueView Nat

private def invalid {α : Type} (why : String) : IO α :=
  throw (IO.userError s!"damaged graph value: {why}")

private def orderedItems (rows : List (Nat × Nat)) : IO (Array Nat) := do
  let some items := (← letters (max 8 rows.length)).ordered? rows | invalid "missing or duplicate position"
  return items

private def octets (items : Array Nat) : IO ByteArray := do
  let some bytes := (← letters 8).octets? items | invalid "expected a byte"
  return bytes

def readByteRecord (s : Store) (h : Nat) : IO ByteArray := do
  octets (← orderedItems (← s.getRows h))

def readSymbol (s : Store) (h : Nat) : IO String := do
  let some text := String.fromUTF8? (← s.readByteRecord h) | invalid "invalid UTF-8"
  return text

/-- Reuse small immutable constructors for the lifetime of a batch or evaluation.
    A miss always goes through the underlying store. Keep no process-wide table. -/
def interning (s : Store) : IO Store := do
  -- Workers share this table. Updating a shared flat bucket array can
  -- copy the entire array on every new constructor. Share unchanged paths.
  let _ : Ord (Nat × Nat) := lexOrd
  let made ← IO.mkRef (∅ : Std.TreeMap (List (Nat × Nat)) Nat)
  let interned : List (Nat × Nat) → IO (Option Nat) := fun rows => do
    if let some h := (← made.get)[rows]? then return some h
    s.interned rows
  let freeze := some do
    let base ← match s.freeze with
      | some f => f
      | none => pure ⟨s.loaded, s.range, s.interned⟩
    let snap ← made.get
    return { base with
      interned := fun rows => do
        if let some h := snap[rows]? then return some h
        base.interned rows }
  return {s with interned, freeze, putRows := fun rows => do
    if rows.length > 8 then return ← s.putRows rows
    -- Use the same set key across permutations, duplicate rows and the
    -- canonical order in which worker results are retained by the parent.
    let rows : List (Nat × Nat) := match rows with
      | [] | [_] => rows
      | _ => (canonicalPairs rows).toList.map Prod.swap
    if let some h ← interned rows then return h
    let h ← s.putRows rows
    made.modify fun m => if m.size < 65536 then m.insert rows h else m
    return h }

-- A compressed radix level over immutable sorted rows. Only the differing
-- bits matter. Equal prefixes retain the full ordered run, including ties.
private structure PrefixIndex where
  shift : Nat
  first : Nat
  offsets : Array Nat

private def prefixIndex (rows : Array (Nat × Nat)) : PrefixIndex := Id.run do
  let low := rows[0]!.2
  let high := rows.back!.2
  let bits := min 16 (rows.size.log2 - 2)
  let shift := (low ^^^ high).log2 + 1 - bits
  let first := low >>> shift
  let mut offsets := #[]
  for i in [:rows.size] do
    let bucket := (rows[i]!.2 >>> shift) - first
    while offsets.size ≤ bucket do offsets := offsets.push i
  return ⟨shift,first,offsets.push rows.size⟩

private structure StagedRows where
  rows : Array (Nat × Nat)
  probes : Option (IO.Ref (Nat × Option PrefixIndex))

private def StagedRows.lowerAt (entry : StagedRows) (lo : Nat) (mutate : Bool) : IO Nat := do
  let rows := entry.rows
  let mut start := 0
  let mut stop := rows.size
  if let some ref := entry.probes then
    let (count,index) ← ref.get
    match index with
    | none =>
      if mutate then
        if count > 1 then ref.set (count-1,none)
        else ref.set (0,some (prefixIndex rows))
    | some p =>
      let radix := lo >>> p.shift
      if radix < p.first then return 0
      let b := radix - p.first
      if b+1 ≥ p.offsets.size then return stop
      start := p.offsets[b]!
      stop := p.offsets[b+1]!
  while start < stop do
    let mid := (start + stop) / 2
    if rows[mid]!.2 < lo then start := mid + 1 else stop := mid
  return start

private def StagedRows.lower (entry : StagedRows) (lo : Nat) : IO Nat := entry.lowerAt lo true
private def StagedRows.lowerReadOnly (entry : StagedRows) (lo : Nat) : IO Nat := entry.lowerAt lo false

-- The same sorted CID table and relocated edges as graphlang.stdlib in WASM.
-- Binary search only needs the high byte except when prefixes coincide.
private def libraryIndex := (bytesOf? (include_str ".lake/stdlib.hex")).get!

private def libraryWord (i : Nat) : Nat :=
  let b := libraryIndex
  b[i]!.toNat + (b[i+1]!.toNat <<< 8) + (b[i+2]!.toNat <<< 16) + (b[i+3]!.toNat <<< 24)

private def libraryCid (i : Nat) : Nat := Id.run do
  let mut h := 0
  for j in [8+36*i:40+36*i] do h := (h <<< 8) + libraryIndex[j]!.toNat
  return h

def libraryRoot : Nat := libraryCid (libraryWord 4)

private def libraryRows? (h : Nat) : Option (Array (Nat × Nat)) := do
  let count := libraryWord 0
  let mut lo := 0
  let mut hi := count
  let high := h >>> 248
  while lo < hi do
    let i := (lo+hi)/2
    let b := libraryIndex[8+36*i]!.toNat
    if b < high || (b == high && libraryCid i < h) then lo := i+1 else hi := i
  guard (lo < count && libraryCid lo == h)
  let start := fun i => if i == count then libraryIndex.size else
    8 + 36*count + libraryWord (40+36*i)
  let mut rows := #[]
  for p in [start lo:start (lo+1):8] do
    rows := rows.push (libraryCid (libraryWord p),libraryCid (libraryWord (p+4)))
  return rows

/-- A query may construct intermediate rows without writing to any source. -/
private partial def staging (s : Store) (library := false) : IO (Store × (Nat → Store → IO Unit)) := do
  let cache ← IO.mkRef (∅ : Std.TreeMap Nat StagedRows)
  let entry? : Nat → IO (Option StagedRows) := fun h => do
    if let some e := (← cache.get)[h]? then return some e
    unless library do return none
    let some rows := libraryRows? h | return none
    unless (← s.addressRows rows.toList) == h do invalid "invalid embedded library address"
    let e : StagedRows := ⟨rows,none⟩
    cache.modify (·.insert h e)
    return some e
  let rec retain (h : Nat) (dest : Store) : IO Unit := do
    let some entry := (← cache.get)[h]? | return
    let rows := entry.rows
    cache.modify (·.erase h)
    for (l,r) in rows do
      retain l dest
      retain r dest
    unless (← dest.putRows rows.toList) == h do invalid "staged address mismatch"
  let freeze := some do
    let base ← match s.freeze with
      | some f => f
      | none => pure ⟨s.loaded, s.range, s.interned⟩
    let snap ← cache.get
    let lookup := fun h => do
      if let some e := snap[h]? then return some e
      unless library do return none
      let some rows := libraryRows? h | return none
      unless (← s.addressRows rows.toList) == h do invalid "invalid embedded library address"
      return some ⟨rows, none⟩
    return { base with
      loaded := some fun h key => do
        let some entry ← lookup h | do
          if let some read := base.loaded then return ← read h key
          return none
        let rows := entry.rows
        let some k := key | return some rows.toList
        let mut found := []
        for i in [(← entry.lowerReadOnly k):rows.size] do
          let row := rows[i]!
          if row.2 != k then break
          found := row :: found
        return some found.reverse
      range := fun h lo hi => do
        let some entry ← lookup h | base.range h lo hi
        let rows := entry.rows
        let pos ← IO.mkRef (← entry.lowerReadOnly lo)
        return do
          repeat
            let i ← pos.get
            let some (l,r) := rows[i]? | return none
            if r ≥ hi then return none
            pos.set (i+1)
            if r ≥ lo then return some (i,l,r)
          return none }
  let view := { s with
    freeze,
    loaded := some fun h key => do
      let some entry ← entry? h | do
        if let some read := s.loaded then return ← read h key
        return none
      let rows := entry.rows
      let some k := key | return some rows.toList
      let mut found := []
      for i in [(← entry.lower k):rows.size] do
        let row := rows[i]!
        if row.2 != k then break
        found := row :: found
      return some found.reverse
    guardedExchange := none
    compareExchange := fun _ _ _ => throw (IO.userError "read-only graph")
    putRows := fun rows => do
      let ordered := (canonicalPairs rows).map Prod.swap
      let h ← s.addressRows ordered.toList
      if !(← cache.get).contains h then
        let probes ← if ordered.size ≥ 256 then some <$> IO.mkRef (ordered.size / 4,none) else pure none
        cache.modify (·.insert h ⟨ordered,probes⟩)
      return h
    range := fun h lo hi => do
      let some entry ← entry? h | s.range h lo hi
      let rows := entry.rows
      let pos ← IO.mkRef (← entry.lower lo)
      return do
        repeat
          let i ← pos.get
          let some (l,r) := rows[i]? | return none
          if r ≥ hi then return none
          pos.set (i+1)
          if r ≥ lo then return some (i,l,r)
        return none }
  return (← view.interning,retain)

def scratch (s : Store) : IO Store := do return (← s.staging).1

namespace Wire

private def badFrame {α : Type} : IO α := throw (IO.userError "invalid graph frame")

-- Graph frames: stream id, flags, payload length. All integers are canonical
-- unsigned base-128, least significant group first. References are scoped to
-- one direction of one stream, never supplied as store addresses by a peer.
def putVar (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut v := n
  let mut buf := out
  while v ≥ 128 do
    buf := buf.push (128 + v%128).toUInt8
    v := v/128
  return buf.push v.toUInt8

def getVar (data : ByteArray) (pos : IO.Ref Nat) : IO Nat := do
  let mut i ← pos.get
  let mut n := 0
  for j in [:5] do
    if i ≥ data.size then badFrame
    let b := data[i]!.toNat
    i := i+1
    n := n + (b%128) * 2^(7*j)
    if b < 128 then
      if (b == 0 && j > 0) || n > 2147483647 then badFrame
      pos.set i
      return n
  badFrame

def chunkSize := 16384
def wireLimit := 1048576

structure Dictionary where
  ids : Std.HashMap Nat Nat := ∅
  edges : Nat := 0

structure Received where
  store : Store
  nodes : Array Nat := #[]
  edges : Nat := 0
  root : Nat := 0
  owned : Std.HashSet Nat := ∅

def receiveGraph (base : Store) (prior : Option Received) (data : ByteArray) : IO Received := do
  if data.size > wireLimit then badFrame
  let state ← match prior with
    | some r => pure r
    | none => do pure {store := ← base.scratch : Received}
  let pos ← IO.mkRef 0
  let count ← getVar data pos
  if count + state.nodes.size > 65536 then badFrame
  let mut nodes := state.nodes
  let mut edges := state.edges
  let mut owned := state.owned
  for _ in [:count] do
    if ← IO.checkCanceled then badFrame
    let size ← getVar data pos
    edges := edges + size
    if edges > 131072 then badFrame
    let mut rows := []
    for _ in [:size] do
      let some v := nodes[← getVar data pos]? | badFrame
      let some k := nodes[← getVar data pos]? | badFrame
      rows := (v,k) :: rows
    let h ← state.store.putRows rows
    nodes := nodes.push h
    owned := owned.insert h
  let some root := nodes[← getVar data pos]? | badFrame
  unless (← pos.get) == data.size do badFrame
  return {state with nodes,edges,root,owned}

def encodeGraph (s : Store) (root : Nat) (prior : Dictionary) :
    IO (Dictionary × ByteArray × Bool) := do
  let reset := prior.ids.size > 32768 || prior.edges > 65536
  let old : Dictionary := if reset then {} else prior
  let (ids,rows,edges) ← s.postorder root old.ids (some (65536-old.ids.size,131072-old.edges))
  let mut out := putVar .empty rows.size
  for pairs in rows do
    out := putVar out pairs.size
    for (v,k) in pairs do out := putVar (putVar out v) k
  out := putVar out ids[root]!
  if out.size > wireLimit then badFrame
  return (⟨ids,old.edges+edges⟩,out,reset)

end Wire

/-- Load the library in a local build view. Use copyFrom on the published
    root to persist just its reachable nodes, including any library parts. -/
def withLibrary (s : Store) : IO (Store × Nat) := do
  return ((← s.staging true).1,libraryRoot)

/-- A durable store writes children before parents. Reopening an installed
    library only needs its root. Scratch views should use withLibrary. -/
def ensureLibrary (s : Store) : IO Nat := do
  try
    discard (s.getRows libraryRoot)
    return libraryRoot
  catch e =>
    unless (match e with | .noFileOrDirectory .. => true | _ => false) ||
        e.toString.startsWith "unknown node " do throw e
  unless (← installStdlib s.putRows) == some libraryRoot do invalid "invalid stdlib"
  return libraryRoot

/-- Each job has its own staging area and reads from an immutable lock-free
    snapshot of the parent's staged/interned caches. Publish reachable results after join. -/
def scheduler (s : Store) (width : Nat := 4) (cancelled : BaseIO Bool := pure false) :
    Wasm.Scheduler IO Nat where
  width := width
  run args rows := do
    -- Snapshot mutable parent caches once so pure staged stores run lock-free;
    -- custom range wrappers (freeze = none, e.g. withImports) stay mutex-guarded.
    let base ← match s.freeze with
      | some f =>
        let frozen ← f
        pure {s with putRows := s.addressRows, loaded := frozen.loaded, range := frozen.range, interned := frozen.interned, freeze := none}
      | none =>
        let lock ← Std.Mutex.new ()
        let parent := {s with putRows := s.addressRows}
        pure {parent with
          loaded := parent.loaded.map fun (readCached : Nat → Option Nat → IO (Option (List (Nat × Nat)))) h k => lock.atomically do readCached h k
          range := fun h lo hi => lock.atomically do parent.range h lo hi
          interned := fun rs => lock.atomically do parent.interned rs }
    let check : IO Unit := do
      if (← IO.checkCanceled) || (← cancelled) then throw (IO.userError "query cancelled")
    let jobs ← rows.mapM fun (l,r) => IO.asTask do
      check
      let (view,retain) ← base.staging
      let access := {view.access with
        next := fun cur => do
          check
          view.access.next cur
        loaded := view.loaded.map fun (readCached : Nat → Option Nat → IO (Option (List (Nat × Nat)))) h k => do
          check
          readCached h k }
      let result ← IO.mkRef none
      discard <| Wasm.collectJob access view.put args l r (fun tag v => do
        result.set (some (tag,v))
        return false) (fun msg => throw (IO.userError msg))
      let some (tag,v) ← result.get | throw (IO.userError "missing job result")
      return (tag,v,retain v)
    let mut finished := []
    try
      for job in jobs do
        check
        -- Task.get releases the waiting worker's place in Lean's pool.
        let answer ← IO.ofExcept (← IO.wait job)
        check
        finished := answer :: finished
        if answer.1 != 0 then break
    finally
      for job in jobs do
        unless ← IO.hasFinished job do IO.cancel job
      for job in jobs do discard (IO.wait job)
    finished.reverse.mapM fun (tag,v,retain) => do
      retain s
      return (tag,v)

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
    return true) handler onMissing (some s.scheduler)
  found.get

/-- Share completed short scans inside one snapshot. A partial cursor never
    populates the table, and each consumer retains its own position. -/
private def memoRanges (s : Store) : IO Store := do
  let _ : Ord (Nat × Nat) := lexOrd
  let _ : Ord (Nat × Nat × Nat) := lexOrd
  let answers ← Std.Mutex.new (∅ : Std.TreeMap (Nat × Nat × Nat) (List (Nat × Nat × Nat)))
  return {s with freeze := none, range := fun h lo hi => do
    let key := (h,lo,hi)
    if let some rows ← answers.atomically (do pure ((← MonadState.get).get? key)) then
      let pending ← IO.mkRef rows
      return do
        let row :: tail ← pending.get | return none
        pending.set tail
        return some row
    let next ← s.range h lo hi
    let seen ← IO.mkRef (some ([] : List (Nat × Nat × Nat)))
    return do
      let result ← next
      if let some rows ← seen.get then
        match result with
        | some row => seen.set (if rows.length < 16 then some (row :: rows) else none)
        | none =>
          seen.set none
          answers.atomically do
            modify fun m => if m.size < 8192 then m.insert key rows.reverse else m
      return result }

/-- For partial functions such as lenses. Use Wasm.query to stream alternatives. -/
def query? (s : Store) (scope : Nat) (name : String) (input : Nat)
    (handler : Option (Nat → Nat → Nat → IO (Option Nat)) := none)
    (onMissing : Option (Nat → IO Unit) := none) : IO (Option Nat) := do
  let run := fun (view : Store) => do
    let program ← Wasm.resolve view.access view.put scope name
    optionalAnswer view (← view.putRows [(input,program)]) handler onMissing
  -- External callbacks may need to read intermediate nodes immediately.
  if handler.isSome || onMissing.isSome || s.loaded.isSome then return ← run s
  let (view,retain) ← (← s.memoRanges).staging
  let answer ← run view
  if let some root := answer then retain root s
  return answer

def named (s : Store) (fields : List (String × Nat)) : IO Nat := do
  s.putRows (← fields.mapM fun (name,v) => do return (v,← s.symbol name))

/-- Narrow a session without publishing its values or its restrictions.
    Return a read-only scratch view so writes cannot outlive this scope. -/
def confine (s : Store) (lib value : Nat) : IO Store := do
  let view ← s.scratch
  let modality ← Wasm.resolve view.access view.put lib "modality"
  let current := view.restrictions.headD (← view.put fZero)
  let input ← view.named [("current",current),("value",value),
    ("mode",← Wasm.resolve view.access view.put modality "session")]
  let some scope ← view.query? modality "restrict" input | invalid "missing modality scope"
  return {view with restrictions := scope :: view.restrictions.drop 1}

/-- One raw head per evaluation. Retain only the graph selected for publication. -/
def headGrant (base : Store) (branch : Nat) (writable := false) :
    IO (Store × (Nat → Nat → Nat → IO (Option Nat))) := do
  let (s,retain) ← base.staging
  let read ← s.symbol "head.read"
  let write ← s.symbol "head.compareExchange"
  let observed ← IO.mkRef (none : Option (Option Nat))
  let effect := fun cap (_ : Nat) value => do
    if cap == read then
      let prior ← base.head branch
      observed.set (some prior)
      return some (← s.named [("current",prior.getD (← s.put fZero))])
    if cap == write && writable then
      let some expected ← observed.get | throw (IO.userError "unobserved head")
      observed.set none
      retain value base
      unless ← base.compareExchange branch expected value do throw (IO.userError "head changed")
      return some value
    throw (IO.userError "ungranted capability")
  return (s,effect)

def runtimeGrants (s : Store) : List (String × (Nat → IO Nat)) := [
  ("clock.unixMs", fun _ => do s.symbol (toString (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val)),
  ("random.bytes32", fun _ => do Wasm.byteRecord s.access s.put (← IO.getRandomBytes 32)),
  ("crypto.sha256", fun value => do Wasm.byteRecord s.access s.put (← digest (← s.readByteRecord value)))]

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
private def editScope (store : Store) (lib : Nat)
    (step : Store → Nat → IO (Nat × Nat)) : IO Nat := do
  let journal ← store.symbol "graphlang.rewrites"
  repeat
    let (s,retain) ← store.staging true
    let run := fun name arg => do
      let some result ← s.query? lib name arg | invalid s!"missing {name} result"
      return result
    let tip ← store.head journal
    let scope ← match tip with
      | some head => run "state" head
      | none => s.putRows []
    let (edit,receipt) ← step s scope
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
        retain version store
        retain receipt store
        unless ← store.compareExchange journal tip version do continue
    retain receipt store
    return receipt
  throw (IO.userError "group publication interrupted")

def Group.call (g : Group) (operation : String) (input : Nat) : IO Nat := do
  let command ← Wasm.resolve g.store.access g.store.put g.actions operation
  g.store.editScope g.lib fun s scope => do
    let found ← IO.mkRef none
    discard <| Wasm.groupStep s.access s.put command g.term scope g.author input
      (fun v => do
        if (← found.get).isSome then invalid "ambiguous group result"
        found.set (some v)
        return true)
      (fun msg => throw (IO.userError msg)) (g.handler s)
    let some edit ← found.get | invalid "unresolved group command"
    return (edit, ← Wasm.resolve s.access s.put edit "receipt")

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
private partial def copyRows (s source : Store) (h : Nat) : IO Nat := do
  try
    discard <| s.range h 0 0
    return h
  catch e =>
    unless (match e with | .noFileOrDirectory .. => true | _ => false) || e.toString.startsWith "unknown node " do throw e
  let rows ← source.getRows h
  unless (← s.addressRows rows) == h do invalid "unverified source rows"
  for (v,k) in rows do
    discard (s.copyRows source v)
    discard (s.copyRows source k)
  s.putRows rows

def copyFrom (s source : Store) (h : Nat) : IO Nat := do
  source.checkTransfer h
  s.copyRows source h

/-- Apply the instance's pure edit to a fresh snapshot on each CAS attempt.
    The caller gets no read grant or predecessor. Only the resulting version
    leaves the local scratch view for its own durable store. -/
def updateHead (dest view : Store) (lib branch delta : Nat) : IO Unit := do
  let runtime ← Wasm.resolve view.access view.put lib "runtime"
  let emptyRoot ← view.put fZero
  discard (dest.copyFrom view branch)
  repeat
    if ← IO.checkCanceled then invalid "cancelled update"
    let prior ← dest.head branch
    let current ← match prior with
      | none => pure emptyRoot
      | some version => do
        let some state ← view.query? lib "state" version | invalid "invalid state"
        pure state
    let args ← view.named [("node",current),("after",delta)]
    let some next ← view.query? runtime "write" args | invalid "edit declined"
    let input ← view.named (("state",next) :: prior.toList.map (fun h => ("previous",h)))
    let publish := fun expected version => do
      discard (dest.copyRows view version)
      dest.compareExchange branch expected version
    if (← Wasm.publishVersion view.access view.put lib input publish).isSome then return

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

private def openssl (args : Array String) : IO Unit := do
  let result ← IO.Process.output { cmd := "openssl", args, stdin := .null }
  unless result.exitCode == 0 do throw (IO.userError "Ed25519 operation failed")

private def edHeader := (bytesOf? "302a300506032b6570032100").get!

private def edPublic (path : System.FilePath) : IO ByteArray := IO.FS.withTempDir fun dir => do
  let pub := dir / "public.der"
  openssl #["pkey","-in",path.toString,"-pubout","-outform","DER","-out",pub.toString]
  let data ← IO.FS.readBinFile pub
  unless data.size == edHeader.size+32 && data.extract 0 edHeader.size == edHeader do invalid "expected an Ed25519 key"
  return data.extract edHeader.size data.size

private def edSign (path : System.FilePath) (message : ByteArray) : IO ByteArray :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "message"
    let sig := dir / "signature"
    IO.FS.writeBinFile file message
    openssl #["pkeyutl","-rawin","-in",file.toString,"-sign","-inkey",path.toString,"-out",sig.toString]
    IO.FS.readBinFile sig

/-- Keep the signing key in a local capability closure, outside the graph. -/
def newSigner : IO (ByteArray × (ByteArray → IO ByteArray)) := IO.FS.withTempDir fun dir => do
  let path := dir / "key"
  openssl #["genpkey","-algorithm","ED25519","-out",path.toString]
  let privateBytes ← IO.FS.readBinFile path
  let publicKey ← edPublic path
  return (publicKey,fun message => IO.FS.withTempDir fun tmp => do
    IO.FS.writeBinFile (tmp / "key") privateBytes
    edSign (tmp / "key") message)

/-- Device-local signing and verification of graph nodes. Without a key the
    handler can only verify. Private key material never enters the graph. -/
def signatures (s : Store) (lib : Nat) (key : Option System.FilePath := none) :
    IO (Nat × (Store → Nat → Nat → Nat → IO (Option Nat))) := do
  let resolve := Wasm.resolve s.access s.put
  let replica ← resolve (← resolve lib "group") "replica"
  let sign ← resolve replica "sign"
  let verify ← resolve replica "verify"
  let author ← match key with
    | none => s.putRows []
    | some path => do Wasm.byteRecord s.access s.put (← edPublic path)
  return (author, fun view cap _ input => IO.FS.withTempDir fun dir => do
    let field := Wasm.resolve view.access view.put input
    let message ← if cap == sign then pure input else field "message"
    let payload := ("graphlang signed node\x00" ++ cid message).toUTF8
    if cap == sign then
      let some path := key | throw (IO.userError "missing device signing key")
      return some (← Wasm.byteRecord view.access view.put (← edSign path payload))
    unless cap == verify do throw (IO.userError "missing signature capability")
    let file := dir / "message"
    let sig := dir / "signature"
    IO.FS.writeBinFile file payload
    let args := #["pkeyutl","-rawin","-in",file.toString]
    let bytes := fun fieldName => do view.readByteRecord (← field fieldName)
    let publicKey ← bytes "author"
    let signature ← bytes "signature"
    unless publicKey.size == 32 && signature.size == 64 do invalid "invalid signature input"
    let pub := dir / "public.der"
    IO.FS.writeBinFile pub (edHeader ++ publicKey)
    IO.FS.writeBinFile sig signature
    openssl (args ++ #["-verify","-pubin","-keyform","DER","-inkey",pub.toString,"-sigfile",sig.toString])
    return some message)

def deviceGroup (s : Store) (lib term : Nat) (key : Option System.FilePath := none) : IO Group := do
  let (author,handler) ← s.signatures lib key
  s.group lib term author handler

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

def sha256Hex (text : String) : IO String := do
  digestHex text.toUTF8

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
    retain next d.store
    if ← d.store.compareExchange branchKey prior next then return next
  return 0

def bootstrapAdmin (d : Directory) (user : String) : IO Unit := do
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← d.programs s) "bootstrapAdmin")
    (fun s => do s.named [("user", ← s.symbol user)])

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

def grantSiteAccess (d : Directory) (owner app user : String) : IO Unit := do
  if (← d.read "app" (fun s => do pure [("app", ← s.symbol app)])).isNone then
    d.createApp owner app app
  d.grantApp owner app user

def revokeApp (d : Directory) (ownerUser appId targetUser : String) : IO Unit := do
  let epoch ← randomHex 16
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") "revokeApp")
    (fun s => do s.named [("epoch", ← s.symbol epoch), ("app", ← s.symbol appId), ("user", ← s.symbol targetUser)])
    (some ownerUser)

def hasMembership (d : Directory) (user appId : String) : IO Bool := do
  return (← d.read "membership" (fun s => do pure [("user", ← s.symbol user), ("app", ← s.symbol appId)])).isSome

def userByName (d : Directory) (username : String) : IO String := do
  let name ← normalizeUsername username
  let s ← d.store.scratch
  let publicUser ← s.query? (← d.programs s) "byName" (← s.named [
    ("scope",← d.root),("input",← s.named [("username",← s.symbol name)])])
  let some entry := publicUser | throw (IO.userError "Account request denied")
  s.readSymbol (← Wasm.resolve s.access s.put entry "user")

def resetPassword (d : Directory) (actor username password : String) : IO Unit := do
  let user ← d.userByName username
  let name ← normalizeUsername username
  if user == actor || password.length < 15 then throw (IO.userError "Account request denied")
  let some salt ← d.read "salt" (fun s => do pure [("username",← s.symbol name)])
    | throw (IO.userError "Account request denied")
  let verifier ← argon2idHex password (cid salt)
  discard <| d.edit
    (fun s => do Wasm.resolve s.access s.put (← Wasm.resolve s.access s.put (← d.programs s) "ports") "resetPassword")
    (fun s => do s.named [("user",← s.symbol user),("verifier",← s.symbol verifier),
      ("generation",← s.symbol (← randomHex 16))]) (some actor)

end Directory

/-- Native peer calls use the same bounded, address-free graph packet as a
    fresh WebSocket stream. Only the source can install a continuation. -/
def graphMedia := "application/vnd.graphlang"

private def portKey (s : Store) (domain path : String) (slot : Nat) : IO Nat := do
  s.named [("graph.port",slot),("domain",← s.symbol domain.toLower),("path",← s.symbol path)]

private def portEdit (store : Store) (lib port : Nat) (op : String) (actor : Nat) : IO Unit := do
  discard <| store.editScope lib fun s scope => do
    let program ← Wasm.resolve s.access s.put lib "transport"
    let args ← s.named [("scope",scope),("actor",actor),("port",port)]
    let some edit ← s.query? program op args | invalid "unavailable role"
    if edit == (← s.put fZero) then invalid "unavailable role"
    return (edit,← s.put fZero)

/-- Install a trusted handler for a group role and one host-owned head.
    Run on the durable store. Replacing the handler requires the previous mount. -/
def mountPort (s : Store) (lib : Nat) (domain path : String) (slot branch handler : Nat)
    (prior : Option Nat := none) : IO Nat := do
  let key ← s.portKey domain path slot
  let port ← s.named [("slot",slot),("branch",branch),("handler",handler)]
  unless (← s.head key) == prior do invalid "port changed"
  if prior.isNone then s.portEdit lib port "offer" (← s.put fZero)
  unless ← s.compareExchange key prior port do invalid "port changed"
  return port

/-- Authenticate before accepting the packet. Lease operations use the same
    rewrite journal as the group. Neither the branch nor the code is taken
    from the incoming graph. -/
def servePacket (store : Store) (domain path token : String) (body : ByteArray)
    (notify : Nat → IO Unit := fun _ => pure ()) : IO (Nat × ByteArray) := do
  let denied := (403,ByteArray.empty)
  let stale := (409,ByteArray.empty)
  let some id := Directory.decodeCredential? token | return denied
  if id.app.any (· != domain) then return denied
  let (base,lib) ← store.withLibrary
  let directory := base.directoryAuth lib
  let revision ← directory.root
  let site ← Wasm.resolve base.access base.put (← Wasm.resolve base.access base.put lib "directory") "site"
  let user ← base.symbol id.user
  let client ← base.symbol id.client
  let auth ← base.named [("user",user),("client",client),("app",← base.symbol domain),
    ("verifier",← base.symbol (← Directory.sha256Hex token))]
  let some _ ← base.query? site "check" (← base.named [("scope",revision),("input",auth)]) | return denied
  let packet ← Wire.receiveGraph base none body
  let s := packet.store
  let get := Wasm.resolve s.access s.put
  let key ← s.portKey domain path (← get packet.root "slot")
  let some port ← store.head key | return denied
  let branch ← get port "branch"
  let actor ← store.named [("user",← store.symbol id.user),("client",← store.symbol id.client),
    ("session",← store.symbol (hex (← IO.getRandomBytes 32)))]
  store.portEdit lib port "assume" actor
  try
    let expected ← store.head branch
    let version ← s.symbol (expected.map cid |>.getD "new")
    unless (← get packet.root "expected") == version do return stale
    let journal ← s.symbol "graphlang.rewrites"
    let some tip ← store.head journal | return denied
    let some scope ← s.query? lib "state" tip | return denied
    let args ← s.named [("scope",scope),("actor",actor),("term",← s.symbol path),("port",port),
      ("current",expected.getD (← s.put fZero)),("version",version),("request",packet.root)]
    let some answer ← s.query? (← get lib "transport") "run" args | return denied
    let reply ← get answer "reply"
    let (_,data,_) ← Wire.encodeGraph s reply {}
    let next ← s.access.fibre answer (← s.symbol "next")
    let guards := [(← s.symbol directory.branch,some revision),(key,some port),(journal,some tip)]
    match next with
    | [] =>
      for (key,prior) in (branch,expected)::guards do
        unless (← store.head key) == prior do return stale
    | [root] =>
      unless ← s.persistable root do return denied
      discard (store.copyRows s root)
      let publish ← store.publisher (← store.putRows [(root,branch)]) expected guards
      unless ← publish branch root do return stale
      notify branch
    | _ => return denied
    return (200,data)
  finally
    store.portEdit lib port "close" actor

/-- Submit a closed graph to a mounted role over HTTP. The native HTTPS
    adapter reads the bearer header from stdin, never from process arguments. -/
def submit (s : Store) (url token : String) (slot : Nat) (expected : Option Nat) (input : Nat) : IO Nat := do
  let loopback := (url.splitOn "/").take 3
  let localHTTP := match loopback with
    | ["http:","",authority] => match authority.splitOn ":" with
      | ["127.0.0.1",port] => port.toNat?.isSome && port.all Char.isDigit
      | ["127.0.0.1"] => true
      | _ => false
    | _ => false
  unless localHTTP || url.startsWith "https://" do invalid "use HTTPS or IPv4 loopback"
  unless (Directory.decodeCredential? token).isSome && token.all (fun c => c.isAlphanum || c == '.') do
    invalid "invalid credential"
  let view ← s.scratch
  let request ← view.named [("slot",slot),("expected",← view.symbol (expected.map cid |>.getD "new")),("input",input)]
  let (_,data,_) ← Wire.encodeGraph view request {}
  IO.FS.withTempDir fun dir => do
    let file := dir / "request"
    let reply := dir / "reply"
    IO.FS.writeBinFile file data
    let result ← IO.Process.output {cmd := "curl", args := #["-q","--silent","--noproxy","*","--globoff","--proto",
      if localHTTP then "=http" else "=https","--max-time","120","--max-filesize",toString Wire.wireLimit,
      "--header","@-","--header","Content-Type: " ++ graphMedia,"--header","Expect:",
      "--data-binary","@" ++ file.toString,"--output",reply.toString,"--write-out","%{response_code}",
      "--url",url]} (some ("Authorization: Bearer " ++ token ++ "\n"))
    unless result.exitCode == 0 do throw (IO.userError s!"graph transport failed ({result.exitCode})")
    unless result.stdout == "200" do throw (IO.userError s!"graph submission HTTP {result.stdout}")
    let answer ← Wire.receiveGraph s none (← IO.FS.readBinFile reply)
    s.copyFrom answer.store answer.root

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
  let routed := { s with loaded := none, freeze := none, range := fun h lo hi => do
    let owner := (← owners.get)[h]?
    let next ← (owner.getD s).range h lo hi
    return do
      let some row ← next | return none
      if let some source := owner then
        owners.modify fun m => (m.insert row.2.1 source).insert row.2.2 source
      return some row }
  let q ← (← routed.memoRanges).scratch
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
    source.checkTransfer root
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
    loaded := none
    freeze := none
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
  Wasm.encodeValue c.store.putRows c.index c.record c.paged c.symbol
    (fun text => c.encodeBytes t.string text.toUTF8) t.list t.integer t.named invalid value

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
  let text := fun v paged => do
    if !paged then return ← c.store.readSymbol v
    let some value := String.fromUTF8? (← c.readBytes v) | invalid "invalid UTF-8"
    pure value
  match ← Wasm.decodeValue c.store.access c.index t.string t.list t.integer t.named t.layout
      orderedItems text invalid h with
  | .str value => return .str value
  | .int value => return .int value
  | .seq items => return .seq items
  | .ctor name args => return .ctor name args

/-- Presentation metadata for a typed document. Event declarations contain
    names only. The reply supplies the corresponding public continuations. -/
structure Presentation where
  classes : Std.HashMap Nat String := ∅
  refs : Std.HashMap Nat String := ∅
  events : Array (String × String × String × Bool) := #[]
  css : String := ""
  values : Std.HashMap Nat Value := ∅

private def localName (name : String) := (name.splitOn ".").getLast?.getD ""

private def argument (fields : Array (String × Nat)) (key : String) : IO Nat := do
  let some (_,v) := fields.find? (·.1 == key) | invalid s!"missing {key}"
  pure v

-- Keep declaration order (including repeated properties and fallbacks).
-- A selector containing & is relative to the element's content-derived class.
private partial def sheet (read : Nat → IO Value) (selector : String) (h : Nat) : IO String := do
  let .seq rules ← read h | invalid "expected ordered style rules"
  let mut out := ""
  let mut declarations := ""
  for rule in rules do
    let v ← read rule
    let .ctor kind fields := v | do
      if !declarations.isEmpty then
        out := out ++ selector ++ "{" ++ declarations ++ "}\n"
        declarations := ""
      let .str css := v | invalid "expected a CSS rule"
      out := out ++ css ++ "\n"
      continue
    let get := argument fields
    let text := fun key => do
      let .str value ← read (← get key) | invalid "expected CSS text"
      pure value
    if localName kind == "declaration" then
      let prop ← text "property"
      let value ← text "value"
      unless !selector.isEmpty && !prop.isEmpty && prop.toList.all (fun c => c.isAlphanum || c == '-') &&
          !value.toList.any (fun c => "{};".contains c) do invalid "invalid CSS declaration"
      declarations := declarations ++ prop ++ ":" ++ value ++ ";"
      continue
    if !declarations.isEmpty then
      out := out ++ selector ++ "{" ++ declarations ++ "}\n"
      declarations := ""
    let children ← get "children"
    match localName kind with
    | "rule" =>
      let target := (← text "selector").replace "&" selector
      out := out ++ (← sheet read target children)
    | "media" | "supports" =>
      out := out ++ "@" ++ localName kind ++ " " ++ (← text "query") ++
        "{" ++ (← sheet read selector children) ++ "}\n"
    | "keyframes" =>
      out := out ++ "@keyframes " ++ (← text "name") ++ "{" ++ (← sheet read "" children) ++ "}\n"
    | _ => invalid "unknown CSS rule"
  if !declarations.isEmpty then out := out ++ selector ++ "{" ++ declarations ++ "}\n"
  return out

def presentation (c : Codec) (root : Nat) : IO Presentation := do
  let memo ← IO.mkRef (∅ : Std.HashMap Nat Value)
  let read := fun h => do
    if let some v := (← memo.get)[h]? then return v
    let v ← c.decode h
    memo.modify (·.insert h v)
    return v
  let text := fun h => do
    let .str value ← read h | invalid "expected a name"
    pure value
  let mut page : Presentation := {}
  let mut cssParts : Array String := #[]
  let mut styles : Std.HashMap Nat String := ∅
  let mut refs : Std.HashSet String := ∅
  let mut todo := [root]
  while let h :: tail := todo do
    todo := tail
    match ← read h with
    | .seq items => for item in items.reverse do todo := item :: todo
    | .ctor name fields =>
      let opt := fun key => (fields.find? (·.1 == key)).map Prod.snd
      if let some children := opt "children" then todo := children :: todo
      if localName name != "element" then continue
      if let some style := opt "style" then
        unless styles.contains style do
          let cls := "gl-" ++ ((String.ofList (Nat.toDigits 16 style)).take 24).toString
          let css ← sheet read ("." ++ cls) style
          if css.toLower.contains "</style" || css.contains '\x00' then invalid "invalid stylesheet"
          styles := styles.insert style cls
          cssParts := cssParts.push css
        page := {page with classes := page.classes.insert h styles[style]!}
      let some ref := opt "ref" | do
        if (opt "events").isSome then invalid "events require a DOM reference"
        continue
      let key ← text ref
      if key.isEmpty || refs.contains key || !key.toList.all (fun ch => ch.isAlphanum || "-_.".contains ch) then
        invalid "invalid or duplicate DOM reference"
      refs := refs.insert key
      page := {page with refs := page.refs.insert h key}
      if let some events := opt "events" then
        let .seq items ← read events | invalid "expected event list"
        for item in items do
          let .ctor kind args ← read item | invalid "expected event binding"
          unless ["on","prevent"].contains (localName kind) do invalid "unknown event binding"
          let event ← text (← argument args "name")
          let handler ← text (← argument args "handler")
          page := {page with events := page.events.push (key,event,handler,localName kind == "prevent")}
    | _ => pure ()
  return {page with css := String.join cssParts.toList, values := ← memo.get}

/-- Single-pass HTML text/attribute escaper (zero allocation when clean). -/
private def escapeHtml (v : String) : String := Id.run do
  let bytes := v.toUTF8
  let mut needsEscape := false
  for b in bytes do
    if b == 38 || b == 60 || b == 62 || b == 34 then
      needsEscape := true
      break
  if !needsEscape then return v
  let mut out := ByteArray.emptyWithCapacity (bytes.size + 16)
  for b in bytes do
    match b with
    | 38 => out := out ++ "&amp;".toUTF8
    | 60 => out := out ++ "&lt;".toUTF8
    | 62 => out := out ++ "&gt;".toUTF8
    | 34 => out := out ++ "&quot;".toUTF8
    | _ => out := out.push b
  return String.fromUTF8! out

/-- Serialize a typed value in document order. The sink can apply backpressure.
    Constructor names may be qualified by the source document schema. -/
def writeBody (c : Codec) (root : Nat) (html : Bool) (page : Presentation)
    (resources : String) (emit : ByteArray → IO Unit) : IO Unit := do
  let memo ← IO.mkRef page.values
  let mut extra := resources.toUTF8
  let read := fun h => do
    if let some value := (← memo.get)[h]? then return value
    let value ← c.decode h
    memo.modify (·.insert h value)
    return value
  let text := fun h => do
    let .str value ← read h | invalid "expected text"
    pure value
  let list := fun h => do
    let .seq items ← read h | invalid "expected a list"
    pure items
  let short := localName
  let arg := argument
  let valid := fun (name : String) => !name.isEmpty && name.toList.all fun ch =>
    ch.isAlphanum || "-_.:".contains ch
  let escape := escapeHtml
  let mut todo : List (Nat ⊕ String) := [.inl root]
  let mut buffer := ByteArray.empty
  while let item :: rest := todo do
    todo := rest
    match item with
    | .inr closing => buffer := buffer ++ closing.toUTF8
    | .inl h =>
      match ← read h with
      | .str v => buffer := buffer ++ (if html then escape v else v).toUTF8
      | .int v => buffer := buffer ++ (toString v).toUTF8
      | .seq children =>
        for child in children.reverse do todo := .inl child :: todo
      | .ctor name fields =>
        unless html do invalid "expected a text body"
        let get := arg fields
        match short name with
        | "Document" | "mk" => todo := .inl (← get "children") :: todo
        | "text" => buffer := buffer ++ (escape (← text (← get "value"))).toUTF8
        | "comment" =>
          let v ← text (← get "value")
          if v.contains "--" || v.endsWith "-" || v.startsWith ">" || v.startsWith "->" then invalid "invalid comment"
          buffer := buffer ++ ("<!--" ++ v ++ "-->").toUTF8
        | "doctype" =>
          let v := (← text (← get "value")).trimAscii.toString
          unless v.toLower == "html" do invalid "expected HTML doctype"
          buffer := buffer ++ "<!DOCTYPE html>".toUTF8
        | "element" =>
          let tag ← text (← get "name")
          unless valid tag && tag.toList.head?.any Char.isAlpha do invalid "invalid element"
          let lower := tag.toLower
          if lower != "html" && lower != "head" && !extra.isEmpty then
            buffer := buffer ++ extra
            extra := .empty
          let mut start := "<" ++ tag
          if let some key := page.refs[h]? then start := start ++ " data-gl-ref=\"" ++ key ++ "\""
          let mut cls := page.classes[h]?
          for attr in ← list (← get "attributes") do
            let .ctor _ args ← read attr | invalid "expected attribute"
            let key ← text (← arg args "name")
            unless valid key && !key.toLower.startsWith "data-gl-" do invalid "invalid attribute"
            start := start ++ " " ++ key
            let .ctor opt values ← read (← arg args "value") | invalid "expected optional attribute"
            let mut value ← match short opt with
              | "none" => pure none
              | "some" => do pure (some (← text (← arg values "val")))
              | _ => invalid "invalid optional attribute"
            if key.toLower == "class" then
              if let some name := cls then
                value := some ((value.map (· ++ " ")).getD "" ++ name)
                cls := none
            if let some v := value then start := start ++ "=\"" ++ escape v ++ "\""
          if let some name := cls then start := start ++ " class=\"" ++ name ++ "\""
          buffer := buffer ++ (start ++ ">").toUTF8
          if lower == "head" then
            buffer := buffer ++ extra
            extra := .empty
          let children ← list (← get "children")
          if ["area","base","br","col","embed","hr","img","input","link","meta","param","source","track","wbr"].contains lower then
            unless children.isEmpty do invalid "void element has children"
          else
            todo := .inr ("</" ++ tag ++ ">") :: todo
            if ["style","script"].contains lower then
              let mut raw := ""
              for child in children do
                let .ctor kind args ← read child | invalid "expected raw text"
                unless short kind == "text" do invalid "expected raw text"
                raw := raw ++ (← text (← arg args "value"))
              if raw.toLower.contains ("</" ++ lower) then invalid "unexpected closing tag"
              buffer := buffer ++ raw.toUTF8
            else
              for child in children.reverse do todo := .inl child :: todo
        | _ => invalid "unknown HTML node"
    if buffer.size ≥ 16384 then
      emit buffer
      buffer := .empty
  unless buffer.isEmpty do emit buffer

end Codec

end Store
end Graphlang
