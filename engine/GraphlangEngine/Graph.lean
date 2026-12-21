import GraphlangEngine.Log
import Graphlang.Mesh.Read
import Graphlang.Mesh.Canon
import Graphlang.Mesh.Cid
import Graphlang.Mesh.Persist
import Graphlang.Mesh.Unfold
import Graphlang.Store.Value
import Leancrypto.Codec.Hex
import Std.Sync.Mutex

/-!
# Persistence, as a capability, and the graph that answers it

What is kept is nodes at places: a scope, and a key that is itself a node. `Handler` is the
capability to keep them. Everything an instance keeps, for itself or for others, it keeps
through one of these and nothing else.

`graph` answers it with a log of nodes. A node is stored as its rows, each a pair of
references to the nodes it joins, and is found by the hash of those rows, which is its
identity (`Mesh/Cid`): there are no literals and no other kind of record. A node is stored
once however often it is used. What is kept is one node too: a scope under its name, and
in a scope each value under its key. A version is a node of that state, who made it, why,
and the version before, and a version's id is its identity. A set is the rows of its
members, each under a key made of it (`memberKey`).

A commit is made against the version it was written for and lands on another: the current
version, or the end of a line of commits that the current version has not moved to (an
open transaction). Each place it writes is merged on its own, by `Mesh.Persist.mergeOne`.
If the place has not changed since the version the commit was written for, the write
stands. If it already holds what the commit writes, there is nothing to do. Otherwise the
commit is refused as a conflict.
-/

namespace Graphlang.Persist
open PuddingDB PuddingDB.Log Fos.Core.Finite Graphlang.Mesh

abbrev Place := Graphlang.Mesh.Persist.Place
abbrev Write := Graphlang.Mesh.Persist.Write

instance : Inhabited FNode := ⟨fZero⟩

/-- Keep a node under a name. -/
def put (scope name : String) (n : FNode) : Write := ⟨⟨scope, Read.ofStr name⟩, some n⟩
/-- Keep nothing under a name. -/
def drop (scope name : String) : Write := ⟨⟨scope, Read.ofStr name⟩, none⟩
/-- The key a member of a set stands under: made of the member, so that no two members
share one and none is taken for a name. -/
def memberKey (member : FNode) : FNode := Data.tagged 9 member
/-- Add a member to a scope's set. -/
def add (scope : String) (member : FNode) : Write := ⟨⟨scope, memberKey member⟩, some member⟩
def remove (scope : String) (member : FNode) : Write := ⟨⟨scope, memberKey member⟩, none⟩

/-- The project's name, where something kept or shown has to carry it: the scopes an
instance keeps for itself, the folder its graphs are in, the author of its own commits.
It is written here and nowhere else in what runs. -/
def projectName := "graphlang"

/-- A scope an instance keeps for itself. -/
def ownScope (name : String) : String := projectName ++ "." ++ name

def isOwnScope (scope : String) : Bool := scope.startsWith (projectName ++ ".")

def emptyId := String.ofList (List.replicate 64 '0')

def hexId (h : Merkle.Hash) : String := Leancrypto.Codec.Hex.encodeString (Merkle.putHash .empty h)

def hashOfId (id : String) : Option Merkle.Hash :=
  if id.length != 64 then none
  else id.foldl (init := some 0) fun acc c =>
    acc.bind fun n =>
      if c.isDigit then some (n * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10))
      else none

/-- One version of what is kept. The empty version, before any commit, is at 0. -/
structure Version where
  offset : Nat
  id : String
  deriving BEq, Inhabited

def Version.empty : Version := ⟨0, emptyId⟩

/-- A commit: writes made against the version `base`. With `strict`, it lands only if
nothing has been committed since. -/
structure Transaction where
  base : String
  message : String
  writes : List Write
  strict : Bool := false

inductive Rejection where
  | unknownBase
  | invalid (message : String)
  | conflict (head : String) (scopes : Array String)

structure Info where
  author : String
  message : String
  previous : String

/-- A node as it is met on a walk: written out if it is text or a whole number in range,
and otherwise named by its identity, without reading what is under it. -/
inductive Met where
  | literal (kind : Merkle.Kind) (text : String)
  | node (id : Merkle.Hash)

/-- A direct file cursor into the content-addressed graph log: either an inline small atom
or a byte offset in the log file, paired with its content hash (`Mesh/Cid`). -/
structure Cursor where
  link : PuddingDB.Log.Link
  hash : Merkle.Hash
  deriving BEq, Inhabited

def Cursor.offset? (c : Cursor) : Option Nat :=
  match c.link with
  | .at o => some o
  | .atom _ => none

/-- One lazily inspected record at a file cursor, without descending into children or
loading the full body of large packed atoms. -/
inductive CursorEntry where
  | atom (kind : Merkle.Kind) (byteLength : Nat) (inline : Option String)
  | node (edges : List (Cursor × Cursor))
  deriving Inhabited

/-- The capability. -/
structure Handler where
  head : IO Version
  find? : String → IO (Option Version)
  info : Version → IO (Option Info)
  scopes : Version → IO (List String)
  /-- Every row of a scope: key, then value. -/
  rows : Version → String → IO (List (FNode × FNode))
  held : Version → Place → IO (Option FNode)
  /-- What identifies a scope's contents in a version: its identity, or 0 if it holds nothing. -/
  mark : Version → String → IO Merkle.Hash
  /-- Everything that differs between two versions, as writes against the first. -/
  net : Version → Version → IO (List Write)
  /-- Walk keys down from a version's own node, which holds its `state`, the version
  `previous` to it, and who made it and why. The rows there, each value and key as it is
  met; none if a key leads nowhere. Only what is walked is read. -/
  walk : Version → List FNode → IO (Option (Option Met × List (Met × Met)))
  /-- Make a commit. It lands on the current version, which moves to it, or with `on` at
  the end of that line, which the current version does not move to. `extra` is written
  with it whatever the merge, and takes no part in it. With `dry` nothing is written. -/
  commit : (author : String) → Transaction → (on : Option String) → (extra : List Write) →
    (dry : Bool) → IO (Except Rejection Version)
  /-- Resolve the exact file cursor of a value at `place` via O(log₁₆ N) trie lookup
  without materializing its subtree. -/
  cursorOf : Version → Place → IO (Option Cursor) := fun _ _ => pure none
  /-- Resolve the exact file cursor of any node by its CID via O(1) positional `.index`
  lookup (no whole-file scan). -/
  locate : Merkle.Hash → IO (Option Cursor) := fun _ => pure none
  /-- Inspect only the single record at `cursor` without descending into children or reading
  the payload of large packed atoms. -/
  readAt : Cursor → IO (Option CursorEntry) := fun _ => pure none
  /-- Stream a UTF-8 byte slice `[start, start + len)` directly from a packed atom cursor. -/
  readSlice : Cursor → (start len : Nat) → IO (Option (Merkle.Kind × Nat × String)) := fun _ _ _ => pure none
  /-- Follow one key (flat or radix-16 trie) from a cursor on disk without materializing siblings. -/
  lookupAt : Cursor → Merkle.Hash → IO (Option Cursor) := fun _ _ => pure none
  /-- Direct `(keyCursor, valCursor)` entries of a scope in `v`, without materializing values. -/
  scopeCursors : Version → String → IO (List (Cursor × Cursor)) := fun _ _ => pure []
  /-- Start a lazy scan without enumerating all leaves. -/
  scopeRoot : Version → String → IO (Option Cursor) := fun _ _ => pure none
  /-- Candidate posting tries. None means this version needs a full scan. -/
  postings : Version → String → List Merkle.Hash → IO (Option (List Cursor)) :=
    fun _ _ _ => pure none
  /-- Materialize a single cursor on demand. -/
  materialize : Cursor → IO FNode := fun _ => pure fZero
  /-- Evaluate a term directly over disk cursors (`Graph.asNodes` + `Unfold.evalModal`),
  fetching ONLY the requested `(refPath, scopeKey)` bindings from the trie on disk and
  skipping packed literals without unfolding them. -/
  evalCursor : Version → (scope : String) → (bindings : List (List String × String)) →
    EvalMode → (linear affine : List FNode) → (term : FNode) → (fuel : Nat) →
    IO (Unfold.ModalResult FNode) := fun _ _ _ _ _ _ _ _ => pure Unfold.ModalResult.rejectedByConstraints

/-! ### Reading a version through the capability -/

def Handler.at? (h : Handler) (v : Version) (scope name : String) : IO (Option FNode) :=
  h.held v ⟨scope, Read.ofStr name⟩

/-- The rows of a scope that are under names, in name order. -/
def Handler.named (h : Handler) (v : Version) (scope : String) (pre : String := "") :
    IO (List (String × FNode)) := do
  let found := (← h.rows v scope).filterMap fun (k, n) =>
    (Read.str? k).bind fun name => if name.startsWith pre then some (name, n) else none
  return (found.toArray.qsort fun a b => a.1 < b.1).toList

/-- The members of a scope's set. -/
def Handler.members (h : Handler) (v : Version) (scope : String) : IO (List FNode) :=
  return (← h.rows v scope).filterMap fun (k, n) => (Read.untag 9 k).map fun _ => n

/-- What is under each name of a scope now. -/
def Handler.under (h : Handler) (scope : String) : IO (List (String × FNode)) := do
  h.named (← h.head) scope

/-- Write to the current version, whatever it is. -/
def Handler.keep (h : Handler) (message : String) (writes : List Write) : IO Unit := do
  if writes.isEmpty then return
  let head ← h.head
  match ← h.commit projectName { base := head.id, message, writes := [] } none writes false with
  | .ok _ => return
  | .error _ => throw (IO.userError "could not keep instance state")

/-! ### The store's records as nodes

A record of the query languages (`Store/Value`) is data, and so a node: text, a whole
number, a list, or a constructor's name over its named arguments. -/

partial def ofValue : Value → FNode
  | .str s => Read.ofStr s
  | .int i => Read.ofInt i
  | .seq items => Read.ofItems (items.toList.map ofValue)
  | .ctor "Bool.true" #[] => Read.ofBool true
  | .ctor "Bool.false" #[] => Read.ofBool false
  | .ctor name args => Read.obj [(name, Read.obj (args.toList.map fun (k, v) => (k, ofValue v)))]

partial def toValue? (n : FNode) : Option Value :=
  if let some s := Read.str? n then some (.str s)
  else if let some i := Read.int? n then some (.int i)
  else if let some b := Read.bool? n then some (.ctor (if b then "Bool.true" else "Bool.false") #[])
  else if let some items := Read.items? n then (items.mapM toValue?).map fun xs => .seq xs.toArray
  else match Read.fields? n with
    | some [(name, inner)] => do
      let args ← (← Read.fields? inner).mapM fun (k, v) => (toValue? v).map (k, ·)
      some (Value.make name args.toArray)
    | _ => none

/-! ### The graph -/

mutual
  private def hashNode : FNode → UInt64
    | .mk rows => hashRows rows
  private def hashRows : FRowList → UInt64
    | .nil => 7
    | .cons l r rest => mixHash (mixHash (hashNode l) (hashNode r)) (hashRows rest)
end

instance : Hashable FNode := ⟨hashNode⟩

/-- What is remembered between one use of a graph and the next. -/
structure Caches where
  /-- Where each node written is. Kept only once what was written is permanent. -/
  written : Std.HashMap FNode Stored := {}
  /-- The node at each place read. -/
  seen : Std.HashMap Nat FNode := {}
  /-- The identity of each name looked for. -/
  names : Std.HashMap String Merkle.Hash := {}
  /-- Whether what was written in this use has been made permanent. -/
  permanent : Bool := false

structure Graph where
  log : Log

/-- One use of a graph: the caches are held here and nowhere else while it runs, so that
they are changed in place. -/
abbrev GM := StateT Caches IO

namespace Graph

/-- Hash function for packed literals in a graph log: preserves the exact canonical `Mesh/Cid`
identity of the expanded row node (`Cid.atomCid_literal?`). -/
def graphAtomHash (a : Merkle.Atom) : Merkle.Hash :=
  (Cid.atomCid a).getD (Merkle.atomHash a)

/-- Store a node: strings and 64-bit integers are stored as packed literal atoms with their
exact `Mesh/Cid` identity (`Cid.atomCid_literal?`); all other nodes are stored as their rows. -/
partial def put (g : Graph) (n : FNode) : GM Stored := do
  if let some s := (← getThe Caches).written[n]? then return s
  let s ← match Cid.literal? n with
    | some a => g.log.putAtom a
    | none =>
      let edges ← (fRows n).mapM fun (l, r) => do return (← g.put r, ← g.put l)
      g.log.putNode edges
  modify fun c => { c with written := (if c.written.size > 200000 then {} else c.written).insert n s }
  return s

/-- Rows in the order of the one form, given that each row's nodes are in theirs. -/
private def ordered (rows : List (FNode × FNode)) : List (FNode × FNode) :=
  rows.mergeSort fun a b => decide (¬ Canon.rowOrder.lt b a)

private def decodeAtom (a : Merkle.Atom) : IO FNode := do
  let some n := Cid.ofLiteral a | throw (IO.userError s!"damaged graph: invalid literal atom '{a.text}'")
  return n

partial def get (g : Graph) (link : Link) : GM FNode := do
  match link with
  | .atom a => decodeAtom a
  | .at offset =>
    if let some n := (← getThe Caches).seen[offset]? then return n
    let n ← match ← g.log.entry offset with
      | .atom a => decodeAtom a
      | .node node =>
        let rows ← node.edges.mapM fun (name, child) => do
          return (← g.get child, ← g.get name)
        pure (ofFRows (ordered rows))
    modify fun c => { c with seen := (if c.seen.size > 200000 then {} else c.seen).insert offset n }
    return n

/-- Lazily unfold a packed literal atom into its canonical top-level `(key, value)` row pair(s)
only when something explicitly inspects its rows (e.g. `Unfold.steps` descending into characters).
Note that the children (`encStr s`/`encInt i` and `kind 3`/`kind 2`) are not scalars themselves,
so `g.put` stores their row representations with no recursion back into `putAtom`. -/
private def unfoldAtomEdges (g : Graph) (a : Merkle.Atom) : GM (List (Stored × Stored)) := do
  let n ← decodeAtom a
  (fRows n).mapM fun (l, r) => do return (← g.put r, ← g.put l)

/-- A stored node's rows as they are stored: key, then value. Packed literals unfold lazily
on demand when their rows are asked for. -/
def edges (g : Graph) (s : Option Stored) : GM (List (Stored × Stored)) := do
  match s with
  | none => return []
  | some ⟨.atom a, _⟩ => g.unfoldAtomEdges a
  | some ⟨.at offset, _⟩ =>
    match ← g.log.entry offset with
    | .node node => node.edges.mapM fun (k, v) => do return (← g.log.stored k, ← g.log.stored v)
    | .atom a => g.unfoldAtomEdges a

/-- The graph as what an evaluator over references asks (`Mesh/Unfold`): a reference is a
stored node, its rows are read when asked for (lazily unfolding packed literals if descended
into), and a node made is written, and forgotten unless something permanent comes to hold it. -/
def asNodes (g : Graph) : Unfold.Nodes GM Stored where
  rows s := do return (← g.edges (some s)).map fun (k, v) => (v, k)
  ofRows rows := g.log.putNode (rows.map fun (l, r) => (r, l))

def field (g : Graph) (s : Option Stored) (key : Merkle.Hash) : GM (Option Stored) := do
  match s with
  | none => return none
  | some ⟨.atom a, _⟩ =>
    return ((← g.unfoldAtomEdges a).find? (·.1.hash == key)).map (·.2)
  | some ⟨.at offset, _⟩ =>
    match ← g.log.entry offset with
    | .node node =>
      for (k, v) in node.edges do
        if (← g.log.hash k) == key then
          return some (← g.log.stored v)
      return none
    | .atom a =>
      return ((← g.unfoldAtomEdges a).find? (·.1.hash == key)).map (·.2)

def name (g : Graph) (text : String) : GM Stored := g.log.putAtom ⟨.str, text⟩

/-- A name's identity, without storing it or allocating `FNode`s (`Cid.cidStr_eq_fast`). -/
def nameId (g : Graph) (text : String) : GM Merkle.Hash := do
  if let some h := (← getThe Caches).names[text]? then return h
  let h := Cid.cidStr text
  modify fun c => { c with names := c.names.insert text h }
  return h

def commitOf (g : Graph) (v : Version) : GM (Option Stored) :=
  if v.offset == 0 then return none else some <$> g.log.stored (.at v.offset)

def stateOf (g : Graph) (v : Version) : GM (Option Stored) := do
  g.field (← g.commitOf v) (← g.nameId "state")

def scopeOf (g : Graph) (v : Version) (scope : String) : GM (Option Stored) := do
  g.field (← g.stateOf v) (← g.nameId scope)

/-! ### Radix-16 hash-trie scopes (pure ordinary nodes, `O(log₁₆ N)` point reads & commits)

Small scopes (`≤ trieLeafMax` entries) stay flat leaves; larger scopes shard automatically
into a radix-16 trie tagged with `trieTagNode = Data.kind 10` (disjoint from all user keys,
strings, integers, and `memberKey`), whose children are keyed by `Data.pos nibble` (`0..15`). -/

private def trieLeafMax : Nat := 16
private def trieMaxDepth : Nat := 60
private def trieTagNode : FNode := Data.kind 10
private def trieTagHash : Merkle.Hash := Cid.cid trieTagNode
private def nibbleKey (b : Nat) : FNode := Data.pos b
private def nibbleHash (b : Nat) : Merkle.Hash := Cid.idOfPos b
private def nibbleAt (h : Merkle.Hash) (depth : Nat) : Nat := (h >>> (depth * 4)) % 16

private def trieBranch? (g : Graph) (s : Option Stored) : GM (Option Stored) := do
  let some ⟨.at offset, _⟩ := s | return none
  match ← g.log.entry offset with
  | .node node =>
    match node.edges with
    | [(k, v)] =>
      if (← g.log.hash k) == trieTagHash then
        return some (← g.log.stored v)
      else return none
    | _ => return none
  | .atom _ => return none

partial def trieGet (g : Graph) (node : Option Stored) (key : Merkle.Hash) (depth : Nat := 0) :
    GM (Option Stored) := do
  if node.isNone then return none
  if let some children ← g.trieBranch? node then
    let child ← g.field (some children) (nibbleHash (nibbleAt key depth))
    g.trieGet child key (depth + 1)
  else
    g.field node key

partial def trieEntries (g : Graph) (node : Option Stored) : GM (List (Stored × Stored)) := do
  if node.isNone then return []
  if let some children ← g.trieBranch? node then
    let mut acc : List (Stored × Stored) := []
    for (_, child) in ← g.edges (some children) do
      acc := acc ++ (← g.trieEntries (some child))
    return acc
  else
    g.edges node

private def mkTrieBranch (g : Graph) (childEdges : List (Stored × Stored)) : GM (Option Stored) := do
  if childEdges.isEmpty then return none
  if let [(_, onlyChild)] := childEdges then
    if (← g.trieBranch? (some onlyChild)).isNone then
      return some onlyChild
  let childrenNode ← g.log.putNode childEdges
  let tag ← g.put trieTagNode
  return some (← g.log.putNode [(tag, childrenNode)])

private partial def trieFromRows (g : Graph) (rows : List (Stored × Stored)) (depth : Nat) :
    GM (Option Stored) := do
  if rows.isEmpty then return none
  if rows.length ≤ trieLeafMax || depth ≥ trieMaxDepth then
    return some (← g.log.putNode rows)
  let mut buckets : Array (List (Stored × Stored)) := Array.replicate 16 []
  for r in rows do
    let b := nibbleAt r.1.hash depth
    buckets := buckets.set! b (r :: buckets[b]!)
  let mut childEdges : List (Stored × Stored) := []
  for b in [0:16] do
    let rs := buckets[b]!
    unless rs.isEmpty do
      if let some child ← g.trieFromRows rs (depth + 1) then
        let bk ← g.put (nibbleKey b)
        childEdges := (bk, child) :: childEdges
  g.mkTrieBranch childEdges

partial def trieSet (g : Graph) (node : Option Stored) (k : Stored) (v : Option Stored)
    (depth : Nat := 0) : GM (Option Stored) := do
  if let some children ← g.trieBranch? node then
    let b := nibbleAt k.hash depth
    let bh := nibbleHash b
    let mut childEdges ← g.edges (some children)
    let oldChild := (childEdges.find? (·.1.hash == bh)).map (·.2)
    let newChild ← g.trieSet oldChild k v (depth + 1)
    childEdges := childEdges.filter (·.1.hash != bh)
    if let some c := newChild then
      let bk ← g.put (nibbleKey b)
      childEdges := (bk, c) :: childEdges
    g.mkTrieBranch childEdges
  else
    let mut rows ← g.edges node
    rows := rows.filter (·.1.hash != k.hash)
    if let some val := v then rows := (k, val) :: rows
    if rows.isEmpty then return none
    if rows.length ≤ trieLeafMax || depth ≥ trieMaxDepth then
      let older := match node with | some ⟨.at o, _⟩ => some o | _ => none
      return some (← g.log.putNode rows older)
    else
      g.trieFromRows rows depth

private partial def trieDiff (g : Graph) (scope : String) (oldNode newNode : Option Stored) :
    GM (List Write) := do
  if oldNode.map (·.hash) == newNode.map (·.hash) then return []
  match ← g.trieBranch? oldNode, ← g.trieBranch? newNode with
  | some oldCh, some newCh =>
    let oldEdges ← g.edges (some oldCh)
    let newEdges ← g.edges (some newCh)
    let allKeys := oldEdges.map (·.1.hash) ++
      (newEdges.filter fun a => !oldEdges.any (·.1.hash == a.1.hash)).map (·.1.hash)
    let mut out : List Write := []
    for kh in allKeys do
      let oc := (oldEdges.find? (·.1.hash == kh)).map (·.2)
      let nc := (newEdges.find? (·.1.hash == kh)).map (·.2)
      out := out ++ (← g.trieDiff scope oc nc)
    return out
  | _, _ =>
    let was ← g.trieEntries oldNode
    let is ← g.trieEntries newNode
    let mut out : List Write := []
    for (k, v) in is do
      unless was.any (fun r => r.1.hash == k.hash && r.2.hash == v.hash) do
        out := out ++ [⟨⟨scope, ← g.get k.link⟩, some (← g.get v.link)⟩]
    for (k, _) in was do
      unless is.any (fun r => r.1.hash == k.hash) do
        out := out ++ [⟨⟨scope, ← g.get k.link⟩, none⟩]
    return out

def heldAt (g : Graph) (v : Version) (scope : String) (key : Merkle.Hash) : GM (Option Stored) := do
  g.trieGet (← g.scopeOf v scope) key

def text (g : Graph) (s : Option Stored) : GM (Option String) := do
  let some s := s | return none
  if let some ⟨.str, t⟩ ← g.log.atom? s.link then return some t
  return Read.str? (← g.get s.link)

def head (g : Graph) : GM Version := do
  let tip ← g.log.tip
  return if tip.commit == 0 then .empty else ⟨tip.commit, hexId tip.hash⟩

def find? (g : Graph) (id : String) : GM (Option Version) := do
  if id == emptyId then return some .empty
  let some h := hashOfId id | return none
  let some offset ← g.log.find? h | return none
  -- Only a version has a state.
  if (← g.stateOf ⟨offset, id⟩).isNone then return none
  return some ⟨offset, id⟩

/-! Secondary indexes are derived commit metadata. Each scope has a trie keyed by
constructor names and singleton field/value nodes. Each posting is itself a trie of
the original places and values. Indexing roots preserves shared descendants on deletion.
The normal query checks every candidate, including nested and live records. -/

private def rawEdges (g : Graph) (s : Stored) : GM (List (Stored × Stored)) := do
  let .at off := s.link | return []
  if (← g.log.atomHeader? off).isSome then return []
  g.edges (some s)

private def stringKey (g : Graph) (s : Stored) : GM Bool := do
  match s.link with
  | .atom a => return a.kind == .str
  | .at off => return (← g.log.atomHeader? off).any (·.1 == .str)

private def indexKeys (g : Graph) (key value : Stored) : GM (List Stored) := do
  let root ← if ← g.stringKey key then do
      let some (_, target) := (← g.rawEdges value).find? (·.1.hash == Cid.cidStr "value")
        | return []
      pure target
    else do
      let [(tag, _)] ← g.rawEdges key | return []
      unless tag.hash == Cid.cid (Data.kind 9) do return []
      pure value
  let mut seen : Std.HashSet Merkle.Hash := {}
  let mut keys : Std.HashMap Merkle.Hash Stored := {}
  let mut todo := [root]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n.hash then continue
    seen := seen.insert n.hash
    if n.hash == Cid.cid (Read.ofBool true) || n.hash == Cid.cid (Read.ofBool false) then
      let name ← g.name (if n.hash == Cid.cid (Read.ofBool true) then "Bool.true" else "Bool.false")
      keys := keys.insert name.hash name
      continue
    let es ← g.rawEdges n
    if let [(name, fields)] := es then
      if ← g.stringKey name then
        keys := keys.insert name.hash name
        for (field, child) in ← g.rawEdges fields do
          let pair ← g.log.putNode [(field, child)]
          keys := keys.insert pair.hash pair
          todo := child :: todo
        continue
    for (_, child) in es do todo := child :: todo
  return keys.toList.map Prod.snd

private def indexPlace (g : Graph) (index : Option Stored) (key value : Stored)
    (adding : Bool) : GM (Option Stored) := do
  let mut result := index
  for term in ← g.indexKeys key value do
    let posting ← g.trieGet result term.hash
    let changed ← g.trieSet posting key (if adding then some value else none)
    result ← g.trieSet result term changed
  return result

private def indexOf (g : Graph) (v : Version) : GM (Option Stored) := do
  g.field (← g.commitOf v) (← g.nameId "queryIndexV1")

def postingRoots (g : Graph) (v : Version) (scope : String) (terms : List Merkle.Hash) :
    GM (Option (List Cursor)) := do
  let some index ← g.field (← g.indexOf v) (← g.nameId scope) | return none
  let roots ← terms.filterMapM fun term => g.trieGet (some index) term
  return some (roots.map fun n => ⟨n.link, n.hash⟩)

/-- The version after `writes` are made on `on`, stored but not yet current. None if they
change nothing. -/
def build (g : Graph) (on : Version) (author message : String) (writes : List Write) :
    GM (Option Stored) := do
  let state ← g.stateOf on
  let mut scopes ← g.edges state
  let mut indexes ← g.edges (← g.indexOf on)
  for scope in (writes.map (·.place.scope)).eraseDups do
    let key ← g.name scope
    let mut cur := (scopes.find? (·.1.hash == key.hash)).map (·.2)
    let indexed := !isOwnScope scope
    let mut index := (indexes.find? (·.1.hash == key.hash)).map (·.2)
    -- Backfill an older scope once, on its first change after upgrade.
    if indexed && index.isNone then
      for (k, v) in ← g.trieEntries cur do index ← g.indexPlace index k v true
    for w in writes do
      if w.place.scope == scope then
        let k ← g.put w.place.key
        let v ← w.node.mapM g.put
        if indexed then
          if let some old ← g.trieGet cur k.hash then index ← g.indexPlace index k old false
          if let some next := v then index ← g.indexPlace index k next true
        cur ← g.trieSet cur k v
    if indexed then
      indexes := indexes.filter (·.1.hash != key.hash)
      if cur.isSome then
        let complete ← match index with
          | some i => pure i
          | none => g.log.putNode []
        indexes := (key, complete) :: indexes
    scopes := scopes.filter (·.1.hash != key.hash)
    if let some updated := cur then
      scopes := (key, updated) :: scopes
  if scopes.isEmpty && state.isNone then return none
  let next ← g.log.putNode scopes
  if state.map (·.hash) == some next.hash then return none
  let metadata ← if indexes.isEmpty then pure [] else
    pure [(← g.name "queryIndexV1", ← g.log.putNode indexes)]
  let fields := metadata ++ [(← g.name "state", next), (← g.name "author", ← g.name author),
    (← g.name "message", ← g.name message)]
  let previous ← match ← g.commitOf on with
    | some c => pure [(← g.name "previous", c)]
    | none => pure []
  return some (← g.log.putNode (fields ++ previous))

/-- Make what was stored permanent, and move the current version to `next` if one is given. -/
def publish (g : Graph) (next : Option Stored) : GM Unit := do
  match next with
  | some c => g.log.publish c
  | none =>
    let tip ← g.log.tip
    g.log.publish ⟨.at tip.commit, tip.hash⟩
  modify fun c => { c with permanent := true }

def commit (g : Graph) (author : String) (tx : Transaction) (on : Option String) (extra : List Write)
    (dry : Bool) : GM (Except Rejection Version) := do
  let tip ← match on with
    | none => g.head
    | some id =>
      let some tip ← g.find? id | return .error .unknownBase
      pure tip
  let some base ← g.find? tx.base | return .error .unknownBase
  if tx.strict && base.id != tip.id then return .error (.conflict tip.id #[])
  let mut apply : List Write := []
  let mut clashes : List String := []
  for w in tx.writes do
    let key ← g.put w.place.key
    let before := (← g.heldAt base w.place.scope key.hash).map (·.hash)
    let now := (← g.heldAt tip w.place.scope key.hash).map (·.hash)
    let wanted ← w.node.mapM fun n => do return (← g.put n).hash
    -- Each place is decided on its own, by the rule proved in `Mesh/Persist` (`merge_held`,
    -- `merge_frame`), over the identities of what the place holds.
    match Graphlang.Mesh.Persist.mergeOne before now wanted with
    | .write => apply := apply ++ [w]
    | .same => pure ()
    | .clash => unless clashes.contains w.place.scope do clashes := clashes ++ [w.place.scope]
  unless clashes.isEmpty do return .error (.conflict tip.id clashes.toArray)
  if dry then return .ok tip
  let mut more : List Write := []
  for w in extra do
    let key ← g.put w.place.key
    let now := (← g.heldAt tip w.place.scope key.hash).map (·.hash)
    let wanted ← w.node.mapM fun n => do return (← g.put n).hash
    unless now == wanted do more := more ++ [w]
  if apply.isEmpty && more.isEmpty then return .ok tip
  let some next ← g.build tip author tx.message (apply ++ more) | return .ok tip
  g.publish (if on.isNone then some next else none)
  let .at offset := next.link | throw (IO.userError "a version must be a node")
  return .ok ⟨offset, hexId next.hash⟩

def net (g : Graph) (old next : Version) : GM (List Write) := do
  let before ← g.edges (← g.stateOf old)
  let after ← g.edges (← g.stateOf next)
  let mut out : List Write := []
  for (key, _) in before ++ after.filter (fun a => !before.any (·.1.hash == a.1.hash)) do
    let oldScope := (before.find? (·.1.hash == key.hash)).map (·.2)
    let newScope := (after.find? (·.1.hash == key.hash)).map (·.2)
    if oldScope.map (·.hash) == newScope.map (·.hash) then continue
    let some scope := Read.str? (← g.get key.link) | continue
    out := out ++ (← g.trieDiff scope oldScope newScope)
  return out

/-- The identities of the keys text and whole numbers stand under. -/
def literalKeys : List Merkle.Hash := [Cid.cid (Data.kind 2), Cid.cid (Data.kind 3)]

def meet (g : Graph) (s : Stored) : GM Met := do
  if let some a ← g.log.atom? s.link then
    return .literal a.kind a.text
  if let [(k, _)] ← g.edges (some s) then
    if literalKeys.contains k.hash then
      if let some ⟨kind, text⟩ := Cid.literal? (← g.get s.link) then return .literal kind text
  return .node s.hash

def walk (g : Graph) (v : Version) (keys : List FNode) : GM (Option (Option Met × List (Met × Met))) := do
  let mut at' ← g.commitOf v
  for key in keys do
    let kh := Cid.cid key
    let some next ← (if (← g.trieBranch? at').isSome then g.trieGet at' kh else g.field at' kh)
      | return none
    at' := some next
  let some here := at' | return some (none, [])
  -- Text and numbers are written out; they are not walked into.
  if let .literal kind text ← g.meet here then return some (some (.literal kind text), [])
  let rawRows ← if (← g.trieBranch? at').isSome then g.trieEntries at' else g.edges at'
  let rows ← rawRows.mapM fun (k, n) => do return (← g.meet n, ← g.meet k)
  return some (some (.node here.hash), rows)

/-! ### Cursor-based lazy streaming & disk-backed modal evaluation -/

private def toCursor (s : Stored) : Cursor := ⟨s.link, s.hash⟩
private def ofCursor (c : Cursor) : Stored := ⟨c.link, c.hash⟩

def locateCursor (g : Graph) (h : Merkle.Hash) : GM (Option Cursor) := do
  match ← g.log.find? h with
  | some offset => return some ⟨.at offset, h⟩
  | none => return none

def readAtCursor (g : Graph) (c : Cursor) : GM (Option CursorEntry) := do
  match c.link with
  | .atom a => return some (.atom a.kind a.text.utf8ByteSize (some a.text))
  | .at offset =>
    if let some (k, byteLen, _) ← g.log.atomHeader? offset then
      return some (.atom k byteLen none)
    match ← g.log.entry offset with
    | .atom a => return some (.atom a.kind a.text.utf8ByteSize (some a.text))
    | .node node =>
      let es ← node.edges.mapM fun (k, v) => do
        return (toCursor (← g.log.stored k), toCursor (← g.log.stored v))
      return some (.node es)

def readSliceCursor (g : Graph) (c : Cursor) (start len : Nat) :
    GM (Option (Merkle.Kind × Nat × String)) := do
  match c.link with
  | .atom a =>
    let bs := a.text.toUTF8
    let s := min start bs.size
    let n := min len (bs.size - s)
    let txt := (String.fromUTF8? (bs.extract s (s + n))).getD ""
    return some (a.kind, bs.size, txt)
  | .at offset =>
    match ← g.log.atomSlice? offset start len with
    | some (k, total, bs) => return some (k, total, (String.fromUTF8? bs).getD "")
    | none => return none

def lookupAtCursor (g : Graph) (c : Cursor) (keyHash : Merkle.Hash) : GM (Option Cursor) := do
  let s := some (ofCursor c)
  let found ← if (← g.trieBranch? s).isSome then g.trieGet s keyHash else g.field s keyHash
  return found.map toCursor

private def refKindHash : Merkle.Hash := Cid.cid (Data.kind 6)

private def isPackedAtom (g : Graph) (s : Stored) : GM Bool :=
  match s.link with
  | .atom _ => pure true
  | .at offset => g.log.isAtomRecord? offset

private partial def hasRefsCursor (g : Graph) (s : Stored) : GM Bool := do
  if ← g.isPackedAtom s then return false
  let es ← g.edges (some s)
  match es with
  | [(k, _)] =>
    if k.hash == refKindHash then return true
    else es.anyM fun (k', v') => do
      if ← g.hasRefsCursor v' then return true else g.hasRefsCursor k'
  | _ =>
    es.anyM fun (k', v') => do
      if ← g.hasRefsCursor v' then return true else g.hasRefsCursor k'

/-- Run `Unfold.evalModal` directly over disk cursors (`Graph.asNodes`).
Only the requested `(refPath, scopeKey)` bindings are fetched from the radix-16 trie on
disk, packed literals are skipped in O(1) via `isAtomRecord?`, and only final result
cursors are materialized. -/
def evalAtCursor (g : Graph) (v : Version) (scope : String)
    (bindings : List (List String × String)) (mode : EvalMode)
    (linear affine : List FNode) (term : FNode) (fuel : Nat) :
    GM (Unfold.ModalResult FNode) := do
  let mut envEdges : List (Stored × Stored) := []
  for (refPath, scopeKey) in bindings do
    if let some valCursor ← g.heldAt v scope (← g.nameId scopeKey) then
      let nameCursor ← g.put (Data.name refPath)
      envEdges := (nameCursor, valCursor) :: envEdges
  let envCursor ← g.log.putNode envEdges
  let termCursor ← g.put term
  let zeroCursor ← g.put fZero
  let linCursors ← linear.mapM g.put
  let affCursors ← affine.mapM g.put
  let pol : Unfold.Policy Stored := fun _ slot =>
    if linCursors.contains slot then some { minUse := 1, maxUse := some 1 }
    else if affCursors.contains slot then some { minUse := 0, maxUse := some 1 }
    else none
  let obs : List (Stored × Stored) := linCursors.map fun s => (envCursor, s)
  let res ← Unfold.evalModal g.asNodes g.isPackedAtom zeroCursor 20 mode pol obs
    g.hasRefsCursor envCursor fuel termCursor
  match res with
  | .terminated vs => return .terminated (← vs.mapM fun s => g.get s.link)
  | .suspended vs => return .suspended (← vs.mapM fun s => g.get s.link)
  | .budgetExhausted vs => return .budgetExhausted (← vs.mapM fun s => g.get s.link)
  | .rejectedByConstraints => return .rejectedByConstraints

end Graph

/-- What is remembered of each file. Nothing stored ever changes, so it stays true however
often the file is opened. -/
initialize cachesByPath : IO.Ref (Std.HashMap String (IO.Ref Caches)) ← IO.mkRef {}

/-- The capability, answered by a graph kept in the file at `path`. Keeps its open file
handle, `.index`, and block/entry caches warm across calls (refreshing the tip via two
96-byte positional reads), with no whole-file scans. -/
def graph (path : System.FilePath) (writable : Bool := true) : IO Handler := do
  if writable then
    if let some dir := path.parent then IO.FS.createDirAll dir
  let kept ← match (← cachesByPath.get)[path.toString]? with
    | some kept => pure kept
    | none =>
      let kept ← IO.mkRef {}
      cachesByPath.modify (·.insert path.toString kept)
      pure kept
  let logRef ← IO.mkRef (none : Option Log)
  let turn ← Std.Mutex.new ()
  let getLog (needsTipRefresh : Bool := true) : IO Log := do
    match ← logRef.get with
    | some log =>
      if needsTipRefresh then
        try
          log.refresh
          return log
        catch _ =>
          let log ← Log.open path (writable := writable) (atomHasher := Graph.graphAtomHash)
          logRef.set (some log)
          return log
      else
        return log
    | none =>
      let log ← Log.open path (writable := writable) (atomHasher := Graph.graphAtomHash)
      logRef.set (some log)
      return log
  -- One thing is done at a time, on the file as it then is. What is written and not made
  -- permanent is rolled back cleanly while keeping committed block/entry caches warm.
  let run := fun {α : Type} (nothing : α) (act : Graph → GM α) => turn.atomically (m := IO) do
    if !writable && !(← path.pathExists) then return nothing
    let log ← getLog true
    let before ← kept.swap {}
    try
      let (out, after) ← (act ⟨log⟩).run { before with permanent := false }
      if !after.permanent then log.rollback
      kept.set (if after.permanent then after else { after with written := before.written })
      return out
    catch e =>
      log.rollback
      kept.set before
      throw e
  -- Reading an already-committed immutable cursor offset never needs a tip refresh unless
  -- the offset lies past the cached tip length.
  let runAt := fun {α : Type} (c : Cursor) (nothing : α) (act : Graph → GM α) => turn.atomically (m := IO) do
    if !writable && !(← path.pathExists) then return nothing
    let needRefresh : Bool ← match ← logRef.get, c.offset? with
      | some log, some off => pure (decide (off ≥ (← log.tip).length))
      | some _, none => pure false
      | none, _ => pure true
    let log ← getLog needRefresh
    let before ← kept.swap {}
    try
      let (out, after) ← (act ⟨log⟩).run { before with permanent := false }
      if !after.permanent then log.rollback
      kept.set (if after.permanent then after else { after with written := before.written })
      return out
    catch e =>
      log.rollback
      kept.set before
      throw e
  return {
    head := run .empty fun g => g.head
    find? := fun id => run (if id == emptyId then some .empty else none) fun g => g.find? id
    info := fun v => run none fun g => do
      let some c ← g.commitOf v | return none
      let previous ← g.field (some c) (← g.nameId "previous")
      return some {
        author := (← g.text (← g.field (some c) (← g.nameId "author"))).getD ""
        message := (← g.text (← g.field (some c) (← g.nameId "message"))).getD ""
        previous := (previous.map (hexId ·.hash)).getD emptyId }
    scopes := fun v => run [] fun g => do
      let found ← (← g.edges (← g.stateOf v)).filterMapM fun (k, _) => do return Read.str? (← g.get k.link)
      return (found.toArray.qsort (· < ·)).toList
    rows := fun v scope => run [] fun g => do
      (← g.trieEntries (← g.scopeOf v scope)).mapM fun (k, n) => do return (← g.get k.link, ← g.get n.link)
    held := fun v place => run none fun g => do
      match ← g.heldAt v place.scope (Cid.cid place.key) with
      | some s => some <$> g.get s.link
      | none => return none
    mark := fun v scope => run 0 fun g => do return ((← g.scopeOf v scope).map (·.hash)).getD 0
    net := fun old next => run [] fun g => g.net old next
    walk := fun v keys => run (if keys.isEmpty then some (none, []) else none) fun g => g.walk v keys
    commit := fun author tx on extra dry => run (.error (.invalid "opened only to read")) fun g =>
      g.commit author tx on extra dry
    cursorOf := fun v place => run none fun g => do
      return (← g.heldAt v place.scope (Cid.cid place.key)).map fun s => ⟨s.link, s.hash⟩
    locate := fun h => run none fun g => g.locateCursor h
    readAt := fun c => runAt c none fun g => g.readAtCursor c
    readSlice := fun c start len => runAt c none fun g => g.readSliceCursor c start len
    lookupAt := fun c kh => runAt c none fun g => g.lookupAtCursor c kh
    scopeCursors := fun v scope => run [] fun g => do
      return (← g.trieEntries (← g.scopeOf v scope)).map fun (k, n) => (⟨k.link, k.hash⟩, ⟨n.link, n.hash⟩)
    postings := fun v scope terms => run none fun g => g.postingRoots v scope terms
    scopeRoot := fun v scope => run none fun g => do
      return (← g.scopeOf v scope).map fun s => ⟨s.link, s.hash⟩
    materialize := fun c => runAt c fZero fun g => g.get c.link
    evalCursor := fun v scope bindings mode lin aff term fuel =>
      run .rejectedByConstraints fun g => g.evalAtCursor v scope bindings mode lin aff term fuel }

/-- Release the graph lock between reads so callbacks may themselves read the store. -/
partial def Handler.scanTrie (h : Handler) (root : Cursor) (cancelled : IO Bool)
    (visit : Cursor → Cursor → IO Bool) : IO Bool := do
  if ← cancelled then return false
  let some (.node es) ← h.readAt root | return true
  if let [(tag, branches)] := es then
    if tag.hash == Cid.cid (Data.kind 10) then
      let some (.node children) ← h.readAt branches | return true
      for (_, child) in children do
        unless ← h.scanTrie child cancelled visit do return false
      return true
  for (k, v) in es do
    if ← cancelled then return false
    unless ← visit k v do return false
  return true

/-- Use the graph in the file at `path` directly, without the capability. For experiments. -/
def withGraph {α : Type} (path : System.FilePath) (act : Graph → GM α) : IO α := do
  let log ← Log.open path (writable := true) (atomHasher := Graph.graphAtomHash)
  (act ⟨log⟩).run' {}

end Graphlang.Persist
