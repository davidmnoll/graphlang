import GraphlangEngine.Graph
import GraphlangEngine.Query
import GraphlangEngine.Datalog
import Graphlang.Mesh.Cid
import Graphlang.Mesh.Types
import Graphlang.Mesh.Schema

/-!
# Native node queries (SQL, Datalog, and schema/type queries over lazy `Graph` cursors)

Runs `type`, `sql`, and `datalog` queries directly over stored `Persist.Cursor` handles
and live `FNode`s using `Mesh/Cid` identity, `Mesh/Types`/`Mesh/Schema` structural matching,
and direct key-indexed lookups (`Handler.lookupAt`, `Handler.readAt`) — without converting
stored scopes into `PuddingDB.Value` records.
-/

namespace Graphlang.NodeQuery
open Lean PuddingDB PuddingDB.Query Fos.Core.Finite Graphlang.Mesh

/-- A lazy reference to a queryable node: either a direct disk file cursor (zero
materialization) or an in-memory native `FNode` (for live capabilities). -/
inductive NodeRef where
  | disk (cursor : Persist.Cursor)
  | mem (node : FNode) (hash : Merkle.Hash)
  deriving BEq, Inhabited

def NodeRef.cid : NodeRef → Merkle.Hash
  | .disk c => c.hash
  | .mem _ h => h

def NodeRef.ofFNode (n : FNode) : NodeRef := .mem n (Cid.cid n)

private def cidTrue : Merkle.Hash := Cid.cid (Read.ofBool true)
private def cidFalse : Merkle.Hash := Cid.cid (Read.ofBool false)
private def cidBoolTrueName : Merkle.Hash := Cid.cidStr "Bool.true"
private def cidBoolFalseName : Merkle.Hash := Cid.cidStr "Bool.false"
private def cidEmptyList : Merkle.Hash := Cid.cid (Data.tagged 4 fZero)
private def cidMemberTag : Merkle.Hash := Cid.cid (Data.kind 9)
private def cidValueKey : Merkle.Hash := Cid.cidStr "value"
private def cidLayoutKey : Merkle.Hash := Cid.cidStr "layout"
private def emptyObjRef : NodeRef := .mem fZero (Cid.cid fZero)

private def isBool? (r : NodeRef) : Option Bool :=
  if r.cid == cidTrue then some true
  else if r.cid == cidFalse then some false
  else none

private def isStr (store : Persist.Handler) (r : NodeRef) : IO Bool := do
  match r with
  | .mem n _ => return (Read.str? n).isSome
  | .disk c =>
    match ← store.readAt c with
    | some (.atom .str _ _) => return true
    | _ => return false

def readStr? (store : Persist.Handler) (r : NodeRef) : IO (Option String) := do
  match r with
  | .mem n _ => return Read.str? n
  | .disk c =>
    match ← store.readAt c with
    | some (.atom .str _ (some s)) => return some s
    | some (.atom .str len none) =>
      match ← store.readSlice c 0 len with
      | some (.str, _, s) => return some s
      | _ => return none
    | _ => return none

private def readInt? (store : Persist.Handler) (r : NodeRef) : IO (Option Int) := do
  match r with
  | .mem n _ => return Read.int? n
  | .disk c =>
    match ← store.readAt c with
    | some (.atom .int _ (some s)) => return s.toInt?
    | some (.atom .int len none) =>
      match ← store.readSlice c 0 len with
      | some (.int, _, s) => return s.toInt?
      | _ => return none
    | _ =>
      -- Fallback for integers outside the packed 64-bit fast range.
      return Read.int? (← store.materialize c)

private def isInt (store : Persist.Handler) (r : NodeRef) : IO Bool := do
  match r with
  | .mem n _ => return (Read.int? n).isSome
  | .disk c =>
    match ← store.readAt c with
    | some (.atom .int _ _) => return true
    | some (.atom _ _ _) => return false
    | _ => return (Read.int? (← store.materialize c)).isSome

/-- If `r` is a sequence (list), return its element `NodeRef`s in index order without
materializing any element. -/
private def seqItems? (store : Persist.Handler) (r : NodeRef) : IO (Option (Array NodeRef)) := do
  if r.cid == cidEmptyList then return some #[]
  match r with
  | .mem n _ =>
    return (Read.items? n).map fun xs => (xs.map NodeRef.ofFNode).toArray
  | .disk c =>
    match ← store.readAt c with
    | some (.node edges) =>
      if edges.isEmpty then return none
      let mut byPos : Std.HashMap Merkle.Hash Persist.Cursor := {}
      for (k, v) in edges do
        byPos := byPos.insert k.hash v
      let mut out : Array NodeRef := Array.mkEmpty edges.length
      for i in [0:edges.length] do
        match byPos[Cid.idOfPos i]? with
        | some v => out := out.push (.disk v)
        | none => return none
      return some out
    | _ => return none

/-- If `r` is a constructor node, return `(ctorNameCid, fieldsRef)` without materializing fields. -/
private def ctor? (store : Persist.Handler) (r : NodeRef) : IO (Option (Merkle.Hash × NodeRef)) := do
  if let some b := isBool? r then
    return some (if b then cidBoolTrueName else cidBoolFalseName, emptyObjRef)
  match r with
  | .mem n _ =>
    match fRows n with
    | [(v, k)] =>
      if (Read.str? k).isSome then return some (Cid.cid k, NodeRef.ofFNode v)
      else return none
    | _ => return none
  | .disk c =>
    match ← store.readAt c with
    | some (.node [(k, v)]) =>
      if ← isStr store (.disk k) then return some (k.hash, .disk v)
      else return none
    | _ => return none

/-- Direct key-indexed field lookup on a constructor's fields node. -/
private def fieldByName? (store : Persist.Handler) (fieldsRef : NodeRef) (name : String) :
    IO (Option NodeRef) := do
  match fieldsRef with
  | .mem n _ => return (Read.get n name).map NodeRef.ofFNode
  | .disk c => return (← store.lookupAt c (Cid.cidStr name)).map .disk

/-- All `(fieldKeyCid, fieldValueRef)` rows of a constructor's fields node, or `none` if
any key is not a string name. -/
private def objectFields? (store : Persist.Handler) (fieldsRef : NodeRef) :
    IO (Option (List (NodeRef × NodeRef))) := do
  match fieldsRef with
  | .mem n _ =>
    let mut out : List (NodeRef × NodeRef) := []
    for (v, k) in fRows n do
      if (Read.str? k).isNone then return none
      out := (NodeRef.ofFNode k, NodeRef.ofFNode v) :: out
    return some out.reverse
  | .disk c =>
    match ← store.readAt c with
    | some (.node edges) =>
      let mut out : List (NodeRef × NodeRef) := []
      for (k, v) in edges do
        if !(← isStr store (.disk k)) then return none
        out := (.disk k, .disk v) :: out
      return some out.reverse
    | _ => return none

/-- Native `Mesh/Types` / `Mesh/Schema` matcher directly over lazy `NodeRef`s.
Non-matching constructors are rejected in O(1) via constructor key hash without touching
their fields or packed blobs. -/
partial def matchesSchema (store : Persist.Handler) (schema : Schema) (idx : Nat) (r : NodeRef) :
    IO Bool := do
  match schema.shapes[idx]? with
  | none => return false
  | some .any => return true
  | some .str => isStr store r
  | some .int => isInt store r
  | some .nat => return ((← readInt? store r).any (· ≥ 0))
  | some (.seq item) =>
    let some xs ← seqItems? store r | return false
    xs.allM (matchesSchema store schema item)
  | some (.sum ctors) =>
    let some (cnameCid, fieldsRef) ← ctor? store r | return false
    let some (_, expectedFields) := ctors.find? fun (cname, _) => Cid.cidStr cname == cnameCid
      | return false
    for (fname, fshape) in expectedFields do
      let some fval ← fieldByName? store fieldsRef fname | return false
      unless ← matchesSchema store schema fshape fval do return false
    return true

/-- Follow a dotted SQL/Datalog path (e.g. `.a.b.c`) directly over lazy `NodeRef`s using
key-indexed lookups (`lookupAt`). -/
def followFieldPath (store : Persist.Handler) (row : NodeRef) (path : String) :
    IO (Except String NodeRef) := do
  let mut cur := row
  for key in (path.drop 1).toString.splitOn "." do
    let some (_, fieldsRef) ← ctor? store cur | return .error s!"Missing field {key}"
    let some next ← fieldByName? store fieldsRef key | return .error s!"Missing field {key}"
    cur := next
  return .ok cur

/-- Render a native `NodeRef` directly to the query wire JSON format (identical to `Value.toJson`)
without constructing `PuddingDB.Value`. -/
partial def toWireJson (store : Persist.Handler) (r : NodeRef) : IO Json := do
  if let some b := isBool? r then return .bool b
  if let some s ← readStr? store r then return .str s
  if let some i ← readInt? store r then return Lean.toJson i
  if let some xs ← seqItems? store r then
    return .arr (← xs.mapM (toWireJson store))
  if let some (_, fieldsRef) ← ctor? store r then
    let cname ← match r with
      | .mem n _ =>
        match fRows n with
        | [(_, k)] => pure ((Read.str? k).getD "")
        | _ => pure ""
      | .disk c =>
        match ← store.readAt c with
        | some (.node [(k, _)]) => pure ((← readStr? store (.disk k)).getD "")
        | _ => pure ""
    let fields ← (← objectFields? store fieldsRef).getD [] |>.mapM fun (kRef, vRef) => do
      let kName := (← readStr? store kRef).getD ""
      return (kName, ← toWireJson store vRef)
    let sorted := (fields.toArray.qsort fun a b => a.1 < b.1).toList
    return Json.mkObj [(cname, Json.mkObj sorted)]
  return .null

/-- Native indexed view over lazy `NodeRef`s collected from visible scopes (and optional
live `FNode`s), with zero `PuddingDB.Value` conversions. -/
structure NativeView where
  store : Persist.Handler
  objects : Array NodeRef := #[]
  byCid : Std.HashMap Merkle.Hash NodeRef := {}
  /-- Constructor field triples `(parentCid, fieldKeyCid, childCid)` built lazily from
  native node edges for Datalog joins. -/
  triples : List Graph.Triple := []

private partial def visitNode (store : Persist.Handler) (r : NodeRef) :
    StateT (Array NodeRef × Std.HashMap Merkle.Hash NodeRef × List Graph.Triple) IO Bool := do
  if (← get).2.1.contains r.cid then return true
  if (isBool? r).isSome then
    modify fun (objs, byCid, ts) => (objs.push r, byCid.insert r.cid r, ts)
    return true
  if ← isStr store r then
    modify fun (objs, byCid, ts) => (objs.push r, byCid.insert r.cid r, ts)
    return true
  if ← isInt store r then
    modify fun (objs, byCid, ts) => (objs.push r, byCid.insert r.cid r, ts)
    return true
  if let some xs ← seqItems? store r then
    for x in xs do
      unless ← visitNode store x do return false
    modify fun (objs, byCid, ts) => (objs.push r, byCid.insert r.cid r, ts)
    return true
  if let some (_, fieldsRef) ← ctor? store r then
    let some fields ← objectFields? store fieldsRef | return false
    let mut localTriples : List Graph.Triple := []
    for (kRef, vRef) in fields do
      unless ← visitNode store vRef do return false
      localTriples := ⟨r.cid, kRef.cid, vRef.cid⟩ :: localTriples
    modify fun (objs, byCid, ts) => (objs.push r, byCid.insert r.cid r, localTriples ++ ts)
    return true
  return false

/-- A posting is a set of candidate roots. Recheck the actual schema and filters
after walking those roots. Primitive schemas and unrestricted edge relations need
the complete view. -/
def typeTerms (schema : Schema) : List Merkle.Hash :=
  match schema.shapes[(0 : Nat)]? with
  | some (.sum ctors) => ctors.toList.map fun (name, _) => Cid.cidStr name
  | _ => []

def sqlTerms (p : Query.Plan) : List Merkle.Hash := Id.run do
  -- Restrict only on the first predicate so earlier comparison errors remain observable.
  if let f :: _ := p.filters then
    let name := (f.path.drop 1).toString
    if f.op == "=" && !name.contains '.' && Query.hasPath p.schema f.path then
      return [Merkle.nodeHash [(Cid.cidStr name, Cid.cid (Persist.ofValue f.value))]]
  return typeTerms p.schema

def datalogTerms (p : Datalog.Program) (aliases : Aliases) : List Merkle.Hash := Id.run do
  if p.rules.any (fun r => r.body.any (fun a => a.relation.startsWith ".")) then return []
  let mut keys := []
  for src in p.sources do
    let .ok schema := Query.resolveType aliases src.type | return []
    let ks := typeTerms schema
    if ks.isEmpty then return []
    keys := ks ++ keys
  return keys.eraseDups

private def scanRoots (store : Persist.Handler) (v : Persist.Version) (visible : String → Bool)
    (extraNodes : Array FNode) (terms : List Merkle.Hash) (cancelled : IO Bool)
    (visit : NodeRef → IO Bool) : IO Unit := do
  let mut keepGoing := true
  for scope in (← store.scopes v).filter visible do
    if !keepGoing then break
    let candidates ← if terms.isEmpty then pure none else store.postings v scope terms
    let roots ← match candidates with
      | some hits => pure hits
      | none => pure (← store.scopeRoot v scope).toList
    for root in roots do
      if !keepGoing then break
      keepGoing ← store.scanTrie root cancelled fun kCur vCur => do
        let root? : Option NodeRef ← match ← store.readAt kCur with
          | some (.node [(tagCur, _)]) =>
            pure (if tagCur.hash == cidMemberTag then some (.disk vCur) else none)
          | some (.atom .str _ _) =>
            match ← store.readAt vCur with
            | some (.node edges) =>
              if edges.all (fun (ek, _) => ek.hash == cidValueKey || ek.hash == cidLayoutKey) then
                pure ((edges.find? (fun (ek, _) => ek.hash == cidValueKey)).map fun (_, tv) => .disk tv)
              else pure none
            | _ => pure none
          | _ => pure none
        if let some r := root? then return ← visit r
        return true
  for n in extraNodes do
    if !keepGoing || (← cancelled) then break
    keepGoing ← visit (NodeRef.ofFNode n)

def loadView (store : Persist.Handler) (v : Persist.Version) (visible : String → Bool)
    (extraNodes : Array FNode := #[]) (cancelled : IO Bool := pure false)
    (terms : List Merkle.Hash := []) : IO NativeView := do
  let state ← IO.mkRef (#[], ({} : Std.HashMap Merkle.Hash NodeRef), ([] : List Graph.Triple))
  scanRoots store v visible extraNodes terms cancelled fun r => do
    let (_, next) ← (visitNode store r).run (← state.swap (#[], {}, []))
    state.set next
    return true
  let (objs, byCid, triples) ← state.get
  return { store, objects := objs, byCid, triples }

/-- Only the supplied roots can be source records. Nested user values contribute
edges, but cannot impersonate a row of another relation by constructor name. -/
def viewOfRoots (store : Persist.Handler) (roots : Array NodeRef) (cancelled : IO Bool) :
    IO NativeView := do
  let mut state := (#[], ({} : Std.HashMap Merkle.Hash NodeRef), ([] : List Graph.Triple))
  for r in roots do
    if ← cancelled then break
    let (_, next) ← (visitNode store r).run state
    state := next
  return { store, objects := roots, byCid := state.2.1, triples := state.2.2 }

/-- Native `type` query: select matching `NodeRef`s directly using `matchesSchema`. -/
def selectNodes (nv : NativeView) (schema : Schema) : IO (Array NodeRef) := do
  let mut out : Array NodeRef := #[]
  for r in nv.objects do
    if ← matchesSchema nv.store schema 0 r then
      out := out.push r
  return out

def selectJson (nv : NativeView) (schema : Schema) : IO (Array Json) := do
  (← selectNodes nv schema).mapM (toWireJson nv.store)

/-! ### Native SQL over lazy `NodeRef`s -/

private def cidOfValue (v : Value) : Merkle.Hash := Cid.cid (Persist.ofValue v)

private def cmpNodeToValue (store : Persist.Handler) (r : NodeRef) (target : Value) :
    IO (Except String Ordering) := do
  match target with
  | .int y =>
    match ← readInt? store r with
    | some x => return .ok (compare x y)
    | none => return .error "Ordered comparisons require two integers or two strings"
  | .str y =>
    match ← readStr? store r with
    | some x => return .ok (compare x y)
    | none => return .error "Ordered comparisons require two integers or two strings"
  | _ => return .error "Ordered comparisons require two integers or two strings"

private def cmpNodes (store : Persist.Handler) (a b : NodeRef) : IO (Except String Ordering) := do
  if let some x ← readInt? store a then
    if let some y ← readInt? store b then return .ok (compare x y)
  if let some x ← readStr? store a then
    if let some y ← readStr? store b then return .ok (compare x y)
  return .error "Ordered comparisons require two integers or two strings"

private def matchesFilter (store : Persist.Handler) (row : NodeRef) (f : Query.Filter) :
    IO (Except String Bool) := do
  match ← followFieldPath store row f.path with
  | .error e => return .error e
  | .ok v =>
    if f.op == "=" then return .ok (v.cid == cidOfValue f.value)
    if f.op == "!=" then return .ok (v.cid != cidOfValue f.value)
    match ← cmpNodeToValue store v f.value with
    | .error e => return .error e
    | .ok ord =>
      return .ok (match f.op with
        | "<" => ord == .lt
        | "<=" => ord != .gt
        | ">" => ord == .gt
        | _ => ord != .lt)

/-- Execute a parsed SQL `Query.Plan` natively over `NativeView` (`Persist.Cursor` + `FNode`). -/
def runSql (p : Query.Plan) (nv : NativeView) (mode : Query.Mode) : IO (Except String Json) := do
  let start ← IO.monoNanosNow
  let mut ops := #[Json.mkObj [("match", toJson p.name)]]
  for f in p.filters do ops := ops.push (Json.mkObj [("filter", toJson f.path), ("op", toJson f.op)])
  if let some (path, desc) := p.order then
    ops := ops.push (Json.mkObj [("sort", toJson path), ("descending", toJson desc)])
  ops := ops.push (Json.mkObj [("project", toJson p.fields)])
  if mode == .explain then return .ok (Json.mkObj [("plan", .arr ops)])
  let input ← selectNodes nv p.schema
  let mut rows : Array NodeRef := #[]
  for row in input do
    let mut ok := true
    for f in p.filters do
      match ← matchesFilter nv.store row f with
      | .error e => return .error e
      | .ok b => if !b then ok := false; break
    if ok then rows := rows.push row
  if let some (path, desc) := p.order then
    let mut keyed : Array (NodeRef × NodeRef) := Array.mkEmpty rows.size
    for row in rows do
      match ← followFieldPath nv.store row path with
      | .error e => return .error e
      | .ok k => keyed := keyed.push (k, row)
    if let some (first, _) := keyed[0]? then
      for (k, _) in keyed do
        match ← cmpNodes nv.store first k with
        | .error e => return .error e
        | .ok _ => pure ()
    -- Extract sort keys once so the pure mergeSort needs no IO.
    let mut sortKeys : Array (Except String (Sum Int String) × NodeRef) := Array.mkEmpty keyed.size
    for (k, row) in keyed do
      if let some i ← readInt? nv.store k then sortKeys := sortKeys.push (.ok (.inl i), row)
      else if let some s ← readStr? nv.store k then sortKeys := sortKeys.push (.ok (.inr s), row)
      else return .error "Ordered comparisons require two integers or two strings"
    let sorted := sortKeys.toList.mergeSort fun a b =>
      let ord := match a.1, b.1 with
        | .ok (.inl x), .ok (.inl y) => compare x y
        | .ok (.inr x), .ok (.inr y) => compare x y
        | _, _ => .eq
      if desc then ord != .lt else ord != .gt
    rows := (sorted.map Prod.snd).toArray
  let mut jsonRows : Array Json := Array.mkEmpty rows.size
  if p.fields.isEmpty then
    for row in rows do jsonRows := jsonRows.push (← toWireJson nv.store row)
  else
    for row in rows do
      let mut proj : List (String × Json) := []
      for f in p.fields do
        match ← followFieldPath nv.store row f with
        | .error e => return .error e
        | .ok v => proj := proj ++ [((f.drop 1).toString, ← toWireJson nv.store v)]
      jsonRows := jsonRows.push (Json.mkObj proj)
  let elapsed := (← IO.monoNanosNow) - start
  return .ok (if mode == .execute then Json.mkObj [("rows", .arr jsonRows)]
    else Json.mkObj [("plan", .arr ops), ("rows", .arr jsonRows), ("scanned", toJson input.size),
      ("returned", toJson jsonRows.size), ("elapsedNs", toJson elapsed)])

/-! ### Native Datalog over `Mesh/Cid`-indexed `Fixpoint.Source` -/

private def varName : Json → Option String
  | .str s => if s.startsWith "$" && !s.startsWith "$$" && s.length > 1 then some s else none
  | _ => none

private def atomVars (a : Datalog.Atom) := a.terms.filterMap varName
private def isPathRel (r : String) : Bool := r.startsWith "."
private def pathKeys (path : String) : List String := (path.drop 1).toString.splitOn "."

private inductive DTerm where
  | var (name : String)
  | const (cid : Merkle.Hash) (json : Json)

/-- Compute the native `Mesh/Cid` of a JSON constant directly (strings, ints, bools, arrays, ctors). -/
private partial def constCidJson : Json → Except String (Merkle.Hash × Json)
  | .str s =>
    let txt := if s.startsWith "$$" then (s.drop 1).toString else s
    .ok (Cid.cidStr txt, .str txt)
  | .num n => do
    let i : Int ← Lean.fromJson? (.num n)
    return (Cid.cidInt i, Lean.toJson i)
  | .bool b => .ok (if b then cidTrue else cidFalse, .bool b)
  | other => do
    let v ← Value.fromJson? other
    return (Cid.cid (Persist.ofValue v), toJson v)

private def parseDTerm (term : Json) : Except String DTerm :=
  match varName term with
  | some name => .ok (.var name)
  | none => do
    let (h, j) ← constCidJson term
    return .const h j

def validateDatalog (p : Datalog.Program) (aliases : Aliases) :
    Except String (Std.HashMap String Nat) := do
  let mut arities : Std.HashMap String Nat := {}
  for s in p.sources do
    unless !s.relation.isEmpty && !isPathRel s.relation && !arities.contains s.relation &&
        s.fields.all (fun f => f == "." || validField f) && (s.fields.filter (· == ".")).size ≤ 1 do
      throw "Invalid source declaration"
    let schema ← resolveType aliases s.type
    for f in s.fields do
      unless f == "." || hasPath schema f do throw s!"Not every {s.type} has the field {f}"
    arities := arities.insert s.relation s.fields.size
  for r in p.rules do
    if r.head.relation.isEmpty || isPathRel r.head.relation then throw "Invalid rule head"
    if p.sources.any (·.relation == r.head.relation) then throw "Rule head shadows a source"
    if (arities.get? r.head.relation).any (· != r.head.terms.size) then throw "Inconsistent head arity"
    arities := arities.insert r.head.relation r.head.terms.size
  let arity := fun (relation : String) =>
    if isPathRel relation then (if validField relation then some 2 else none) else arities.get? relation
  for r in p.rules do
    for a in r.body do
      unless arity a.relation == some a.terms.size do throw s!"Unknown relation or wrong arity: {a.relation}"
    unless (atomVars r.head).all (r.body.flatMap atomVars).contains do throw "Unbound head variable"
  unless (arity p.output).isSome do throw "Unknown output relation"
  return arities

private structure DCtx where
  types : Array String
  derived : Std.HashMap String Nat
  sources : Array Datalog.Source

private structure DNames where
  constants : Std.HashMap Nat Json := {}
  edges : Std.HashMap Nat String := {}
  fresh : Nat := 0

private abbrev DCompile := ReaderT DCtx (StateT DNames (Except String))

private def freshDVar : DCompile Fixpoint.Term :=
  modifyGet fun s => (.var s.fresh, { s with fresh := s.fresh + 1 })

private def compileDTerm (names : List String) (term : Json) : DCompile Fixpoint.Term := do
  match ← parseDTerm term with
  | .var name => return .var (names.idxOf name)
  | .const h j =>
    modify fun s => { s with constants := s.constants.insert h j }
    return .const h

private def followDPath (parent target : Fixpoint.Term) : List String → DCompile (List Fixpoint.Atom)
  | [] => return []
  | key :: keys => do
    let edge := Cid.cidStr key
    modify fun s => { s with edges := s.edges.insert edge ("." ++ key) }
    let child ← if keys.isEmpty then pure target else freshDVar
    return ⟨0, [parent, .const edge, child]⟩ :: (← followDPath child target keys)

private def compileDAtom (names : List String) (a : Datalog.Atom) : DCompile (List Fixpoint.Atom) := do
  let terms ← a.terms.mapM (compileDTerm names)
  let ctx ← read
  if isPathRel a.relation then return ← followDPath terms[0]! terms[1]! (pathKeys a.relation)
  let some s := ctx.sources.find? (·.relation == a.relation)
    | return [⟨ctx.derived.getD a.relation 0, terms.toList⟩]
  let fields := s.fields.zip terms
  let object ← match fields.find? (·.1 == ".") with
    | some (_, term) => pure term
    | none => freshDVar
  let mut atoms := [⟨ctx.types.idxOf s.type + 1, [object]⟩]
  for (path, term) in fields do
    unless path == "." do atoms := atoms ++ (← followDPath object term (pathKeys path))
  return atoms

private def joinOrderD (body : List Fixpoint.Atom) : List Fixpoint.Atom := Id.run do
  let varsOf := fun (a : Fixpoint.Atom) => a.args.filterMap fun | .var x => some x | .const _ => none
  let mut pending := body.toArray
  let mut order := #[]
  let mut bound : Std.HashSet Nat := {}
  for _ in body do
    let known := bound
    let score := fun (a : Fixpoint.Atom) => a.args.length - ((varsOf a).filter (!known.contains ·)).length
    let mut best := 0
    for i in [1:pending.size] do
      if score pending[i]! > score pending[best]! then best := i
    let atom := pending[best]!
    order := order.push atom
    bound := bound.insertMany (varsOf atom)
    pending := pending.eraseIdx! best
  return order.toList

private def compileDRule (head : Nat) (r : Datalog.Rule) : DCompile (Fixpoint.Rule × List String) := do
  let names := (r.body.flatMap atomVars).toList.eraseDups
  modify fun s => { s with fresh := names.length }
  let body ← r.body.toList.mapM (compileDAtom names)
  return (⟨⟨head, ← r.head.terms.toList.mapM (compileDTerm names)⟩, joinOrderD body.flatten⟩, names)

private def describeD (ctx : DCtx) (n : DNames) (names : List String) (a : Fixpoint.Atom) : String :=
  let term := fun
    | .var x => names.getD x s!"$_{x}"
    | .const h => (n.edges.get? h).getD (((n.constants.get? h).map Json.compress).getD "?")
  let args := ", ".intercalate (a.args.map term)
  if a.rel == 0 then s!"find ({args})"
  else if a.rel ≤ ctx.types.size then s!"{args} is {ctx.types[a.rel - 1]!}"
  else s!"{((ctx.derived.toList.find? (·.2 == a.rel)).map Prod.fst).getD "output"}({args})"

/-- Execute a Datalog `Program` natively over `Mesh/Cid`-indexed `NativeView` (`Fixpoint.solve`),
without converting stored scopes into `PuddingDB.Value`. -/
def runDatalog (p : Datalog.Program) (aliases : Aliases) (nv : NativeView) (mode : Query.Mode)
    (limit : Option Nat := none) : IO (Except String Json) := do
  let start ← IO.monoNanosNow
  let compiled : Except String _ := do
    let arities ← validateDatalog p aliases
    let types := (p.sources.map (·.type)).toList.eraseDups.toArray
    let heads := (p.rules.map (·.head.relation)).toList.eraseDups
    let derived := Std.HashMap.ofList (heads.zipIdx.map fun (name, i) => (name, types.size + 1 + i))
    let ctx : DCtx := ⟨types, derived, p.sources⟩
    let output := (derived.get? p.output).getD (types.size + 1 + heads.length)
    let terms := (Array.range ((arities.get? p.output).getD 2)).map fun i => toJson s!"${i}"
    let select : List (Nat × Datalog.Rule) :=
      if derived.contains p.output then [] else [(output, ⟨⟨p.output, terms⟩, #[⟨p.output, terms⟩]⟩)]
    let rules := p.rules.toList.map (fun r => (derived.getD r.head.relation 0, r)) ++ select
    let (rules, names) ← ((rules.mapM fun (head, r) => compileDRule head r).run ctx).run {}
    let schemas ← types.mapM (resolveType aliases)
    return (ctx, rules, names, schemas, output)
  match compiled with
  | .error e => return .error e
  | .ok (ctx, rules, names, schemas, output) =>
    let plan := Json.mkObj [("operator", "checkedFixpoint"), ("rules", toJson (rules.map fun (r, vars) =>
      Json.mkObj [("head", toJson (describeD ctx names vars r.head)),
        ("lookups", toJson (r.body.map (describeD ctx names vars)))]))]
    if mode == .explain then return .ok (Json.mkObj [("plan", plan)])
    let mut typeSets : Array (Std.HashSet Nat) := Array.mkEmpty schemas.size
    for schema in schemas do
      let matching ← selectNodes nv schema
      typeSets := typeSets.push (matching.foldl (fun hs r => hs.insert r.cid) ∅)
    let source := Stored.source (PuddingDB.Graph.Graph.ofList nv.triples) typeSets
    match Fixpoint.solve (rules.map Prod.fst) source limit with
    | .error e => return .error e
    | .ok (facts, work) =>
      let mut rows := #[]
      for f in facts.val do
        if f.rel == output then
          let mut row : Array Json := Array.mkEmpty f.args.length
          for h in f.args do
            if let some nr := nv.byCid[h]? then
              row := row.push (← toWireJson nv.store nr)
            else if let some j := names.constants[h]? then
              row := row.push j
            else
              return .error "a result is not a value"
          rows := rows.push (Json.arr row)
      let elapsed := (← IO.monoNanosNow) - start
      return .ok (if mode == .execute then Json.mkObj [("rows", toJson rows)]
        else Json.mkObj [("plan", plan), ("rows", toJson rows), ("returned", toJson rows.size),
          ("steps", toJson work), ("elapsedNs", toJson elapsed)])

/-! ### Truly incremental streaming queries (emitting rows as disk cursors are visited) -/

private partial def streamVisitNode (store : Persist.Handler) (seenRef : IO.Ref (Std.HashSet Merkle.Hash))
    (cancelled : IO Bool) (onNode : NodeRef → IO Bool) (r : NodeRef) : IO (Bool × Bool) := do
  if ← cancelled then return (false, false)
  -- Returns `(isValidRecord, keepGoing)`.
  if (← seenRef.get).contains r.cid then return (true, true)
  if (isBool? r).isSome then
    seenRef.modify (·.insert r.cid)
    return (true, ← onNode r)
  if ← isStr store r then
    seenRef.modify (·.insert r.cid)
    return (true, ← onNode r)
  if ← isInt store r then
    seenRef.modify (·.insert r.cid)
    return (true, ← onNode r)
  if let some xs ← seqItems? store r then
    for x in xs do
      let (ok, cont) ← streamVisitNode store seenRef cancelled onNode x
      if !cont then return (ok, false)
      if !ok then return (false, true)
    seenRef.modify (·.insert r.cid)
    return (true, ← onNode r)
  if let some (_, fieldsRef) ← ctor? store r then
    let some fields ← objectFields? store fieldsRef | return (false, true)
    for (_, vRef) in fields do
      let (ok, cont) ← streamVisitNode store seenRef cancelled onNode vRef
      if !cont then return (ok, false)
      if !ok then return (false, true)
    seenRef.modify (·.insert r.cid)
    return (true, ← onNode r)
  return (false, true)

/-- Stream reachable `NodeRef`s across visible scopes (and optional live `FNode`s) one by one
without buffering the whole scope; stops early as soon as `onNode` returns `false`. -/
def streamNodes (store : Persist.Handler) (v : Persist.Version) (visible : String → Bool)
    (extraNodes : Array FNode) (onNode : NodeRef → IO Bool) (cancelled : IO Bool := pure false)
    (terms : List Merkle.Hash := []) : IO Unit := do
  let seenRef ← IO.mkRef (∅ : Std.HashSet Merkle.Hash)
  scanRoots store v visible extraNodes terms cancelled fun r => do
    return (← streamVisitNode store seenRef cancelled onNode r).2

/-- Stream `type` query matches directly as each matching disk cursor is discovered. -/
def streamType (store : Persist.Handler) (v : Persist.Version) (visible : String → Bool)
    (extraNodes : Array FNode) (schema : Schema) (emit : Json → IO Bool) (cancelled : IO Bool := pure false) : IO Unit :=
  streamNodes store v visible extraNodes (terms := typeTerms schema) (cancelled := cancelled) fun r => do
    if ← matchesSchema store schema 0 r then
      emit (← toWireJson store r)
    else
      return true

/-- Stream `sql` query rows incrementally: unordered queries stream directly off disk cursors
as matches are found; ordered queries sort first and stream each projected row one by one. -/
def streamSql (store : Persist.Handler) (v : Persist.Version) (visible : String → Bool)
    (extraNodes : Array FNode) (p : Query.Plan) (emit : Json → IO Bool) (cancelled : IO Bool := pure false) : IO (Except String Unit) := do
  if p.order.isSome then
    let nv ← loadView store v visible extraNodes cancelled (sqlTerms p)
    match ← runSql p nv .execute with
    | .error e => return .error e
    | .ok j =>
      let rows := (j.getObjValAs? (Array Json) "rows").toOption.getD #[]
      for row in rows do
        unless ← emit row do break
      return .ok ()
  let errRef ← IO.mkRef (none : Option String)
  streamNodes store v visible extraNodes (terms := sqlTerms p) (cancelled := cancelled) fun r => do
    unless ← matchesSchema store p.schema 0 r do return true
    for f in p.filters do
      match ← matchesFilter store r f with
      | .error e => errRef.set (some e); return false
      | .ok false => return true
      | .ok true => pure ()
    let rowJson ← if p.fields.isEmpty then
        toWireJson store r
      else
        let mut proj : List (String × Json) := []
        for f in p.fields do
          match ← followFieldPath store r f with
          | .error e => errRef.set (some e); return false
          | .ok valRef => proj := proj ++ [((f.drop 1).toString, ← toWireJson store valRef)]
        pure (Json.mkObj proj)
    emit rowJson
  match ← errRef.get with
  | some e => return .error e
  | none => return .ok ()

/-- Stream `datalog` output rows one by one to `emit`. -/
def streamDatalog (store : Persist.Handler) (v : Persist.Version) (visible : String → Bool)
    (extraNodes : Array FNode) (p : Datalog.Program) (aliases : Aliases)
    (limit : Option Nat) (emit : Json → IO Bool) (cancelled : IO Bool := pure false) : IO (Except String Unit) := do
  let nv ← loadView store v visible extraNodes cancelled (datalogTerms p aliases)
  match ← runDatalog p aliases nv .execute limit with
  | .error e => return .error e
  | .ok j =>
    let rows := (j.getObjValAs? (Array Json) "rows").toOption.getD #[]
    for row in rows do
      unless ← emit row do break
    return .ok ()

end Graphlang.NodeQuery
