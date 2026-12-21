import GraphlangEngine.NodeQuery
import Graphlang.Mesh.Inclusion

/-! Shared relational plan over named pointers. Module paths are static. Only literal restrictions
may cross into a provider. Row-dependent probes stay on the store side. -/
namespace Graphlang.ModuleQuery
open Lean Graphlang.Mesh PuddingDB

structure Column where
  alias : String
  path : List String
  deriving BEq, Inhabited

def Column.label (c : Column) := ".".intercalate (c.alias :: c.path)

inductive Expr where
  | col (c : Column)
  | lit (j : Json)
  deriving Inhabited

structure Test where
  left : Column
  op : String
  right : Expr

structure Source where
  alias : String
  endpoint : Module.Import

structure Step extends Source where
  probe : Option Expr
  pre : Option String
  tests : List Test
  constraints : List Schema := []

structure Relations where
  program : Datalog.Program
  aliases : Query.Aliases
  projections : List (String × String × List Column)

inductive Output where
  | rows
  | nested
  | unionAll
  | lookup
  | fixpoint (relations : Relations)

structure Plan where
  steps : List Step
  fields : List Column
  count : Bool
  order : Option (String × Bool)
  mode : Query.Mode
  output : Output := .rows

private def Expr.bound (known : List String) : Expr → Bool
  | .lit _ => true
  | .col c => known.contains c.alias

/-- Prefer a known key over a scan, regardless of the order in FROM.
A live handler can receive only a name or prefix provided by the caller. -/
def schedule (sources : List Source) (tests : List Test) : Except String (List Step) := do
  let mut steps : List Step := []
  let mut known : List String := []
  let mut pending := tests
  for _ in sources do
    let mut best : Option (Nat × Step) := none
    for s in sources do
      if known.contains s.alias then continue
      let live := match s.endpoint with | .handler .. => true | _ => false
      let key := Column.mk s.alias ["name"]
      let mut probe := none
      let mut pre := none
      let mut awaitsKey := false
      for t in tests do
        if t.left == key && t.op == "startswith" then
          if let .lit (.str p) := t.right then pre := some p
        if t.op != "=" then continue
        if t.left == key && t.right.bound (if live then [] else known) then probe := some t.right
        if let .col c := t.right then
          if t.left == key && c.alias != s.alias then awaitsKey := true
          if c == key && t.left.alias != s.alias then
            awaitsKey := true
            if !live && known.contains t.left.alias then probe := some (.col t.left)
      if live && probe.isNone && pre.isNone then throw s!"Constrain {s.alias}.name with = or startsWith and a parameter"
      if live then
        if let some (.lit value) := probe then
          unless value.getStr?.toOption.any (!·.isEmpty) do throw "Expected a nonempty input name"
      -- Defer an unbound key join when another source can supply the key.
      let rank := if live then 0 else if probe.isSome then 1 else if awaitsKey then 3 else 2
      if best.all (fun x => rank < x.1) then best := some (rank, ⟨s, probe, pre, [], []⟩)
    let some (_, step) := best | throw "Missing source"
    known := step.alias :: known
    let (ready, later) := pending.partition fun t => known.contains t.left.alias && t.right.bound known
    pending := later
    steps := {step with tests := ready} :: steps
  return steps.reverse

def Step.request (s : Step) : Json :=
  match s.probe with
  | some (.lit value) => Json.mkObj [("language","pointer"),("name",value)]
  | _ => Json.mkObj [("language","pointers"),("prefix",toJson (s.pre.getD ""))]

def Plan.explain (p : Plan) : Json := .arr <| p.steps.toArray.map fun s =>
  let remote := match s.endpoint with
    | .handler .. => [("request", s.request)]
    | _ => []
  Json.mkObj ([("alias",s.alias), ("access", if s.probe.isSome then Json.str "pointer" else .str "scan"),
    ("filters",toJson s.tests.length), ("typeTests",toJson s.constraints.length)] ++ remote)


inductive Item where
  | disk (cur : Persist.Cursor)
  | live (value : Json)

abbrev Entries := Array (Option String × Item)
abbrev Row := List (String × (Option String × Item))

/-- A provider cannot smuggle in extra names or duplicate a pointer. -/
def Step.decode (s : Step) (answer : Json) : Except String Entries := do
  if let some (.lit (.str name)) := s.probe then
    let target ← answer.getObjVal? "target"
    if target.isNull then return #[]
    return #[(some name, .live (← target.getObjVal? "value"))]
  let mut result := #[]
  let mut seen : Std.HashSet String := {}
  for p in ← answer.getObjValAs? (Array Json) "pointers" do
    let name ← p.getObjValAs? String "name"
    unless name.startsWith (s.pre.getD "") && !seen.contains name do throw "invalid_answer"
    seen := seen.insert name
    result := result.push (some name, Item.live (← (← p.getObjVal? "target").getObjVal? "value"))
  return result

def pointer (store : Persist.Handler) (ptr : Persist.Cursor) : IO (Option Persist.Cursor) := do
  let some (.node edges) ← store.readAt ptr | return none
  let value := Cid.cidStr "value"
  let layout := Cid.cidStr "layout"
  unless edges.all (fun (k, _) => k.hash == value || k.hash == layout) do return none
  return (edges.find? (fun (k, _) => k.hash == value)).map Prod.snd

def pointerValue (store : Persist.Handler) (v : Persist.Version) (scope key : String) :
    IO (Option Persist.Cursor) := do
  let some ptr ← store.cursorOf v ⟨scope, Read.ofStr key⟩ | return none
  pointer store ptr

private def scan (store : Persist.Handler) (v : Persist.Version) (scope : String) (pre : Option String)
    (cancel : IO Bool) : IO Entries := do
  let some root ← store.scopeRoot v scope | return #[]
  let entries ← IO.mkRef (#[] : Entries)
  discard <| store.scanTrie root cancel fun k ptr => do
    if let some key ← NodeQuery.readStr? store (.disk k) then
      if key.startsWith (pre.getD "") then
        if let some cur ← pointer store ptr then entries.modify (·.push (some key, .disk cur))
    else if pre.isNone then
      if let some (.node [(tag, _)]) ← store.readAt k then
        if tag.hash == Cid.cid (Data.kind 9) then entries.modify (·.push (none, .disk ptr))
    return true
  entries.get

private def read (store : Persist.Handler) (r : Row) (c : Column) : IO (Option Json) := do
  let some (name, item) := r.lookup c.alias | return none
  if c.path == ["name"] then return name.map Json.str
  let fields := c.path.drop 1
  match item with
  | .disk cur =>
    if fields.isEmpty then return some (← NodeQuery.toWireJson store (.disk cur))
    let .ok val ← NodeQuery.followFieldPath store (.disk cur) ("." ++ ".".intercalate fields)
      | return none
    return some (← NodeQuery.toWireJson store val)
  | .live j =>
    let mut value := j
    for field in fields do
      if let .ok child := value.getObjVal? field then value := child
      else
        let .obj obj := value | return none
        let [(_, body)] := obj.toList | return none
        let .ok child := body.getObjVal? field | return none
        value := child
    return some value

private def eval (store : Persist.Handler) (r : Row) : Expr → IO (Option Json)
  | .lit j => pure (some j)
  | .col c => read store r c

private def cmp (a b : Json) : Option Ordering := do
  if let .str x := a then
    let .str y := b | none
    return compare x y
  let x ← (fromJson? a : Except String Int).toOption
  let y ← (fromJson? b : Except String Int).toOption
  return compare x y

private def accepts (store : Persist.Handler) (r : Row) (t : Test) : IO Bool := do
  let some a ← read store r t.left | return false
  let some b ← eval store r t.right | return false
  if t.op == "=" then return a == b
  if t.op == "!=" then return a != b
  if t.op == "contains" || t.op == "startswith" then
    let .str x := a | return false
    let .str y := b | return false
    return if t.op == "contains" then x.contains y else x.startsWith y
  let some ord := cmp a b | return false
  return match t.op with
    | "<" => ord == .lt
    | "<=" => ord != .gt
    | ">" => ord == .gt
    | _ => ord != .lt

private def project (store : Persist.Handler) (fields : List Column) (r : Row) : IO (Option Json) := do
  let mut pairs := []
  for c in fields do
    let some value ← read store r c | return none
    pairs := (c.label, value) :: pairs
  return some (Json.mkObj pairs)

/-- Structural membership is a unary constraint available to every query.
A disk cursor can be checked without rendering the complete record. -/
private def satisfiesTypes (store : Persist.Handler) (constraints : List Schema) (item : Item) : IO Bool := do
  if constraints.isEmpty then return true
  let ref ← match item with
    | .disk cur => pure (NodeQuery.NodeRef.disk cur)
    | .live j => do
      let .ok value := Value.fromJson? j | return false
      pure (.ofFNode (Persist.ofValue value))
  constraints.allM fun schema => NodeQuery.matchesSchema store schema 0 ref

/-- All native sources share one version. Scan each unbound source once and
apply predicates as soon as both operands are available. -/
private def Plan.joinRows (p : Plan) (store : Persist.Handler) (v : Persist.Version)
    (live : List (String × Entries)) (cancel : IO Bool) : IO (Except String (Array Row)) := do
  let mut rows : Array Row := #[[]]
  let mut budget := 1000000
  for s in p.steps do
    if rows.isEmpty then break
    let base ← match s.endpoint with
      | .query scope => if s.probe.isSome then pure #[] else scan store v scope s.pre cancel
      | _ => pure ((live.lookup s.alias).getD #[])
    let mut next := #[]
    for r in rows do
      if ← cancel then return .error "cancelled"
      let mut entries := base
      if let .query scope := s.endpoint then
        if let some expr := s.probe then
          let some (.str key) ← eval store r expr
            | if let .lookup := p.output then return .error "invalid_selection" else continue
          let some cur ← pointerValue store v scope key | continue
          entries := #[(some key, .disk cur)]
      for entry in entries do
        if budget == 0 then return .error "query_limit"
        budget := budget - 1
        if budget % 256 == 0 && (← cancel) then return .error "cancelled"
        unless ← satisfiesTypes store s.constraints entry.2 do continue
        let row := (s.alias, entry) :: r
        if ← s.tests.allM (accepts store row) then next := next.push row
    rows := next
  return .ok rows

private def Plan.render (p : Plan) (store : Persist.Handler) (rows : Array Row)
    (cancel : IO Bool) : IO (Except String (Array Json)) := do
  let mut result := #[]
  let mut groups : Std.HashMap String (Json × Nat) := {}
  for row in rows do
    if ← cancel then return .error "cancelled"
    if let .unionAll := p.output then
      let [(a, name, _)] := row | return .error "invalid_query"
      let some value ← read store row ⟨a, ["value"]⟩ | continue
      result := result.push (Json.mkObj [("module",a), ("name",toJson name), ("value",value)])
      continue
    let some out ← project store p.fields row
      | if let .lookup := p.output then return .error "missing_field" else continue
    if let .lookup := p.output then
      if p.fields.isEmpty then
        let some value ← read store row ⟨"target", ["value"]⟩ | return .error "missing_field"
        result := result.push value
      else
        result := result.push (Json.mkObj (p.fields.map fun c =>
          (".".intercalate c.path.tail, (out.getObjVal? c.label).toOption.getD .null)))
      continue
    if p.count then
      let k := out.compress
      groups := groups.insert k (out, (groups.getD k (out, 0)).2 + 1)
    else result := result.push out
  if p.count then
    if groups.isEmpty && p.fields.isEmpty then result := #[Json.mkObj [("count", 0)]]
    for (_, (out, n)) in groups.toList do result := result.push (out.setObjVal! "count" (toJson n))
  if let some (key, desc) := p.order then
    let get := fun (j : Json) => (j.getObjVal? key).toOption.getD .null
    if let some first := result[0]? then
      unless result.all (fun j => (cmp (get first) (get j)).isSome) do return .error "invalid_order"
    result := result.qsort fun a b => cmp (get a) (get b) == some (if desc then .gt else .lt)
  return .ok result

private def nested (obj : Json) (value : Json) : List String → Json
  | [] => value
  | key :: rest =>
    let child := (obj.getObjVal? key).toOption.getD (Json.mkObj [])
    obj.setObjVal! key (nested child value rest)

/-- Project only the fields a rule source declares, then use the existing
native edge index and checked fixpoint solver. -/
private def relationRow (store : Persist.Handler) (row : Row) (tag : String)
    (fields : List Column) : IO (Except String (Option NodeQuery.NodeRef)) := do
  let mut args := #[]
  for c in fields do
    let some j ← read store row c | return .ok none
    let .ok value := Value.fromJson? j | return .error "invalid_value"
    args := args.push ("f" ++ toString args.size, value)
  return .ok (some (.ofFNode (Persist.ofValue (.ctor tag args))))

def Plan.run (p : Plan) (store : Persist.Handler) (v : Persist.Version)
    (live : List (String × Entries)) (cancel : IO Bool) : IO (Except String (Array Json)) := do
  let branches := match p.output with
    | .unionAll | .fixpoint _ => p.steps.map (fun step => [step])
    | _ => [p.steps]
  let mut roots := #[]
  let mut results := #[]
  for steps in branches do
    match ← Plan.joinRows {p with steps} store v live cancel with
    | .error e => return .error e
    | .ok rows =>
      if let .fixpoint rel := p.output then
        for row in rows do
          if ← cancel then return .error "cancelled"
          for (a, tag, fields) in rel.projections do
            if !(row.lookup a).isSome then continue
            match ← relationRow store row tag fields with
            | .error e => return .error e
            | .ok (some r) => roots := roots.push r
            | .ok none => pure ()
      else
        match ← p.render store rows cancel with
        | .error e => return .error e
        | .ok batch => results := results ++ batch
  if let .fixpoint rel := p.output then
    let view ← NodeQuery.viewOfRoots store roots cancel
    if ← cancel then return .error "cancelled"
    let result ← NodeQuery.runDatalog rel.program rel.aliases view .execute (some 5000000)
    return result >>= fun j => j.getObjValAs? (Array Json) "rows"
  if let .nested := p.output then
    results := results.map fun row =>
      p.fields.foldl (fun acc c => nested acc ((row.getObjVal? c.label).toOption.getD .null)
        (c.alias :: c.path)) (Json.mkObj [])
  return .ok results

end Graphlang.ModuleQuery
