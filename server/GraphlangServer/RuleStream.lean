import GraphlangEngine.Datalog

/-! Demand-driven positive rules. Each suspended conjunction is registered at its
next relation. It sees each old fact once, then each new fact once. A FIFO queue
interleaves branches. Constructor arguments are shared references, so a recursive
term need only expose the finite part requested by the consumer. -/
namespace Graphlang.RuleStream
open Lean PuddingDB

private inductive Node where
  | literal (value : Json)
  | ctor (name : String) (fields : List (String × Option Nat))

private structure Goal where
  head : Datalog.Atom
  remaining : List Datalog.Atom
  vars : List String
  env : Fixpoint.Env := []

private inductive Job where
  | resume (g : Goal)
  | matchFact (g : Goal) (args : List Nat)
  | insert (relation : String) (args : List Nat)

structure Table where
  output : String
  depth : Option Nat
  private nodes : Array Node := #[]
  private ids : Std.HashMap String Nat := {}
  private seen : Std.HashSet (String × List Nat) := {}
  private facts : Std.HashMap String (List (List Nat)) := {}
  private waiting : Std.HashMap String (List Goal) := {}
  private jobs : Std.Queue Job := ∅

private abbrev M := StateT Table (Except String)

private def push (j : Job) : M Unit := modify fun t => {t with jobs := t.jobs.enqueue j}

private def intern (key : String) (node : Node) : M Nat := do
  if let some i := (← get).ids[key]? then return i
  let i := (← get).nodes.size
  modify fun t => {t with nodes := t.nodes.push node, ids := t.ids.insert key i}
  return i

private def ctor (name : String) (fields : List (String × Option Nat)) : M Nat :=
  intern ("c" ++ (toJson (name,fields)).compress) (.ctor name fields)

private partial def literal (j : Json) : M Nat := do
  if let .obj obj := j then
    if let [(name, .obj fields)] := obj.toList then
      return ← ctor name (← fields.toList.mapM fun (k,v) => do return (k, some (← literal v)))
  intern ("l" ++ j.compress) (.literal j)

private def variable? (j : Json) : Option String := do
  let .str v := j | none
  guard (v.startsWith "$" && !v.startsWith "$$" && v.length > 1)
  return v

private def term (g : Goal) (j : Json) : M Fixpoint.Term := do
  if let some v := variable? j then return .var (g.vars.idxOf v)
  if let .str s := j then
    if s.startsWith "$$" then return .const (← literal (.str (s.drop 1).toString))
  return .const (← literal j)

private def value (g : Goal) (j : Json) : M Nat := do
  let some i := (← term g j).value? g.env | throw "unbound_variable"
  return i

private def headValue (g : Goal) (j : Json) : M Nat := do
  let .ok tag := j.getObjValAs? String "$ctor" | return ← value g j
  let .ok (.obj fields) := j.getObjVal? "fields" | throw "invalid_constructor"
  ctor tag (← fields.toList.mapM fun (k,v) => do
    if v == Json.mkObj [("$self",true)] then return (k, none)
    return (k, some (← value g v)))

private partial def observe (t : Table) (id : Nat) (depth : Option Nat) : Except String Json := do
  let some n := t.nodes[id]? | throw "unknown_term"
  match n with
  | .literal v => return v
  | .ctor tag fields =>
    if depth == some 0 then return Json.mkObj [("$ref",toJson id)]
    let body ← fields.mapM fun (k,child) => do
      return (k, ← observe t (child.getD id) (depth.map (· - 1)))
    return Json.mkObj [(tag, Json.mkObj body)]

def start (p : Datalog.Program) (depth : Option Nat) : Except String Table := do
  let mut t : Table := {output := p.output, depth}
  for rule in p.rules do
    let vars := (rule.body.flatMap fun a => a.terms.filterMap variable?).toList.eraseDups
    for a in rule.body do
      if a.relation.startsWith "." then throw "Use source field projections for streaming rules"
    for j in rule.head.terms do
      if (j.getObjVal? "$ctor").isOk then
        let .ok tag := j.getObjValAs? String "$ctor" | throw "Invalid constructor name"
        let .ok (.obj fields) := j.getObjVal? "fields" | throw "Expected constructor fields"
        if tag.isEmpty || (← j.getObj?).size != 2 then throw "Invalid constructor"
        for (_,v) in fields.toList do
          if v == Json.mkObj [("$self",true)] && depth.isNone then throw "Cyclic observations require depth"
          if let some name := variable? v then
            unless vars.contains name do throw "Unbound constructor argument"
    let g : Goal := {head := rule.head, remaining := rule.body.toList, vars}
    t := {t with jobs := t.jobs.enqueue (.resume g)}
  return t

def add (relation : String) (args : List Json) : M Unit := do
  push (.insert relation (← args.mapM literal))

def Table.idle (t : Table) := t.jobs.isEmpty

/-- Perform one job. No recursive call drives another branch to completion. -/
def step : M (Option Json) := do
  let some (job, rest) := (← get).jobs.dequeue? | return none
  modify fun t => {t with jobs := rest}
  match job with
  | .resume g =>
    match g.remaining with
    | [] => push (.insert g.head.relation (← g.head.terms.toList.mapM (headValue g)))
    | a :: _ =>
      modify fun t => {t with waiting := t.waiting.insert a.relation (g :: t.waiting.getD a.relation [])}
      for args in (← get).facts.getD a.relation [] do push (.matchFact g args)
  | .matchFact g args =>
    let a :: tail := g.remaining | throw "invalid_goal"
    let terms ← a.terms.toList.mapM (term g)
    if let some env := Fixpoint.unify terms args g.env then
      push (.resume {g with remaining := tail, env})
  | .insert rel args =>
    if (← get).seen.contains (rel,args) then return none
    modify fun t => {t with seen := t.seen.insert (rel,args), facts := t.facts.insert rel (args :: t.facts.getD rel [])}
    for g in (← get).waiting.getD rel [] do push (.matchFact g args)
    let t ← get
    if rel == t.output then
      let .ok tuple := args.mapM (fun i => observe t i t.depth) | throw "invalid_term"
      return some (.arr tuple.toArray)
  return none

end Graphlang.RuleStream
