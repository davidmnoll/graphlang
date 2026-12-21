import Graphlang.Mesh.Lookup
import GraphlangServer.Eval
import GraphlangServer.ModuleQuery

namespace Graphlang.ModuleQuery
open Lean Graphlang.Mesh PuddingDB

private def bindSources (scope : String) (bindings : Json) (names : List String) :
    Except String (List Source) := do
  unless names.eraseDups == names && names.length ≤ 16 && (← bindings.getObj?).size == names.length do
    throw "Bind each FROM alias once (up to 16)"
  let sources ← names.mapM fun a => do
    unless Query.validField ("." ++ a) && !a.contains '.' do throw "Invalid alias"
    let path ← bindings.getObjValAs? (List String) a
    let some endpoint := Module.Import.decode ("modules" :: "query" :: path) | throw "Invalid module"
    return Source.mk a endpoint
  unless sources.any (·.endpoint == .query scope) do throw "Include the addressed store"
  return sources

private def column (names : List String) (s : String) : Except String Column := do
  let a :: path := s.splitOn "." | throw "Expected alias.field"
  unless names.contains a && Query.validField ("." ++ s) &&
      (path == ["name"] || path.head? == some "value") do
    throw s!"Unknown column {s}. Use alias.name or alias.value[.field]"
  return ⟨a, path⟩

private def commaList : List String → Except String (List String)
  | [one] => pure [one]
  | x :: "," :: rest => return x :: (← commaList rest)
  | _ => throw "Expected a comma-separated list"

private def predicates (names : List String) (params : Json) :
    List String → Except String (List Test)
  | lhs :: op :: rhs :: rest => do
    let left ← column names lhs
    let op := op.toLower
    unless ["=","!=","<",">","<=",">=","contains","startswith"].contains op do
      throw "Unknown comparison"
    let right ← if rhs.startsWith "$" then
        pure (Expr.lit (← params.getObjVal? (rhs.drop 1).toString))
      else if (rhs.splitOn ".").head?.any names.contains then
        pure (.col (← column names rhs))
      else pure (.lit (← Json.parse rhs))
    let test := Test.mk left op right
    if rest.isEmpty then return [test]
    let word :: more := rest | throw "Expected AND"
    unless word.toLower == "and" do throw "Expected AND"
    return test :: (← predicates names params more)
  | _ => throw "Expected a comparison"

def sql (scope : String) (q : Json) : Except String Plan := do
  let bindings ← q.getObjVal? "modules"
  let sql ← q.getObjValAs? String "spec"
  let mode ← if (q.getObjVal? "mode").isOk then q.getObjValAs? Query.Mode "mode" else pure .execute
  let first :: rest := Query.tokens sql | throw "Expected SELECT"
  unless first.toLower == "select" do throw "Expected SELECT"
  let projection := rest.takeWhile (·.toLower != "from")
  let _ :: tail := rest.drop projection.length | throw "Expected FROM"
  let froms := tail.takeWhile fun w => !["where","group","order"].contains w.toLower
  let names ← commaList froms
  let sources ← bindSources scope bindings names
  let cols ← commaList projection
  let count := cols.getLast?.any (·.toLower == "count(*)")
  let fields ← (if count then cols.dropLast else cols).mapM (column names)
  unless fields.eraseDups == fields do throw "Duplicate projection"
  let tail := tail.drop froms.length
  let wherePart := tail.takeWhile fun w => !["group","order"].contains w.toLower
  let tests ← match wherePart with
    | [] => pure []
    | w :: ps => do
      unless w.toLower == "where" do throw "Expected WHERE"
      predicates names ((q.getObjVal? "params").toOption.getD .null) ps
  let tail := tail.drop wherePart.length
  let group := tail.takeWhile (·.toLower != "order")
  if count && !fields.isEmpty then
    let g :: b :: keys := group | throw "Expected GROUP BY"
    unless g.toLower == "group" && b.toLower == "by" && (← commaList keys) == fields.map Column.label do
      throw "Group by the projected columns"
  else unless group.isEmpty do throw "Unexpected GROUP BY"
  let order ← match tail.drop group.length with
    | [] => pure none
    | o :: b :: key :: dir => do
      unless o.toLower == "order" && b.toLower == "by" &&
          ((fields.map Column.label).contains key || (count && key == "count")) &&
          [[],["asc"],["desc"]].contains (dir.map String.toLower) do throw "Order by a projected column"
      pure (some (key, dir.map String.toLower == ["desc"]))
    | _ => throw "Expected ORDER BY"
  return ⟨← schedule sources tests, fields, count, order, mode, .rows⟩

/-- Each declaration becomes a relation containing only its projected columns.
The original Datalog rule syntax and validation apply unchanged. -/
private def relations (names : List String) (p : Datalog.Program) : Except String Output := do
  let mut aliases : Query.Aliases := []
  let mut projections := []
  let mut sources := #[]
  for src in p.sources do
    unless names.contains src.type do throw "Unknown module alias"
    let fields ← src.fields.toList.mapM fun f => do
      unless f.startsWith "." do throw "Expected .name or .value.field"
      column names (src.type ++ (if f == "." then ".value" else f))
    let tag := "Relation" ++ toString sources.size
    let args := (Array.range fields.length).map fun i => ("f" ++ toString i, 1)
    let schema : Schema := ⟨#[.sum #[(tag, args)], .any], false⟩
    aliases := (tag, schema) :: aliases
    projections := (src.type, tag, fields) :: projections
    sources := sources.push {src with type := tag, fields := args.map fun a => "." ++ a.1}
  unless names.all (fun a => p.sources.any (·.type == a)) ||
      (p.sources.isEmpty && names.length == 1) do throw "Unused module"
  let program := {p with sources}
  discard <| NodeQuery.validateDatalog program aliases
  return .fixpoint ⟨program, aliases, projections⟩

/-- Basic graph patterns lower to a positive rule, including repeated variables. -/
private def triples (names : List String) (spec : Json) : Except String Datalog.Program := do
  let vars ← spec.getObjValAs? (Array String) "select"
  unless !vars.isEmpty && vars.all (fun v => v.startsWith "$" && !v.startsWith "$$" && v.length > 1) do
    throw "Select variables beginning with $"
  let sources := names.toArray.map fun a =>
    Datalog.Source.mk ("source_" ++ a) a #[".value.subject", ".value.predicate", ".value.object"]
  let patterns ← spec.getObjValAs? (Array (Array Json)) "where"
  let body ← patterns.mapM fun terms => do
    let #[.str a, s, p, o] := terms | throw "Expected [alias, subject, predicate, object]"
    unless names.contains a do throw "Unknown triple source"
    return Datalog.Atom.mk ("source_" ++ a) #[s,p,o]
  unless names.all (fun a => body.any (·.relation == "source_" ++ a)) do throw "Unused triple source"
  return ⟨sources, #[⟨⟨"answer", vars.map Json.str⟩, body⟩], "answer"⟩

private def restrictions (names : List String) (q : Json) : Except String (List Test) := do
  let reads := (q.getObjVal? "reads").toOption.getD (Json.mkObj [])
  (← reads.getObj?).toList.mapM fun (a, r) => do
    unless names.contains a do throw "Unknown read alias"
    let [(k, .str v)] := (← r.getObj?).toList | throw "Expected name or prefix"
    unless k == "name" || k == "prefix" do throw "Expected name or prefix"
    return ⟨⟨a, ["name"]⟩, if k == "name" then "=" else "startswith", .lit (.str v)⟩

/-- A deliberately small read-only GraphQL selection grammar. Arguments bind
a pointer name, a prefix or the column supplying the name for a join. -/
private def lexSelection (text : String) : Except String (List String) := do
  let mut out := #[]
  let mut word := ""
  let mut quoted := false
  let mut escape := false
  for c in text.toList do
    if quoted then
      word := word.push c
      if escape then escape := false
      else if c == '\\' then escape := true
      else if c == '"' then
        out := out.push word
        word := ""
        quoted := false
    else if c.isWhitespace || "{},():\"".contains c then
      if !word.isEmpty then out := out.push word
      word := ""
      if c == '"' then
        quoted := true
        word := "\""
      else if !c.isWhitespace && c != ',' then out := out.push (String.singleton c)
    else word := word.push c
  unless !quoted && word.isEmpty do throw "Unclosed selection"
  return out.toList

private def graphql (sources : List Source) (mode : Query.Mode) (text : String) : Except String Plan := do
  let names := sources.map (·.alias)
  let tokens ← lexSelection text
  let "{" :: "join" :: "{" :: rest := (if tokens.head? == some "query" then tokens.drop 1 else tokens)
    | throw "Expected { join { ... } }"
  let mut tail := rest
  let mut path : List String := []
  let mut tests := []
  let mut fields := []
  let mut seen := []
  for _ in rest do
    if tail == ["}","}"] && path.isEmpty then break
    let key :: after := tail | throw "Unclosed selection"
    tail := after
    if key == "}" then
      if path.isEmpty then throw "Unexpected closing brace"
      path := path.dropLast
      continue
    unless Query.validField ("." ++ key) && !key.contains '.' do throw "Expected field"
    if path.isEmpty then
      unless names.contains key && !seen.contains key do throw "Unknown or duplicate source"
      seen := key :: seen
      if let "(" :: arg :: ":" :: literal :: ")" :: more := tail then
        let value ← (← Json.parse literal).getStr?
        let rhs ← match arg with
          | "name" | "prefix" => pure (Expr.lit (.str value))
          | "by" => pure (.col (← column names value))
          | _ => throw "Expected name, prefix or by"
        tests := Test.mk ⟨key, ["name"]⟩ (if arg == "prefix" then "startswith" else "=") rhs :: tests
        tail := more
    if let "{" :: more := tail then
      if more.head? == some "}" || path.length ≥ 32 then throw "Empty or too deep selection"
      path := path ++ [key]
      tail := more
    else
      let c ← column names (".".intercalate (path ++ [key]))
      if fields.any (fun f : Column => f.alias == c.alias &&
          (f.path.isPrefixOf c.path || c.path.isPrefixOf f.path)) then throw "Conflicting fields"
      fields := c :: fields
  unless seen.length == names.length && path.isEmpty && tail == ["}","}"] do throw "Invalid selection"
  return ⟨← schedule sources tests, fields, false, none, mode, .nested⟩

private def lower (scope : String) (q : Json) : Except String Plan := do
  let lang ← q.getObjValAs? String "language"
  if lang == "lookup" then
    if (q.getObjVal? "modules").isOk then throw "Lookup already specifies its sources"
    let some p := Lookup.decode (Eval.data (← q.getObjVal? "spec")) | throw "Invalid lookup"
    unless scope == p.scope && p.fields.all (fun f => Query.validField ("." ++ f)) do throw "Invalid lookup"
    let sources := [Source.mk "input" p.source, Source.mk "target" (.query scope)]
    let tests := [Test.mk ⟨"input", ["name"]⟩ "=" (.lit (.str p.name)),
                  Test.mk ⟨"target", ["name"]⟩ "=" (.col ⟨"input", ["value"]⟩)]
    let fields := p.fields.map fun f => Column.mk "target" ("value" :: f.splitOn ".")
    return ⟨← schedule sources tests, fields, false, none, .execute, .lookup⟩
  if lang == "sql" then return ← sql scope q
  let bindings ← q.getObjVal? "modules"
  let names := (← bindings.getObj?).toList.map Prod.fst
  let sources ← bindSources scope bindings names
  let mode ← if (q.getObjVal? "mode").isOk then q.getObjValAs? Query.Mode "mode" else pure .execute
  let spec ← q.getObjVal? "spec"
  if lang == "graphql" then return ← graphql sources mode (← spec.getStr?)
  let tests ← restrictions names q
  let output ← match lang with
    | "type" => pure Output.unionAll
    | "datalog" => relations names (← fromJson? spec)
    | "triples" => relations names (← triples names spec)
    | _ => throw "Unsupported module query"
  return ⟨← schedule sources tests, [], false, none, mode, output⟩

private def checkedSchema (j : Json) : Except String Schema := do
  let schema : Schema ← fromJson? j
  if schema.refined || schema.shapes.isEmpty then throw "Expected an unrefined schema"
  return schema

def plan (scope : String) (q : Json) : Except String Plan := do
  let p ← lower scope q
  if let .fixpoint rel := p.output then
    if (q.getObjValAs? Bool "stream").toOption != some true then
      if rel.program.sources.isEmpty || rel.program.rules.any (fun r =>
          r.head.terms.any fun j => (j.getObjVal? "$ctor").isOk) then
        throw "Constructor and source-free rules require a stream"
  let lang ← q.getObjValAs? String "language"
  if ["sql","graphql","lookup"].contains lang && (q.getObjVal? "reads").isOk then
    throw "Use source predicates for this language"
  let types ← ((q.getObjVal? "types").toOption.getD (Json.mkObj [])).getObj?
  for (alias, _) in types.toList do
    unless p.steps.any (·.alias == alias) do throw "Unknown type constraint alias"
  let common ← if lang == "type" then pure [← checkedSchema (← q.getObjVal? "spec")] else pure []
  let steps ← p.steps.mapM fun s => do
    let constraints ← match types.get? s.alias with
      | none => pure common
      | some j => pure ((← checkedSchema j) :: common)
    return {s with constraints}
  return {p with steps}

end Graphlang.ModuleQuery
