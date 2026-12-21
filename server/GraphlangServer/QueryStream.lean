import GraphlangServer.ModuleQuery
import GraphlangServer.RuleStream

/-! A cursor per independent input. Advance one input at a time and join only
its delta against the memoized prefixes of the others. Indexed dependent
lookups need no scan. A suspended emit holds the continuation of the walk. -/
namespace Graphlang.ModuleQuery
open Lean Graphlang.Mesh PuddingDB

abbrev Flow := ExceptT String IO
abbrev Entry := Option String × Item
abbrev Pull := Flow (Option Entry)
abbrev Remote := Step → Json → Flow Json
abbrev Emit := Json → Flow Unit

private def checkStop (cancel : IO Bool) : Flow Unit := do
  if ← cancel then throw "cancelled"

private def diskPull (store : Persist.Handler) (v : Persist.Version) (scope : String)
    (s : Step) (cancel : IO Bool) : IO Pull := do
  if let some (.lit j) := s.probe then
    let done ← IO.mkRef false
    return do
      if ← done.swap true then return none
      let .str key := j | return none
      let some cur ← pointerValue store v scope key | return none
      return some (some key, .disk cur)
  let stack ← IO.mkRef (← store.scopeRoot v scope).toList
  let leaf ← IO.mkRef ([] : List (Persist.Cursor × Persist.Cursor))
  return do
    repeat
      checkStop cancel
      if let (k,ptr) :: rest ← leaf.get then
        leaf.set rest
        if let some key ← NodeQuery.readStr? store (.disk k) then
          if key.startsWith (s.pre.getD "") then
            if let some cur ← pointer store ptr then return some (some key, .disk cur)
        else if s.pre.isNone then
          if let some (.node [(tag, _)]) ← store.readAt k then
            if tag.hash == Cid.cid (Data.kind 9) then return some (none, .disk ptr)
      else
        let cur :: rest ← stack.get | return none
        stack.set rest
        let some (.node es) ← store.readAt cur | continue
        if let [(tag, branches)] := es then
          if tag.hash == Cid.cid (Data.kind 10) then
            if let some (.node children) ← store.readAt branches then
              stack.set (children.map Prod.snd ++ rest)
            continue
        leaf.set es
    return none

/-- Old providers can return a complete listing. Cooperative providers return
one bounded page and an optional continuation at the last name in that page. -/
private def livePull (s : Step) (remote : Remote) : IO Pull := do
  let buffer ← IO.mkRef ([] : List Entry)
  let done ← IO.mkRef false
  let after ← IO.mkRef (none : Option String)
  let revision ← IO.mkRef (none : Option String)
  return do
    if let e :: rest ← buffer.get then
      buffer.set rest
      return some e
    if ← done.get then return none
    let prev ← after.get
    let mut request := s.request
    if s.probe.isNone then request := request.setObjVal! "limit" 1
    if let some key := prev then request := request.setObjVal! "after" (.str key)
    let page ← remote s request
    let .ok id := page.getObjValAs? String "id" | throw "invalid_answer"
    if (← revision.get).any (· != id) then throw "source_changed"
    revision.set (some id)
    let .ok entries := s.decode page | throw "invalid_answer"
    let next := (page.getObjVal? "next").toOption
    if prev.isSome || next.isSome then
      let mut last := prev
      for (key,_) in entries do
        let some k := key | throw "invalid_answer"
        if last.any (· >= k) then throw "invalid_answer"
        last := some k
      if let some j := next then
        let .str k := j | throw "invalid_answer"
        unless s.probe.isNone && !entries.isEmpty && last == some k do throw "invalid_answer"
        after.set (some k)
    done.set next.isNone
    buffer.set (entries.toList.drop 1)
    return entries[0]?

private def Step.dependent (s : Step) := match s.probe with
  | some (.col _) => true
  | _ => false

private abbrev Prefixes := Std.HashMap String Entries

private def combinations (store : Persist.Handler) (v : Persist.Version)
    (cache : Prefixes) (fresh : String) (entry : Entry) (cancel : IO Bool)
    (yieldRow : Row → Flow Unit) (strict : Bool) (charge : Flow Unit) : List Step → Row → Flow Unit
  | [], row => yieldRow row
  | s :: rest, row => do
    checkStop cancel
    let mut entries := if fresh == s.alias then #[entry] else cache.getD s.alias #[]
    if s.dependent then
      let (.query scope, some expr) := (s.endpoint, s.probe) | throw "invalid_query"
      let some (.str key) ← eval store row expr | if strict then throw "invalid_selection" else return
      let some cur ← pointerValue store v scope key | return
      entries := #[(some key, .disk cur)]
    for e in entries do
      checkStop cancel
      charge
      let r := (s.alias,e) :: row
      if (← satisfiesTypes store s.constraints e.2) && (← s.tests.allM (fun t => do return ← accepts store r t)) then
        combinations store v cache fresh entry cancel yieldRow strict charge rest r

private def addFacts (rel : Relations) (store : Persist.Handler) (row : Row)
    (t : RuleStream.Table) : Flow RuleStream.Table := do
  let mut table := t
  for (a, tag, fields) in rel.projections do
    unless (row.lookup a).isSome do continue
    let some src := rel.program.sources.find? (·.type == tag) | throw "invalid_source"
    let mut args := #[]
    for c in fields do
      let some val ← read store row c | break
      args := args.push val
    if args.size == fields.length then
      let (_, next) ← liftExcept ((RuleStream.add src.relation args.toList).run table)
      table := next
  return table

def Plan.drive (p : Plan) (store : Persist.Handler) (v : Persist.Version)
    (remote : Remote) (cancel : IO Bool) (emit : Emit) (rules : Option RuleStream.Table) (streaming : Bool) :
    Flow Unit := do
  let independent := match p.output with | .unionAll | .fixpoint _ => true | _ => false
  let strict := match p.output with | .lookup => true | _ => false
  let mut pulls : Std.Queue (Step × Pull) := ∅
  for s in p.steps do
    if s.dependent then continue
    if let .fixpoint rel := p.output then
      if rel.program.sources.isEmpty then continue
    let pull ← match s.endpoint with
      | .query scope => diskPull store v scope s cancel
      | _ => livePull s remote
    pulls := pulls.enqueue (s,pull)
  let share := !independent && (p.steps.filter (!·.dependent)).length > 1
  let mut cache : Prefixes := {}
  let table ← IO.mkRef rules
  let roots ← IO.mkRef (#[] : Array NodeQuery.NodeRef)
  let budget ← IO.mkRef 1000000
  let charge : Flow Unit := do
    if !streaming then
      if (← budget.get) == 0 then throw "query_limit"
      budget.modify (· - 1)
  let buffered ← IO.mkRef (#[] : Array Row)
  let yieldRow := fun row => do
    if let .fixpoint rel := p.output then
      if let some t ← table.swap none then
        table.set (some (← addFacts rel store row t))
      else
        -- A request for the complete finite answer uses the checked solver.
        for (a,tag,fields) in rel.projections do
          if (row.lookup a).isSome then
            if let some root ← ExceptT.mk (relationRow store row tag fields) then
              roots.modify (·.push root)
    else if p.count || p.order.isSome then
      buffered.modify (·.push row)
    else
      for value in ← ExceptT.mk (p.render store #[row] cancel) do
        if let .nested := p.output then
          emit (p.fields.foldl (fun acc c => nested acc ((value.getObjVal? c.label).toOption.getD .null)
            (c.alias :: c.path)) (Json.mkObj []))
        else emit value
  repeat
    checkStop cancel
    -- Bound the work per turn so a generative rule cannot starve another source.
    if let some t ← table.swap none then
      let mut current := t
      for _ in [:32] do
        if current.idle then break
        checkStop cancel
        let (out, next) ← liftExcept (RuleStream.step.run current)
        current := next
        if let some value := out then emit value
      table.set (some current)
    let some ((s,pull), rest) := pulls.dequeue? | do
      if (← table.get).any (!·.idle) then continue
      break
    pulls := rest
    let some e ← pull | do
      if share && (cache.getD s.alias #[]).isEmpty then break
      continue
    pulls := pulls.enqueue (s,pull)
    combinations store v cache s.alias e cancel yieldRow strict charge (if independent then [s] else p.steps) []
    if share then cache := cache.insert s.alias ((cache.getD s.alias #[]).push e)
  if let .fixpoint rel := p.output then
    if !streaming then
      let view ← NodeQuery.viewOfRoots store (← roots.get) cancel
      checkStop cancel
      let result ← ExceptT.mk (NodeQuery.runDatalog rel.program rel.aliases view .execute (some 5000000))
      for value in ← liftExcept (result.getObjValAs? (Array Json) "rows") do emit value
  if p.count || p.order.isSome then
    for value in ← ExceptT.mk (p.render store (← buffered.get) cancel) do emit value

end Graphlang.ModuleQuery
