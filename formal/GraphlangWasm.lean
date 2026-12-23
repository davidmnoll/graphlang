import Graphlang.Mesh.Canon

namespace Graphlang.Wasm
open Fos.Core.Finite Mesh.Canon

variable {m : Type → Type} [Monad m] {N σ : Type} [DecidableEq N] [Ord N]

/-- Record positions are ordinary structural indices. A sequence retains
    distinct occurrences even when values coincide. -/
def record (s : Stdlib.Access m N σ) (put : FNode → m N) (xs : List N) : m N := do
  let zero ← put fZero
  let mut index := zero
  let mut rows := []
  for x in xs do
    unless rows.isEmpty do index ← s.make [(zero,index)]
    rows := (x,index) :: rows
  s.make rows.reverse

private def witness (s : Stdlib.Access m N σ) (put : FNode → m N) (w : Trace N)
    (position : Nat → m N := fun i => put (fIndex i)) : m N := do
  let hits ← w.2.mapM fun h => do
    let path ← h.actPath.mapM fun step => do
      let (side,i) := match step with
        | .rowL i => (0,i)
        | .rowR i => (1,i)
        | .chainProj i => (2,i)
        | .chainHead i => (3,i)
      s.make [(← put (fIndex i), ← put (fIndex side))]
    record s put [← record s put path,h.env,h.slot,← position h.rowIdx]
  record s put [w.1,← record s put hits]

/-- A UTF-8 record. Each byte is an eight-slot record, least significant bit first. -/
def symbol (s : Stdlib.Access m N σ) (put : FNode → m N) (name : String) : m N := do
  let zero ← put fZero
  let one ← put fOne
  let positions ← (List.range 8).mapM fun i => put (fIndex i)
  let bytes ← name.toUTF8.data.toList.mapM fun byte =>
    s.make (Store.byteRows positions zero one byte)
  record s put bytes

/-- A grouped projection can delegate an unresolved key to another
    projection in its scope. Only functional columns can be opened this way.
    The scope maps names to modes, so recursive policies need no cyclic nodes. -/
private partial def grouped (s : Stdlib.Access m N σ)
    (family : List (N × N)) (plan output : N) (byPair : Bool)
    (send : Option (N → List (N × N) → Option (List N) → m Bool))
    (only : Option N) (policy : Option (N × N × N × N × N)) :
    m (Stdlib.Access.GroupResult N) := do
  let mut current := plan
  let mut fields := none
  let mut fallback := none
  if let some (env,mode,keys,otherwiseKey,rule) := policy then
    let [spec] ← s.fibre env mode | return .missing [mode]
    match ← s.fibre spec keys with
    | [f] => fields := some f
    | [] => pure ()
    | _ => return .missing [mode]
    match ← s.fibre spec otherwiseKey with
    | [f] => fallback := some f
    | [] => pure ()
    | _ => return .missing [mode]
    match ← s.fibre spec rule with
    | [p] => current := p
    | [] => pure ()
    | _ => return .missing [mode]
  let resolve := fun k (input : List (N × N)) => do
    let some (env,_,keys,otherwiseKey,rule) := policy | return none
    let targets ← match fields with
      | none => pure []
      | some fs => s.fibre fs k
    let [next] := if targets.isEmpty then fallback.toList else targets | return none
    let cols := family.map Prod.snd
    unless cols.length == cols.eraseDups.length && cols.all (fun c => (s.hit input c).length == 1) do
      return none
    let .built result ← grouped s input plan output byPair none none
      (some (env,next,keys,otherwiseKey,rule)) | return none
    return some [result]
  s.each (← s.projection current) family output byPair send resolve only

/-- Follow a structural sequence of keys. The graph supplies the edge and
    payload fields and the projection that constructs a replacement payload.
    Reads seek down one spine. A write rebuilds just that spine. -/
private def focus (s : Stdlib.Access m N σ) (put : FNode → m N) (input config plan args : N)
    (output : Option N) (emit : Nat → N → m Bool) (fail : String → m Bool) : m Bool := do
  let key := fun i => put (fIndex i)
  let z ← key 0
  let [root] ← s.fibre args z | return ← fail "missing or ambiguous root"
  let [path] ← s.fibre args (← key 1) | return ← fail "missing or ambiguous path"
  let [edge] ← s.fibre config (← key 4) | return ← fail "missing edge field"
  let payload ← s.fibre config (← key 5)
  if payload.length > 1 then return ← fail "ambiguous payload field"
  let mut here := root
  let mut frames := []
  let mut index := z
  let mut cur ← s.openRows path none
  while let some (_,tail) ← s.next cur do
    let [step] ← s.fibre path index | return ← fail "expected a dense path"
    let links ← s.fibre here edge
    if links.length > 1 then return ← fail "ambiguous edges"
    let children := links.head?.getD z
    let child ← s.fibre children step
    if child.length > 1 then return ← fail "ambiguous child"
    if child.isEmpty then
      if output.isSome then return true
      if payload.isEmpty then return ← emit 1 input
    if output.isNone then frames := (children,step) :: (here,edge) :: frames
    here := child.head?.getD z
    index ← s.make [(z,index)]
    cur := tail
  if let some field := output then
    let [payload] := payload | return ← emit 0 here
    if field != edge then
      for v in ← s.fibre here field do
        unless ← emit 0 v do return false
      return true
    let mut stack := []
    repeat
      for v in ← s.fibre here payload do
        unless ← emit 0 v do return false
      for children in ← s.fibre here edge do
        stack := (← s.openRows children none) :: stack
      repeat
        let cursor :: rest := stack | return true
        stack := rest
        if let some ((_,child,_),next) ← s.next cursor then
          stack := next :: rest
          here := child
          break
  let replace := fun h k (vs : List N) => do
    let kept := (← s.rows h).filter (fun p => p.2 != k)
    s.make (kept ++ vs.map (·,k))
  let (some rs,_) ← (← s.projection plan) (s.fibre input) [] | return ← emit 1 input
  if let [field] := payload then
    let replacement ← if rs.isEmpty then pure [] else do pure [← s.make rs]
    here ← replace here field replacement
  else
    -- Whole-node edits are conditional, including edits of the root.
    unless s.hit rs z == [here] do return ← emit 1 input
    let [next] := s.hit rs (← key 1) | return ← emit 1 input
    here := next
  for (parent,k) in frames do
    here ← replace parent k (if !payload.isEmpty && here == z then [] else [here])
  emit 0 here

/-- An application pairs the argument with a callable graph. The graph
    binds a plan, an optional input projection and an optional output key. -/
private partial def dispatch (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (emit : Nat → N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)) := none) : m Bool := do
  let some (input,program) ← s.singleton? request | return ← fail "expected one application"
  let some (config,cap) ← s.singleton? program | return ← fail "expected a callable node"
  let key := fun i => put (fIndex i)
  -- Compose ordinary callables, forwarding unanswered requests unchanged.
  for required in ← s.fibre config (← key 7) do
    for (field,_) in ← s.rows required do
      unless (← s.fibre input field).length == 1 do return ← emit 1 input
  let next ← s.fibre config (← key 3)
  if next.length > 1 then return ← fail "ambiguous continuation"
  let emit := fun tag value => do
    if let [callee] := next then
      if tag == 0 then
        -- A continuation can capture a projection of its caller's input.
        let mut argument := value
        for layout in ← s.fibre config (← key 8) do
          let (some captured,_) ← (← s.projection layout) (s.fibre input) [] | return true
          argument ← s.make (captured ++ (← s.rows argument))
        return ← dispatch s put (← s.make [(argument,callee)]) emit fail external
    emit tag value
  let evaluate := fun (plan args : N) (_ : Option N) => do
    let field := fun (i : Nat) => do s.fibre args (← key i)
    let [env] ← field 0 | return ← fail "missing or ambiguous scope"
    let [term] ← field 1 | return ← fail "missing or ambiguous term"
    let mut evaluator := plan
    match ← field 2 with
    | [] => pure ()
    | [custom] => evaluator := custom
    | _ => return ← fail "ambiguous evaluator"
    let mut scope := env
    for extra in ← field 4 do scope ← s.make ((← s.rows scope) ++ (← s.rows extra))
    -- Only an empty local search may ask for grants. A stopped consumer
    -- must also stop the enclosing scan, even after earlier answers.
    let run := fun e (output : N → m Bool) => s.search (β := Option Bool) put evaluator e term
      (fun w more => do
        unless ← output (← witness s put w) do return some false
        return some ((← more ()).getD true))
      (fun _ => pure none) (fun msg => some <$> fail msg)
    if let some keepGoing ← run scope (emit 0) then return keepGoing
    let [grants] ← field 3 | return true
    unless ← emit 1 request do return false
    return ← s.scan (← s.openRows grants none) (fun (_,graph,slot) next => do
      let result ← run graph fun w => do emit 2 (← record s put [slot,w])
      if result == some false then return false
      next ()) (fun _ => pure true)
  let image := fun (plan args : N) (output : Option N) => do
    -- A requested fibre can override the projection, which then supplies
    -- the default only when that key has no explicit entries.
    for lens in ← s.fibre config (← key 4) do
      let some (source,selector) ← s.singleton? lens | return ← fail "expected a lookup"
      let [scope] ← s.fibre args source | return ← emit 1 input
      let fixed ← s.fibre config (← key 5)
      let [term] ← (if fixed.isEmpty then s.fibre args selector else pure fixed) | return ← emit 1 input
      let mut found := false
      let mut cur ← s.openRows scope (some term)
      while let some ((_,v,_),tail) ← s.next cur do
        found := true
        unless ← emit 0 v do return false
        cur := tail
      if found then return true
    let (some rs,_) ← (← s.projection plan) (s.fibre args) [] | return ← emit 1 args
    let some k := output | return ← emit 0 (← s.make rs)
    for v in (s.hit rs k).eraseDups do
      unless ← emit 0 v do return false
    return true
  -- Scan an indexed record in position order, independent of physical key
  -- order. A projection carries arbitrary columns to the next step. Column
  -- zero supplies the item, one marks the last position, two emits a value.
  let scan := fun (plan args : N) (source : Option N) => do
    let z ← key 0
    let last ← key 1
    let out ← key 2
    let [constants] ← s.fibre config (← key 4) | return ← fail "missing scan constants"
    let [finish] ← s.fibre config (← key 5) | return ← fail "missing final projection"
    let fixed ← s.rows constants
    let step ← s.projection plan
    let mut seq := args
    let mut state := []
    if let some k := source then
      let [items] ← s.fibre args k | return ← emit 1 input
      seq := items
      state := (← s.rows args).filter (·.2 != k)
    let mut values := (s.hit state out).reverse
    let mut cache := []
    let mut pos := z
    let mut cur ← s.next (← s.openRows seq none)
    while let some (_,tail) := cur do
      let [x] ← s.fibre seq pos | return ← emit 1 input
      cur ← s.next tail
      let cols := (x,z) :: ((if cur.isNone then last else z),last) :: state ++ fixed
      let (some next,loaded) ← step (pure ∘ s.hit cols) cache | return ← emit 1 input
      cache := loaded
      state := next
      match (s.hit state out).eraseDups with
      | [] => pure ()
      | [v] => values := v :: values
      | _ => return ← emit 1 input
      pos ← s.make [(z,pos)]
    let (some final,_) ← (← s.projection finish) (pure ∘ s.hit (state ++ fixed)) cache | return true
    match (s.hit final out).eraseDups with
    | [] => pure ()
    | [v] => values := v :: values
    | _ => return ← emit 1 input
    let result ← record s put values.reverse
    match ← s.fibre config (← key 6) with
    | [] => emit 0 result
    | [k] => emit 0 (← s.make ((result,k) :: final.filter (·.2 != out)))
    | _ => fail "ambiguous result field"
  -- A converse lookup can stop at the first demanded answer, without
  -- constructing the inverse relation or opening either child.
  let converse := fun (_ args : N) (output : Option N) => do
    match output with
    | none => emit 0 (← s.make ((← s.rows args).map Prod.swap))
    | some k =>
      s.scan (← s.openRows args none) (fun (_,v,r) next => do
        if v == k then
          unless ← emit 0 r do return false
        next ()) (fun _ => pure true)
  -- The graph selects the relation and projects each witnessed row.
  let observe := fun (plan args : N) (output : Option N) => do
    let mut source := args
    if let some field := output then
      match ← s.fibre args field with
      | [] => return true
      | [child] => source := child
      | _ => return ← fail "ambiguous relation"
    let project ← s.projection plan
    let z ← key 0
    let u ← key 1
    let two ← key 2
    let boundary ← put scopeKey
    let mut cur ← s.openRows source none
    let mut pos := z
    let mut cache := []
    while let some ((i,v,k),tail) ← s.next cur do
      let hit := rowHit [] source k i (← s.slot? z boundary k)
      let proof ← witness s put (v,[hit]) (fun _ => pure pos)
      let cols := [(k,z),(v,u),(proof,two)]
      let (rows,loaded) ← project (pure ∘ s.hit cols) cache
      cache := loaded
      if let some rs := rows then
        unless ← emit 0 (← s.make rs) do return false
      pos ← s.make [(z,pos)]
      cur := tail
    return true
  let each := fun (collect byPair : Bool) (plan args : N) (output : Option N) => do
    let some k := output | return ← fail "missing output key"
    let mut family ← s.rows args
    let mut only := none
    let mut policy := none
    -- A streaming program may project the groups for which its guards
    -- found no match. It can also select a relation and restrict its keys.
    let mut unmatched := none
    if !collect then
      if let [projection] ← s.fibre config (← key 6) then
        unmatched := some (← s.projection projection)
      if let [field] ← s.fibre config (← key 5) then
        let mut sources := []
        for (source,col) in family do
          match ← s.fibre source field with
          | [] => pure ()
          | [child] => sources := (child,col) :: sources
          | _ => return ← fail "ambiguous relation"
        family := sources
      if let [selector] ← s.fibre config (← key 4) then
        match ← s.fibre input selector with
        | [] => pure ()
        | [keys] => only := some keys
        | _ => return ← fail "ambiguous selection"
    else if let [spec] ← s.fibre config (← key 4) then
      let param := fun (i : Nat) => do s.fibre spec (← key i)
      let [selector] ← param 0 | return ← fail "missing scope selector"
      let [mode] ← param 1 | return ← fail "missing initial mode"
      let [fields] ← param 2 | return ← fail "missing field selector"
      let [fallback] ← param 3 | return ← fail "missing default selector"
      let [rule] ← param 4 | return ← fail "missing rule selector"
      let env ← param 5
      let [scope] ← (if env.isEmpty then s.fibre input selector else pure env)
        | return ← fail "missing or ambiguous policy"
      policy := some (scope,mode,fields,fallback,rule)
    let push := fun keyFound group (vs : Option (List N)) => do
      if let some project := unmatched then
        if vs.isSome then return true
        let cols := (keyFound,k) :: group
        let (some rs,_) ← project (pure ∘ s.hit cols) [] | return true
        return ← emit 0 (← s.make rs)
      match vs with
      | none => emit 1 keyFound
      | some values => emit 0 (← record s put [keyFound,← record s put values])
    match ← grouped s family plan k byPair (if collect then none else some push) only policy with
    | .streamed more => return more
    | .built result => emit 0 result
    | .missing keys => do emit 1 (← record s put keys)
  let walk := fun (plan args : N) (_ : Option N) => do
    let [tip] ← s.fibre args (← key 0) | return ← fail "missing or ambiguous origin"
    let [base] ← s.fibre args (← key 1) | return ← fail "missing or ambiguous target"
    emit 0 (← put (if ← s.walk (← s.projection plan) tip base then fOne else fZero))
  -- Bound requires uniqueness. A successful hit alone cannot establish it.
  let bindFrame := fun (_ args : N) (output : Option N) => do
    let [env] ← s.fibre args (← key 0) | return ← fail "missing context"
    let [refs] ← s.fibre args (← key 1) | return ← fail "missing references"
    let some bound ← s.bindings (← key 0) env refs | return true
    let some k := output | return ← emit 0 bound
    emit 0 (← s.make [(bound,k)])
  let handlers : Bindings (N → N → Option N → m Bool) := [
    (scopeNode (scopeNode scopeKey),scan),
    (scopeNode (scopeNode (scopeNode fOne)),bindFrame),
    (scopeKey,evaluate), (fZero,image), (fOne,each false false),
    (scopeNode scopeKey,walk), (scopeNode fOne,each true false), (scopeNode fZero,converse),
    (scopeNode (scopeNode fZero),observe), (scopeNode (scopeNode fOne),each true true),
    (scopeNode (scopeNode (scopeNode fZero)),fun p a o => focus s put input config p a o emit fail)]
  let [plan] ← s.fibre config (← key 0) | return ← fail "missing or ambiguous plan"
  let mut args := input
  match ← s.fibre config (← key 1) with
  | [] => pure ()
  | [layout] =>
    let (some rows,_) ← (← s.projection layout) (s.fibre input) [] | return ← emit 1 input
    args ← s.make rows
  | _ => return ← fail "ambiguous input layout"
  let output ← s.fibre config (← key 2)
  if output.length > 1 then return ← fail "ambiguous output key"
  for (node,handler) in handlers do
    if cap == (← put node) then return ← handler plan args output.head?
  if let some invoke := external then
    let some result ← invoke cap config args | return true
    return ← emit 0 result
  fail "no handler in scope for capability"

/-- Encode events only for consumers of the raw transport protocol. -/
def serve (s : Stdlib.Access m N σ) (put : FNode → m N) (request : N)
    (send : N → m Bool) (fail : String → m Bool)
    (external : Option (N → N → N → m (Option N)) := none) : m Bool :=
  dispatch s put request (fun i v => do send (← s.make [(v,← put (fIndex i))])) fail external

def resolve (s : Stdlib.Access IO N σ) (put : FNode → IO N) (scope : N) (name : String) : IO N := do
  let [program] ← s.fibre scope (← symbol s put name)
    | throw (IO.userError s!"missing or ambiguous alias {name}")
  return program

def invoke (s : Stdlib.Access IO N σ) (put : FNode → IO N) (request : N)
    (onResult : N → IO Bool)
    (external : Option (N → N → N → IO (Option N)) := none) : IO Bool := do
  dispatch s put request (fun tag answer =>
    if tag == 0 then onResult answer
    else throw (IO.userError "unresolved graph request"))
    (fun msg => throw (IO.userError msg)) external

/-- Deliver one answer at a time. False means the consumer stopped early. -/
def query (s : Stdlib.Access IO N σ) (put : FNode → IO N) (scope : N) (name : String)
    (input : N) (onResult : N → IO Bool)
    (external : Option (N → N → N → IO (Option N)) := none) : IO Bool := do
  let program ← resolve s put scope name
  let request ← s.make [(input,program)]
  invoke s put request onResult external

/-- Supply a compare-exchange on a single head to the library's publication
    program. A stale predecessor produces no version. -/
def publishVersion (s : Stdlib.Access IO N σ) (put : FNode → IO N) (lib input : N)
    (publish : Option N → N → IO Bool) : IO (Option N) := do
  let scope ← resolve s put lib "reference"
  let cas ← resolve s put scope "compareExchange"
  let handler := fun (cap _ version : N) => do
    unless cap == cas do throw (IO.userError "no handler in scope for capability")
    let previous ← IO.mkRef none
    discard <| query s put scope "previous" version fun v => do
      if (← previous.get).isSome then throw (IO.userError "ambiguous previous version")
      previous.set (some v)
      return true
    if ← publish (← previous.get) version then return some version
    return none
  let result ← IO.mkRef none
  discard <| query s put scope "publish" input (fun v => do result.set (some v); return false) (some handler)
  result.get

/-- Suspension protocol carries only opaque handles and shallow row pairs.
    No graph is recursively serialized across the reactor boundary. -/
private inductive Reply where
  | finish (status : String)
  | memo (step : BaseIO Store.Alphabet) (resume : Store.Alphabet → Reply)
  | later (resume : Unit → Reply)
  | ask (request : String) (resume : String → Reply)

private def Host (α : Type) := (α → Reply) → Reply

private instance : Monad Host where
  pure x k := .later (fun _ => k x)
  bind x f k := .later (fun _ => x (fun v => f v k))

private def failed {α : Type} (msg : String) : Host α :=
  fun _ => .finish ("error " ++ msg)

private def ask (msg : String) : Host String := fun k => .ask msg k

private def remote : Stdlib.Access Host String String where
  openRows h key := ask ("open " ++ h ++ (key.map (" " ++ ·)).getD "")
  next cur := do
    let row ← ask ("next " ++ cur)
    if row == "-" then return none
    let [i,l,r] := row.splitOn " " | return ← failed "expected a row"
    let some idx := i.toNat? | return ← failed "expected a row position"
    return some ((idx,l,r),cur)
  make rows := ask (String.intercalate " " ("make" :: rows.flatMap (fun (a,b) => [a,b])))
  hit := Stdlib.Access.lookup

private partial def intern (n : FNode) : Host String := do
  remote.make (← (fRows n).mapM fun (l,r) => do return (← intern l, ← intern r))

open Store (hex)
private def bytesOf (text : String) : Host ByteArray := do
  let some b := Store.bytesOf? text | return ← failed "invalid byte frame"
  return b

private def digest (bytes : ByteArray) : Host ByteArray := do
  let result ← bytesOf (← ask ("sha256 " ++ hex bytes))
  unless result.size == 32 do return ← failed "invalid digest"
  return result

private def letters := Store.dictionary digest (fun action k => .memo action k)

private def storage (request : String) (send : String → Host Bool) : Host Unit := do
  let address := fun arg => Store.resolveCid arg (fun v _ => failed (Store.missingVersion v)) failed
  let sizeOfField := fun (arg : String) => do
    let some n := arg.toNat? | return ← failed "invalid size"
    return n
  let sql := fun q => do discard (send (← ask ("sql " ++ q)))
  match request.splitOn " " with
  | ["pgInit"] => sql Store.Postgres.init
  | ["pgSize",h] => sql (Store.Postgres.size (← address h))
  | ["pgRead",h,i] => sql (Store.Postgres.read (← address h) (← sizeOfField i))
  | ["pgHead",k] => sql (Store.Postgres.head (← address k))
  | ["pgPublish",k,prior,h] =>
    let key ← address k
    let next ← address h
    let old ← if prior == "-" then pure none else some <$> Store.encodeHead digest key (← address prior)
    sql (Store.Postgres.publish key old next (← Store.encodeHead digest key next))
  | "block" :: words | "pgPut" :: words =>
    let mut rows := []
    let mut rest := words
    while let v :: k :: tail := rest do
      rows := (← address v,← address k) :: rows
      rest := tail
    unless rest.isEmpty do return ← failed "invalid pair"
    let (h,bytes) ← Store.tree digest rows letters
    if request.startsWith "pgPut" then
      let query := Store.Postgres.put h bytes rows
      let mut result ← ask ("sql " ++ query)
      if result == "check" then result ← ask ("sql " ++ query)
      if result != "ok" then return ← failed "unknown child or damaged node"
      discard (send (Store.cid h))
    else discard (send s!"{Store.cid h} {hex bytes}")
  | ["locate",h,size] =>
    let read := fun (i : Nat) => do bytesOf (← ask s!"read {i}")
    let some (start,count) ← Store.locate digest read ((← sizeOfField size)/128) (← address h)
        (failed "damaged pack") | return ← failed "unknown node"
    discard (send s!"{start} {count}")
  | ["range",h,size,lo,hi] =>
    let root ← address h
    let some n := size.toNat? | return ← failed "invalid size"
    let some lower := lo.toNat? | return ← failed "invalid bound"
    let some upper := hi.toNat? | return ← failed "invalid bound"
    unless n % 128 == 0 do return ← failed "damaged node"
    let read := fun (i : Nat) => do bytesOf (← ask s!"read {i}")
    let empty ← Store.emptyHash digest
    let mut todo := [Store.Task.subtree 0 (n/128) root]
    while let some ((i,v,k),tail) ← Store.advance digest read (failed "damaged node") empty lower upper todo letters do
      unless ← send s!"{i} {Store.cid v} {Store.cid k}" do break
      todo := tail
  | ["encodeHead",k,h] =>
    discard (send (hex (← Store.encodeHead digest (← address k) (← address h))))
  | ["decodeHead",k,data] =>
    let some h ← Store.decodeHead digest (← address k) (← bytesOf data) | return ← failed "damaged root or wrong reference namespace"
    discard (send (Store.cid h))
  | _ => failed "invalid storage request"

private def start (request : String) : Host Unit := do
  let send := fun h => do return (← ask ("result " ++ h)) == "+"
  if request.startsWith "store " then
    storage (request.drop 6).toString send
  else if request == "dataVersion" then discard (send Store.dataVersion)
  else if request == "stdlib" then
    let some root ← installStdlib remote.make | return ← failed "invalid stdlib"
    discard (send root)
  else if request.startsWith "symbol " then
    discard (send (← symbol remote intern (request.drop 7).toString))
  else
    let invoke := fun cap config args => do
      let result ← ask s!"invoke {cap} {config} {args}"
      return if result == "-" then none else some result
    discard (serve remote intern request send failed (some invoke))

private initialize pending : IO.Ref (Std.TreeMap String (String → Reply)) ← IO.mkRef ∅

@[export graphlang_eval]
def eval (input : String) : IO String := do
  let token := (input.takeWhile (· != ' ')).toString
  let data := (input.drop (token.length+1)).toString
  let saved := (← pending.get).get? token
  pending.modify (·.erase token)
  if data.isEmpty then return "done"
  let mut current := match saved with
    | some resume => resume data
    | none => start data (fun _ => .finish "done")
  repeat
    match current with
    | .memo action resume => current := resume (← action)
    | .later resume => current := resume ()
    | .finish status => return status
    | .ask request resume =>
      pending.modify (·.insert token resume)
      return request

end Graphlang.Wasm
