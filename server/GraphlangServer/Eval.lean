import Lean.Data.Json
import Graphlang.Mesh.Data
import Graphlang.Mesh.Box
import Graphlang.Mesh.Read
import Graphlang.Mesh.Cid
import Graphlang.Mesh.Unfold

/-!
# Evaluation

Terms arrive as JSON and are evaluated as nodes, by fos's evaluator and nothing else
(`evalTerminalValues` in `Graphlang.Kernel.Finite`, proved sound and complete for its five
step rules). This file is only the translation in and out.

There is one way a JSON value is a node (`Mesh/Data`): an object is a row `(value, key)`
for each field, a list a row `(item, position)` for each item, and anything else a single
row under its kind. `read` writes it with the writers of `Mesh/Read`, which are proved to
be `Data.enc`, and `written` reads it back with that file's readers.

On the wire a term has four more forms, which are notation and not other nodes:

- `{"ref": ["a", "b"]}` is a reference to the capability at that path;
- `{"rows": [[left, right], …]}` is a node given directly by its rows;
- `{"box": {"mode", "place", "linear", "affine", "fuel", "term"}}` is a box (`Mesh/Box`);
- `{"quote": x}` is `x` taken literally, for data that happens to look like one of these.
-/

namespace Graphlang.Eval
open Lean Fos.Core.Finite Graphlang.Mesh

/-! ### What a box says, as written on the wire -/

def parseEvalMode : String → Except String EvalMode
  | "opaque" => pure .opaqueLookup
  | "structural" => pure .structural
  | "workspace" => pure (.workspace 1)
  | other => throw s!"unknown evaluation mode: {other}"

def evalModeName : EvalMode → String
  | .opaqueLookup => "opaque"
  | .structural => "structural"
  | .workspace _ => "workspace"

/-- A place. A string is one place's name, whatever characters it has; a route is a list of
names. Each name becomes a node, and is not looked into again. -/
def placeOf : Lean.Json → Except String Box.Place
  | .str "mobile" => pure .mobile
  | .str "local" => pure (.atPath [])
  | j@(.obj _) =>
    if let .ok name := j.getObjValAs? String "at" then
      if name.isEmpty then throw "place 'at' must be a non-empty place name or a list of them"
      else pure (.atPath [Data.encStr name])
    else if let .ok hops := j.getObjValAs? (List String) "at" then
      if hops.isEmpty || hops.any String.isEmpty then
        throw "place 'at' path must be a non-empty list of non-empty place names"
      else pure (.atPath (hops.map Data.encStr))
    else if let .ok k := j.getObjValAs? Nat "quorum" then
      if k == 0 then throw "place 'quorum' threshold must be at least 1"
      else pure (.quorum [] k)
    else
      throw "invalid place (expected \"mobile\", \"local\", {\"at\": name | [names…]}, or {\"quorum\": k})"
  | _ => throw "invalid place (expected \"mobile\", \"local\", {\"at\": name | [names…]}, or {\"quorum\": k})"

def specOf (j : Lean.Json) : Except String Box.Spec := do
  let mode ← match j.getObjVal? "mode" with
    | .error _ | .ok .null => pure none
    | .ok (.str s) => some <$> parseEvalMode s
    | .ok _ => throw "box mode must be a string (opaque, structural, or workspace)"
  let place ← match j.getObjVal? "place" with
    | .error _ | .ok .null => pure none
    | .ok p => some <$> placeOf p
  let names := fun (key : String) => match j.getObjVal? key with
    | .error _ | .ok .null => pure []
    | .ok v =>
      match (fromJson? v : Except String (List (List String))) with
      | .ok paths => pure (paths.map Data.name)
      | .error _ => throw s!"box {key} must be a list of paths"
  return { mode, place, linear := ← names "linear", affine := ← names "affine",
           fuel := (j.getObjValAs? Nat "fuel").toOption }

/-- How much of the wire's notation is read. -/
inductive Notation where
  /-- A term: references, rows, boxes and quotes. -/
  | term
  /-- A node given by its rows, as a type is: rows and quotes. Nothing is looked up. -/
  | rows
  /-- Data: every JSON value is itself. -/
  | data
  deriving DecidableEq

/-- A JSON value as a node. -/
partial def read (how : Notation) : Lean.Json → Except String FNode
  | .null => pure Read.null
  | .bool b => pure (Read.ofBool b)
  | .num n => pure (if n.exponent == 0 then Read.ofInt n.mantissa else Read.ofFrac n.mantissa n.exponent)
  | .str s => pure (Read.ofStr s)
  | .arr xs => return Read.ofItems (← xs.toList.mapM (read how))
  | .obj kvs =>
    let fields := kvs.toList
    let plain : Except String FNode := do
      return Read.obj (← fields.mapM fun (k, v) => return (k, ← read how v))
    if how == .data then plain else
    match fields with
    | [("quote", inner)] => read .data inner
    | [("rows", .arr rows)] => do
      let pairs ← rows.toList.mapM fun row =>
        match row with
        | .arr #[l, r] => return (← read how l, ← read how r)
        | _ => throw "a row is a pair"
      return ofFRows pairs
    | [("unit", .bool true)] => if how == .rows then pure fOne else plain
    | [("ref", path)] =>
      if how == .term then do
        let .ok (p : List String) := fromJson? path | throw "a reference is a list of strings"
        return Data.name p
      else plain
    | [("box", said)] =>
      if how == .term then
        return Box.box (← specOf said) (← read .term ((said.getObjVal? "term").toOption.getD .null))
      else plain
    | _ => plain

/-- A term as a node, in its one form (`Mesh/Canon`). -/
def nodeOf (j : Lean.Json) : Except String FNode := Canon.canon <$> read .term j

/-- Data as a node, with nothing in it read as a reference. -/
def dataNode (j : Lean.Json) : Except String FNode := Canon.canon <$> read .data j

/-- A node given by its rows, as a type is. -/
def rowsNode (j : Lean.Json) : Except String FNode := Canon.canon <$> read .rows j

/-- The same, as what it is: every JSON value has a node. -/
def data (j : Lean.Json) : FNode := (dataNode j).toOption.getD Read.null

/-! ### Reading nodes back -/

def strOf? (n : FNode) : Option String := Read.decStr n

def pathOf? (n : FNode) : Option (List String) := (Data.decList n).bind (Read.decAll Read.decStr)

/-- A scalar's kind and payload. -/
def scalar? (n : FNode) : Option (Nat × FNode) :=
  match fRows n with
  | [(payload, key)] => (Data.kindOf? key).map (·, payload)
  | _ => none

/-- The path a reference node names. -/
def refPath? (n : FNode) : Option (List String) :=
  match scalar? n with
  | some (6, payload) => pathOf? payload
  | _ => none

/-- A decimal number, from its payload. -/
def fracOf? (payload : FNode) : Option Lean.Json := do
  let [(mantissa, exponent)] := fRows payload | none
  some (.num ⟨← Read.decInt mantissa, ← Read.decNat exponent⟩)

/-- The fields that are notation when they stand alone in an object. -/
def special : List String := ["ref", "rows", "quote", "box"]

/-- A node as the JSON `read` makes it from, in the same notation. None if there is none. -/
partial def written (how : Notation) (n : FNode) : Option Lean.Json :=
  match scalar? n with
  | some (0, p) => if p = fZero then some .null else none
  | some (1, p) => (Data.decBit p).map .bool
  | some (2, p) => (Read.decInt p).map fun i => .num ⟨i, 0⟩
  | some (3, p) => (Read.decStr p).map .str
  | some (4, p) => if p = fZero then some (.arr #[]) else none
  | some (6, p) => do
    guard (how == .term)
    some (Lean.Json.mkObj [("ref", toJson (← pathOf? p))])
  | some (7, p) => do
    guard (how == .term)
    let [(said, body)] := fRows p | none
    let spec ← Box.decSpec said
    let place ← match spec.place with
      | none => some []
      | some .mobile => some [("place", ("mobile" : Lean.Json))]
      | some (.atPath []) => some [("place", ("local" : Lean.Json))]
      | some (.atPath hops) => do some [("place", Lean.Json.mkObj [("at", toJson (← hops.mapM strOf?))])]
      | some (.quorum _ k) => some [("place", Lean.Json.mkObj [("quorum", k)])]
    let linear ← spec.linear.mapM refPath?
    let affine ← spec.affine.mapM refPath?
    some (Lean.Json.mkObj [("box", Lean.Json.mkObj (
      (spec.mode.map fun m => [("mode", (evalModeName m : Lean.Json))]).getD [] ++ place ++
      (if linear.isEmpty then [] else [("linear", toJson linear)]) ++
      (if affine.isEmpty then [] else [("affine", toJson affine)]) ++
      (spec.fuel.map fun f => [("fuel", (f : Lean.Json))]).getD [] ++
      [("term", ← written how body)]))])
  | some (8, p) => fracOf? p
  | some _ => none
  | none =>
    match Read.items? n with
    | some items => do some (.arr (← items.mapM (written how)).toArray)
    | none => do
      let fields ← (← Read.fields? n).mapM fun (k, v) => return (k, ← written how v)
      -- Data that looks like notation is shown quoted, so it reads back as data.
      if how != .data && fields.length == 1 && special.contains (fields.map (·.1)).head! then
        some (Lean.Json.mkObj [("quote", Lean.Json.mkObj fields)])
      else some (Lean.Json.mkObj fields)

/-- A node as JSON: the term it is written from if reading that back gives the same node,
and otherwise its rows. So what is shown is never a guess. The same node means the same
rows, in whatever order they are held. -/
partial def show_ (n : FNode) : Lean.Json :=
  -- `Read.decStr` is exact and `Cid.canon_ofStr` proves strings are already canonical,
  -- avoiding re-encoding/re-sorting long text (e.g. 70 KB strings).
  if let some (3, p) := scalar? n then
    if let some s := Read.decStr p then .str s else rows
  else
    match written .term n with
    | some j =>
      match nodeOf j with
      | .ok m => if m = Canon.canon n then j else rows
      | .error _ => rows
    | none => rows
where rows := Lean.Json.mkObj [("rows", Lean.Json.arr ((fRows n).map fun (l, r) => Lean.Json.arr #[show_ l, show_ r]).toArray)]

/-- Data as JSON. A node that is not data is shown as a term is. -/
def dataJson (n : FNode) : Lean.Json :=
  if let some (3, p) := scalar? n then
    if let some s := Read.decStr p then .str s else show_ n
  else
    match written .data n with
    | some j => if data j = Canon.canon n then j else show_ n
    | none => show_ n

/-- The kinds with nothing in them to evaluate: numbers, text, references. -/
def inert (kind : Nat) : Bool := [0, 1, 2, 3, 4, 6, 8].contains kind

/-- Every reference left anywhere in a node. Of a box, those in the term inside it. -/
partial def refsIn (n : FNode) : List (List String) :=
  match Box.decode? n with
  | some (_, body) => refsIn body
  | none =>
    match scalar? n with
    | some (6, payload) => (pathOf? payload).toList
    | some (kind, payload) => if inert kind then [] else refsIn payload
    | none => (fRows n).flatMap fun (l, r) => refsIn l ++ refsIn r

/-- The most steps one evaluation may take. fos's evaluator explores every order in which
steps can be taken, so this has to stay small. -/
def maxFuel := 8

/-- Outcome of modal and linear evaluation. -/
inductive ModalOutcome where
  | terminated (values : List FNode)
  | suspended (values : List FNode)
  | budgetExhausted (values : List FNode)
  | rejectedByConstraints

/-! ### Lazy reference-based modal & linear evaluation (`Mesh/Unfold.evalModal`)

Evaluates terms over hash-consed references (`Unfold.Table`) while keeping inert scalars
(`null`, `bool`, `int`, `str`, empty `arr`, `frac`) as `O(1)` opaque handles (`defined 1 idx`)
and capability references (`kind 6`) as `O(1)` canonical handles (`defined 2 idx`).
- Untouched variables in `bound` are never interned (`reachableBound`).
- Large scalars (e.g. 70,000-character strings) are never unpacked into rows during stepping.
- All modal modes (`opaqueLookup`, `structural`, `workspace d`), correlation coherence, and
  linear/affine resource bounds are enforced by the proved `Mesh/Unfold.evalModal`. -/

private structure LazyState where
  table : Unfold.Table := {}
  inerts : Array FNode := #[]
  refs : Array (List String) := #[]
  refIdx : Std.HashMap (List String) Nat := {}

private def LazyState.internTable (rs : List (Nat × Nat)) : StateM LazyState Nat := do
  let st ← get
  let (ref, table') := (Unfold.Table.intern rs).run st.table
  set { st with table := table' }
  return ref

private def LazyState.putRef (path : List String) : StateM LazyState Nat := do
  let st ← get
  match st.refIdx[path]? with
  | some idx => return Unfold.defined 2 idx
  | none =>
    let idx := st.refs.size
    set { st with refs := st.refs.push path, refIdx := st.refIdx.insert path idx }
    return Unfold.defined 2 idx

private partial def LazyState.put (n : FNode) : StateM LazyState Nat := do
  match scalar? n with
  | some (6, payload) =>
    if let some path := pathOf? payload then
      return ← LazyState.putRef path
  | some (k, _) =>
    if inert k then
      let st ← get
      let idx := st.inerts.size
      set { st with inerts := st.inerts.push n }
      return Unfold.defined 1 idx
  | none => pure ()
  let rows ← (fRows n).mapM fun (l, r) => do return (← LazyState.put l, ← LazyState.put r)
  LazyState.internTable rows

private def LazyState.asNodes : Unfold.Nodes (StateM LazyState) Nat where
  rows ref := do
    if ref % 2 == 0 then return (← get).table.nodes.getD (ref / 2) []
    else return []
  ofRows rs := LazyState.internTable rs

private def LazyState.skip (ref : Nat) : StateM LazyState Bool :=
  pure (ref % 2 == 1)

private partial def LazyState.hasRefs (ref : Nat) : StateM LazyState Bool := do
  if ref % 2 == 1 then
    return (decodePair (ref / 2)).1 == 2
  else
    let rs := (← get).table.nodes.getD (ref / 2) []
    rs.anyM fun (l, r) => do
      if ← LazyState.hasRefs l then return true
      else LazyState.hasRefs r

instance : Inhabited FNode := ⟨fZero⟩

/-- Sort materialized rows in canonical key-then-value order (`Canon.cmp`), restoring
list index order (`pos 0 < pos 1 < ...`) without comparing large values under distinct keys. -/
private def orderRows (rows : List (FNode × FNode)) : List (FNode × FNode) :=
  rows.mergeSort fun a b =>
    match Canon.cmp a.2 b.2 with
    | .lt => true
    | .gt => false
    | .eq => Canon.cmp a.1 b.1 != .gt

private partial def LazyState.materialize (st : LazyState) (ref : Nat) : FNode :=
  if ref % 2 == 1 then
    let (tag, idx) := decodePair (ref / 2)
    if tag == 1 then st.inerts.getD idx fZero
    else if tag == 2 then Data.name (st.refs.getD idx [])
    else fZero
  else
    let rs := st.table.nodes.getD (ref / 2) []
    ofFRows (orderRows (rs.map fun (l, r) => (LazyState.materialize st l, LazyState.materialize st r)))

/-- Demand-driven variable filtering: keep only bindings reachable from `refsIn term`
plus any paths constrained by `linear`/`affine`, so untouched bindings are never interned. -/
private def reachableBound (bound : List (List String × FNode)) (seedPaths : List (List String)) :
    List (List String × FNode) := Id.run do
  let mut wanted : Std.HashSet (List String) := seedPaths.foldl (·.insert ·) {}
  let mut frontier := seedPaths
  let mut remaining := bound.length + 1
  while !frontier.isEmpty && remaining > 0 do
    remaining := remaining - 1
    let mut next : List (List String) := []
    for (p, v) in bound do
      if wanted.contains p then
        for r in refsIn v do
          unless wanted.contains r do
            wanted := wanted.insert r
            next := r :: next
    frontier := next
  return bound.filter fun (p, _) => wanted.contains p

/-- Lazy modal & substructural evaluation backed by `Mesh/Unfold.evalModal`. -/
def evaluateLazy (mode : EvalMode) (bound : List (List String × FNode))
    (linear affine : List FNode) (term : FNode) (fuel : Nat) : ModalOutcome :=
  let extraPaths := (linear ++ affine).filterMap fun n =>
    match scalar? n with
    | some (6, p) => pathOf? p
    | _ => none
  let needed := reachableBound bound (refsIn term ++ extraPaths)
  let run : StateM LazyState (Unfold.ModalResult Nat) := do
    let envRows ← needed.mapM fun (p, v) => do
      return (← LazyState.put v, ← LazyState.putRef p)
    let envRef ← LazyState.internTable envRows
    let termRef ← LazyState.put term
    let linRefs ← linear.mapM LazyState.put
    let affRefs ← affine.mapM LazyState.put
    let pol : Unfold.Policy Nat := fun e s =>
      if e == envRef && linRefs.contains s then some ⟨1, some 1⟩
      else if e == envRef && affRefs.contains s then some ⟨0, some 1⟩
      else none
    let obs := linRefs.map fun s => (envRef, s)
    Unfold.evalModal LazyState.asNodes LazyState.skip (Unfold.held 0) 64 mode pol obs
      LazyState.hasRefs envRef (min fuel maxFuel) termRef
  let (res, st) := run.run {}
  let mat := fun (rs : List Nat) => dedupFNodes (rs.map (LazyState.materialize st))
  match res with
  | .terminated vs => .terminated (mat vs)
  | .suspended vs => .suspended (mat vs)
  | .budgetExhausted vs => .budgetExhausted (mat vs)
  | .rejectedByConstraints => .rejectedByConstraints

/-- Evaluate a term among bound variables lazily (`Mesh/Unfold.evalModal`). -/
def evaluate (bound : List (List String × FNode)) (term : FNode) (fuel : Nat) : List FNode :=
  match evaluateLazy .structural bound [] [] term fuel with
  | .terminated vs | .suspended vs => vs
  | .budgetExhausted _ | .rejectedByConstraints => []

/-- Evaluate a term under an explicit `EvalMode` (`opaqueLookup`, `structural`, `workspace d`)
and exact-linearity / affine resource constraints, using lazy reference evaluation. -/
def evaluateNamed (mode : EvalMode) (bound : List (List String × FNode))
    (linear affine : List FNode) (term : FNode) (fuel : Nat) : ModalOutcome :=
  evaluateLazy mode bound linear affine term fuel

/-- The same, with the linear and affine names given as paths. -/
def evaluateModal (mode : EvalMode) (bound : List (List String × FNode))
    (linearPaths affinePaths : List (List String)) (term : FNode) (fuel : Nat) : ModalOutcome :=
  evaluateNamed mode bound (linearPaths.map Data.name) (affinePaths.map Data.name) term fuel

/-! ### Boxes

A box is a node (`Mesh/Box`), found by reading nodes and evaluated to a node. Whether it
may sit where it does, and whether it stays or is sent, is `Box.modeAllowed` and
`Box.whereTo`: the mode theories' own boundary policies. -/

/-- Whether a node has a box in it. -/
partial def hasBox (n : FNode) : Bool :=
  (Box.decode? n).isSome ||
    match scalar? n with
    | some (kind, payload) => !inert kind && hasBox payload
    | none => (fRows n).any fun (l, r) => hasBox l || hasBox r

/-- Replace each outermost box in a node by what `onBox` makes of it. -/
partial def overBoxes {m : Type → Type} [Monad m] (onBox : Box.Spec → FNode → m FNode)
    (n : FNode) : m FNode := do
  match Box.decode? n with
  | some (spec, body) => onBox spec body
  | none =>
    match scalar? n with
    | some (kind, payload) =>
      if inert kind then return n
      else return Data.tagged kind (← overBoxes onBox payload)
    | none =>
      let rows ← (fRows n).mapM fun (l, r) => return (← overBoxes onBox l, ← overBoxes onBox r)
      return ofFRows rows

/-- References made into data that reads the same, so that nothing looks them up. -/
partial def quoteRefs (n : FNode) : FNode :=
  match scalar? n with
  | some (6, payload) =>
    match Data.decList payload with
    | some names => Read.obj [("ref", Read.ofItems (names.map (Data.tagged 3)))]
    | none => n
  | some (kind, payload) => if inert kind then n else Data.tagged kind (quoteRefs payload)
  | none => ofFRows ((fRows n).map fun (l, r) => (quoteRefs l, quoteRefs r))

/-- The value of a box whose inside has no boxes left, among what is bound. None if its
linear and affine names are not used as they must be. -/
def boxValue (mode : EvalMode) (bound : List (List String × FNode)) (spec : Box.Spec)
    (body : FNode) (fuel : Nat) : Except String (Option FNode) :=
  match evaluateNamed mode bound spec.linear spec.affine body
      (spec.fuel.getD (max fuel ((refsIn body).length + 1))) with
  | .terminated (v :: _) => pure (some v)
  | .suspended (v :: _) =>
    -- An opaque box keeps what it could not look up, as it was written.
    pure (some (if mode == .opaqueLookup then quoteRefs v else v))
  | .budgetExhausted _ => throw "out_of_fuel"
  | .rejectedByConstraints | .terminated [] | .suspended [] => pure none

/-- Evaluate every box in a node, innermost first, where there is no instance (the
WebAssembly build): everything is mobile, so only a mobile box may stand. None if some
box's linear or affine names are not used as they must be. -/
partial def evalBoxes (outerMode : EvalMode) (bound : List (List String × FNode)) (fuel : Nat)
    (n : FNode) : ExceptT String Option FNode :=
  overBoxes (n := n) fun spec body => do
    let mode := spec.mode.getD outerMode
    unless Box.modeAllowed outerMode mode do
      throw "mode_escalation: inner modal box cannot widen outer evaluation mode"
    match Box.whereTo .mobile (spec.place.getD .mobile) with
    | .stay _ => pure ()
    | _ => throw "place_violation: only a mobile box can be evaluated where there is no instance"
    let inner ← evalBoxes mode bound fuel body
    match boxValue mode bound spec inner fuel with
    | .ok (some v) => pure v
    | .ok none => liftM (none : Option FNode)
    | .error e => throw e

end Graphlang.Eval
