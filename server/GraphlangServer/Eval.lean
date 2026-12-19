import Lean.Data.Json
import Graphlang.Mesh.Data

/-!
# Evaluation

Terms arrive as JSON and are evaluated as nodes, by fos's evaluator and nothing else
(`evalTerminalValues` in `Graphlang.Kernel.Finite`, proved sound and complete for its five
step rules). This file is only the translation in and out.

A term is JSON, with two extra forms:

- `{"ref": ["a", "b"]}` is a reference to the capability at that path;
- `{"rows": [[left, right], …]}` is a node given directly by its rows;
- `{"quote": x}` is `x` taken literally, for data that happens to look like the two above.

JSON is written as nodes by `Mesh.Data.enc`, which is proved injective. Fractional numbers
have no encoding and are refused.
-/

namespace Graphlang.Eval
open Lean Fos.Core.Finite Graphlang.Mesh

mutual
  partial def termOf : Lean.Json → Except String Data.Term
    | .null => pure .null
    | .bool b => pure (.bool b)
    | .num n => if n.exponent == 0 then pure (.int n.mantissa) else throw "fractional numbers cannot be evaluated"
    | .str s => pure (.str s)
    | .arr xs => return .arr (← itemsOf xs.toList)
    | .obj kvs =>
      match kvs.toList with
      | [("ref", path)] => do
        let .ok (p : List String) := fromJson? path | throw "a reference is a list of strings"
        return .ref p
      | [("quote", inner)] => quoted inner
      | fields => return .obj (← fieldsOf fields)
  partial def itemsOf : List Lean.Json → Except String Data.TermList
    | [] => pure .nil
    | x :: xs => return .cons (← termOf x) (← itemsOf xs)
  partial def fieldsOf : List (String × Lean.Json) → Except String Data.TermFields
    | [] => pure .nil
    | (k, v) :: rest => return .cons k (← termOf v) (← fieldsOf rest)
  /-- JSON taken literally: nothing inside it is a reference. -/
  partial def quoted : Lean.Json → Except String Data.Term
    | .arr xs => return .arr (← xs.toList.foldrM (fun x acc => return .cons (← quoted x) acc) .nil)
    | .obj kvs => return .obj (← kvs.toList.foldrM (fun (k, v) acc => return .cons k (← quoted v) acc) .nil)
    | .num n => if n.exponent == 0 then pure (.int n.mantissa) else throw "fractional numbers cannot be evaluated"
    | .null => pure .null
    | .bool b => pure (.bool b)
    | .str s => pure (.str s)
end

/-- A term as a node. -/
partial def nodeOf : Lean.Json → Except String FNode
  | j@(.obj kvs) =>
    match kvs.toList with
    | [("rows", .arr rows)] => do
      let pairs ← rows.toList.mapM fun row =>
        match row with
        | .arr #[l, r] => return (← nodeOf l, ← nodeOf r)
        | _ => throw "a row is a pair"
      return ofFRows pairs
    | _ => return Data.enc (← termOf j)
  | j => return Data.enc (← termOf j)

/-- Data as a node, with nothing in it read as a reference. -/
def dataNode (j : Lean.Json) : Except String FNode := return Data.enc (← quoted j)

/-! ### Reading nodes back -/

def listOf? : Nat → FNode → Option (List FNode)
  | 0, _ => none
  | fuel + 1, n =>
    match fRows n with
    | [] => some []
    | [(x, rest)] => (listOf? fuel rest).map (x :: ·)
    | _ => none

def bitOf? (n : FNode) : Option Bool :=
  if n = fZero then some false else if n = fOne then some true else none

def natOf? (n : FNode) : Option Nat := do
  let bits ← (← listOf? 4096 n).mapM bitOf?
  return Data.ofBits bits

def strOf? (n : FNode) : Option String := do
  let codes ← (← listOf? 1000000 n).mapM natOf?
  return String.ofList (codes.map Char.ofNat)

def pathOf? (n : FNode) : Option (List String) := do (← listOf? 4096 n).mapM strOf?

/-- A node as the JSON it was written from, if it was. -/
partial def jsonOf? (n : FNode) : Option Lean.Json := do
  let [(tag, payload)] := fRows n | none
  match ← decodeFIndex tag with
  | 0 => if payload = fZero then some .null else none
  | 1 => (bitOf? payload).map .bool
  | 2 =>
    let [(sign, size)] := fRows payload | none
    let negative ← bitOf? sign
    let size ← natOf? size
    some (.num ⟨if negative then -(size : Int) else size, 0⟩)
  | 3 => (strOf? payload).map .str
  | 4 => do
    let items ← (← listOf? 1000000 payload).mapM jsonOf?
    some (.arr items.toArray)
  | 5 => do
    let fields ← (← listOf? 1000000 payload).mapM fun f => do
      let [(k, v)] := fRows f | none
      some (← strOf? k, ← jsonOf? v)
    -- Data that looks like one of the special forms is shown quoted, so it reads back as data.
    if fields.length == 1 && ["ref", "rows", "quote", "box"].contains (fields.map (·.1)).head! then
      some (Lean.Json.mkObj [("quote", Lean.Json.mkObj fields)])
    else some (Lean.Json.mkObj fields)
  | 6 => do some (Lean.Json.mkObj [("ref", toJson (← pathOf? payload))])
  | _ => none

/-- A node as JSON: the value it encodes if reading it back gives the same node, and
otherwise its rows. So what is shown is never a guess. -/
partial def show_ (n : FNode) : Lean.Json :=
  match jsonOf? n with
  | some j =>
    match nodeOf j with
    | .ok m => if m = n then j else rows
    | .error _ => rows
  | none => rows
where rows := Lean.Json.mkObj [("rows", Lean.Json.arr ((fRows n).map fun (l, r) => Lean.Json.arr #[show_ l, show_ r]).toArray)]

/-- Every reference left anywhere in a node. -/
partial def refsIn (n : FNode) : List (List String) :=
  let here := match fRows n with
    | [(tag, payload)] => if decodeFIndex tag == some 6 then (pathOf? payload).toList else []
    | _ => []
  if here.isEmpty then (fRows n).flatMap fun (l, r) => refsIn l ++ refsIn r else here

/-- The most steps one evaluation may take. fos's evaluator explores every order in which
steps can be taken, so this has to stay small. -/
def maxFuel := 8

/-- Evaluate a term among bound variables, by fos's evaluator. -/
def evaluate (bound : List (List String × FNode)) (term : FNode) (fuel : Nat) : List FNode :=
  evalTerminalValues 0 (min fuel maxFuel) noBudget (Data.environment bound) term

/-- Outcome of modal and linear evaluation. -/
inductive ModalOutcome where
  | terminated (values : List FNode)
  | suspended (values : List FNode)
  | budgetExhausted (values : List FNode)
  | rejectedByConstraints

/-- The slot key recorded in `FHitEvent.slot` when the kernel hits `Data.name path`. -/
def slotOfPath (path : List String) : FNode :=
  let n := Data.name path
  match decodeVarSlot n with
  | some (_, s) => s
  | none => n

/-- Build a kernel `LinearPolicy` and lower-bound obligation list from linear (`= 1`) and
affine (`≤ 1`) capability paths. -/
def buildLinearPolicy (env : FNode) (linearPaths affinePaths : List (List String)) :
    LinearPolicy × List (FNode × FNode) :=
  let linSlots := linearPaths.map slotOfPath
  let affSlots := affinePaths.map slotOfPath
  let pol : LinearPolicy := fun e s =>
    if e == env && linSlots.contains s then some ⟨1, some 1⟩
    else if e == env && affSlots.contains s then some ⟨0, some 1⟩
    else none
  (pol, linSlots.map fun s => (env, s))

/-- Evaluate a term under an explicit `EvalMode` (`opaqueLookup`, `structural`, `workspace d`)
and exact-linearity / affine resource constraints. -/
def evaluateModal (mode : EvalMode) (bound : List (List String × FNode))
    (linearPaths affinePaths : List (List String)) (term : FNode) (fuel : Nat) : ModalOutcome :=
  let env := Data.environment bound
  let (pol, obs) := buildLinearPolicy env linearPaths affinePaths
  match mode with
  | .opaqueLookup =>
    let steps := evalStepMode .opaqueLookup [] [] env term
    let candidates := if steps.isEmpty then [(term, [])] else steps
    let valid := candidates.filter fun w => checkUpperBounds pol w.2 && checkLowerBounds pol obs w.2
    if valid.isEmpty then
      .rejectedByConstraints
    else
      let vals := dedupFNodes (valid.map Prod.fst)
      if vals.all (fun v => (refsIn v).isEmpty) then .terminated vals else .suspended vals
  | .structural | .workspace _ =>
    let d := match mode with | .workspace d => d | _ => 0
    let (doneUpper, frontier) := evalLinearIncGo d pol env (min fuel maxFuel) term []
    let validDone := doneUpper.filter fun w => checkLowerBounds pol obs w.2
    let resolved := validDone.filter fun w => (refsIn w.1).isEmpty
    let waiting := validDone.filter fun w => !(refsIn w.1).isEmpty
    if !resolved.isEmpty then
      .terminated (dedupFNodes (resolved.map Prod.fst))
    else if !waiting.isEmpty then
      .suspended (dedupFNodes (waiting.map Prod.fst))
    else if !frontier.isEmpty then
      .budgetExhausted (dedupFNodes (frontier.map Prod.fst))
    else
      .rejectedByConstraints

/-! ### Nested runtime modal boxes (`ModalSystem.EvalModeOrder.theory.allowBox`) -/

def parseEvalMode : String → Except String EvalMode
  | "opaque" => pure .opaqueLookup
  | "structural" => pure .structural
  | "workspace" => pure (.workspace 1)
  | other => throw s!"unknown evaluation mode: {other}"

def evalModeRank : EvalMode → Nat
  | .opaqueLookup => 0
  | .structural => 1
  | .workspace d => d + 1

/-- Mirrors `Graphlang.Mesh.Modal.EvalModeOrder.theory.allowBox`: inner mode may narrow
(`workspace → structural → opaque`), never escalate (`opaque ↛ structural/workspace`). -/
def allowBoxMode (outer inner : EvalMode) : Bool :=
  evalModeRank inner ≤ evalModeRank outer

/-- Check whether a JSON term contains any nested `{"box": {...}}` modal boundaries. -/
partial def hasBox : Lean.Json → Bool
  | .arr xs => xs.any hasBox
  | .obj kvs =>
    match kvs.toList with
    | [("box", _)] => true
    | [("quote", _)] => false
    | fields => fields.any fun (_, v) => hasBox v
  | _ => false

/-- Spatial / locality modality specification for a modal box (`ModalSystem.PlaceMode`):
- `.local_`: current node (default)
- `.mobile`: pure portable computation (no pinned local handlers, cannot nest `atPlace`/`quorum`)
- `.atPlace name`: execute at named cluster peer `name`, returning a mobile value
- `.quorum k`: execute across cluster replicas and require `k` agreeing results -/
inductive PlaceSpec where
  | local_
  | mobile
  | atPlace (name : String)
  | quorum (k : Nat)
  deriving BEq, Repr

def evalModeName : EvalMode → String
  | .opaqueLookup => "opaque"
  | .structural => "structural"
  | .workspace _ => "workspace"

def parsePlaceSpec : Lean.Json → Except String PlaceSpec
  | .null => pure .local_
  | .str "mobile" => pure .mobile
  | .str "local" => pure .local_
  | j@(.obj _) =>
    if let .ok name := j.getObjValAs? String "at" then
      if name.isEmpty then throw "place 'at' must be a non-empty string"
      else pure (.atPlace name)
    else if let .ok k := j.getObjValAs? Nat "quorum" then
      if k == 0 then throw "place 'quorum' threshold must be at least 1"
      else pure (.quorum k)
    else
      throw "invalid place spec (expected \"mobile\", {\"at\": name}, or {\"quorum\": k})"
  | _ => throw "invalid place spec (expected \"mobile\", {\"at\": name}, or {\"quorum\": k})"

/-- Evaluate all nested `{"box": {"mode": ..., "place": ..., "linear": ..., "affine": ..., "term": ...}}`
subtrees bottom-up in a pure mobile evaluator (such as standalone WASM), enforcing
`allowBoxMode` (no mode escalation), `PlaceMode.mobile_cannot_box_atPlace` / `quorum`
(pinned/quorum places are rejected in standalone mobile mode), and per-box substructural
`linear`/`affine` resource bounds. -/
partial def evalBoxes (outerMode : EvalMode) (bound : List (List String × FNode)) (fuel : Nat) :
    Lean.Json → Except String (Option Lean.Json)
  | .arr xs => do
    let mut out : Array Lean.Json := #[]
    for x in xs do
      match ← evalBoxes outerMode bound fuel x with
      | none => return none
      | some v => out := out.push v
    return some (.arr out)
  | j@(.obj kvs) =>
    match kvs.toList with
    | [("quote", _)] | [("ref", _)] => return some j
    | [("box", boxSpec)] => do
      let innerMode ← match boxSpec.getObjVal? "mode" with
        | .error _ | .ok .null => pure outerMode
        | .ok (.str s) => parseEvalMode s
        | .ok _ => throw "box mode must be a string (opaque, structural, or workspace)"
      unless allowBoxMode outerMode innerMode do
        throw "mode_escalation: inner modal box cannot widen outer evaluation mode"
      let innerPlace ← match boxSpec.getObjVal? "place" with
        | .error _ | .ok .null => pure .mobile
        | .ok pj => parsePlaceSpec pj
      match innerPlace with
      | .mobile | .local_ => pure ()
      | .atPlace name =>
        throw s!"place_violation: cannot execute pinned place '{name}' inside mobile evaluator"
      | .quorum k =>
        throw s!"place_violation: cannot execute quorum({k}) place inside mobile evaluator"
      let innerLin : List (List String) ← match boxSpec.getObjVal? "linear" with
        | .error _ | .ok .null => pure []
        | .ok lv => fromJson? lv
      let innerAff : List (List String) ← match boxSpec.getObjVal? "affine" with
        | .error _ | .ok .null => pure []
        | .ok av => fromJson? av
      let innerJson := (boxSpec.getObjVal? "term").toOption.getD .null
      -- Recursively resolve any deeper boxes nested inside this box under `innerMode`
      let some resolvedInner ← evalBoxes innerMode bound fuel innerJson | return none
      let innerNode ← nodeOf resolvedInner
      let innerFuel := (boxSpec.getObjValAs? Nat "fuel").toOption.getD (max fuel ((refsIn innerNode).length + 1))
      match evaluateModal innerMode bound innerLin innerAff innerNode innerFuel with
      | .terminated (v :: _) =>
        -- Quote the resulting value so outer evaluation treats the sealed box output as data!
        return some (Lean.Json.mkObj [("quote", show_ v)])
      | .suspended (v :: _) =>
        -- In opaque mode, a suspended nested structure is intentionally preserved as literal data!
        if innerMode == .opaqueLookup then
          return some (Lean.Json.mkObj [("quote", show_ v)])
        else
          return some (show_ v)
      | .budgetExhausted _ => throw "out_of_fuel"
      | .rejectedByConstraints | .terminated [] | .suspended [] => return none
    | fields => do
      let mut out : List (String × Lean.Json) := []
      for (k, v) in fields do
        match ← evalBoxes outerMode bound fuel v with
        | none => return none
        | some v' => out := out ++ [(k, v')]
      return some (Lean.Json.mkObj out)
  | other => return some other

end Graphlang.Eval
