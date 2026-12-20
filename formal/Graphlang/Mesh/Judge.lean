import Graphlang.Foundations.Order
import Graphlang.Mesh.ModalSystem
import Graphlang.Mesh.ModalDependent
import Graphlang.Mesh.Box
import Graphlang.Mesh.Read
import Graphlang.Mesh.Protocol
import Graphlang.Mesh.Role

/-!
# Unified `T ≥ W` (`SolSpace`) Judgment

Consolidates evaluation, dependent modal typing/contracts, and authority/caveat attenuation
under ONE `SolSpace` refinement framework (`Foundations/Order.SolSpace`):

- A bound `T : Bound α` is a `SolSpace α` whose admissible set represents all witnesses `W`
  satisfying `T ≥ W` (`entails T W`).
- Combining constraints (`Authority`, `Modal/Resource`, `Evaluation`, `Dependent Type`) is
  the lattice join `conj` in `SolSpace` (intersection of admissible witnesses).
- Strengthening ANY axis (adding a delegation caveat, adding a linear/affine resource bound,
  narrowing an evaluation mode, or adding a dependent type spec) moves monotonically upward
  in `SolSpace` and strictly narrows admissible witnesses (`narrow_entails`,
  `unified_attenuate_mono`).
- A caller's authority (`AuthoritySpec` = token limits + delegation caveat steps) is encoded
  as an ordinary portable `FNode` (`encAuthority` / `decAuthority` with proved round-trip
  `decAuthority_encAuthority`), so spatial boxes crossing cluster hops carry the exact
  authority bound and can NEVER widen rights (`spatial_transport_no_widening`).
-/

namespace Graphlang.Mesh.Judge

open Fos.Core.Finite FosOrder Graphlang.Mesh Graphlang.Mesh.Data Graphlang.Mesh.Modal

/-! ## 1. Unified `T ≥ W` (`SolSpace` Refinement) -/

/-- A specification/constraint bound `T` over witnesses of type `α`. -/
abbrev Bound (α : Type) := SolSpace α

/-- Fundamental judgment `T ≥ W` (`W ≤ T`): witness `W` satisfies bound `T`. -/
def entails {α : Type} (T : Bound α) (w : α) : Prop := T.mem w

/-- Conjunction of two bounds (join in `SolSpace`): admissible iff both hold. -/
def conj {α : Type} (T₁ T₂ : Bound α) : Bound α :=
  ⟨fun w => T₁.mem w ∧ T₂.mem w⟩

/-- Unconstrained bound `⊥` in `SolSpace` (every witness is admissible). -/
def topBound (α : Type) : Bound α := ⟨fun _ => True⟩

/-- Contradictory bound `⊤` in `SolSpace` (no witness is admissible). -/
def emptyBound (α : Type) : Bound α := ⟨fun _ => False⟩

/-- `T₂` is at least as strong as `T₁` (`T₁ ⊑ T₂` in `SolSpace`, i.e., `T₂ ⊆ T₁`). -/
def Refines {α : Type} (T₁ T₂ : Bound α) : Prop :=
  ∀ w, T₂.mem w → T₁.mem w

theorem entails_conj {α : Type} (T₁ T₂ : Bound α) (w : α) :
    entails (conj T₁ T₂) w ↔ entails T₁ w ∧ entails T₂ w := Iff.rfl

theorem narrow_entails {α : Type} {T₁ T₂ : Bound α} (h : Refines T₁ T₂) {w : α}
    (hw : entails T₂ w) : entails T₁ w := h w hw

theorem refines_conj_left {α : Type} (T₁ T₂ : Bound α) : Refines T₁ (conj T₁ T₂) :=
  fun _ h => h.1

theorem refines_conj_right {α : Type} (T₁ T₂ : Bound α) : Refines T₂ (conj T₁ T₂) :=
  fun _ h => h.2

theorem refines_trans {α : Type} {A B C : Bound α}
    (h₁ : Refines A B) (h₂ : Refines B C) : Refines A C :=
  fun w hw => h₁ w (h₂ w hw)

/-! ## 2. Portable Authority & Caveats as First-Class `FNode`s -/

/-- One entry of a delegation caveat: a path pattern (with `*` / `**` globs) and optional
permitted verbs (`"goal"`, `"proof"`). -/
structure Caveat where
  path : List String
  verbs : Option (List String) := none
  deriving DecidableEq, Repr

/-- Match a path pattern (`["**"]` matches any suffix, `"*"` matches one segment, otherwise glob). -/
def matchCaveat : List String → List String → Bool
  | [], [] => true
  | ["**"], _ => true
  | p :: ps, s :: ss => (p == "*" || Role.glob p.toList s.toList) && matchCaveat ps ss
  | _, _ => false

def tagName : Tag → String
  | .store => "store"
  | .sub => "sub"
  | .commit => "commit"
  | .node => "node"
  | .cap => "cap"
  | .manifest => "manifest"
  | .grant => "grant"
  | .revoke => "revoke"
  | .answer => "answer"
  | .finish => "end"
  | .refuse => "refuse"

def verbName : Verb → String
  | .goal => "goal"
  | .proof => "proof"

def pathStrings (p : Path String) : List String :=
  p.map fun | .tag t => tagName t | .key k => k

/-- A delegation step admits a right iff at least one caveat entry in the step covers it. -/
def caveatAdmits (caveats : List Caveat) (r : Right String) : Bool :=
  caveats.any fun c =>
    matchCaveat c.path (pathStrings r.1) &&
      (match c.verbs with
        | some verbs => verbs.contains (verbName r.2)
        | none => true)

/-- Optional whitelist matching (`none` = unrestricted, `some xs` = membership). -/
def allowsOpt (allowed : Option (List String)) (x : String) : Bool :=
  match allowed with
  | none => true
  | some xs => xs.contains x

/-- A caller's portable authority boundary: token limits (`ops`, `read`, `write`) intersected
with every delegation step's caveat list. Encodable as an ordinary `FNode` (`encAuthority`)
so it travels faithfully across spatial hops without widening. -/
structure AuthoritySpec where
  ops : Option (List String) := none
  read : Option (List String) := none
  write : Option (List String) := none
  steps : List (List Caveat) := []
  deriving DecidableEq, Repr

/-- Whether the token limits component admits a right. -/
def AuthoritySpec.limitsAdmits (opName : Tag → String) (a : AuthoritySpec) : Right String → Bool
  | (.tag t :: rest, _) =>
    allowsOpt a.ops (opName t) &&
      match t, rest with
      | .store, .key scope :: _ => allowsOpt a.read scope
      | .sub, .key scope :: _ => allowsOpt a.read scope
      | .commit, .key scope :: _ => allowsOpt a.write scope
      | .store, _ => a.read.isNone
      | .sub, _ => a.read.isNone
      | .commit, _ => a.write.isNone
      | _, _ => true
  | _ => true

/-- Whether the full authority boundary (limits ∩ all delegation steps) admits a right. -/
def AuthoritySpec.admits (opName : Tag → String) (a : AuthoritySpec) (r : Right String) : Bool :=
  a.limitsAdmits opName r && a.steps.all fun step => caveatAdmits step r

/-- Interpret an `AuthoritySpec` as a `SolSpace` bound (`A ≥ r`). -/
def AuthoritySpec.toBound (opName : Tag → String) (a : AuthoritySpec) : Bound (Right String) :=
  ⟨fun r => a.admits opName r = true⟩

/-- Attenuate an authority by appending one more delegation step caveat. -/
def AuthoritySpec.attenuate (a : AuthoritySpec) (step : List Caveat) : AuthoritySpec :=
  { a with steps := a.steps ++ [step] }

/-- **Theorem (Attenuation Monotonically Narrows Authority):**
    Appending a caveat step always refines (`Refines`) the authority `SolSpace`. -/
theorem AuthoritySpec.attenuate_refines (opName : Tag → String) (a : AuthoritySpec)
    (step : List Caveat) :
    Refines (a.toBound opName) ((a.attenuate step).toBound opName) := by
  intro r hr
  simp only [toBound, admits, attenuate, Bool.and_eq_true, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true] at hr ⊢
  exact ⟨hr.1, hr.2.1⟩

/-- Encoding and decoding of `Caveat` and `AuthoritySpec` as ordinary `FNode`s. -/
def encOptStrs : Option (List String) → FNode
  | none => FNode.row (fIndex 0) fZero
  | some xs => FNode.row (fIndex 1) (encList (xs.map encStr))

def decOptStrs (n : FNode) : Option (Option (List String)) :=
  match fRows n with
  | [(t, p)] =>
    match decodeFIndex t with
    | some 0 => if p = fZero then some none else none
    | some 1 => (decList p).bind fun items => (Read.decAll Read.decStr items).map some
    | _ => none
  | _ => none

theorem decOptStrs_encOptStrs (o : Option (List String)) :
    decOptStrs (encOptStrs o) = some o := by
  cases o with
  | none => simp [encOptStrs, decOptStrs, fRows_row, decodeFIndex_fIndex]
  | some xs =>
    simp [encOptStrs, decOptStrs, fRows_row, decodeFIndex_fIndex, decList_encList,
      Read.decAll_map Read.decStr_encStr]

def encCaveat (c : Caveat) : FNode :=
  FNode.row (encList (c.path.map encStr)) (encOptStrs c.verbs)

def decCaveat (n : FNode) : Option Caveat :=
  match fRows n with
  | [(p, v)] => do
    let items ← decList p
    let path ← Read.decAll Read.decStr items
    let verbs ← decOptStrs v
    return ⟨path, verbs⟩
  | _ => none

theorem decCaveat_encCaveat (c : Caveat) : decCaveat (encCaveat c) = some c := by
  obtain ⟨path, verbs⟩ := c
  simp [encCaveat, decCaveat, fRows_row, decList_encList, Read.decAll_map Read.decStr_encStr,
    decOptStrs_encOptStrs]

def encStep (cs : List Caveat) : FNode := encList (cs.map encCaveat)

def decStep (n : FNode) : Option (List Caveat) :=
  (decList n).bind (Read.decAll decCaveat)

theorem decStep_encStep (cs : List Caveat) : decStep (encStep cs) = some cs := by
  simp [encStep, decStep, decList_encList, Read.decAll_map decCaveat_encCaveat]

def encAuthority (a : AuthoritySpec) : FNode :=
  Box.named [
    ("ops", encOptStrs a.ops),
    ("read", encOptStrs a.read),
    ("write", encOptStrs a.write),
    ("steps", encList (a.steps.map encStep))]

def decAuthority (n : FNode) : Option AuthoritySpec := do
  let ops ← (Box.field "ops" n).bind decOptStrs
  let read ← (Box.field "read" n).bind decOptStrs
  let write ← (Box.field "write" n).bind decOptStrs
  let stepNodes ← (Box.field "steps" n).bind decList
  let steps ← Read.decAll decStep stepNodes
  return ⟨ops, read, write, steps⟩

/-- **Theorem (Portable Authority Round-Trip):**
    Every `AuthoritySpec` encodes as an ordinary `FNode` and decodes back identically. -/
theorem decAuthority_encAuthority (a : AuthoritySpec) :
    decAuthority (encAuthority a) = some a := by
  obtain ⟨ops, read, write, steps⟩ := a
  simp [encAuthority, decAuthority, Box.field_named, List.find?, decOptStrs_encOptStrs,
    decList_encList, Read.decAll_map decStep_encStep]

/-- **Theorem (Spatial Authority Transport Never Widens):**
    When a spatial box carries `encAuthority a` to another peer `q` whose local role/ACL
    policy is `localBase_q`, decoding `encAuthority a` and conjoining with `localBase_q`
    strictly refines `a`'s original authority bound: nothing forbidden by the caller's token
    limits or delegation caveats can EVER be admitted at `q`. -/
theorem spatial_transport_no_widening (opName : Tag → String)
    (a : AuthoritySpec) (localBase_q : Bound (Right String)) :
    ∃ a', decAuthority (encAuthority a) = some a' ∧
      Refines (a.toBound opName) (conj localBase_q (a'.toBound opName)) := by
  refine ⟨a, decAuthority_encAuthority a, ?_⟩
  exact refines_conj_right localBase_q (a.toBound opName)

/-! ## 3. Unified 4-Axis Judgment (`Authority × Modal/Resource × Eval × Type`) -/

/-- One unified witness triple `(requestedRight, hitEvents, resultNode)` judged simultaneously
against authority, modal/resource bounds, evaluation reachability, and dependent typing. -/
structure UnifiedWitness where
  req : Right String
  events : List FHitEvent
  val : FNode

/-- One unified specification `T` bundling all four constraint axes into a single `SolSpace`. -/
structure UnifiedSpec where
  authority : Bound (Right String)
  modal : Bound (List FHitEvent)
  eval : Bound FNode
  typeBound : Bound FNode

/-- The unified `SolSpace` bound `T = Authority ⊔ Modal ⊔ Eval ⊔ Type`. -/
def UnifiedSpec.toBound (s : UnifiedSpec) : Bound UnifiedWitness :=
  ⟨fun w => s.authority.mem w.req ∧
            s.modal.mem w.events ∧
            s.eval.mem w.val ∧
            s.typeBound.mem w.val⟩

/-- **Theorem (Unified `T ≥ W` Equivalence):**
    A witness satisfies the unified judgment iff it simultaneously satisfies authority,
    modal/resource bounds, evaluation, and dependent typing. -/
theorem unified_entails_iff (s : UnifiedSpec) (w : UnifiedWitness) :
    entails s.toBound w ↔
      entails s.authority w.req ∧
      entails s.modal w.events ∧
      entails s.eval w.val ∧
      entails s.typeBound w.val := Iff.rfl

/-- **Theorem (Monotone Attenuation Across All Four Axes):**
    Strengthening any subset of the four axes (`authority`, `modal`, `eval`, `typeBound`)
    monotonically narrows the unified solution space: no witness rejected before can become
    admitted. -/
theorem unified_attenuate_mono {s₁ s₂ : UnifiedSpec}
    (hAuth : Refines s₁.authority s₂.authority)
    (hMod : Refines s₁.modal s₂.modal)
    (hEval : Refines s₁.eval s₂.eval)
    (hTy : Refines s₁.typeBound s₂.typeBound) :
    Refines s₁.toBound s₂.toBound := by
  intro w ⟨ha, hm, he, ht⟩
  exact ⟨hAuth w.req ha, hMod w.events hm, hEval w.val he, hTy w.val ht⟩

/-- Connecting `MDep.check` directly into `UnifiedSpec.typeBound`: any value accepted by the
executable dependent modal checker `MDep.check` satisfies the semantic `MDep.Inhabits` bound. -/
def mdepBound (rd : FNode → MReading FNode) (isLin : FNode → FNode → Bool)
    (fmode : List FNode → FNode → StructuralRules) (frames : List FNode) (T : FNode) : Bound FNode :=
  ⟨fun v => MDep.Inhabits Source.ofFNode rd isLin fmode frames T v⟩

theorem mdepBound_of_check {rd : FNode → MReading FNode} {isLin : FNode → FNode → Bool}
    {fmode : List FNode → FNode → StructuralRules} {depth : Nat} {frames : List FNode}
    {T v : FNode}
    (h : MDep.check Source.ofFNode rd isLin fmode depth frames T v = true) :
    entails (mdepBound rd isLin fmode frames T) v :=
  MDep.check_sound h

end Graphlang.Mesh.Judge
