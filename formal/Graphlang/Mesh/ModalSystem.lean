import Graphlang.Mesh.Modality
import Graphlang.Mesh.Linear
import Graphlang.Mesh.Step

/-!
# Modal system and linear integration

`Mesh/Modality` gives the shape of a modality: a reading of shared syntax trees whose evaluation
is local (`evalIn_local`) and whose self-boundaries disappear (`evalIn_flatten`). What it did
not say is *which* modalities may sit inside which, how structural resource disciplines
(linear, affine, relevant, unrestricted) connect to the kernel's usage bounds, or how
evaluation modes (`opaqueLookup`, `structural`, `workspace d`) restrict `Source.Step`.

This file builds the general modal foundation and instantiates it for graphlang:

1. **Mode theories (`ModeTheory M`).** A preorder `le` (`m₁ ⊑ m₂`) together with a boundary
   policy `allowBox outer inner` governing when `.box inner t` is legal inside `outer`.
   Well-modedness (`WellModed`) is preserved by `flatten` whenever `allowBox` is transitive
   (`flatten_wellModed`).

2. **Substructural modalities (`StructuralRules`).** The four-point diamond formed by
   `(weaken, contract)`: `linear`, `affine`, `relevant`, `unrestricted`. Maps directly to the
   kernel's `UseBound` (`toUseBound`), proving:
   - usage admissibility is monotone in the structural preorder (`satisfiesBound_mono`),
   - prefix-closure holds **if and only if** weakening is permitted (`prefix_closed_iff_weaken`),
     explaining why linear and relevant modes need a completion check while affine and
     unrestricted modes do not,
   - **Linear boundary discipline (`ModalExpr`):** an unrestricted box cannot capture a free
     linear resource from its enclosing scope (`no_linear_escape`), whereas a closed linear box
     (`Expr.Linear`) discharges every linear resource it owns exactly once and safely returns an
     unrestricted value to its surrounding scope (`closed_linear_box_safe`).

3. **Evaluation modes over any `Source` (`ModalStep`).** Lifts `Fos.Core.Finite.EvalMode`
   (`opaqueLookup ⊑ structural ⊑ workspace d`) to `Source.Step` for *every* node
   representation, proving:
   - monotonicity along the evaluation mode lattice (`ModalStep.mono`),
   - exact equivalence with `Source.Step` (`ModalStep.toStep`, `Step.exists_modalStep`),
   - tag-free whole-object lookup characterization (`ModalStep.opaque_iff_hit`),
   - agreement with `Fos.Core.Finite.evalStepMode` on `ofFNode`.

4. **Combined graphlang mode (`GraphMode := StructuralRules × EvalMode`).** A 2D product mode
   theory combining resource discipline and evaluation scope in one preorder.
-/

namespace Graphlang.Mesh.Modal

open Graphlang.Mesh
open Graphlang.Mesh.Source
open Fos.Core.Finite

/-! ## 1. General mode theories and well-moded terms -/

/-- A mode theory: a preorder on modes plus a boundary relation `allowBox outer inner` saying
when a `.box inner t` subtree is permitted inside an `outer` context. -/
structure ModeTheory (M : Type) where
  le : M → M → Prop
  le_refl : ∀ m, le m m
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  allowBox : M → M → Prop
  allowBox_refl : ∀ m, allowBox m m
  allowBox_trans : ∀ {a b c}, allowBox a b → allowBox b c → allowBox a c

/-- Every `.box m' t` inside a term respects the mode theory's boundary policy. -/
def WellModed {M N : Type} (th : ModeTheory M) : M → Term M N → Prop
  | _, .lit _ => True
  | m, .app f x => WellModed th m f ∧ WellModed th m x
  | m, .box m' t => th.allowBox m m' ∧ WellModed th m' t

/-- Flattening redundant self-boundaries preserves well-modedness. -/
theorem flatten_wellModed {M N : Type} [DecidableEq M] (th : ModeTheory M) :
    ∀ (t : Term M N) (m : M), WellModed th m t → WellModed th m (flatten m t)
  | .lit _, _, _ => trivial
  | .app f x, m, ⟨hf, hx⟩ => ⟨flatten_wellModed th f m hf, flatten_wellModed th x m hx⟩
  | .box m' t, m, ⟨hallow, ht⟩ => by
    unfold flatten
    by_cases h : m' = m
    · subst h
      simp only [↓reduceIte]
      exact flatten_wellModed th t m' ht
    · simp only [h, ↓reduceIte]
      exact ⟨hallow, flatten_wellModed th t m' ht⟩

/-- Stepping through a nested box whose outer and middle modes both permit entry is still
permitted directly by transitivity of the mode theory. -/
theorem wellModed_box_trans {M N : Type} {th : ModeTheory M} {m₁ m₂ m₃ : M} {t : Term M N}
    (h : WellModed th m₁ (.box m₂ (.box m₃ t))) :
    WellModed th m₁ (.box m₃ t) :=
  ⟨th.allowBox_trans h.1 h.2.1, h.2.2⟩

/-- Product of two independent mode theories (e.g., structural resource discipline × evaluation mode). -/
def ModeTheory.prod {M₁ M₂ : Type} (th₁ : ModeTheory M₁) (th₂ : ModeTheory M₂) :
    ModeTheory (M₁ × M₂) where
  le a b := th₁.le a.1 b.1 ∧ th₂.le a.2 b.2
  le_refl a := ⟨th₁.le_refl a.1, th₂.le_refl a.2⟩
  le_trans h₁ h₂ := ⟨th₁.le_trans h₁.1 h₂.1, th₂.le_trans h₁.2 h₂.2⟩
  allowBox a b := th₁.allowBox a.1 b.1 ∧ th₂.allowBox a.2 b.2
  allowBox_refl a := ⟨th₁.allowBox_refl a.1, th₂.allowBox_refl a.2⟩
  allowBox_trans h₁ h₂ := ⟨th₁.allowBox_trans h₁.1 h₂.1, th₂.allowBox_trans h₁.2 h₂.2⟩

/-! ## 2. Substructural modalities (linear, affine, relevant, unrestricted) -/

/-- The structural capabilities a modality permits on values of its type:
- `weaken`: may be dropped (0 uses allowed)
- `contract`: may be duplicated (≥ 2 uses allowed) -/
structure StructuralRules where
  weaken : Bool
  contract : Bool
  deriving DecidableEq, Repr

namespace StructuralRules

def linear       : StructuralRules := ⟨false, false⟩
def affine       : StructuralRules := ⟨true,  false⟩
def relevant     : StructuralRules := ⟨false, true⟩
def unrestricted : StructuralRules := ⟨true,  true⟩

/-- `r₁ ⊑ r₂`: `r₂` permits every structural operation that `r₁` permits (so `r₂` is at least
as permissive in the diamond `linear ⊑ {affine, relevant} ⊑ unrestricted`). -/
def le (r₁ r₂ : StructuralRules) : Prop :=
  (r₁.weaken = true → r₂.weaken = true) ∧ (r₁.contract = true → r₂.contract = true)

theorem le_refl (r : StructuralRules) : le r r := ⟨id, id⟩

theorem le_trans {a b c : StructuralRules} (h₁ : le a b) (h₂ : le b c) : le a c :=
  ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2 (h₁.2 h)⟩

theorem le_antisymm {a b : StructuralRules} (h₁ : le a b) (h₂ : le b a) : a = b := by
  cases a with | mk wa ca =>
  cases b with | mk wb cb =>
  cases wa <;> cases wb <;> cases ca <;> cases cb <;> simp_all [le]

/-- Every substructural discipline sits between `linear` (strictest) and `unrestricted` (loosest). -/
theorem linear_le (r : StructuralRules) : le linear r := by
  simp [le, linear]

theorem le_unrestricted (r : StructuralRules) : le r unrestricted := by
  simp [le, unrestricted]

/-- Direct translation from substructural modality to the kernel's `ResourceBounds`. -/
def toResourceBounds (r : StructuralRules) : ResourceBounds where
  minUse := if r.weaken then 0 else 1
  maxUse := if r.contract then none else some 1

/-- Whether a concrete usage count `k` satisfies a substructural modality. -/
def acceptsCount (r : StructuralRules) (k : Nat) : Prop :=
  let b := r.toResourceBounds
  b.minUse ≤ k ∧ match b.maxUse with | none => True | some m => k ≤ m

theorem linear_accepts_iff (k : Nat) : acceptsCount linear k ↔ k = 1 := by
  simp [acceptsCount, toResourceBounds, linear]
  omega

theorem affine_accepts_iff (k : Nat) : acceptsCount affine k ↔ k ≤ 1 := by
  simp [acceptsCount, toResourceBounds, affine]

theorem relevant_accepts_iff (k : Nat) : acceptsCount relevant k ↔ 1 ≤ k := by
  simp [acceptsCount, toResourceBounds, relevant]

theorem unrestricted_accepts (k : Nat) : acceptsCount unrestricted k := by
  simp [acceptsCount, toResourceBounds, unrestricted]

/-- **Substructural Admissibility Monotonicity:**
    If a usage count is valid under a stricter modality `r₁` (`r₁ ⊑ r₂`), then it is
    automatically valid under the looser modality `r₂`. -/
theorem acceptsCount_mono {r₁ r₂ : StructuralRules} (hle : le r₁ r₂) {k : Nat}
    (h : acceptsCount r₁ k) : acceptsCount r₂ k := by
  cases r₁ with | mk w₁ c₁ =>
  cases r₂ with | mk w₂ c₂ =>
  cases w₁ <;> cases w₂ <;> cases c₁ <;> cases c₂ <;>
    simp_all [le, acceptsCount, toResourceBounds] <;> omega

/-- **Prefix-Closure Characterization Theorem:**
    A substructural modality is prefix-closed (every partial usage count `j ≤ k` of an
    admissible count `k` is already admissible, so incremental upper-bound checking alone
    suffices without a final lower-bound check) **if and only if** weakening is permitted
    (`affine` or `unrestricted`). -/
theorem prefix_closed_iff_weaken (r : StructuralRules) :
    (∀ k j, acceptsCount r k → j ≤ k → acceptsCount r j) ↔ r.weaken = true := by
  cases r with | mk w c =>
  cases w <;> cases c
  · -- linear
    constructor
    · intro h
      have h0 := h 1 0 (by simp [acceptsCount, toResourceBounds]) (by omega)
      simp [acceptsCount, toResourceBounds] at h0
    · intro h; cases h
  · -- relevant
    constructor
    · intro h
      have h0 := h 1 0 (by simp [acceptsCount, toResourceBounds]) (by omega)
      simp [acceptsCount, toResourceBounds] at h0
    · intro h; cases h
  · -- affine
    constructor
    · intro _; rfl
    · intro _ k j hk hj
      simp only [acceptsCount, toResourceBounds, ↓reduceIte] at hk ⊢
      exact ⟨Nat.zero_le _, Nat.le_trans hj hk.2⟩
  · -- unrestricted
    constructor
    · intro _; rfl
    · intro _ _ _ _ _
      simp [acceptsCount, toResourceBounds]

/-- Substructural mode theory. In `allowBox outer inner`, an outer context may enter a
*stricter or equal* inner discipline (`le inner outer`) — e.g., an unrestricted outer context
may open a closed linear box (`linear ⊑ unrestricted`), whereas a linear outer context may not
arbitrarily enter an unrestricted box that could drop/copy its linear obligations! -/
def theory : ModeTheory StructuralRules where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  allowBox outer inner := le inner outer
  allowBox_refl := le_refl
  allowBox_trans h₁ h₂ := le_trans h₂ h₁

/-- A linear box is allowed inside an unrestricted context, while an unrestricted box is NOT
allowed inside a linear context. -/
theorem linear_box_in_unrestricted : theory.allowBox unrestricted linear :=
  linear_le unrestricted

theorem no_unrestricted_box_in_linear : ¬ theory.allowBox linear unrestricted := by
  intro h
  have := h.1 rfl
  cases this

end StructuralRules

/-! ## 3. Linear boundary discipline for expressions (`ModalExpr`)

Connects `Mesh/Linear.lean` (`Expr.Linear`, `Comp.trace`) directly to modal box boundaries:
- Inside a linear box `.boxLinear held body`, the body owns `held` linearly and MUST discharge
  every `x ∈ held` exactly once (`Expr.Linear isLin held body`), while referencing no external
  linear capability.
- Inside an unrestricted box `.boxUnrestricted body`, NO linear capability from the surrounding
  scope may be referenced (`NoLinearEscape`), so copying or dropping the box can never violate
  linearity!
- Once a linear box is well-typed, its run discharges its own `held` resources exactly once and
  leaves ZERO linear obligations on the outer scope, so its value safely crosses `linear ⊑ unrestricted`.
-/

section ModalExpr

variable {N V : Type} [DecidableEq N]

/-- An expression with explicit modal boxes: either a plain `Expr`, a closed linear box that
owns and discharges `held` linearly, or an unrestricted box that may not touch linear names. -/
inductive ModalExpr (N V : Type) where
  | plain (e : Expr N V)
  | boxLinear (held : List N) (body : Expr N V)
  | boxUnrestricted (body : Expr N V)

/-- Whether a `ModalExpr` respects modal linearity under predicate `isLin` and outer linear
resources `outerHeld`. -/
def ModalExpr.Valid (isLin : N → Bool) (outerHeld : List N) : ModalExpr N V → Prop
  | .plain e => Expr.Linear isLin outerHeld e
  | .boxLinear held body =>
      outerHeld = [] ∧ Expr.Linear isLin held body
  | .boxUnrestricted body =>
      outerHeld = [] ∧ ∀ x ∈ Expr.refs body, isLin x = false

/-- The capabilities traced when running a `ModalExpr`. -/
def ModalExpr.trace (ans : N → V) : ModalExpr N V → List N
  | .plain e => (Expr.denote e).trace ans
  | .boxLinear _ body => (Expr.denote body).trace ans
  | .boxUnrestricted body => (Expr.denote body).trace ans

/-- **Theorem (No Linear Escape into Unrestricted Boxes):**
    A valid unrestricted box NEVER calls any linear capability handler on any execution! -/
theorem ModalExpr.unrestricted_no_linear_use {isLin : N → Bool} {outerHeld : List N}
    {body : Expr N V} (hv : ModalExpr.Valid isLin outerHeld (.boxUnrestricted body))
    (ans : N → V) {x : N} (hx : isLin x = true) :
    ((ModalExpr.boxUnrestricted body).trace ans).count x = 0 := by
  simp only [ModalExpr.trace, Expr.trace_denote]
  refine List.count_eq_zero_of_not_mem fun hmem => ?_
  have hf := hv.2 x hmem
  rw [hx] at hf
  cases hf

/-- **Theorem (Closed Linear Box Safety across `linear ⊑ unrestricted`):**
    A valid closed linear box discharges every linear resource it owns (`x ∈ held`) **exact once**,
    and touches **zero** external linear resources (`x ∉ held`), so its result can safely cross
    into an unrestricted outer context (which may copy or discard the result!). -/
theorem ModalExpr.closed_linear_box_safe {isLin : N → Bool} {outerHeld held : List N}
    {body : Expr N V} (hv : ModalExpr.Valid isLin outerHeld (.boxLinear held body))
    (ans : N → V) :
    (∀ x ∈ held, ((ModalExpr.boxLinear held body).trace ans).count x = 1) ∧
    (∀ x, isLin x = true → x ∉ held → ((ModalExpr.boxLinear held body).trace ans).count x = 0) :=
  ⟨fun _ hx => hv.2.run_once ans hx,
   fun _ hl hnot => hv.2.unheld_unused ans hl hnot⟩

/-- Bridge to the kernel's `LinearPolicy`: assigning `StructuralRules.linear.toResourceBounds`
(`minUse = 1, maxUse = some 1`) to every owed slot enforces exact linearity in `Kernel/Finite`. -/
theorem linear_mode_matches_kernel_policy (pol : LinearPolicy) (owed : List (FNode × FNode))
    (evs : List FHitEvent)
    (hpol : ∀ p ∈ owed, pol p.1 p.2 = some StructuralRules.linear.toResourceBounds)
    (hup : SatisfiesUpper pol evs) (hlow : SatisfiesLower pol owed evs) :
    ∀ p ∈ owed, StructuralRules.acceptsCount StructuralRules.linear (countEnvSlot evs p.1 p.2) := by
  intro p hp
  rw [StructuralRules.linear_accepts_iff]
  exact kernel_once pol owed evs hpol hup hlow p hp

end ModalExpr

/-! ## 4. Evaluation modes over any `Source` (`ModalStep`)

Lifts `Fos.Core.Finite.EvalMode` (`opaqueLookup`, `structural`, `workspace d`) from `FNode` to
the universal `Mesh/Source` interface, so every representation (`Graph`, `FNode`, `RawNode`,
`PuddingDB.Log.Model`) shares one modal step relation.
-/

namespace EvalModeOrder

/-- The evaluation mode preorder:
    `opaqueLookup ⊑ structural ⊑ workspace 0 ⊑ workspace 1 ⊑ ...`
    (Note `structural` and `workspace 0` have identical step rules and are equivalent in the preorder.) -/
def rank : EvalMode → Nat
  | .opaqueLookup => 0
  | .structural   => 1
  | .workspace d  => d + 1

def le (m₁ m₂ : EvalMode) : Prop := rank m₁ ≤ rank m₂

theorem le_refl (m : EvalMode) : le m m := Nat.le_refl _

theorem le_trans {a b c : EvalMode} (h₁ : le a b) (h₂ : le b c) : le a c :=
  Nat.le_trans h₁ h₂

/-- Evaluation mode theory: an outer mode `m` may run any inner mode `m'` with `m' ⊑ m`
(a workspace can run an opaque lookup or structural match without widening authority; an opaque
lookup cannot silently escalate to workspace `chain` execution!). -/
def theory : ModeTheory EvalMode where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  allowBox outer inner := le inner outer
  allowBox_refl := le_refl
  allowBox_trans h₁ h₂ := le_trans h₂ h₁

theorem opaque_le_structural : le .opaqueLookup .structural := by
  simp [le, rank]
theorem structural_le_workspace (d : Nat) : le .structural (.workspace d) := by
  simp [le, rank]
theorem workspace_le_workspace {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    le (.workspace d₁) (.workspace d₂) := by
  simp only [le, rank]; omega

end EvalModeOrder

/-- Modality-aware kernel step relation over ANY `Source A` with `Builder S`:
- `.opaqueLookup`: whole-object `hit` only (immune to Peano subterm leaks and accidental `chain`),
- `.structural`: `hit`, `id`, `rowLeft`, `rowRight` (no `chain`),
- `.workspace d`: full 5-rule stepping with `chain` nesting depth bounded by `d`. -/
inductive ModalStep {A : Type} (S : Source A) (b : Builder S) :
    EvalMode → A → A → A → Prop where
  | hit {m : EvalMode} {env x out : A} :
      (out, x) ∈ S.rows env → ModalStep S b m env x out
  | id {m : EvalMode} {env x : A} :
      EvalModeOrder.le .structural m →
      (b.zero, b.zero) ∈ S.rows env → ModalStep S b m env x x
  | chain {d : Nat} {m : EvalMode} {env head proj x v out : A} :
      EvalModeOrder.le (.workspace (d + 1)) m →
      (head, proj) ∈ S.rows env →
      ModalStep S b (.workspace d) proj x v →
      ModalStep S b (.workspace d) head v out →
      ModalStep S b m env x out
  | rowLeft {m : EvalMode} {env body l r l' : A} (k : Nat) :
      EvalModeOrder.le .structural m →
      (S.rows body)[k]? = some (l, r) →
      ModalStep S b m env l l' →
      ModalStep S b m env body (b.ofRows ((S.rows body).set k (l', r)))
  | rowRight {m : EvalMode} {env body l r r' : A} (k : Nat) :
      EvalModeOrder.le .structural m →
      (S.rows body)[k]? = some (l, r) →
      ModalStep S b m env r r' →
      ModalStep S b m env body (b.ofRows ((S.rows body).set k (l, r')))

/-- **Theorem (Monotonicity Along the Evaluation Mode Lattice):**
    Every step valid in a narrower evaluation mode `m₁` (`m₁ ⊑ m₂`) remains valid in `m₂`. -/
theorem ModalStep.mono {A : Type} {S : Source A} {b : Builder S}
    {m₁ m₂ : EvalMode} (hle : EvalModeOrder.le m₁ m₂)
    {env x out : A} (s : ModalStep S b m₁ env x out) :
    ModalStep S b m₂ env x out := by
  induction s with
  | hit h => exact .hit h
  | id hle' h => exact .id (EvalModeOrder.le_trans hle' hle) h
  | chain hle' h s₁ s₂ _ _ => exact .chain (EvalModeOrder.le_trans hle' hle) h s₁ s₂
  | rowLeft k hle' h _ ih => exact .rowLeft k (EvalModeOrder.le_trans hle' hle) h (ih hle)
  | rowRight k hle' h _ ih => exact .rowRight k (EvalModeOrder.le_trans hle' hle) h (ih hle)

/-- **Theorem (Exact Characterization of `.opaqueLookup`):**
    In `.opaqueLookup` mode over *any* `Source`, a step is possible **if and only if** the
    exact row `(out, x)` is present in `S.rows env` — zero subterm collisions, zero `chain`
    amplification, zero reserved tags. -/
theorem ModalStep.opaque_iff_hit {A : Type} {S : Source A} {b : Builder S} {env x out : A} :
    ModalStep S b .opaqueLookup env x out ↔ (out, x) ∈ S.rows env := by
  constructor
  · intro s
    cases s with
    | hit h => exact h
    | id hle _ => simp [EvalModeOrder.le, EvalModeOrder.rank] at hle
    | chain hle _ _ _ => simp [EvalModeOrder.le, EvalModeOrder.rank] at hle
    | rowLeft _ hle _ _ => simp [EvalModeOrder.le, EvalModeOrder.rank] at hle
    | rowRight _ hle _ _ => simp [EvalModeOrder.le, EvalModeOrder.rank] at hle
  · exact .hit

/-- Every modal step is a kernel `Source.Step`. -/
theorem ModalStep.toStep {A : Type} {S : Source A} {b : Builder S} {m : EvalMode}
    {env x out : A} (s : ModalStep S b m env x out) : Step S b env x out := by
  induction s with
  | hit h => exact .hit h
  | id _ h => exact .id h
  | chain _ h _ _ ih₁ ih₂ => exact .chain h ih₁ ih₂
  | rowLeft k _ h _ ih => exact .rowLeft k h ih
  | rowRight k _ h _ ih => exact .rowRight k h ih

/-- Every kernel `Source.Step` is a `ModalStep` at some workspace depth `d`. -/
theorem Step.exists_modalStep {A : Type} {S : Source A} {b : Builder S}
    {env x out : A} (s : Step S b env x out) :
    ∃ d : Nat, ModalStep S b (.workspace d) env x out := by
  induction s with
  | hit h => exact ⟨0, .hit h⟩
  | id h => exact ⟨0, .id (EvalModeOrder.structural_le_workspace 0) h⟩
  | chain h _ _ ih₁ ih₂ =>
    obtain ⟨d₁, s₁⟩ := ih₁
    obtain ⟨d₂, s₂⟩ := ih₂
    let d := max d₁ d₂
    exact ⟨d + 1, .chain (EvalModeOrder.le_refl _) h
      (s₁.mono (EvalModeOrder.workspace_le_workspace (Nat.le_max_left d₁ d₂)))
      (s₂.mono (EvalModeOrder.workspace_le_workspace (Nat.le_max_right d₁ d₂)))⟩
  | rowLeft k h _ ih =>
    obtain ⟨d, s⟩ := ih
    exact ⟨d, .rowLeft k (EvalModeOrder.structural_le_workspace d) h s⟩
  | rowRight k h _ ih =>
    obtain ⟨d, s⟩ := ih
    exact ⟨d, .rowRight k (EvalModeOrder.structural_le_workspace d) h s⟩

/-- A rows-preserving map that respects building carries `ModalStep` at the exact same mode. -/
theorem ModalStep.map {A B : Type} {S : Source A} {S' : Source B}
    {b : Builder S} {b' : Builder S'} (f : Hom S S')
    (hb : ∀ l, f.map (b.ofRows l) = b'.ofRows (l.map fun p => (f.map p.1, f.map p.2)))
    {m : EvalMode} {env x out : A} (s : ModalStep S b m env x out) :
    ModalStep S' b' m (f.map env) (f.map x) (f.map out) := by
  have hz : f.map b.zero = b'.zero := by simpa [Builder.zero] using hb []
  induction s with
  | hit h => exact .hit (by rw [f.rows_map]; exact List.mem_map.2 ⟨_, h, rfl⟩)
  | id hle h => exact .id hle (by rw [f.rows_map, ← hz]; exact List.mem_map.2 ⟨_, h, rfl⟩)
  | chain hle h _ _ ih₁ ih₂ =>
    exact .chain hle (by rw [f.rows_map]; exact List.mem_map.2 ⟨_, h, rfl⟩) ih₁ ih₂
  | rowLeft k hle h _ ih =>
    rw [hb, List.map_set, ← f.rows_map]
    exact .rowLeft k hle (by rw [f.rows_map]; simp [h]) ih
  | rowRight k hle h _ ih =>
    rw [hb, List.map_set, ← f.rows_map]
    exact .rowRight k hle (by rw [f.rows_map]; simp [h]) ih

/-- **Bridge to `Kernel/Finite.evalStepMode`:**
    Every transition produced by `evalStepMode .opaqueLookup` on `FNode` is a `ModalStep` at
    mode `.opaqueLookup` on `ofFNode`. -/
theorem evalStepMode_opaque_sound {pfx : FScopePath} {stack : List FScopePath}
    {env x : FNode} {w : TraceOut}
    (h : w ∈ evalStepMode .opaqueLookup pfx stack env x) :
    ModalStep ofFNode fBuilder .opaqueLookup env x w.1 := by
  unfold evalStepMode at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨⟨l, r⟩, i⟩, hmem, hsome⟩
  have hzip := List.mem_zipIdx hmem
  rcases hzip with ⟨_, hi_lt, hget⟩
  simp only [Nat.zero_add, Nat.sub_zero] at hi_lt hget
  dsimp only at hsome
  by_cases hreq : r = x
  · subst hreq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    exact .hit (hget ▸ List.getElem_mem hi_lt)
  · have hbf : (r == x) = false := beq_false_of_ne hreq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hsome

/-! ## 5. Combined 2D Graphlang Mode (`GraphMode`) -/

/-- A full Graphlang mode specifies *both* the structural resource discipline and the evaluation
mode. -/
abbrev GraphMode := StructuralRules × EvalMode

/-- The combined mode theory for Graphlang. -/
def graphModeTheory : ModeTheory GraphMode :=
  ModeTheory.prod StructuralRules.theory EvalModeOrder.theory

/-- Standard named Graphlang modes. -/
def GraphMode.pureData   : GraphMode := (.unrestricted, .opaqueLookup)
def GraphMode.linearData : GraphMode := (.linear,       .opaqueLookup)
def GraphMode.structural : GraphMode := (.unrestricted, .structural)
def GraphMode.linearEval (d : Nat) : GraphMode := (.linear, .workspace d)
def GraphMode.eval       (d : Nat) : GraphMode := (.unrestricted, .workspace d)

/-- Any pure data or closed linear computation can be boxed inside an unrestricted workspace,
while an unrestricted evaluation cannot be silently smuggled into a linear or pure-data mode. -/
theorem graphMode_box_discipline (d : Nat) :
    graphModeTheory.allowBox (GraphMode.eval d) GraphMode.pureData ∧
    graphModeTheory.allowBox (GraphMode.eval d) (GraphMode.linearEval d) ∧
    ¬ graphModeTheory.allowBox GraphMode.pureData (GraphMode.eval d) ∧
    ¬ graphModeTheory.allowBox (GraphMode.linearEval d) (GraphMode.eval d) := by
  refine ⟨⟨StructuralRules.le_refl _, ?_⟩, ⟨StructuralRules.linear_le _, EvalModeOrder.le_refl _⟩, ?_, ?_⟩
  · simp [GraphMode.eval, GraphMode.pureData, EvalModeOrder.theory, EvalModeOrder.le, EvalModeOrder.rank]
  · intro h
    have h2 : EvalModeOrder.le (.workspace d) .opaqueLookup := h.2
    simp [EvalModeOrder.le, EvalModeOrder.rank] at h2
  · intro h
    have h1 := h.1.1 rfl
    cases h1

/-! ## 6. Places (`PlaceMode`, `SpatialGraphMode`)

Where something is valid, as a third axis beside resource discipline and evaluation mode
(after ML5), composed with them by `ModeTheory.prod`:

- `.mobile`: valid everywhere, so it may be used at any place and sent between places.
- `.atPath path`: held at one place, named by the route to it. `.atPlace p` is the one-hop
  route `[p]`: a phone's camera, an actuator, whatever a connection to `p` answers for.
- `.quorum ms k`: what `k` of the members `ms` agree on (`Mesh/Group`).

The boundary policy says what may be used *directly*: anything may use what is mobile, and
otherwise only what is at its own place. Going to another place is not a box of this
theory. It is a request sent there whose answer is mobile, and nothing here models the
request, the answer, or agreement among replicas.
-/

inductive PlaceMode (P : Type) where
  | mobile
  | atPath (path : List P)
  | quorum (members : List P) (threshold : Nat)
  deriving DecidableEq, Repr

namespace PlaceMode

/-- Single-hop pinned place `@p` is the singleton path `[p]`. -/
abbrev atPlace {P : Type} (place : P) : PlaceMode P := .atPath [place]

/-- Current local place (empty relative path `[]`). -/
abbrev here {P : Type} : PlaceMode P := .atPath []

/-- A place as seen from one route further back: `prefix_` is put before a route. What is
mobile stays mobile, and a quorum is not on any route. -/
def subPlace {P : Type} : List P → PlaceMode P → PlaceMode P
  | _, .mobile => .mobile
  | prefix_, .atPath rest => .atPath (prefix_ ++ rest)
  | _, .quorum ms k => .quorum ms k

theorem subPlace_nil {P : Type} (m : PlaceMode P) : subPlace [] m = m := by
  cases m <;> rfl

theorem subPlace_append {P : Type} (p₁ p₂ : List P) (m : PlaceMode P) :
    subPlace (p₁ ++ p₂) m = subPlace p₁ (subPlace p₂ m) := by
  cases m with
  | mobile => rfl
  | atPath rest => simp [subPlace, List.append_assoc]
  | quorum ms k => rfl

theorem atPath_cons_eq_subPlace {P : Type} (p : P) (rest : List P) :
    PlaceMode.atPath (p :: rest) = subPlace [p] (.atPath rest) := rfl

/-- Portability preorder: `.mobile` is portable to every place; pinned paths and quorum places are
incomparable with other places. -/
def le {P : Type} (a b : PlaceMode P) : Prop :=
  a = .mobile ∨ a = b

theorem le_refl {P : Type} (m : PlaceMode P) : le m m := Or.inr rfl

theorem le_trans {P : Type} {a b c : PlaceMode P} (h₁ : le a b) (h₂ : le b c) : le a c := by
  rcases h₁ with rfl | rfl
  · exact Or.inl rfl
  · exact h₂

/-- Spatial mode theory: any place may box a `.mobile` subcomputation or stay in the same place,
while `.mobile` cannot directly box pinned/quorum places and distinct place paths (`@A`, `@A.B`,
`@A.C`) cannot leak non-mobile handles across boundaries. -/
def theory (P : Type) : ModeTheory (PlaceMode P) where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  allowBox outer inner := inner = .mobile ∨ outer = inner
  allowBox_refl _ := Or.inr rfl
  allowBox_trans := by
    intro a b c hab hbc
    rcases hbc with rfl | rfl
    · exact Or.inl rfl
    · exact hab

theorem any_place_allows_mobile {P : Type} (outer : PlaceMode P) :
    (theory P).allowBox outer .mobile :=
  Or.inl rfl

theorem mobile_cannot_box_atPath {P : Type} (path : List P) :
    ¬ (theory P).allowBox .mobile (.atPath path) := by
  intro h
  rcases h with h | h <;> cases h

theorem mobile_cannot_box_atPlace {P : Type} (p : P) :
    ¬ (theory P).allowBox .mobile (.atPlace p) :=
  mobile_cannot_box_atPath [p]

theorem mobile_cannot_box_quorum {P : Type} (ms : List P) (k : Nat) :
    ¬ (theory P).allowBox .mobile (.quorum ms k) := by
  intro h
  rcases h with h | h <;> cases h

theorem distinct_paths_isolated {P : Type} {p₁ p₂ : List P} (hne : p₁ ≠ p₂) :
    ¬ (theory P).allowBox (.atPath p₁) (.atPath p₂) := by
  intro h
  rcases h with h | h
  · cases h
  · cases h; exact hne rfl

theorem distinct_places_isolated {P : Type} {p q : P} (hne : p ≠ q) :
    ¬ (theory P).allowBox (.atPlace p) (.atPlace q) :=
  distinct_paths_isolated fun h => hne (List.cons.inj h).1

/-- A place on the way does not hold what is one hop past it. -/
theorem subPlace_isolated {P : Type} (a b : P) :
    ¬ (theory P).allowBox (.atPlace a) (.atPath [a, b]) :=
  distinct_paths_isolated (by simp)

end PlaceMode

/-- Full 3D Graphlang mode: `(StructuralRules × EvalMode) × PlaceMode P`. -/
abbrev SpatialGraphMode (P : Type) := GraphMode × PlaceMode P

/-- The 3D mode theory composing substructural discipline, evaluation scope, and spatial place. -/
def spatialGraphModeTheory (P : Type) : ModeTheory (SpatialGraphMode P) :=
  ModeTheory.prod graphModeTheory (PlaceMode.theory P)

/-- The three axes together:
1. Any place may box what is mobile, pure or linear.
2. What is mobile cannot box what is held at a place or needs a quorum.
3. Two different places cannot box what the other holds. -/
theorem spatialMode_box_discipline {P : Type} (d : Nat) (p q : P) (hne : p ≠ q)
    (ms : List P) (k : Nat) :
    (spatialGraphModeTheory P).allowBox (GraphMode.eval d, .atPlace p) (GraphMode.pureData, .mobile) ∧
    (spatialGraphModeTheory P).allowBox (GraphMode.eval d, .atPlace p) (GraphMode.linearEval d, .mobile) ∧
    ¬ (spatialGraphModeTheory P).allowBox (GraphMode.eval d, .mobile) (GraphMode.eval d, .atPlace p) ∧
    ¬ (spatialGraphModeTheory P).allowBox (GraphMode.eval d, .mobile) (GraphMode.eval d, .quorum ms k) ∧
    ¬ (spatialGraphModeTheory P).allowBox (GraphMode.eval d, .atPlace p) (GraphMode.eval d, .atPlace q) := by
  refine ⟨⟨(graphMode_box_discipline d).1, PlaceMode.any_place_allows_mobile _⟩,
          ⟨(graphMode_box_discipline d).2.1, PlaceMode.any_place_allows_mobile _⟩,
          fun h => PlaceMode.mobile_cannot_box_atPlace p h.2,
          fun h => PlaceMode.mobile_cannot_box_quorum ms k h.2,
          fun h => PlaceMode.distinct_places_isolated hne h.2⟩

end Graphlang.Mesh.Modal
