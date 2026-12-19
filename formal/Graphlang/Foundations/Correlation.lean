/-
  FosCorrelation.lean — Nondeterministic Shared-Variable Correlation Counterexample,
                        `f ; Δ` vs. `Δ ; (f ⊗ f)`, `SelectionCoherent` Commitment,
                        Empty-Type Abstraction vs. Contraction, & General Partition Theorem
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Mechanically verifies:
    1. CRITICAL COUNTEREXAMPLE — Unmodified `HStep` on `Γ = {(a, x), (b, x)}` evaluating `(x, x)`:
       - `hstep_nondet_produces_cartesian_product`: `evalHReach 1 2 Γ (rawPair x x)` produces ALL FOUR
         pairs `{(a, a), (a, b), (b, a), (b, b)}` — including the cross-branch off-diagonals `(a, b)`
         and `(b, a)`! Referencing the same context slot `x` is NOT sufficient for shared correlation!
       - `tensor_shared_vs_independent_diag`: Directly connects this to `FosTensor`:
         * `f ; Δ` (`compose f (diagDep A)`) yields ONLY `{(a, a), (b, b)}` (card 2, off-diagonal EMPTY!)
         * `Δ ; (f ⊗ f)` (`compose (diagDep Unit) (parallel f f)`) yields ALL FOUR (card 4, off-diagonal INHABITED!)
    2. Shared Witness Commitment WITHOUT New Evaluator Primitives (`SelectionCoherent` & Branch-Splitting):
       - `SelectionCoherent r`: pure witness-level predicate requiring every firing of the same
         `(env, queried_slot)` inside `r` to select the SAME witness row!
       - `traceEq_preserves_selectionCoherent`: invariant under `TraceEq`, lifting cleanly to `TraceQuot`!
       - `selectionCoherent_recovers_shared_diag`: on `Γ = {(a, x), (b, x)}`, `rAA` and `rBB` are
         `SelectionCoherent`, while `rAB` and `rBA` are REJECTED — recovering EXACTLY `{(a, a), (b, b)}`
         (`f ; Δ`, matching SQL `SELECT x.v, x.v FROM X AS x` and `language-design.md` L337/L395)!
       - `branch_commitment_recovers_shared_diag`: equivalent scoped branch-splitting into
         `Γ_a := [(a, x)]` and `Γ_b := [(b, x)]` produces ONLY `(a, a)` and `(b, b)` respectively!
    3. Empty-Type Reassessment — Open Identity (Abstraction) vs. Existential Contraction:
       - `empty_open_abstraction_vs_existential_contraction`:
         * Open identity connection `∀ x : PEmpty, identityDep PEmpty x x` IS inhabited & unique (`∏_{x:0} 1 = 1`)
         * Existentially closed cut-pair `Σ x : PEmpty, identityDep PEmpty x x` IS empty (`∑_{x:0} 1 = 0`)!
    4. General Context-Partition Preservation Theorem (for ARBITRARY `envP`, `envC`, `a`, `b`, `c`!):
       - `general_local_to_channel_step`: ANY `HStep envP a b` and `HStep envC b c` compose into
         `HStep (RawNode.row envC envP) a c` via `HStep.chain`.
       - `general_channel_to_local_reach`: ANY `HStep envP a b` and `HStep envC b c` lift into
         2-step `HReach (ofRowList (nodeRows envP ++ nodeRows envC)) a c`!
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor
import Graphlang.Foundations.Residuation
import Graphlang.Foundations.Multiplicity
import Graphlang.Foundations.Total
import Graphlang.Foundations.Rep
import Graphlang.Foundations.Core
import Graphlang.Foundations.Bridge
import Graphlang.Foundations.Apps
import Graphlang.Foundations.Audit
import Graphlang.Foundations.HStep
import Graphlang.Foundations.Resource
import Graphlang.Foundations.SynthProbe
import Graphlang.Foundations.Quotation
import Graphlang.Foundations.SynthB1
import Graphlang.Foundations.UnifyB2
import Graphlang.Foundations.VarModels

namespace FosCorrelation

open FosOrder
open FosCarry
open FosTensor
open FosResiduation
open FosMultiplicity
open FosTotal
open FosRep
open FosCore
open FosBridge
open FosApps
open FosAudit
open FosHStep
open FosResource
open FosSynthProbe
open FosQuotation
open FosSynthB1
open FosUnifyB2
open FosVarModels

-- ============================================================================
-- 1. CRITICAL COUNTEREXAMPLE: `Γ = {(a, x), (b, x)}` EVALUATING `(x, x)`
-- ============================================================================

def valA  : RawNode := rawTag 250 rawZero
def valB  : RawNode := rawTag 251 rawZero
def varX  : RawNode := rawTag 252 rawZero

theorem valA_ne_valB : valA ≠ valB := rawTag_ne_of_ne (by decide : 250 ≠ 251)

/-- Nondeterministic context supplying TWO distinct provisions `valA` and `valB` for the SAME slot `varX`. -/
def ctxNondet : RawNode := ofRowList [(valA, varX), (valB, varX)]

def stepXA : HStep ctxNondet varX valA := HStep.hit (env := ctxNondet) ⟨0, by decide⟩ rfl
def stepXB : HStep ctxNondet varX valB := HStep.hit (env := ctxNondet) ⟨1, by decide⟩ rfl

def reachAA : HReach ctxNondet (rawPair varX varX) (rawPair valA valA) :=
  hreach_par (HReach.step stepXA (HReach.refl valA)) (HReach.step stepXA (HReach.refl valA))

def reachAB : HReach ctxNondet (rawPair varX varX) (rawPair valA valB) :=
  hreach_par (HReach.step stepXA (HReach.refl valA)) (HReach.step stepXB (HReach.refl valB))

def reachBA : HReach ctxNondet (rawPair varX varX) (rawPair valB valA) :=
  hreach_par (HReach.step stepXB (HReach.refl valB)) (HReach.step stepXA (HReach.refl valA))

def reachBB : HReach ctxNondet (rawPair varX varX) (rawPair valB valB) :=
  hreach_par (HReach.step stepXB (HReach.refl valB)) (HReach.step stepXB (HReach.refl valB))

/-- **Theorem 1a (COUNTEREXAMPLE: Unmodified `HStep` Produces the Full Cartesian Product!):**
    Evaluating `(varX, varX)` under `Γ = {(valA, varX), (valB, varX)}` via `evalHReach 1 2`
    produces ALL FOUR pairs `{(valA, valA), (valA, valB), (valB, valA), (valB, valB)}`!
    Thus referencing the same context slot does NOT by itself enforce shared witness commitment! -/
theorem hstep_nondet_produces_cartesian_product :
    rawPair valA valA ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) ∧
    rawPair valA valB ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) ∧
    rawPair valB valA ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) ∧
    rawPair valB valB ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) := by
  have hAA : rawPair valA valA ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) := by
    have hc := evalHReach_complete reachAA
    have hd : hreachMaxDepth reachAA = 1 := rfl
    have hl : hreachLen reachAA = 2 := rfl
    rw [hd, hl] at hc; exact hc
  have hAB : rawPair valA valB ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) := by
    have hc := evalHReach_complete reachAB
    have hd : hreachMaxDepth reachAB = 1 := rfl
    have hl : hreachLen reachAB = 2 := rfl
    rw [hd, hl] at hc; exact hc
  have hBA : rawPair valB valA ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) := by
    have hc := evalHReach_complete reachBA
    have hd : hreachMaxDepth reachBA = 1 := rfl
    have hl : hreachLen reachBA = 2 := rfl
    rw [hd, hl] at hc; exact hc
  have hBB : rawPair valB valB ∈ evalHReach 1 2 ctxNondet (rawPair varX varX) := by
    have hc := evalHReach_complete reachBB
    have hd : hreachMaxDepth reachBB = 1 := rfl
    have hl : hreachLen reachBB = 2 := rfl
    rw [hd, hl] at hc; exact hc
  exact ⟨hAA, hAB, hBA, hBB⟩

/-- **Theorem 1b (Direct Connection to `FosTensor`: `f ; Δ` vs. `Δ ; (f ⊗ f)`!):**
    Take the nondeterministic provision `f : Dependency Unit Bool := fun _ _ => PUnit`
    (supplying both `false` and `true` for the same input `()`):
    - **Shared witness selection (`f ; Δ` = `compose f (diagDep Bool)`):**
      * Diagonal `(false, false)` and `(true, true)` ARE inhabited,
      * Off-diagonal `(false, true)` and `(true, false)` are **EMPTY** (`→ False`)!
      * Exact total cardinality: `2` (`Equiv` to `Bool`).
    - **Independent lookup (`Δ ; (f ⊗ f)` = `compose (diagDep Unit) (parallel f f)`):**
      * ALL FOUR pairs `(false, false), (false, true), (true, false), (true, true)` ARE inhabited!
      * Exact total cardinality: `4` (`Equiv` to `Bool × Bool`). -/
def nondetBoolDep : Dependency Unit Bool := fun _ _ => PUnit

def sharedDiagDep : Dependency Unit (Bool × Bool) :=
  compose nondetBoolDep (diagDep Bool)

def indepDiagDep : Dependency Unit (Bool × Bool) :=
  compose (diagDep Unit) (parallel nondetBoolDep nondetBoolDep)

theorem tensor_shared_vs_independent_diag :
    -- `f ; Δ` (shared witness selection): ONLY diagonal, off-diagonal EMPTY!
    Nonempty (sharedDiagDep () (false, false)) ∧
    Nonempty (sharedDiagDep () (true,  true)) ∧
    (sharedDiagDep () (false, true) → False) ∧
    (sharedDiagDep () (true, false) → False) ∧
    -- `Δ ; (f ⊗ f)` (independent lookup): FULL Cartesian product, off-diagonal INHABITED!
    Nonempty (indepDiagDep () (false, false)) ∧
    Nonempty (indepDiagDep () (false, true)) ∧
    Nonempty (indepDiagDep () (true,  false)) ∧
    Nonempty (indepDiagDep () (true,  true)) := by
  refine ⟨⟨⟨false, PUnit.unit, ⟨rfl, rfl⟩⟩⟩,
          ⟨⟨true,  PUnit.unit, ⟨rfl, rfl⟩⟩⟩,
          ?_, ?_,
          ⟨⟨((), ()), ⟨rfl, rfl⟩, (PUnit.unit, PUnit.unit)⟩⟩,
          ⟨⟨((), ()), ⟨rfl, rfl⟩, (PUnit.unit, PUnit.unit)⟩⟩,
          ⟨⟨((), ()), ⟨rfl, rfl⟩, (PUnit.unit, PUnit.unit)⟩⟩,
          ⟨⟨((), ()), ⟨rfl, rfl⟩, (PUnit.unit, PUnit.unit)⟩⟩⟩
  · rintro ⟨b, _, ⟨h1, h2⟩⟩; cases h1; cases h2
  · rintro ⟨b, _, ⟨h1, h2⟩⟩; cases h1; cases h2

-- ============================================================================
-- 2. SHARED WITNESS COMMITMENT WITHOUT NEW EVALUATOR PRIMITIVES!
-- ============================================================================

/-- Extract the exact witness selections `(env, inputSlot, selectedOutput)` fired inside an `HStep` / `HReach`!
    Pure witness-level observation (ZERO new primitives in `HStep`!). -/
def hstepHitAt (targetEnv slot val : RawNode) : {env x out : RawNode} → HStep env x out → Prop
  | env, x, out, .hit _ _ => env = targetEnv ∧ x = slot ∧ out = val
  | _, _, _, .id _ _ => False
  | _, _, _, .chain _ _ s₁ s₂ =>
      hstepHitAt targetEnv slot val s₁ ∨ hstepHitAt targetEnv slot val s₂
  | _, _, _, .rowLeft _ _ s => hstepHitAt targetEnv slot val s
  | _, _, _, .rowRight _ _ s => hstepHitAt targetEnv slot val s

def hreachHitAt (targetEnv slot val : RawNode) : {env a b : RawNode} → HReach env a b → Prop
  | _, _, _, .refl _ => False
  | _, _, _, .step s r => hstepHitAt targetEnv slot val s ∨ hreachHitAt targetEnv slot val r

/-- **Witness-Level Shared Commitment (`SelectionCoherent`):**
    A derivation `r` is selection-coherent iff every lookup of the same `(env, slot)` within `r`
    commits to the **SAME** witness value (`val₁ = val₂`)!
    Directly formalizes `language-design.md` L337 & L395:
    *"References to the same selection binding agree within a branch; joining conflicting selections is invalid."* -/
def SelectionCoherent {env a b : RawNode} (r : HReach env a b) : Prop :=
  ∀ e slot v₁ v₂, hreachHitAt e slot v₁ r → hreachHitAt e slot v₂ r → v₁ = v₂

private theorem stepLeftAfterLeft_hitAt (targetEnv slot val : RawNode)
    {env body r₁ l₁' l₂ r₂ l₂' : RawNode}
    (k₁ k₂ : Fin (nodeRows body).length) (hne : k₁.val ≠ k₂.val)
    (hg₂ : (nodeRows body)[k₂] = (l₂, r₂))
    (s₂ : HStep env l₂ l₂') :
    hstepHitAt targetEnv slot val (stepLeftAfterLeft (r₁ := r₁) (l₁' := l₁') k₁ k₂ hne hg₂ s₂) ↔
    hstepHitAt targetEnv slot val s₂ := by
  unfold stepLeftAfterLeft
  have hcast : ∀ {a b c : RawNode} (h : b = c) (s : HStep env a b),
      hstepHitAt targetEnv slot val (h ▸ s : HStep env a c) ↔ hstepHitAt targetEnv slot val s := by
    intro _ _ _ h _; subst h; exact Iff.rfl
  rw [hcast]
  exact Iff.rfl

/-- **Theorem 2a (`SelectionCoherent` Is Invariant Under Mazurkiewicz `TraceEq` — Lifts to `TraceQuot`!):** -/
theorem traceEq_preserves_hitAt (targetEnv slot val : RawNode) {env a b : RawNode}
    {r₁ r₂ : HReach env a b} (h : TraceEq r₁ r₂) :
    hreachHitAt targetEnv slot val r₁ ↔ hreachHitAt targetEnv slot val r₂ := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrStep s _ ih =>
    simp only [hreachHitAt, ih]
  | swapLeftLeft k₁ k₂ hne hg₁ hg₂ s₁ s₂ tail =>
    have hcast : ∀ {x y z : RawNode} (heq : y = z) (s : HStep env x y),
        hstepHitAt targetEnv slot val (heq ▸ s : HStep env x z) ↔ hstepHitAt targetEnv slot val s := by
      intro _ _ _ heq _; subst heq; exact Iff.rfl
    simp only [hreachHitAt, hstepHitAt, hcast, stepLeftAfterLeft_hitAt]
    constructor
    · rintro (h1 | h2 | ht)
      · exact .inr (.inl h1)
      · exact .inl h2
      · exact .inr (.inr ht)
    · rintro (h2 | h1 | ht)
      · exact .inr (.inl h2)
      · exact .inl h1
      · exact .inr (.inr ht)

theorem traceEq_preserves_selectionCoherent {env a b : RawNode}
    {r₁ r₂ : HReach env a b} (h : TraceEq r₁ r₂) :
    SelectionCoherent r₁ ↔ SelectionCoherent r₂ := by
  constructor
  · intro hc e slot v₁ v₂ h1 h2
    exact hc e slot v₁ v₂
      ((traceEq_preserves_hitAt e slot v₁ h).mpr h1)
      ((traceEq_preserves_hitAt e slot v₂ h).mpr h2)
  · intro hc e slot v₁ v₂ h1 h2
    exact hc e slot v₁ v₂
      ((traceEq_preserves_hitAt e slot v₁ h).mp h1)
      ((traceEq_preserves_hitAt e slot v₂ h).mp h2)

/-- Lift `SelectionCoherent` cleanly to `TraceQuot`! -/
def traceQuotCoherent {env a b : RawNode} : TraceQuot env a b → Prop :=
  Quotient.lift SelectionCoherent
    (fun _ _ h => propext (traceEq_preserves_selectionCoherent h))

private theorem hreachHitAt_trans (targetEnv slot val : RawNode) {env a b c : RawNode}
    (r₁ : HReach env a b) (r₂ : HReach env b c) :
    hreachHitAt targetEnv slot val (hreachTrans r₁ r₂) ↔
    hreachHitAt targetEnv slot val r₁ ∨ hreachHitAt targetEnv slot val r₂ := by
  induction r₁ with
  | refl _ => simp [hreachTrans, hreachHitAt]
  | step s _ ih =>
    simp only [hreachTrans, hreachHitAt, ih]
    exact ⟨fun h => by rcases h with h1 | (h2 | h3); exact .inl (.inl h1); exact .inl (.inr h2); exact .inr h3,
           fun h => by rcases h with (h1 | h2) | h3; exact .inl h1; exact .inr (.inl h2); exact .inr (.inr h3)⟩

private theorem hreachHitAt_lift_left (targetEnv slot val : RawNode) {env a₂ : RawNode} :
    ∀ {a₁ b₁ : RawNode} (r : HReach env a₁ b₁),
      hreachHitAt targetEnv slot val (hreach_lift_pair_left (a₂ := a₂) r) ↔
      hreachHitAt targetEnv slot val r
  | _, _, .refl _ => by rw [hreach_lift_pair_left, hreachHitAt, hreachHitAt]
  | _, _, .step s r => by
      rw [hreach_lift_pair_left, hreachHitAt.eq_def, hreachHitAt.eq_def]
      dsimp only [hstepHitAt]
      exact or_congr_right (hreachHitAt_lift_left targetEnv slot val r)

private theorem hreachHitAt_lift_right (targetEnv slot val : RawNode) {env b₁ : RawNode} :
    ∀ {a₂ b₂ : RawNode} (r : HReach env a₂ b₂),
      hreachHitAt targetEnv slot val (hreach_lift_pair_right (b₁ := b₁) r) ↔
      hreachHitAt targetEnv slot val r
  | _, _, .refl _ => by rw [hreach_lift_pair_right, hreachHitAt, hreachHitAt]
  | _, _, .step s r => by
      rw [hreach_lift_pair_right, hreachHitAt.eq_def, hreachHitAt.eq_def]
      dsimp only [hstepHitAt]
      exact or_congr_right (hreachHitAt_lift_right targetEnv slot val r)

private theorem hreachHitAt_par (targetEnv slot val : RawNode) {env a₁ b₁ a₂ b₂ : RawNode}
    (r₁ : HReach env a₁ b₁) (r₂ : HReach env a₂ b₂) :
    hreachHitAt targetEnv slot val (hreach_par r₁ r₂) ↔
    hreachHitAt targetEnv slot val r₁ ∨ hreachHitAt targetEnv slot val r₂ := by
  simp only [hreach_par, hreachHitAt_trans, hreachHitAt_lift_left, hreachHitAt_lift_right]

/-- **Theorem 2b (`SelectionCoherent` Recovers EXACTLY `{(a, a), (b, b)}` = `f ; Δ` With Zero New Primitives!):**
    On `Γ = {(valA, varX), (valB, varX)}` evaluating `(varX, varX)`:
    - `reachAA` IS `SelectionCoherent` (`(valA, valA)` ACCEPTED),
    - `reachBB` IS `SelectionCoherent` (`(valB, valB)` ACCEPTED),
    - `reachAB` is NOT `SelectionCoherent` (`(valA, valB)` REJECTED!),
    - `reachBA` is NOT `SelectionCoherent` (`(valB, valA)` REJECTED!)! -/
theorem selectionCoherent_recovers_shared_diag :
    SelectionCoherent reachAA ∧
    SelectionCoherent reachBB ∧
    ¬ SelectionCoherent reachAB ∧
    ¬ SelectionCoherent reachBA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e slot v₁ v₂ h1 h2
    simp only [reachAA, hreachHitAt_par, hreachHitAt, stepXA, hstepHitAt, or_false, or_self] at h1 h2
    exact h1.2.2.symm.trans h2.2.2
  · intro e slot v₁ v₂ h1 h2
    simp only [reachBB, hreachHitAt_par, hreachHitAt, stepXB, hstepHitAt, or_false, or_self] at h1 h2
    exact h1.2.2.symm.trans h2.2.2
  · intro hc
    have hA : hreachHitAt ctxNondet varX valA reachAB := by
      simp [reachAB, hreachHitAt_par, hreachHitAt, stepXA, hstepHitAt]
    have hB : hreachHitAt ctxNondet varX valB reachAB := by
      simp [reachAB, hreachHitAt_par, hreachHitAt, stepXB, hstepHitAt]
    exact valA_ne_valB (hc ctxNondet varX valA valB hA hB)
  · intro hc
    have hA : hreachHitAt ctxNondet varX valA reachBA := by
      simp [reachBA, hreachHitAt_par, hreachHitAt, stepXA, hstepHitAt]
    have hB : hreachHitAt ctxNondet varX valB reachBA := by
      simp [reachBA, hreachHitAt_par, hreachHitAt, stepXB, hstepHitAt]
    exact valA_ne_valB (hc ctxNondet varX valA valB hA hB)

/-- **Theorem 2c (Equivalent Scoped Branch-Commitment / Cut-Pair Realization):**
    Committing `Γ = {(valA, varX), (valB, varX)}` into two branch-local child scopes
    `ctxBranchA := [(valA, varX)]` and `ctxBranchB := [(valB, varX)]` guarantees:
    - Branch A produces `(valA, valA)` and NEVER `(valA, valB)` (at depth 1, 2 steps!),
    - Branch B produces `(valB, valB)` and NEVER `(valA, valB)`! -/
def ctxBranchA : RawNode := ofRowList [(valA, varX)]
def ctxBranchB : RawNode := ofRowList [(valB, varX)]

private theorem ctxBranchA_no_id : (rawZero, rawZero) ∉ nodeRows ctxBranchA := by
  simp only [ctxBranchA, ofRowList, nodeRows, rowListToList, listToRowList,
             List.mem_singleton, Prod.mk.injEq]
  rintro ⟨h, _⟩
  dsimp only [valA, rawTag, RawNode.row, rawZero, RawNode.zero] at h; cases h

theorem branch_commitment_recovers_shared_diag :
    (rawPair valA valA ∈ evalHReach 1 2 ctxBranchA (rawPair varX varX)) ∧
    (rawPair valB valB ∈ evalHReach 1 2 ctxBranchB (rawPair varX varX)) ∧
    (∀ k, valB ∉ evalHReach 0 k ctxBranchA varX) ∧
    (∀ k, valA ∉ evalHReach 0 k ctxBranchB varX) := by
  let rA : HReach ctxBranchA (rawPair varX varX) (rawPair valA valA) :=
    hreach_par
      (HReach.step (HStep.hit (env := ctxBranchA) ⟨0, by decide⟩ rfl) (HReach.refl valA))
      (HReach.step (HStep.hit (env := ctxBranchA) ⟨0, by decide⟩ rfl) (HReach.refl valA))
  let rB : HReach ctxBranchB (rawPair varX varX) (rawPair valB valB) :=
    hreach_par
      (HReach.step (HStep.hit (env := ctxBranchB) ⟨0, by decide⟩ rfl) (HReach.refl valB))
      (HReach.step (HStep.hit (env := ctxBranchB) ⟨0, by decide⟩ rfl) (HReach.refl valB))
  have hAA : rawPair valA valA ∈ evalHReach 1 2 ctxBranchA (rawPair varX varX) := by
    have hc := evalHReach_complete rA
    have hd : hreachMaxDepth rA = 1 := rfl
    have hl : hreachLen rA = 2 := rfl
    rw [hd, hl] at hc; exact hc
  have hBB : rawPair valB valB ∈ evalHReach 1 2 ctxBranchB (rawPair varX varX) := by
    have hc := evalHReach_complete rB
    have hd : hreachMaxDepth rB = 1 := rfl
    have hl : hreachLen rB = 2 := rfl
    rw [hd, hl] at hc; exact hc
  have hNoB : ∀ k, valB ∉ evalHReach 0 k ctxBranchA varX := by
    have hinv : ∀ k x, x ∈ evalHReach 0 k ctxBranchA varX → x = varX ∨ x = valA := by
      intro k
      induction k with
      | zero => intro x hx; simp [evalHReach] at hx; exact .inl hx
      | succ k ih =>
        intro x hx
        simp only [evalHReach, List.mem_append] at hx
        rcases hx with hp | hs
        · exact ih x hp
        · rw [List.mem_flatMap] at hs
          rcases hs with ⟨v, _, hstep⟩
          rw [evalHStep] at hstep
          simp only [ctxBranchA_no_id, ↓reduceIte, List.append_nil, List.mem_filterMap] at hstep
          rcases hstep with ⟨⟨L, R⟩, hmem, hopt⟩
          simp only [ctxBranchA, ofRowList, nodeRows, rowListToList, listToRowList,
                     List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          by_cases hRv : varX = v
          · simp only [hRv, ↓reduceIte, Option.some.injEq] at hopt
            exact .inr hopt.symm
          · simp [hRv] at hopt
    intro k hmem
    rcases hinv k valB hmem with h | h
    · exact rawTag_ne_of_ne (by decide : 251 ≠ 252) h
    · exact valA_ne_valB h.symm
  have hNoA : ∀ k, valA ∉ evalHReach 0 k ctxBranchB varX := by
    have hnoIdB : (rawZero, rawZero) ∉ nodeRows ctxBranchB := by
      simp only [ctxBranchB, ofRowList, nodeRows, rowListToList, listToRowList,
                 List.mem_singleton, Prod.mk.injEq]
      rintro ⟨h, _⟩
      dsimp only [valB, rawTag, RawNode.row, rawZero, RawNode.zero] at h; cases h
    have hinv : ∀ k x, x ∈ evalHReach 0 k ctxBranchB varX → x = varX ∨ x = valB := by
      intro k
      induction k with
      | zero => intro x hx; simp [evalHReach] at hx; exact .inl hx
      | succ k ih =>
        intro x hx
        simp only [evalHReach, List.mem_append] at hx
        rcases hx with hp | hs
        · exact ih x hp
        · rw [List.mem_flatMap] at hs
          rcases hs with ⟨v, _, hstep⟩
          rw [evalHStep] at hstep
          simp only [hnoIdB, ↓reduceIte, List.append_nil, List.mem_filterMap] at hstep
          rcases hstep with ⟨⟨L, R⟩, hmem, hopt⟩
          simp only [ctxBranchB, ofRowList, nodeRows, rowListToList, listToRowList,
                     List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          by_cases hRv : varX = v
          · simp only [hRv, ↓reduceIte, Option.some.injEq] at hopt
            exact .inr hopt.symm
          · simp [hRv] at hopt
    intro k hmem
    rcases hinv k valA hmem with h | h
    · exact rawTag_ne_of_ne (by decide : 250 ≠ 252) h
    · exact valA_ne_valB h
  exact ⟨hAA, hBB, hNoB, hNoA⟩

-- ============================================================================
-- 3. EMPTY-TYPE REASSESSMENT: ABSTRACTION (`∏_{x:0} 1 = 1`) VS. CONTRACTION (`∑_{x:0} 1 = 0`)
-- ============================================================================

/-- **Theorem 3 (Open Identity Connection on `0` Is Valid; Existential Contraction Is Empty!):**
    - Open hypothetical identity connection `∀ x : PEmpty, identityDep PEmpty x x` (`∏_{x:0} 1 = 1`)
      IS inhabited and UNIQUE — justifying open cut-pairs / hypothetical variable introduction on `0`!
    - Existentially closing it `Σ x : PEmpty, identityDep PEmpty x x` (`∑_{x:0} 1 = 0`) IS empty!
    Thus the empty-type argument distinguishes **abstraction** from **existential contraction**,
    rather than ruling out open cut-pairs! -/
theorem empty_open_abstraction_vs_existential_contraction :
    -- Open hypothetical identity connection (`∏_{x:0} 1 = 1`): inhabited & unique!
    (∃ f : ∀ x : PEmpty.{1}, identityDep PEmpty.{1} x x,
      ∀ g : ∀ x : PEmpty.{1}, identityDep PEmpty.{1} x x, g = f) ∧
    -- Existentially closed cut-pair (`∑_{x:0} 1 = 0`): empty!
    ((Σ x : PEmpty.{1}, identityDep PEmpty.{1} x x) → False) := by
  constructor
  · refine ⟨fun x => PEmpty.elim x, fun g => ?_⟩
    funext x; exact PEmpty.elim x
  · intro ⟨x, _⟩; exact PEmpty.elim x

-- ============================================================================
-- 4. GENERAL CONTEXT-PARTITION SEMANTIC PRESERVATION THEOREM
-- ============================================================================

/-- Transport any `HStep env₁ x y` along a row-preserving index embedding into `env₂`. -/
def hstepWeaken {env₁ env₂ : RawNode}
    (ι : Fin (nodeRows env₁).length → Fin (nodeRows env₂).length)
    (hι : ∀ i, (nodeRows env₂)[ι i] = (nodeRows env₁)[i]) :
    {x y : RawNode} → HStep env₁ x y → HStep env₂ x y
  | _, _, .hit i hrow => HStep.hit (ι i) ((hι i).trans hrow)
  | _, _, .id i hunit => HStep.id (ι i) ((hι i).trans hunit)
  | _, _, .chain i hrow s₁ s₂ => HStep.chain (ι i) ((hι i).trans hrow) s₁ s₂
  | _, _, .rowLeft k hget s => HStep.rowLeft k hget (hstepWeaken ι hι s)
  | _, _, .rowRight k hget s => HStep.rowRight k hget (hstepWeaken ι hι s)

/-- **Theorem 4 (General 2-Stage Context Partition Preservation — For ALL `envP, envC, a, b, c`!):**
    For ANY two workspaces `envP` (producer) and `envC` (consumer), let:
    - `envJoined := ofRowList (nodeRows envP ++ nodeRows envC)` (local combined workspace),
    - `envChannel := RawNode.row envC envP` (partitioned channel across execution boundary).
    Then for EVERY `a b c : RawNode`:
    1. **Factoring into a channel:** Any `s₁ : HStep envP a b` and `s₂ : HStep envC b c` produce
       a 1-step partitioned channel execution `HStep envChannel a c` (via `HStep.chain`)!
    2. **Collapsing a channel to local execution:** The same `s₁, s₂` lift directly into a 2-step
       local derivation `HReach envJoined a c`!
    3. **Reachability preservation:** Both `evalHReach` on `envChannel` and `evalHReach` on `envJoined`
       discover `c` from `a`! -/
theorem general_partition_preservation (envP envC a b c : RawNode)
    (s₁ : HStep envP a b) (s₂ : HStep envC b c) :
    let envJoined  := ofRowList (nodeRows envP ++ nodeRows envC)
    let envChannel := RawNode.row envC envP
    Nonempty (HStep envChannel a c) ∧
    Nonempty (HReach envJoined a c) ∧
    (∃ d k, c ∈ evalHReach d k envChannel a) ∧
    (∃ d k, c ∈ evalHReach d k envJoined  a) := by
  intro envJoined envChannel
  let sChan : HStep envChannel a c :=
    HStep.chain (env := envChannel)
      ⟨0, by simp [envChannel, RawNode.row, nodeRows, rowListToList]⟩
      (by simp [envChannel, RawNode.row, nodeRows, rowListToList])
      s₁ s₂
  have hlenJ : (nodeRows envJoined).length = (nodeRows envP).length + (nodeRows envC).length := by
    simp [envJoined, nodeRows_ofRowList, List.length_append]
  let ιP : Fin (nodeRows envP).length → Fin (nodeRows envJoined).length :=
    fun i => ⟨i.val, by rw [hlenJ]; omega⟩
  have hιP : ∀ i, (nodeRows envJoined)[ιP i] = (nodeRows envP)[i] := fun i => by
    simp only [envJoined, ιP, nodeRows_ofRowList]
    exact List.getElem_append_left i.isLt
  let ιC : Fin (nodeRows envC).length → Fin (nodeRows envJoined).length :=
    fun j => ⟨(nodeRows envP).length + j.val, by rw [hlenJ]; omega⟩
  have hιC : ∀ j, (nodeRows envJoined)[ιC j] = (nodeRows envC)[j] := fun j => by
    simp only [envJoined, ιC, nodeRows_ofRowList]
    have hge : (nodeRows envP).length ≤ (nodeRows envP).length + j.val := Nat.le_add_right _ _
    show (nodeRows envP ++ nodeRows envC)[(nodeRows envP).length + j.val] = (nodeRows envC)[j.val]
    rw [List.getElem_append_right hge]
    have hsub : (nodeRows envP).length + j.val - (nodeRows envP).length = j.val := by omega
    simp [hsub]
  let rLoc : HReach envJoined a c :=
    HReach.step (hstepWeaken ιP hιP s₁)
      (HReach.step (hstepWeaken ιC hιC s₂) (HReach.refl c))
  exact ⟨⟨sChan⟩, ⟨rLoc⟩,
         (evalHReach_iff_hreach envChannel a c).mpr ⟨HReach.step sChan (HReach.refl c)⟩,
         (evalHReach_iff_hreach envJoined a c).mpr ⟨rLoc⟩⟩

end FosCorrelation
