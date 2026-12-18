/-
  FosUnifyB2.lean — Option B2 Minimality Comparison: Shared-Index Matching / Unification (`UStep`)
                    Corresponding to `FosTensor`'s Diagonal `Δ_A(x) = (x, x)`
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Investigates replacing ground `HStep.hit` with ONE explicit shared-index matching/substitution
  rule `UStep.matchBind` (yielding a 5-rule calculus `{matchBind, id, chain, rowLeft, rowRight}`
  where ground `hit` is a strict special case `ustep_hit_of_ground`!):

    1. Pattern Variables, Structural Substitution, & Explicit Duplication Accounting:
       - `pVar k : RawNode` (pure `RawNode` pattern variable slots), `pSubst σ`, `pVarUses k`
       - Ground nodes satisfy `pSubst σ x = x` (`pSubst_ground`), so `hit` is subsumed!
    2. ALL FOUR Capabilities Derived From Tiny Finite `RawNode` Workspaces Under `UStep`:
       - **Arbitrary Duplication (`Δ_A(x) = (x, x)`):** 1-row `envDup` duplicates ANY `x : RawNode`
         (`b2_arbitrary_duplication`), with exact resource multiplicity `pVarUses 0 = 2`!
       - **Polymorphic Equality Constraint (`Δ†`):** 1-row `envEq` accepts `RawNode.row a b ──▸ wYes`
         IF AND ONLY IF `a = b` for ALL `a, b : RawNode` (`b2_equality_constraint_iff`),
         directly overcoming `hstep_five_rule_no_universal_diagonal`!
       - **Complete Internalization of B1's `CoreRules`:** A **6-row finite `RawNode`** `envB2Synth`
         derives EVERY rule of `B1SynthRule` (`b2_internalizes_b1_coreRules`), PLUS 1-row
         polymorphic distributivity `L^(R₁ + R₂) ↦ L^R₁ × L^R₂` (`b2_polymorphic_distributivity`)
         for arbitrary `L, R₁, R₂ : RawNode`!
       - **Generalized Database Equi-Join Over Arbitrary Shared Fields:** 1-row `envEquiJoin`
         joins `(emp, k₁) ⋈ (k₂, mgr) ↦ (emp, mgr)` IF AND ONLY IF `k₁ = k₂` for ALL arbitrary
         `RawNode` records and keys (`b2_generalized_equijoin_iff`)!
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

namespace FosUnifyB2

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

-- ============================================================================
-- 1. PATTERN VARIABLES, SUBSTITUTION, & EXPLICIT DUPLICATION ACCOUNTING
-- ============================================================================

/-- Distinct 2-row pure-`RawNode` marker `tagVar := {(0, 1), (1, 0)}` (structurally disjoint from
    `rawZero`, `rawOne`, `rawBool`, and all 1-row nodes!). -/
def tagVar : RawNode := ofRowList [(rawZero, rawOne), (rawOne, rawZero)]

def pVar (k : Nat) : RawNode := RawNode.row tagVar (RawNode.unit k)

abbrev v0 : RawNode := pVar 0
abbrev v1 : RawNode := pVar 1
abbrev v2 : RawNode := pVar 2

/-- Recognize neutral unit tower `RawNode.unit k` (`unit 0 = {(0,0)}`, `unit (k+1) = {(unit k, unit k)}`). -/
def matchUnit : RawNode → Option Nat
  | .mk (.cons (.mk .nil) (.mk .nil) .nil) => some 0
  | .mk (.cons l r .nil) => if l = r then (matchUnit r).map Nat.succ else none
  | _ => none

theorem matchUnit_unit : ∀ k : Nat, matchUnit (RawNode.unit k) = some k
  | 0 => rfl
  | k + 1 => by
      have hne : RawNode.unit k ≠ RawNode.mk .nil := by
        cases k <;> intro h <;> cases h
      cases hk : RawNode.unit k with
      | mk rs =>
        cases rs with
        | nil => exact absurd hk hne
        | cons L R tl =>
          change matchUnit (RawNode.mk (.cons (RawNode.unit k) (RawNode.unit k) .nil)) = some (k + 1)
          rw [hk]
          simp only [matchUnit, ↓reduceIte]
          rw [← hk, matchUnit_unit k]
          rfl

def isPVar (n : RawNode) : Option Nat :=
  match n with
  | .mk (.cons L R .nil) => if L = tagVar then matchUnit R else none
  | _ => none

theorem isPVar_pVar (k : Nat) : isPVar (pVar k) = some k := by
  simp [isPVar, pVar, RawNode.row, matchUnit_unit]

-- Simultaneous structural substitution `pSubst σ` replacing every `pVar k` with `σ k`.
mutual
  def pSubst (σ : Nat → RawNode) : RawNode → RawNode
    | .mk rs =>
      match isPVar (.mk rs) with
      | some k => σ k
      | none => .mk (pSubstRows σ rs)
  def pSubstRows (σ : Nat → RawNode) : RowList → RowList
    | .nil => .nil
    | .cons L R tl => .cons (pSubst σ L) (pSubst σ R) (pSubstRows σ tl)
end

-- Exact occurrence count of pattern variable `k` inside a template (tracks duplication multiplicity!).
mutual
  def pVarUses (k : Nat) : RawNode → Nat
    | .mk rs =>
      match isPVar (.mk rs) with
      | some j => if j = k then 1 else 0
      | none => pVarUsesRows k rs
  def pVarUsesRows (k : Nat) : RowList → Nat
    | .nil => 0
    | .cons L R tl => pVarUses k L + pVarUses k R + pVarUsesRows k tl
end

-- A `RawNode` is ground (variable-free) if `isPVar` is `none` everywhere inside it.
mutual
  def isGround : RawNode → Prop
    | .mk rs => isPVar (.mk rs) = none ∧ isGroundRows rs
  def isGroundRows : RowList → Prop
    | .nil => True
    | .cons L R tl => isGround L ∧ isGround R ∧ isGroundRows tl
end

-- Ground nodes are completely fixed by `pSubst σ`!
mutual
  theorem pSubst_ground (σ : Nat → RawNode) :
      ∀ (n : RawNode), isGround n → pSubst σ n = n
    | .mk rs, ⟨hnot, hrows⟩ => by
      rw [pSubst]
      simp only [hnot]
      exact congrArg RawNode.mk (pSubstRows_ground σ rs hrows)
  theorem pSubstRows_ground (σ : Nat → RawNode) :
      ∀ (rs : RowList), isGroundRows rs → pSubstRows σ rs = rs
    | .nil, _ => rfl
    | .cons L R tl, ⟨hL, hR, htl⟩ => by
      rw [pSubstRows, pSubst_ground σ L hL, pSubst_ground σ R hR, pSubstRows_ground σ tl htl]
end

theorem pSubst_pVar (σ : Nat → RawNode) (k : Nat) : pSubst σ (pVar k) = σ k := by
  unfold pVar RawNode.row
  rw [pSubst]
  have h : isPVar (RawNode.mk (RowList.cons tagVar (RawNode.unit k) RowList.nil)) = some k :=
    isPVar_pVar k
  rw [h]

private theorem isPVar_rawRow_of_ne {L R : RawNode} (hne : L ≠ tagVar) :
    isPVar (RawNode.row L R) = none := by
  simp [isPVar, RawNode.row, hne]

private theorem isPVar_rawPair (a b : RawNode) : isPVar (rawPair a b) = none := rfl

private theorem pSubst_zero (σ : Nat → RawNode) : pSubst σ RawNode.zero = RawNode.zero := by
  rw [RawNode.zero, pSubst]; rfl

private theorem pSubst_unit (σ : Nat → RawNode) : ∀ k : Nat, pSubst σ (RawNode.unit k) = RawNode.unit k
  | 0 => by
    unfold RawNode.unit RawNode.row
    rw [pSubst]
    have hne : RawNode.zero ≠ tagVar := by intro h; cases h
    have his : isPVar (RawNode.mk (RowList.cons RawNode.zero RawNode.zero RowList.nil)) = none := by
      simp [isPVar, hne]
    rw [his]
    simp only [pSubstRows, pSubst_zero]
  | k + 1 => by
    have hne : RawNode.unit k ≠ tagVar := by
      intro h; have hlen := congrArg (fun a => (nodeRows a).length) h
      cases k <;> simp [RawNode.unit, RawNode.row, tagVar, ofRowList, nodeRows, rowListToList, listToRowList] at hlen
    change pSubst σ (RawNode.mk (RowList.cons (RawNode.unit k) (RawNode.unit k) RowList.nil)) = _
    rw [pSubst]
    have his : isPVar (RawNode.mk (RowList.cons (RawNode.unit k) (RawNode.unit k) RowList.nil)) = none := by
      simp [isPVar, hne]
    rw [his]
    simp only [pSubstRows, pSubst_unit σ k]
    rfl

theorem pSubst_rawPair (σ : Nat → RawNode) (a b : RawNode) :
    pSubst σ (rawPair a b) = rawPair (pSubst σ a) (pSubst σ b) := by
  unfold rawPair
  rw [pSubst]
  have his : isPVar (RawNode.mk (RowList.cons a (RawNode.unit 0) (RowList.cons b (RawNode.unit 1) RowList.nil))) = none := rfl
  rw [his]
  simp only [pSubstRows, pSubst_unit]

-- ============================================================================
-- 2. OPTION B2: SHARED-INDEX UNIFICATION CALCULUS (`UStep` — 5 RULES TOTAL!)
-- ============================================================================

/-- **Option B2 Calculus `UStep env x out`:**
    Replaces ground `HStep.hit` with shared-index `matchBind` (`FosTensor` diagonal `Δ` / `Δ†`):
      1. `matchBind` — matches pattern row `(tmplOut, tmplIn)` at index `i` of `env` under
                       substitution `σ : Nat → RawNode` with `pSubst σ tmplIn = x`!
      2. `id`        — unit-gated identity (`(0, 0)` in `env`)
      3. `chain`     — reflection (`proj` then `head`)
      4. `rowLeft` / 5. `rowRight` — structural descent!
    NOTE: Ground `hit` is strictly subsumed by `matchBind` (`ustep_hit_of_ground`)! -/
inductive UStep : RawNode → RawNode → RawNode → Type where
  | matchBind {env tmplOut tmplIn x : RawNode} (i : Fin (nodeRows env).length)
      (hrow : (nodeRows env)[i] = (tmplOut, tmplIn))
      (σ : Nat → RawNode)
      (hmatch : pSubst σ tmplIn = x) :
      UStep env x (pSubst σ tmplOut)
  | id {env x : RawNode} (i : Fin (nodeRows env).length)
      (hunit : (nodeRows env)[i] = (rawZero, rawZero)) : UStep env x x
  | chain {env head proj x v out : RawNode} (i : Fin (nodeRows env).length)
      (hrow : (nodeRows env)[i] = (head, proj))
      (s₁ : UStep proj x v) (s₂ : UStep head v out) : UStep env x out
  | rowLeft {env body l r l' : RawNode} (k : Fin (nodeRows body).length)
      (hget : (nodeRows body)[k] = (l, r)) (s : UStep env l l') :
      UStep env body (ofRowList (replaceAt (nodeRows body) k.val (l', r)))
  | rowRight {env body l r r' : RawNode} (k : Fin (nodeRows body).length)
      (hget : (nodeRows body)[k] = (l, r)) (s : UStep env r r') :
      UStep env body (ofRowList (replaceAt (nodeRows body) k.val (l, r')))

/-- Ground `hit` is a strict special case of `UStep.matchBind`! -/
def ustep_hit_of_ground {env x out : RawNode} (i : Fin (nodeRows env).length)
    (hrow : (nodeRows env)[i] = (out, x))
    (hx : isGround x) (hout : isGround out) : UStep env x out :=
  let σ : Nat → RawNode := fun _ => rawZero
  (pSubst_ground σ out hout) ▸
    UStep.matchBind i hrow σ (pSubst_ground σ x hx)

-- ============================================================================
-- 3. CAPABILITY 1: ARBITRARY DUPLICATION (`Δ_A(x) = (x, x)`) + MULTIPLICITY!
-- ============================================================================

/-- 1-row finite workspace implementing `FosTensor`'s diagonal `Δ(x) = (x, x)` for ALL `x : RawNode`! -/
def envDup : RawNode := ofRowList [(rawPair v0 v0, v0)]

/-- **Theorem B2-1 (Arbitrary Duplication + Explicit Resource Multiplicity = 2):** -/
theorem b2_arbitrary_duplication :
    (∀ x : RawNode, Nonempty (UStep envDup x (rawPair x x))) ∧
    pVarUses 0 (rawPair v0 v0) = 2 := by
  refine ⟨fun x => ?_, rfl⟩
  let σ : Nat → RawNode := fun _ => x
  have hL : pSubst σ (rawPair v0 v0) = rawPair x x := by
    rw [pSubst_rawPair, pSubst_pVar]
  have hR : pSubst σ v0 = x := pSubst_pVar σ 0
  exact ⟨hL ▸ UStep.matchBind (env := envDup) ⟨0, by decide⟩ rfl σ hR⟩

-- ============================================================================
-- 4. CAPABILITY 2: POLYMORPHIC EQUALITY CONSTRAINT (`(a, b) ──▸ wYes ↔ a = b`!)
-- ============================================================================

def wYes : RawNode := rawTag 230 rawZero

/-- 1-row finite workspace implementing polymorphic diagonal equality matching `Δ†`! -/
def envEq : RawNode := ofRowList [(wYes, RawNode.row v0 v0)]

private theorem v0_ne_tagVar : v0 ≠ tagVar := by
  intro h; have hlen := congrArg (fun a => (nodeRows a).length) h; cases hlen

private theorem pSubst_row_v0 (σ : Nat → RawNode) (R : RawNode) :
    pSubst σ (RawNode.row v0 R) = RawNode.row (σ 0) (pSubst σ R) := by
  unfold RawNode.row
  rw [pSubst]
  have his : isPVar (RawNode.mk (RowList.cons v0 R RowList.nil)) = none :=
    isPVar_rawRow_of_ne v0_ne_tagVar
  rw [his]
  simp only [pSubstRows, pSubst_pVar]

private theorem pSubst_row_v0_v0 (σ : Nat → RawNode) :
    pSubst σ (RawNode.row v0 v0) = RawNode.row (σ 0) (σ 0) := by
  rw [pSubst_row_v0, pSubst_pVar]

private theorem pSubst_rawTag (σ : Nat → RawNode) (k : Nat) :
    pSubst σ (rawTag k rawZero) = rawTag k rawZero := by
  unfold rawTag RawNode.row rawZero
  rw [pSubst]
  have hne : RawNode.zero ≠ tagVar := by intro h; cases h
  have his : isPVar (RawNode.mk (RowList.cons RawNode.zero (RawNode.unit k) RowList.nil)) = none := by
    simp [isPVar, hne]
  rw [his]
  simp only [pSubstRows, pSubst_zero, pSubst_unit]

/-- **Theorem B2-2 (Polymorphic Equality Constraint `Δ†` — Breaks 1-Step Sibling Blindness!):**
    In the 1-row finite workspace `envEq`:
    1. `∀ a : RawNode, Nonempty (UStep envEq (RawNode.row a a) wYes)` (succeeds for ALL `a`!),
    2. For ANY `a, b : RawNode`, a `matchBind` step on `envEq` matching `RawNode.row a b`
       forces **`a = b`**! -/
theorem b2_equality_constraint_iff (a b : RawNode) :
    (∃ (i : Fin (nodeRows envEq).length) (σ : Nat → RawNode),
        pSubst σ ((nodeRows envEq)[i]).2 = RawNode.row a b ∧
        pSubst σ ((nodeRows envEq)[i]).1 = wYes) ↔ a = b := by
  constructor
  · rintro ⟨i, σ, hmatch, _⟩
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [envEq, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    change pSubst σ (RawNode.row v0 v0) = RawNode.row a b at hmatch
    rw [pSubst_row_v0_v0] at hmatch
    rcases RowList.cons.inj (RawNode.mk.inj hmatch) with ⟨h1, h2, _⟩
    exact h1.symm.trans h2
  · rintro rfl
    refine ⟨⟨0, by decide⟩, fun _ => a, ?_, ?_⟩
    · exact pSubst_row_v0_v0 (fun _ => a)
    · exact pSubst_rawTag (fun _ => a) 230

-- ============================================================================
-- 5. CAPABILITY 3: COMPLETE INTERNALIZATION OF B1'S `CoreRules` AS A 6-ROW FINITE NODE!
-- ============================================================================

/-- **6-Row Finite Pure-`RawNode` Synthesis Workspace `envB2Synth`!**
    NO host-language predicate `B1SynthRule` — EVERY polymorphic rule is an ordinary row of `envB2Synth`:
      0: `(RawNode.row v0 wAbsurd, RawNode.row v0 tyZero)` — polymorphic `exfalso : 0 → A`
      1: `(RawNode.row v0 wId,     RawNode.row v0 v0)`     — polymorphic `id : A → A`
      2: `(wFalse, g1to2)`                                  — Bool `False`
      3: `(wTrue,  g1to2)`                                  — Bool `True`
      4: `(rawPair (RawNode.row v0 tyOne) (RawNode.row v0 tyOne), RawNode.row v0 tyTwo)`
      5: `(rawPair (RawNode.row v0 tyTwo) (RawNode.row v0 tyTwo), RawNode.row v0 ty2to2)` -/
def envB2Synth : RawNode :=
  ofRowList
    [ (RawNode.row v0 wAbsurd, RawNode.row v0 tyZero),
      (RawNode.row v0 wId,     RawNode.row v0 v0),
      (wFalse, g1to2),
      (wTrue,  g1to2),
      (rawPair (RawNode.row v0 tyOne) (RawNode.row v0 tyOne), RawNode.row v0 tyTwo),
      (rawPair (RawNode.row v0 tyTwo) (RawNode.row v0 tyTwo), RawNode.row v0 ty2to2) ]

private theorem pSubst_tyZero (σ : Nat → RawNode) : pSubst σ tyZero = tyZero :=
  pSubst_zero σ

private theorem pSubst_tyOne (σ : Nat → RawNode) : pSubst σ tyOne = tyOne :=
  pSubst_unit σ 0

private theorem pSubst_tyTwo (σ : Nat → RawNode) : pSubst σ tyTwo = tyTwo := by
  unfold tyTwo rawBool
  rw [pSubst]
  have his : isPVar (RawNode.mk (RowList.cons rawZero rawZero (RowList.cons rawOne rawZero RowList.nil))) = none := rfl
  rw [his]
  simp only [pSubstRows, rawZero, rawOne, pSubst_zero, pSubst_unit]

private theorem pSubst_ty2to2 (σ : Nat → RawNode) : pSubst σ ty2to2 = ty2to2 := by
  unfold ty2to2 RawNode.row
  rw [pSubst]
  have hne : tyTwo ≠ tagVar := by
    intro h; have h1 := (RowList.cons.inj (RawNode.mk.inj h)).2.1
    dsimp only [rawZero, RawNode.zero, rawOne, RawNode.unit, RawNode.row] at h1; cases h1
  have his : isPVar (RawNode.mk (RowList.cons tyTwo tyTwo RowList.nil)) = none := by
    simp [isPVar, hne]
  rw [his]
  simp only [pSubstRows, pSubst_tyTwo]

private theorem pSubst_g1to2 (σ : Nat → RawNode) : pSubst σ g1to2 = g1to2 := by
  unfold g1to2 RawNode.row
  rw [pSubst]
  have hne : tyTwo ≠ tagVar := by
    intro h; have h1 := (RowList.cons.inj (RawNode.mk.inj h)).2.1
    dsimp only [rawZero, RawNode.zero, rawOne, RawNode.unit, RawNode.row] at h1; cases h1
  have his : isPVar (RawNode.mk (RowList.cons tyTwo tyOne RowList.nil)) = none := by
    simp [isPVar, hne]
  rw [his]
  simp only [pSubstRows, pSubst_tyTwo, pSubst_tyOne]

/-- **Theorem B2-3a (COMPLETE INTERNALIZATION OF B1'S `CoreRules`!):**
    EVERY single host-computed rule `B1SynthRule out inp` is derived as a 1-step `UStep envB2Synth inp out`
    inside the FINITE 6-row pure-`RawNode` workspace `envB2Synth`! -/
theorem b2_internalizes_b1_coreRules {out inp : RawNode} (h : B1SynthRule out inp) :
    Nonempty (UStep envB2Synth inp out) := by
  cases h with
  | exfalso A =>
    let σ : Nat → RawNode := fun _ => A
    have hIn : pSubst σ (RawNode.row v0 tyZero) = RawNode.row A tyZero := by
      rw [pSubst_row_v0, pSubst_tyZero]
    have hOut : pSubst σ (RawNode.row v0 wAbsurd) = RawNode.row A wAbsurd := by
      rw [pSubst_row_v0]; exact congrArg (RawNode.row A) (pSubst_rawTag σ 200)
    exact ⟨hOut ▸ UStep.matchBind (env := envB2Synth) ⟨0, by decide⟩ rfl σ hIn⟩
  | reflId A =>
    let σ : Nat → RawNode := fun _ => A
    have hIn : pSubst σ (RawNode.row v0 v0) = RawNode.row A A := pSubst_row_v0_v0 σ
    have hOut : pSubst σ (RawNode.row v0 wId) = RawNode.row A wId := by
      rw [pSubst_row_v0]; exact congrArg (RawNode.row A) (pSubst_rawTag σ 203)
    exact ⟨hOut ▸ UStep.matchBind (env := envB2Synth) ⟨1, by decide⟩ rfl σ hIn⟩
  | boolF =>
    let σ : Nat → RawNode := fun _ => rawZero
    have hIn : pSubst σ g1to2 = g1to2 := pSubst_g1to2 σ
    have hOut : pSubst σ wFalse = wFalse := pSubst_rawTag σ 201
    exact ⟨hOut ▸ UStep.matchBind (env := envB2Synth) ⟨2, by decide⟩ rfl σ hIn⟩
  | boolT =>
    let σ : Nat → RawNode := fun _ => rawZero
    have hIn : pSubst σ g1to2 = g1to2 := pSubst_g1to2 σ
    have hOut : pSubst σ wTrue = wTrue := pSubst_rawTag σ 202
    exact ⟨hOut ▸ UStep.matchBind (env := envB2Synth) ⟨3, by decide⟩ rfl σ hIn⟩
  | split2 L =>
    let σ : Nat → RawNode := fun _ => L
    have hIn : pSubst σ (RawNode.row v0 tyTwo) = RawNode.row L tyTwo := by
      rw [pSubst_row_v0, pSubst_tyTwo]
    have hOut : pSubst σ (rawPair (RawNode.row v0 tyOne) (RawNode.row v0 tyOne)) =
                rawPair (RawNode.row L tyOne) (RawNode.row L tyOne) := by
      rw [pSubst_rawPair, pSubst_row_v0, pSubst_tyOne]
    exact ⟨hOut ▸ UStep.matchBind (env := envB2Synth) ⟨4, by decide⟩ rfl σ hIn⟩
  | splitHO L =>
    let σ : Nat → RawNode := fun _ => L
    have hIn : pSubst σ (RawNode.row v0 ty2to2) = RawNode.row L ty2to2 := by
      rw [pSubst_row_v0, pSubst_ty2to2]
    have hOut : pSubst σ (rawPair (RawNode.row v0 tyTwo) (RawNode.row v0 tyTwo)) =
                rawPair (RawNode.row L tyTwo) (RawNode.row L tyTwo) := by
      rw [pSubst_rawPair, pSubst_row_v0, pSubst_tyTwo]
    exact ⟨hOut ▸ UStep.matchBind (env := envB2Synth) ⟨5, by decide⟩ rfl σ hIn⟩

/-- **Theorem B2-3b (Polymorphic Distributivity `L^(R₁ + R₂) ↦ L^R₁ × L^R₂` as a 1-Row Finite Node!):**
    For ALL arbitrary `L, R₁, R₂ : RawNode`, ONE finite row duplicates `L` across `R₁` and `R₂`
    with explicit multiplicity `pVarUses 0 = 2`! -/
def envDist : RawNode :=
  ofRowList [(rawPair (RawNode.row v0 v1) (RawNode.row v0 v2), RawNode.row v0 (rawPair v1 v2))]

theorem b2_polymorphic_distributivity :
    (∀ L R₁ R₂ : RawNode,
      Nonempty (UStep envDist (RawNode.row L (rawPair R₁ R₂))
                              (rawPair (RawNode.row L R₁) (RawNode.row L R₂)))) ∧
    pVarUses 0 (rawPair (RawNode.row v0 v1) (RawNode.row v0 v2)) = 2 := by
  refine ⟨fun L R₁ R₂ => ?_, by decide⟩
  let σ : Nat → RawNode := fun | 0 => L | 1 => R₁ | _ => R₂
  have hIn : pSubst σ (RawNode.row v0 (rawPair v1 v2)) = RawNode.row L (rawPair R₁ R₂) := by
    rw [pSubst_row_v0, pSubst_rawPair, pSubst_pVar, pSubst_pVar]; rfl
  have hOut : pSubst σ (rawPair (RawNode.row v0 v1) (RawNode.row v0 v2)) =
              rawPair (RawNode.row L R₁) (RawNode.row L R₂) := by
    rw [pSubst_rawPair, pSubst_row_v0, pSubst_row_v0, pSubst_pVar, pSubst_pVar]; rfl
  exact ⟨hOut ▸ UStep.matchBind (env := envDist) ⟨0, by decide⟩ rfl σ hIn⟩

-- ============================================================================
-- 6. CAPABILITY 4: GENERALIZED DATABASE EQUI-JOIN OVER ARBITRARY SHARED FIELDS!
-- ============================================================================

/-- 1-row finite workspace implementing generalized relational equi-join `(emp, k) ⋈ (k, mgr) ↦ (emp, mgr)`
    for ANY arbitrary `emp, k, mgr : RawNode`! -/
def envEquiJoin : RawNode :=
  ofRowList [(rawPair v0 v2, rawPair (rawPair v0 v1) (rawPair v1 v2))]

/-- **Theorem B2-4 (Generalized Database Equi-Join Over Arbitrary Shared Fields — Exact Biconditional!):**
    For ALL arbitrary `emp, k₁, k₂, mgr : RawNode`:
    1. `envEquiJoin` joins `rawPair (rawPair emp k₁) (rawPair k₂ mgr)` to `rawPair emp mgr`
       **IF AND ONLY IF `k₁ = k₂`**!
    2. Works uniformly over ANY database schema & ANY key type with ZERO database-specific rules! -/
theorem b2_generalized_equijoin_iff (emp k₁ k₂ mgr : RawNode) :
    (∃ (i : Fin (nodeRows envEquiJoin).length) (σ : Nat → RawNode),
        pSubst σ ((nodeRows envEquiJoin)[i]).2 = rawPair (rawPair emp k₁) (rawPair k₂ mgr) ∧
        pSubst σ ((nodeRows envEquiJoin)[i]).1 = rawPair emp mgr) ↔ k₁ = k₂ := by
  constructor
  · rintro ⟨i, σ, hmatch, _⟩
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [envEquiJoin, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    change pSubst σ (rawPair (rawPair v0 v1) (rawPair v1 v2)) =
           rawPair (rawPair emp k₁) (rawPair k₂ mgr) at hmatch
    rw [pSubst_rawPair, pSubst_rawPair, pSubst_rawPair, pSubst_pVar, pSubst_pVar, pSubst_pVar] at hmatch
    rcases rawPair_inj hmatch with ⟨hL, hR⟩
    exact (rawPair_inj hL).2.symm.trans (rawPair_inj hR).1
  · rintro rfl
    let σ : Nat → RawNode := fun | 0 => emp | 1 => k₁ | _ => mgr
    refine ⟨⟨0, by decide⟩, σ, ?_, ?_⟩
    · change pSubst σ (rawPair (rawPair v0 v1) (rawPair v1 v2)) =
             rawPair (rawPair emp k₁) (rawPair k₁ mgr)
      rw [pSubst_rawPair, pSubst_rawPair, pSubst_rawPair, pSubst_pVar, pSubst_pVar, pSubst_pVar]; rfl
    · change pSubst σ (rawPair v0 v2) = rawPair emp mgr
      rw [pSubst_rawPair, pSubst_pVar, pSubst_pVar]; rfl

end FosUnifyB2
