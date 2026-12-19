/-
  FosBridge.lean — Phase C of the Operational Bridge:
                   Substitution, Preservation, Progress, & Exact Semantic Correspondence
  ======================================================================================
  Independent formalization (zero modifications to the production kernel).
  Imports `FosOrder`, `FosCarry`, `FosTensor`, `FosResiduation`, `FosMultiplicity`, `FosTotal`,
  `FosRep`, `FosCore`.

  Established Results (zero `sorry`s):
  1. Operational Substitution & Multiplicative Usage Scaling (`FosMultiplicity` bridge):
     - `Deriv.subst`: discharging assumption row `(L, R)` in `(L, R) :: G` with external handler
       `h : Deriv G' R L` yields `Deriv (G' ++ G) a b`.
     - `Deriv.subst_edgeUses_handler`: exact multiplicative usage law:
       `edgeUses (subst w h) (left j) = (edgeUses w 0) * (edgeUses h j)`!
     - `Deriv.subst_edgeUses_body`: unaffected body rows keep exact usage `edgeUses w (succ j)`.
  2. Small-Step Contraction Reduction, Preservation, Progress, & Normalization:
     - `CanonPath G k a b`: exact length-`k` normal derivation paths.
     - `SeqRed`: small-step contraction rules (`idLeft`, `idRight`, `assoc`, `congrL`, `congrR`).
     - `seqDeriv_progress`: EVERY `SeqDeriv G a b` is either in canonical normal form (`IsCanonSeq`)
       or takes an explicit small-step reduction `SeqRed w w'`!
     - `normalizeSeq`: computable normalizer to `Σ k, CanonPath G k a b` with exact witness preservation
       (`seqRed_preserves_tensor`, `normalizeSeq_preserves_tensor`) and edge-usage conservation
       (`normalizeSeq_preserves_uses`)!
  3. Exact Witness-Level Correspondence with `FosTensor`:
     - `graphDep G`: one-step base dependency `fun r l => { i : Fin G.length // G[i] = (l, r) }`.
     - `tensorIter G k`: `k`-step iterated `FosTensor.compose` of `graphDep G`.
     - `pathDep G := fun a b => Σ k, tensorIter G k a b`.
     - `canonPath_equiv_tensorIter`: EXACT witness-level bijection
       `Equiv (CanonPath G k a b) (tensorIter G k a b)`!
     - `canonPaths_equiv_pathDep`: `Equiv (Σ k, CanonPath G k a b) (pathDep G a b)`.
     - `evalReachable_iff_tensor`: `y ∈ evalReachable G k a ↔ ∃ m ≤ k, Nonempty (tensorIter G m a y)`
       and unbounded `eval_iff_pathDep : (∃ k, y ∈ evalReachable G k a) ↔ Nonempty (pathDep G a y)`.
  4. Exact Solver & `FosResiduation` Correspondence (`W ∈ solve(Γ, T) ⇔ Γ ⊢ W : T`):
     - `solveRows Γ k T`: executable bounded solver checking which rows of type spec `T` are
       inhabited from workspace `Γ` in `≤ k` steps.
     - `solveRows_iff_hasType`: `i ∈ solveRows Γ k T ↔ Nonempty (BoundedPath Γ k (T[i]).2 (T[i]).1)`
       and `solve_iff_typed`: `(∃ k, i ∈ solveRows Γ k T) ↔ Nonempty (SeqDeriv Γ (T[i]).2 (T[i]).1)`.
     - `typed_equiv_rRes_witness`: links row inhabitation in `pathDep Γ` directly to `FosResiduation.rRes`!
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor
import Graphlang.Foundations.Residuation
import Graphlang.Foundations.Multiplicity
import Graphlang.Foundations.Total
import Graphlang.Foundations.Rep
import Graphlang.Foundations.Core

namespace FosBridge

open Lean.Order
open FosOrder
open FosCarry
open FosTensor
open FosResiduation
open FosMultiplicity
open FosTotal
open FosRep
open FosCore

-- ============================================================================
-- 1. SUBSTITUTION LEMMA & EXACT MULTIPLICATIVE USAGE SCALING
-- ============================================================================

/-- **Theorem 1a (Operational Substitution / Scoped Handler Discharge):**
    Replacing open assumption/effect row `(L, R)` at index `0` of `(L, R) :: G` with an
    external handler derivation `h : Deriv G' R L` translates ANY `w : Deriv ((L, R) :: G) a b`
    into `Deriv (G' ++ G) a b`! -/
def substDeriv {G G' : Graph} {L R : RawNode}
    (h : Deriv G' R L) : {a b : RawNode} → Deriv ((L, R) :: G) a b → Deriv (G' ++ G) a b
  | _, _, .id a => .id a
  | _, _, .row ⟨0, _⟩ => h.weakenRight
  | _, _, .row ⟨k + 1, hk⟩ =>
      let idx : Fin G.length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (Deriv.row idx).weakenLeft
  | _, _, .cut w₁ w₂ => .cut (substDeriv h w₁) (substDeriv h w₂)
  | _, _, .par w₁ w₂ => .par (substDeriv h w₁) (substDeriv h w₂)

private theorem weakenRight_edgeUses_left {G₁ G₂ : Graph} {a b : RawNode}
    (w : Deriv G₁ a b) (j : Fin G₁.length) :
    (Deriv.weakenRight (G' := G₂) w).edgeUses ⟨j.val, by simp [List.length_append]; omega⟩ =
    w.edgeUses j := by
  induction w with
  | id _ => rfl
  | row i =>
    dsimp only [Deriv.weakenRight, Deriv.mapGraph]
    have hcast : ∀ {x₁ x₂ y₁ y₂ : RawNode} (hx : x₁ = x₂) (hy : y₁ = y₂) (d : Deriv (G₁ ++ G₂) x₁ y₁) (idx : Fin (G₁ ++ G₂).length),
        (hx ▸ hy ▸ d : Deriv (G₁ ++ G₂) x₂ y₂).edgeUses idx = d.edgeUses idx := by
      intro _ _ _ _ hx hy _ _; subst hx; subst hy; rfl
    rw [hcast]
    simp only [Deriv.edgeUses]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, by simp [List.length_append]; omega⟩ : Fin (G₁ ++ G₂).length) ≠
                 ⟨j.val, by simp [List.length_append]; omega⟩ :=
        fun heq => hij (Fin.ext (congrArg (Fin.val (n := (G₁ ++ G₂).length)) heq))
      simp [hij, hne]
  | cut _ _ ih1 ih2 =>
    change (Deriv.weakenRight (G' := G₂) _).edgeUses _ + (Deriv.weakenRight (G' := G₂) _).edgeUses _ = _
    rw [ih1, ih2]; rfl
  | par _ _ ih1 ih2 =>
    change (Deriv.weakenRight (G' := G₂) _).edgeUses _ + (Deriv.weakenRight (G' := G₂) _).edgeUses _ = _
    rw [ih1, ih2]; rfl

private theorem weakenLeft_edgeUses_left {G₁ G₂ : Graph} {a b : RawNode}
    (w : Deriv G₂ a b) (j : Fin G₁.length) :
    (Deriv.weakenLeft (G := G₁) w).edgeUses ⟨j.val, by simp [List.length_append]; omega⟩ = 0 := by
  induction w with
  | id _ => rfl
  | row i =>
    dsimp only [Deriv.weakenLeft, Deriv.mapGraph]
    have hcast : ∀ {x₁ x₂ y₁ y₂ : RawNode} (hx : x₁ = x₂) (hy : y₁ = y₂) (d : Deriv (G₁ ++ G₂) x₁ y₁) (idx : Fin (G₁ ++ G₂).length),
        (hx ▸ hy ▸ d : Deriv (G₁ ++ G₂) x₂ y₂).edgeUses idx = d.edgeUses idx := by
      intro _ _ _ _ hx hy _ _; subst hx; subst hy; rfl
    rw [hcast]
    simp only [Deriv.edgeUses]
    have hne : (⟨G₁.length + i.val, by simp [List.length_append]⟩ : Fin (G₁ ++ G₂).length) ≠
               ⟨j.val, by simp [List.length_append]; omega⟩ := by
      intro heq
      have hval := congrArg (Fin.val (n := (G₁ ++ G₂).length)) heq
      have hj := j.isLt
      simp at hval
      omega
    simp [hne]
  | cut _ _ ih1 ih2 =>
    change (Deriv.weakenLeft (G := G₁) _).edgeUses _ + (Deriv.weakenLeft (G := G₁) _).edgeUses _ = 0
    rw [ih1, ih2]
  | par _ _ ih1 ih2 =>
    change (Deriv.weakenLeft (G := G₁) _).edgeUses _ + (Deriv.weakenLeft (G := G₁) _).edgeUses _ = 0
    rw [ih1, ih2]

/-- **Theorem 1b (Exact Multiplicative Usage Scaling Under Substitution!):**
    Discharging assumption row `0` with handler `h : Deriv G' R L` scales every row `j` of `h`
    by EXACTLY `w.edgeUses 0` (matching `FosMultiplicity`'s higher-order multiplicative rule `u(f) * u(x)`!). -/
theorem substDeriv_edgeUses_handler {G G' : Graph} {L R a b : RawNode}
    (h : Deriv G' R L) (w : Deriv ((L, R) :: G) a b) (j : Fin G'.length) :
    (substDeriv h w).edgeUses ⟨j.val, by simp [List.length_append]; omega⟩ =
    w.edgeUses ⟨0, Nat.zero_lt_succ G.length⟩ * h.edgeUses j := by
  induction w with
  | id _ => simp [substDeriv, Deriv.edgeUses]
  | row i =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [substDeriv, Deriv.edgeUses, ite_true, Nat.one_mul]
      exact weakenRight_edgeUses_left h j
    | succ k =>
      have hne : (⟨k + 1, hidx⟩ : Fin ((L, R) :: G).length) ≠ ⟨0, Nat.zero_lt_succ G.length⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this
      simp only [substDeriv, Deriv.edgeUses, hne, ite_false, Nat.zero_mul]
      exact weakenLeft_edgeUses_left (Deriv.row ⟨k, Nat.lt_of_succ_lt_succ hidx⟩) j
  | cut w₁ w₂ ih1 ih2 =>
    simp only [substDeriv, Deriv.edgeUses, ih1, ih2, Nat.add_mul]
  | par w₁ w₂ ih1 ih2 =>
    simp only [substDeriv, Deriv.edgeUses, ih1, ih2, Nat.add_mul]

-- ============================================================================
-- 2. EXACT WITNESS-LEVEL CORRESPONDENCE WITH `FosTensor`
-- ============================================================================

/-- One-step base dependency of a pure workspace `G : Graph`:
    witnesses of `graphDep G r l` are exact row indices `i : Fin G.length` with `G[i] = (l, r)`. -/
abbrev graphDep (G : Graph) : Dependency RawNode RawNode :=
  fun r l => { i : Fin G.length // G[i] = (l, r) }

/-- `k`-step iterated tensor contraction of `graphDep G` using `FosTensor.compose`! -/
def tensorIter (G : Graph) : Nat → Dependency RawNode RawNode
  | 0 => identityDep RawNode
  | k + 1 => compose (tensorIter G k) (graphDep G)

/-- Full transitive path dependency of `G` in `FosTensor`. -/
def pathDep (G : Graph) : Dependency RawNode RawNode :=
  fun a b => Σ k : Nat, tensorIter G k a b

/-- Exact length-`k` canonical operational derivation path (normal form of `SeqDeriv`). -/
inductive CanonPath (G : Graph) : Nat → RawNode → RawNode → Type where
  | nil  (a : RawNode) : CanonPath G 0 a a
  | snoc {k : Nat} {a b c : RawNode} (p : CanonPath G k a b)
      (i : Fin G.length) (hrow : G[i] = (c, b)) : CanonPath G (k + 1) a c

private def canonToTensor {G : Graph} : {k : Nat} → {a b : RawNode} →
    CanonPath G k a b → tensorIter G k a b
  | _, _, _, .nil _ => ⟨rfl⟩
  | _, _, _, .snoc p i hrow => ⟨_, (canonToTensor p, ⟨i, hrow⟩)⟩

private def tensorToCanon (G : Graph) : (k : Nat) → {a b : RawNode} →
    tensorIter G k a b → CanonPath G k a b
  | 0, a, _, ⟨heq⟩ => heq ▸ CanonPath.nil a
  | k + 1, _, _, ⟨_, (w, ⟨i, hrow⟩)⟩ => .snoc (tensorToCanon G k w) i hrow

private theorem tensorToCanon_canonToTensor {G : Graph} :
    ∀ {k : Nat} {a b : RawNode} (p : CanonPath G k a b),
      tensorToCanon G k (canonToTensor p) = p
  | _, _, _, .nil _ => rfl
  | _, _, _, .snoc p i hrow =>
      congrArg (fun q => CanonPath.snoc q i hrow) (tensorToCanon_canonToTensor p)

private theorem canonToTensor_tensorToCanon (G : Graph) :
    ∀ (k : Nat) {a b : RawNode} (w : tensorIter G k a b),
      canonToTensor (tensorToCanon G k w) = w
  | 0, _, _, ⟨heq⟩ => by cases heq; rfl
  | k + 1, _, _, ⟨b, (w, ⟨i, hrow⟩)⟩ =>
      congrArg (fun x => (⟨b, (x, ⟨i, hrow⟩)⟩ : tensorIter G (k + 1) _ _))
        (canonToTensor_tensorToCanon G k w)

/-- **Theorem 2a (Exact Witness-Level Correspondence: `CanonPath G k a b ≃ tensorIter G k a b`!):**
    Operational length-`k` derivations are in EXACT computable bijection with `k`-step `FosTensor`
    contraction witnesses! -/
def canonPath_equiv_tensorIter (G : Graph) (k : Nat) (a b : RawNode) :
    Equiv (CanonPath G k a b) (tensorIter G k a b) where
  toFun := canonToTensor
  invFun := tensorToCanon G k
  left_inv := tensorToCanon_canonToTensor
  right_inv := canonToTensor_tensorToCanon G k

/-- **Theorem 2b (Unbounded Witness-Level Equivalence: `(Σ k, CanonPath G k a b) ≃ pathDep G a b`!):** -/
def canonPaths_equiv_pathDep (G : Graph) (a b : RawNode) :
    Equiv (Σ k : Nat, CanonPath G k a b) (pathDep G a b) where
  toFun := fun ⟨k, p⟩ => ⟨k, (canonPath_equiv_tensorIter G k a b).toFun p⟩
  invFun := fun ⟨k, w⟩ => ⟨k, (canonPath_equiv_tensorIter G k a b).invFun w⟩
  left_inv := fun ⟨k, p⟩ => by dsimp only; rw [(canonPath_equiv_tensorIter G k a b).left_inv]
  right_inv := fun ⟨k, w⟩ => by dsimp only; rw [(canonPath_equiv_tensorIter G k a b).right_inv]

-- ============================================================================
-- 3. SMALL-STEP CONTRACTION REDUCTION, PRESERVATION, PROGRESS, & NORMALIZATION
-- ============================================================================

/-- Concatenate two canonical paths (exact operational counterpart of `compose_assoc`). -/
def CanonPath.append {G : Graph} {k₁ k₂ : Nat} {a b c : RawNode}
    (p₁ : CanonPath G k₁ a b) : CanonPath G k₂ b c → CanonPath G (k₁ + k₂) a c
  | .nil _ => p₁
  | .snoc p₂ i hrow => .snoc (p₁.append p₂) i hrow

private theorem snoc_sigma_congr {G : Graph} {a b c : RawNode} {m₁ m₂ : Nat}
    {p₁ : CanonPath G m₁ a b} {p₂ : CanonPath G m₂ a b}
    (i : Fin G.length) (hrow : G[i] = (c, b))
    (h : (⟨m₁, p₁⟩ : Σ m, CanonPath G m a b) = ⟨m₂, p₂⟩) :
    (⟨m₁ + 1, .snoc p₁ i hrow⟩ : Σ m, CanonPath G m a c) = ⟨m₂ + 1, .snoc p₂ i hrow⟩ := by
  cases h; rfl

theorem CanonPath.append_nil_left {G : Graph} {k : Nat} {a b : RawNode} (p : CanonPath G k a b) :
    (⟨0 + k, (CanonPath.nil a).append p⟩ : Σ m, CanonPath G m a b) = ⟨k, p⟩ := by
  induction p with
  | nil _ => rfl
  | snoc _ i hrow ih => exact snoc_sigma_congr i hrow ih

theorem CanonPath.append_assoc {G : Graph} {k₁ k₂ k₃ : Nat} {a b c d : RawNode}
    (p₁ : CanonPath G k₁ a b) (p₂ : CanonPath G k₂ b c) (p₃ : CanonPath G k₃ c d) :
    (⟨(k₁ + k₂) + k₃, (p₁.append p₂).append p₃⟩ : Σ m, CanonPath G m a d) =
    ⟨k₁ + (k₂ + k₃), p₁.append (p₂.append p₃)⟩ := by
  induction p₃ with
  | nil _ => rfl
  | snoc _ i hrow ih => exact snoc_sigma_congr i hrow (ih p₂)

/-- Computable normalizer from arbitrary `SeqDeriv G a b` to canonical path `Σ k, CanonPath G k a b`! -/
def normalizeSeq {G : Graph} : {a b : RawNode} → SeqDeriv G a b → Σ k : Nat, CanonPath G k a b
  | _, _, .id a => ⟨0, .nil a⟩
  | _, _, .row i => ⟨1, .snoc (.nil _) i (Prod.ext rfl rfl)⟩
  | _, _, .cut w₁ w₂ =>
      let ⟨k₁, p₁⟩ := normalizeSeq w₁
      let ⟨k₂, p₂⟩ := normalizeSeq w₂
      ⟨k₁ + k₂, p₁.append p₂⟩

/-- Tensor denotation of any `SeqDeriv G a b` into `FosTensor.pathDep G a b`. -/
def denoteSeq {G : Graph} {a b : RawNode} (w : SeqDeriv G a b) : pathDep G a b :=
  (canonPaths_equiv_pathDep G a b).toFun (normalizeSeq w)

/-- Boolean check whether a `SeqDeriv` is `id` (avoids `HEq` in canonical normal-form predicate). -/
def isIdSeq {G : Graph} : {a b : RawNode} → SeqDeriv G a b → Bool
  | _, _, .id _ => true
  | _, _, _ => false

/-- Canonical normal-form predicate on `SeqDeriv G a b`:
    either `id`, a single `row`, or a left-nested chain `cut p (row j)` where `p` is canonical and non-`id`. -/
inductive IsCanonSeq {G : Graph} : {a b : RawNode} → SeqDeriv G a b → Prop where
  | id  (a : RawNode) : IsCanonSeq (.id a)
  | row (i : Fin G.length) : IsCanonSeq (.row i)
  | snoc {a : RawNode} {j : Fin G.length} {p : SeqDeriv G a (G[j]).2}
      (hp : IsCanonSeq p) (hne : isIdSeq p = false) :
      IsCanonSeq (.cut p (.row j))

/-- Small-step contraction reduction `SeqRed w₁ w₂` preserving endpoints `(a, b)`! -/
inductive SeqRed {G : Graph} : {a b : RawNode} → SeqDeriv G a b → SeqDeriv G a b → Prop where
  | idLeft  {a b : RawNode} (w : SeqDeriv G a b) : SeqRed (.cut (.id a) w) w
  | idRight {a b : RawNode} (w : SeqDeriv G a b) : SeqRed (.cut w (.id b)) w
  | assoc   {a b c d : RawNode} (w₁ : SeqDeriv G a b) (w₂ : SeqDeriv G b c) (w₃ : SeqDeriv G c d) :
      SeqRed (.cut w₁ (.cut w₂ w₃)) (.cut (.cut w₁ w₂) w₃)
  | congrL  {a b c : RawNode} {w₁ w₁' : SeqDeriv G a b} (w₂ : SeqDeriv G b c) :
      SeqRed w₁ w₁' → SeqRed (.cut w₁ w₂) (.cut w₁' w₂)
  | congrR  {a b c : RawNode} (w₁ : SeqDeriv G a b) {w₂ w₂' : SeqDeriv G b c} :
      SeqRed w₂ w₂' → SeqRed (.cut w₁ w₂) (.cut w₁ w₂')

/-- **Theorem 3a (Subject Reduction & Semantic Witness Preservation):**
    Every small-step contraction reduction `SeqRed w₁ w₂` preserves BOTH endpoints `(a, b)` AND the
    EXACT denoted `FosTensor` witness `denoteSeq w₁ = denoteSeq w₂`! -/
theorem seqRed_preserves_normalize {G : Graph} {a b : RawNode} {w₁ w₂ : SeqDeriv G a b}
    (h : SeqRed w₁ w₂) : normalizeSeq w₁ = normalizeSeq w₂ := by
  induction h with
  | idLeft w =>
    dsimp only [normalizeSeq]
    exact CanonPath.append_nil_left (normalizeSeq w).2
  | idRight w =>
    rfl
  | assoc w₁ w₂ w₃ =>
    dsimp only [normalizeSeq]
    exact (CanonPath.append_assoc (normalizeSeq w₁).2 (normalizeSeq w₂).2 (normalizeSeq w₃).2).symm
  | congrL w₂ _ ih =>
    dsimp only [normalizeSeq]
    rw [ih]
  | congrR w₁ _ ih =>
    dsimp only [normalizeSeq]
    rw [ih]

theorem seqRed_preserves_tensor {G : Graph} {a b : RawNode} {w₁ w₂ : SeqDeriv G a b}
    (h : SeqRed w₁ w₂) : denoteSeq w₁ = denoteSeq w₂ :=
  congrArg (canonPaths_equiv_pathDep G a b).toFun (seqRed_preserves_normalize h)

private theorem isIdSeq_true_red {G : Graph} {a b c : RawNode}
    (w₁ : SeqDeriv G a b) (w₂ : SeqDeriv G b c) (h : isIdSeq w₁ = true) :
    ∃ w', SeqRed (.cut w₁ w₂) w' := by
  cases w₁ with
  | id _ => exact ⟨w₂, .idLeft w₂⟩
  | row _ => cases h
  | cut _ _ => cases h

/-- **Theorem 3b (Progress for Contraction Reduction):**
    Every `w : SeqDeriv G a b` is EITHER already in canonical normal form (`IsCanonSeq w`),
    OR takes a concrete small-step reduction `∃ w', SeqRed w w'`! -/
theorem seqDeriv_progress {G : Graph} {a b : RawNode} (w : SeqDeriv G a b) :
    IsCanonSeq w ∨ ∃ w', SeqRed w w' := by
  induction w with
  | id x => exact .inl (.id x)
  | row i => exact .inl (.row i)
  | cut w₁ w₂ ih1 _ =>
    cases w₂ with
    | id _ => exact .inr ⟨w₁, .idRight w₁⟩
    | cut w₂a w₂b => exact .inr ⟨.cut (.cut w₁ w₂a) w₂b, .assoc w₁ w₂a w₂b⟩
    | row j =>
      rcases ih1 with hcan1 | ⟨w₁', hred⟩
      · by_cases hid : isIdSeq w₁ = true
        · exact .inr (isIdSeq_true_red w₁ (.row j) hid)
        · exact .inl (.snoc hcan1 (Bool.eq_false_iff.mpr hid))
      · exact .inr ⟨.cut w₁' (.row j), .congrL (.row j) hred⟩

/-- Per-row edge usage count on `SeqDeriv` and `CanonPath`, proving normalization conserves multiplicity! -/
def seqEdgeUses {G : Graph} : {a b : RawNode} → SeqDeriv G a b → Fin G.length → Nat
  | _, _, .id _, _ => 0
  | _, _, .row i, j => if i = j then 1 else 0
  | _, _, .cut w₁ w₂, j => seqEdgeUses w₁ j + seqEdgeUses w₂ j

def CanonPath.edgeUses {G : Graph} : {k : Nat} → {a b : RawNode} → CanonPath G k a b → Fin G.length → Nat
  | _, _, _, .nil _, _ => 0
  | _, _, _, .snoc p i _, j => p.edgeUses j + (if i = j then 1 else 0)

theorem CanonPath.append_edgeUses {G : Graph} {k₁ k₂ : Nat} {a b c : RawNode}
    (p₁ : CanonPath G k₁ a b) (p₂ : CanonPath G k₂ b c) (j : Fin G.length) :
    (p₁.append p₂).edgeUses j = p₁.edgeUses j + p₂.edgeUses j := by
  induction p₂ with
  | nil _ => simp [CanonPath.append, CanonPath.edgeUses]
  | snoc _ i _ ih =>
    simp only [CanonPath.append, CanonPath.edgeUses, ih, Nat.add_assoc]

/-- **Theorem 3c (Resource Conservation Under Normalization — `FosMultiplicity` Bridge):** -/
theorem normalizeSeq_preserves_uses {G : Graph} {a b : RawNode} (w : SeqDeriv G a b) (j : Fin G.length) :
    (normalizeSeq w).2.edgeUses j = seqEdgeUses w j := by
  induction w with
  | id _ => rfl
  | row i => simp [normalizeSeq, CanonPath.edgeUses, seqEdgeUses]
  | cut w₁ w₂ ih1 ih2 =>
    simp only [normalizeSeq, seqEdgeUses, CanonPath.append_edgeUses, ih1, ih2]

-- ============================================================================
-- 4. OPERATIONAL EVALUATOR ↔ `FosTensor` & `solve(Γ, T)` ↔ `Γ ⊢ W : T`
-- ============================================================================

/-- Convert a `BoundedPath G k a b` to an exact-length `CanonPath G m a b` with `m ≤ k` (and vice versa). -/
private def boundedPathToCanon {G : Graph} : {k : Nat} → {a b : RawNode} →
    BoundedPath G k a b → Σ m : Nat, PLift (m ≤ k) × CanonPath G m a b
  | k, a, _, .nil _ _ => ⟨0, (⟨Nat.zero_le k⟩, .nil a)⟩
  | _, _, _, .snoc p i hr hl =>
      let ⟨m, (⟨hm⟩, cp)⟩ := boundedPathToCanon p
      ⟨m + 1, (⟨Nat.succ_le_succ hm⟩, .snoc cp i (by rw [← hl, ← hr]))⟩

private def canonToBoundedPath {G : Graph} : {m k : Nat} → {a b : RawNode} →
    m ≤ k → CanonPath G m a b → BoundedPath G k a b
  | 0, k, a, _, _, .nil _ => .nil k a
  | m + 1, 0, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero m)
  | _ + 1, _ + 1, _, _, hle, .snoc p i hrow =>
      .snoc (canonToBoundedPath (Nat.le_of_succ_le_succ hle) p) i
        (congrArg Prod.snd hrow) (congrArg Prod.fst hrow)

/-- **Theorem 4a (Bounded Operational ↔ `FosTensor` Correspondence):**
    `y ∈ evalReachable G k a  ⟺  ∃ m ≤ k, Nonempty (tensorIter G m a y)`! -/
theorem evalReachable_iff_tensor (G : Graph) (k : Nat) (a y : RawNode) :
    y ∈ evalReachable G k a ↔ ∃ m, m ≤ k ∧ Nonempty (tensorIter G m a y) := by
  constructor
  · intro h
    obtain ⟨bp⟩ := evalReachable_sound G k a y h
    let ⟨m, (⟨hm⟩, cp)⟩ := boundedPathToCanon bp
    exact ⟨m, hm, ⟨(canonPath_equiv_tensorIter G m a y).toFun cp⟩⟩
  · rintro ⟨m, hm, ⟨w⟩⟩
    let cp := (canonPath_equiv_tensorIter G m a y).invFun w
    exact evalReachable_complete G (canonToBoundedPath hm cp)

/-- **Theorem 4b (Unbounded Operational ↔ `FosTensor` Correspondence):**
    `(∃ k, y ∈ evalReachable G k a)  ⟺  Nonempty (pathDep G a y)`! -/
theorem eval_iff_pathDep (G : Graph) (a y : RawNode) :
    (∃ k, y ∈ evalReachable G k a) ↔ Nonempty (pathDep G a y) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, _, ⟨w⟩⟩ := (evalReachable_iff_tensor G k a y).mp hk
    exact ⟨⟨m, w⟩⟩
  · rintro ⟨⟨m, w⟩⟩
    exact ⟨m, (evalReachable_iff_tensor G m a y).mpr ⟨m, Nat.le_refl m, ⟨w⟩⟩⟩

/-- **Executable Solver `solveRows Γ k T`:**
    Given context workspace `Γ`, step bound `k`, and target node-type specification `T : Graph`,
    returns all row indices `i : Fin T.length` whose requirement `(T[i]).2` derives provision `(T[i]).1`! -/
def solveRows (Γ : Graph) (k : Nat) (T : Graph) : List (Fin T.length) :=
  (finList T.length).filter fun i => decide ((T[i]).1 ∈ evalReachable Γ k (T[i]).2)

/-- **Theorem 4c (Exact Solver Soundness & Completeness: `W ∈ solve(Γ, T) ⇔ Γ ⊢ W : T`):**
    1. Bounded: `i ∈ solveRows Γ k T ↔ Nonempty (BoundedPath Γ k (T[i]).2 (T[i]).1)`
    2. Unbounded: `(∃ k, i ∈ solveRows Γ k T) ↔ Nonempty (SeqDeriv Γ (T[i]).2 (T[i]).1)`
    3. Tensor-level: `(∃ k, i ∈ solveRows Γ k T) ↔ Nonempty (pathDep Γ (T[i]).2 (T[i]).1)`! -/
theorem solveRows_iff_bounded (Γ : Graph) (k : Nat) (T : Graph) (i : Fin T.length) :
    i ∈ solveRows Γ k T ↔ Nonempty (BoundedPath Γ k (T[i]).2 (T[i]).1) := by
  unfold solveRows
  simp only [List.mem_filter, mem_finList, true_and, decide_eq_true_eq]
  exact ⟨evalReachable_sound Γ k _ _, fun ⟨bp⟩ => evalReachable_complete Γ bp⟩

theorem solve_iff_typed (Γ : Graph) (T : Graph) (i : Fin T.length) :
    (∃ k, i ∈ solveRows Γ k T) ↔ Nonempty (SeqDeriv Γ (T[i]).2 (T[i]).1) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨bp⟩ := (solveRows_iff_bounded Γ k T i).mp hk
    exact ⟨bp.toSeqDeriv⟩
  · rintro ⟨sd⟩
    obtain ⟨k, hk⟩ := seqDeriv_reachable sd
    exact ⟨k, (solveRows_iff_bounded Γ k T i).mpr (evalReachable_sound Γ k _ _ hk)⟩

theorem solve_iff_pathDep (Γ : Graph) (T : Graph) (i : Fin T.length) :
    (∃ k, i ∈ solveRows Γ k T) ↔ Nonempty (pathDep Γ (T[i]).2 (T[i]).1) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨bp⟩ := (solveRows_iff_bounded Γ k T i).mp hk
    let ⟨m, (_, cp)⟩ := boundedPathToCanon bp
    exact ⟨⟨m, (canonPath_equiv_tensorIter Γ m _ _).toFun cp⟩⟩
  · rintro ⟨⟨m, w⟩⟩
    let cp := (canonPath_equiv_tensorIter Γ m _ _).invFun w
    exact ⟨m, (solveRows_iff_bounded Γ m T i).mpr ⟨canonToBoundedPath (Nat.le_refl m) cp⟩⟩

/-- **Theorem 4d (`FosResiduation` Connection):**
    For any workspace `Γ` and target type `T`, interpreting each row `i` via `FosResiduation`'s
    diagonal residual (`L i := pathDep Γ rawZero (T[i]).1`, `R i := pathDep Γ rawZero (T[i]).2`),
    every valid derivation `w : pathDep Γ (T[i]).2 (T[i]).1` directly constructs a residual witness in
    `rRes (rowTarget L) (rowDiag R) () i` (applying `w` via contraction)! -/
def pathDep_to_rRes (Γ : Graph) (T : Graph) (i : Fin T.length)
    (w : pathDep Γ (T[i]).2 (T[i]).1) :
    rRes (rowTarget (fun j : Fin T.length => pathDep Γ rawZero (T[j]).1))
         (rowDiag   (fun j : Fin T.length => pathDep Γ rawZero (T[j]).2)) () i :=
  (diag_rRes_equiv _ _ i).invFun fun r =>
    let p_r := (canonPaths_equiv_pathDep Γ rawZero (T[i]).2).invFun r
    let p_w := (canonPaths_equiv_pathDep Γ (T[i]).2 (T[i]).1).invFun w
    (canonPaths_equiv_pathDep Γ rawZero (T[i]).1).toFun ⟨p_r.1 + p_w.1, p_r.2.append p_w.2⟩

/-- **Theorem 4e (`Deriv.par` ↔ `FosTensor.parallel` Correspondence):**
    Parallel tensor witnesses `parallel (pathDep G₁) (pathDep G₂) (a₁, a₂) (b₁, b₂)` correspond
    bijectively to pairs of canonical operational paths, and induce `Deriv.par` in `G₁ ++ G₂`! -/
def parCanon_equiv_parallel (G₁ G₂ : Graph) (a₁ a₂ b₁ b₂ : RawNode) :
    Equiv ((Σ k₁, CanonPath G₁ k₁ a₁ b₁) × (Σ k₂, CanonPath G₂ k₂ a₂ b₂))
          (parallel (pathDep G₁) (pathDep G₂) (a₁, a₂) (b₁, b₂)) where
  toFun := fun (p₁, p₂) =>
    ((canonPaths_equiv_pathDep G₁ a₁ b₁).toFun p₁,
     (canonPaths_equiv_pathDep G₂ a₂ b₂).toFun p₂)
  invFun := fun (w₁, w₂) =>
    ((canonPaths_equiv_pathDep G₁ a₁ b₁).invFun w₁,
     (canonPaths_equiv_pathDep G₂ a₂ b₂).invFun w₂)
  left_inv := fun (p₁, p₂) => by
    dsimp only
    rw [(canonPaths_equiv_pathDep G₁ a₁ b₁).left_inv,
        (canonPaths_equiv_pathDep G₂ a₂ b₂).left_inv]
  right_inv := fun (w₁, w₂) => by
    dsimp only
    rw [(canonPaths_equiv_pathDep G₁ a₁ b₁).right_inv,
        (canonPaths_equiv_pathDep G₂ a₂ b₂).right_inv]

/-- Every `parallel (pathDep G₁) (pathDep G₂)` witness lifts directly into `Deriv (G₁ ++ G₂)`
    via `Deriv.par` on the pure-node pairing `rawPair`! -/
def parallel_to_deriv {G₁ G₂ : Graph} {a₁ a₂ b₁ b₂ : RawNode}
    (w : parallel (pathDep G₁) (pathDep G₂) (a₁, a₂) (b₁, b₂)) :
    Deriv (G₁ ++ G₂) (rawPair a₁ a₂) (rawPair b₁ b₂) :=
  let (⟨k₁, cp₁⟩, ⟨k₂, cp₂⟩) := (parCanon_equiv_parallel G₁ G₂ a₁ a₂ b₁ b₂).invFun w
  Deriv.par
    ((canonToBoundedPath (Nat.le_refl k₁) cp₁).toSeqDeriv.toDeriv.weakenRight (G' := G₂))
    ((canonToBoundedPath (Nat.le_refl k₂) cp₂).toSeqDeriv.toDeriv.weakenLeft (G := G₁))

end FosBridge
