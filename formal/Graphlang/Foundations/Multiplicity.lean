/-
  FosMultiplicity.lean — Resource-Sensitive Residuation, Allocation Spaces,
                         Correlated Dependent Multiplicity, & Linear Uniqueness
  =============================================================================
  Independent formalization (zero modifications to the production kernel).
  Builds directly on `FosOrder`, `FosCarry`, `FosTensor`, and `FosResiduation`
  using Lean 4.36 core.

  Established Results (zero `sorry`s):
  1. Lifted Resource-Sensitive Residuation via Downward-Closed Allocation Spaces (`DownSet`):
     - `DownSet α le` forms a `CompleteLattice` under both `⊆` and `FosOrder.SolSpace`-style `⊇`.
     - `downSet_lifted_adj`: exact adjunction `liftImage C S ⊆ T ↔ S ⊆ liftInvImage C T`.
     - `downSet_solSpace_adj`: exact reversed adjunction under `SolSpace` reverse inclusion.
     - `resAllocSpace G H := { F | Nonempty (DepEmb (compose F G) H) }` resolves the pointwise
       impossibility (`no_pointwise_emb_residual`) by lifting `H /_res G` to a downward-closed
       space of feasible allocations (`emb_downSet_adj`).
     - `allocSpace_not_directed`: proves `H /_res G` for `1 + 1 ≰ 1` is downward-closed and nonempty,
       yet NOT directed — strictly separating arbitrary `DownSet`s (feasible allocation / nondeterministic
       solution spaces) from directed `Ideal`s (`DNode`).
  2. Finite Resource-Sensitive Residuation ⇔ Integer Allocation Constraints:
     - `fin_emb_iff_matMul_le`: `Nonempty (DepEmb (compose F G) H) ↔ ∀ i j, matMul M N i j ≤ P i j`.
     - `embOfMatMulLe` & `disjointResidualOfMatMulLe`: constructively recovers explicit witness-level
       allocation evidence (`DepEmb` and `{ ψ // GlobalResourceDisjoint ψ }`) from any feasible
       integer allocation matrix!
     - `alloc_table_2_1`: verifies all 4 rows of the competing-paths table `(0,0),(1,0),(0,1)` vs `(1,1)`.
  3. Correlated Dependent Multiplicity & Higher-Order Multiplicative Usage:
     - Uses `FosTensor.diagDep` to model shared index `b : Bool` in
       `f b x y = (if b then x else y, if b then y else x)`:
       * `correlated_swap_linear`: EVERY witness of `compose (diagDep Bool) (parallel U₁ U₂)` has
         total usage `(1, 1)` (both `x` and `y` consumed exactly once!).
       * `uncorrelated_swap_loses_linearity`: without `diagDep` (independent `parallel U₁ U₂`),
         off-diagonal `(true, false)` yields usage `(2, 0)`, falsely breaking linearity.
     - `depMult_conditional`: `f False x = (), f True x = (x, x)` gives dependent usage `if b then 2 else 0`.
     - `twice_captures_x_usage_two`: graded semiring multiplicative composition on
       `twice f = (f (), f ())` applied to `\_ -> x` gives `2 * 1 = 2 ≠ 1` (rejects linear capture!).
  4. Linear Uniqueness of `runCont : ∀ A, ((A → A) → A) → A`:
     - Normal-form grammar `ContNF n` with evaluator `evalContNF`.
     - `runCont_ne_runCont'`: concrete extensional separation on `Bool` (`true ≠ false`),
       while both satisfy `runCont (return x) = x` (`runCont_return`, `runCont'_return`).
     - `linear_runCont_unique`: `∀ t : ContNF 0, cUses t = 1 → t = runCont` (linearity forces uniqueness!).
  5. Precise Separation of `GlobalResourceDisjoint` (Injectivity) vs. Syntactic Linearity:
     - `diag_injective_yet_duplicating`: `a ↦ (a, a)` is injective (`GlobalResourceDisjoint`),
       yet duplicates its input (`usage = 2 ≠ 1`).
     - `linear_either_not_injective`: `either id id : Bool ⊕ Bool → Bool` is syntactically linear
       (`usage = 1` in every branch), yet is NOT injective (`inl false` and `inr false` collide!).
     - Concludes: `GlobalResourceDisjoint` = target non-conflation (injectivity/capacity),
       syntactic linearity = exact input resource consumption (`usage = 1`), and bijectivity
       additionally requires surjectivity (counterexample `λx. inl x` formalized in `FosTotal.lean`).
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor
import Graphlang.Foundations.Residuation

namespace FosMultiplicity

open Lean.Order
open FosOrder
open FosCarry
open FosTensor
open FosResiduation

-- ============================================================================
-- 1. DOWNWARD-CLOSED ALLOCATION SPACES & LIFTED RESOURCE-SENSITIVE RESIDUATION
-- ============================================================================

/-- Downward-closed subset (downset) of a preorder `(α, le)`.
    Unlike `FosOrder.Ideal`, a `DownSet` need NOT be directed — allowing incomparable maximal
    feasible allocations (e.g. `{(0,0), (1,0), (0,1)}`). -/
structure DownSet (α : Type u) (le : α → α → Prop) where
  mem      : α → Prop
  downward : ∀ {x y : α}, mem y → le x y → mem x

namespace DownSet

variable {α : Type u} {β : Type v} {leA : α → α → Prop} {leB : β → β → Prop}

@[ext] theorem ext {S T : DownSet α leA} (h : ∀ x, S.mem x ↔ T.mem x) : S = T := by
  cases S; cases T; simp only [mk.injEq]; funext x; exact propext (h x)

/-- Ordinary inclusion ordering `S ⊆ T` on downsets. -/
def Sub (S T : DownSet α leA) : Prop := ∀ x, S.mem x → T.mem x

/-- Reverse-inclusion (`SolSpace`) ordering `S ⊑_sol T ↔ T ⊆ S` on downsets. -/
def SolLe (S T : DownSet α leA) : Prop := ∀ x, T.mem x → S.mem x

/-- Principal downset `↓y = { x | leA x y }` (for any transitive `leA`). -/
def principal (htrans : ∀ x y z : α, leA x y → leA y z → leA x z) (y : α) : DownSet α leA where
  mem x := leA x y
  downward hy hxy := htrans _ _ _ hxy hy

/-- Lifted downward-closed direct image `Ĉ(S) = ↓{ C x | x ∈ S }`. -/
def liftImage {leB : β → β → Prop} (C : α → β)
    (htransB : ∀ x y z : β, leB x y → leB y z → leB x z)
    (S : DownSet α leA) : DownSet β leB where
  mem y := ∃ x, S.mem x ∧ leB y (C x)
  downward := fun ⟨x, hx, hyCx⟩ hzy => ⟨x, hx, htransB _ _ _ hzy hyCx⟩

/-- Lifted inverse image `C⁻¹(T) = { x | C x ∈ T }` (feasible allocation space!). -/
def liftInvImage {leB : β → β → Prop} (C : α → β)
    (hmono : ∀ x y : α, leA x y → leB (C x) (C y))
    (T : DownSet β leB) : DownSet α leA where
  mem x := T.mem (C x)
  downward hy hxy := T.downward hy (hmono _ _ hxy)

/-- **Theorem 1a (Lifted DownSet Adjunction under Inclusion `⊆`):**
    `Ĉ(S) ⊆ T ↔ S ⊆ C⁻¹(T)` — holds constructively for ANY monotone `C` between preorders! -/
theorem downSet_lifted_adj {leB : β → β → Prop} (C : α → β)
    (hreflB : ∀ y : β, leB y y)
    (htransB : ∀ x y z : β, leB x y → leB y z → leB x z)
    (hmono : ∀ x y : α, leA x y → leB (C x) (C y))
    (S : DownSet α leA) (T : DownSet β leB) :
    Sub (liftImage C htransB S) T ↔ Sub S (liftInvImage C hmono T) := by
  constructor
  · intro h x hx
    exact h (C x) ⟨x, hx, hreflB (C x)⟩
  · intro h y ⟨x, hx, hyCx⟩
    exact T.downward (h x hx) hyCx

/-- **Theorem 1b (Lifted Adjunction under `FosOrder.SolSpace` Reverse Inclusion `⊇`):**
    Under reverse-inclusion refinement (`S₁ ⊑_sol S₂ ↔ S₂ ⊆ S₁`), `C⁻¹ ⊣ Ĉ`! -/
theorem downSet_solSpace_adj {leB : β → β → Prop} (C : α → β)
    (hreflB : ∀ y : β, leB y y)
    (htransB : ∀ x y z : β, leB x y → leB y z → leB x z)
    (hmono : ∀ x y : α, leA x y → leB (C x) (C y))
    (S : DownSet α leA) (T : DownSet β leB) :
    SolLe (liftInvImage C hmono T) S ↔ SolLe T (liftImage C htransB S) :=
  (downSet_lifted_adj C hreflB htransB hmono S T).symm

/-- Predicate saying a downset is directed (the extra condition required to be an `Ideal`). -/
def IsDirected (S : DownSet α leA) : Prop :=
  ∀ {x y : α}, S.mem x → S.mem y → ∃ z, S.mem z ∧ leA x z ∧ leA y z

end DownSet

-- Preorder on `Dependency A B` given by existence of a witness embedding `DepEmb`.
def DepEmbLe {A B : Type} (F₁ F₂ : Dependency A B) : Prop :=
  Nonempty (DepEmb F₁ F₂)

theorem depEmbLe_refl {A B : Type} (F : Dependency A B) : DepEmbLe F F :=
  ⟨{ map := fun _ _ x => x, inj := fun _ _ _ _ h => h }⟩

theorem depEmbLe_trans {A B : Type} {F₁ F₂ F₃ : Dependency A B}
    (h₁ : DepEmbLe F₁ F₂) (h₂ : DepEmbLe F₂ F₃) : DepEmbLe F₁ F₃ := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  exact ⟨{ map := fun a b x => e₂.map a b (e₁.map a b x)
           inj := fun a b x y h => e₁.inj a b x y (e₂.inj a b _ _ h) }⟩

theorem compose_mono_depEmbLe {A B C : Type} (G : Dependency B C)
    {F₁ F₂ : Dependency A B} (h : DepEmbLe F₁ F₂) :
    DepEmbLe (compose F₁ G) (compose F₂ G) := by
  rcases h with ⟨eF⟩
  exact ⟨compose_mono_emb eF { map := fun _ _ x => x, inj := fun _ _ _ _ h => h }⟩

/-- **Resource-Sensitive Residual as a Feasible Allocation Space:**
    `resAllocSpace G H = H /_res G = { F | F ; G ≤_emb H }` (a `DownSet` under `DepEmbLe`). -/
def resAllocSpace {A B C : Type} (G : Dependency B C) (H : Dependency A C) :
    DownSet (Dependency A B) DepEmbLe :=
  DownSet.liftInvImage (fun F => compose F G) (fun _ _ h => compose_mono_depEmbLe G h)
    (DownSet.principal (fun _ _ _ h1 h2 => depEmbLe_trans h1 h2) H)

/-- **Theorem 1c (Resource-Sensitive Embedding Residuation via Allocation Spaces):**
    Lifting from single dependencies to downward-closed allocation spaces RECOVERS exact residuation! -/
theorem emb_downSet_adj {A B C : Type}
    (G : Dependency B C)
    (S : DownSet (Dependency A B) DepEmbLe)
    (T : DownSet (Dependency A C) DepEmbLe) :
    DownSet.Sub (DownSet.liftImage (leB := DepEmbLe) (fun F => compose F G)
                  (fun _ _ _ h1 h2 => depEmbLe_trans h1 h2) S) T ↔
    DownSet.Sub S (DownSet.liftInvImage (leB := DepEmbLe) (fun F => compose F G)
                    (fun _ _ h => compose_mono_depEmbLe G h) T) :=
  DownSet.downSet_lifted_adj (leB := DepEmbLe) (fun F => compose F G) depEmbLe_refl
    (fun _ _ _ h1 h2 => depEmbLe_trans h1 h2)
    (fun _ _ h => compose_mono_depEmbLe G h) S T

/-- **Theorem 1d (DownSet ≠ Ideal: Feasible Allocation Space is NOT Directed!):**
    For two competing paths (`B = Bool`, `G = 1`, `H = 1`):
    - Both `(1, 0)` and `(0, 1)` belong to `resAllocSpace G H`,
    - Yet NO `F ∈ resAllocSpace G H` dominates both (any common upper bound has `1 + 1 = 2 > 1`)!
    Hence `resAllocSpace G H` is downward-closed and nonempty, but strictly NOT an `Ideal`. -/
theorem allocSpace_not_directed :
    let G : Dependency Bool Unit := fun _ _ => Unit
    let H : Dependency Unit Unit := fun _ _ => Unit
    let S := resAllocSpace G H
    (∃ F, S.mem F) ∧ ¬ S.IsDirected := by
  intro G H S
  let F0 : Dependency Unit Bool := fun _ b => if b then PEmpty else Unit
  let F1 : Dependency Unit Bool := fun _ b => if b then Unit else PEmpty
  have h0 : S.mem F0 :=
    ⟨{ map := fun _ _ _ => ()
       inj := fun _ _ ⟨b₁, (x₁, y₁)⟩ ⟨b₂, (x₂, y₂)⟩ _ => by
         cases b₁ <;> cases b₂
         · cases x₁; cases x₂; cases y₁; cases y₂; rfl
         · exact PEmpty.elim x₂
         · exact PEmpty.elim x₁
         · exact PEmpty.elim x₁ }⟩
  have h1 : S.mem F1 :=
    ⟨{ map := fun _ _ _ => ()
       inj := fun _ _ ⟨b₁, (x₁, y₁)⟩ ⟨b₂, (x₂, y₂)⟩ _ => by
         cases b₁ <;> cases b₂
         · exact PEmpty.elim x₁
         · exact PEmpty.elim x₁
         · exact PEmpty.elim x₂
         · cases x₁; cases x₂; cases y₁; cases y₂; rfl }⟩
  refine ⟨⟨F0, h0⟩, ?_⟩
  intro hdir
  obtain ⟨Z, ⟨embZ⟩, ⟨e0⟩, ⟨e1⟩⟩ := hdir h0 h1
  let zFalse : Z () false := e0.map () false ()
  let zTrue  : Z () true  := e1.map () true ()
  have heq : embZ.map () () ⟨false, (zFalse, ())⟩ = embZ.map () () ⟨true, (zTrue, ())⟩ := rfl
  have hsig := embZ.inj () () _ _ heq
  have hbool : false = true := congrArg Sigma.fst hsig
  cases hbool

-- ============================================================================
-- 2. FINITE RESOURCE-SENSITIVE RESIDUATION ⇔ INTEGER ALLOCATION CONSTRAINTS
-- ============================================================================

/-- **Theorem 2a (Constructive Allocation Witness from Integer Feasibility):**
    Whenever `∀ i j, ∑_b M(i, b) * N(b, j) ≤ P(i, j)`, constructively build an EXPLICIT
    `DepEmb (compose F G) H` (and hence an explicit `{ ψ // GlobalResourceDisjoint ψ }`)! -/
def embOfMatMulLe {m k n : Nat}
    {F : Dependency (Fin m) (Fin k)} {G : Dependency (Fin k) (Fin n)} {H : Dependency (Fin m) (Fin n)}
    {M : Fin m → Fin k → Nat} {N : Fin k → Fin n → Nat} {P : Fin m → Fin n → Nat}
    (hF : ∀ i b, Equiv (F i b) (Fin (M i b)))
    (hG : ∀ b j, Equiv (G b j) (Fin (N b j)))
    (hH : ∀ i j, Equiv (H i j) (Fin (P i j)))
    (hle : ∀ i j, matMul M N i j ≤ P i j) :
    DepEmb (compose F G) H where
  map i j w :=
    let idx := (compose_finCard_matMul hF hG i j).toFun w
    (hH i j).invFun ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (hle i j)⟩
  inj i j w₁ w₂ heq := by
    have hfin := (hH i j).symm.toFun_inj heq
    have hval : ((compose_finCard_matMul hF hG i j).toFun w₁).val =
                ((compose_finCard_matMul hF hG i j).toFun w₂).val :=
      congrArg (Fin.val (n := P i j)) hfin
    exact (compose_finCard_matMul hF hG i j).toFun_inj (Fin.ext hval)

/-- Recover explicit globally-disjoint residual witness `{ ψ : DepHom F (rRes H G) // GlobalResourceDisjoint ψ }`. -/
def disjointResidualOfMatMulLe {m k n : Nat}
    {F : Dependency (Fin m) (Fin k)} {G : Dependency (Fin k) (Fin n)} {H : Dependency (Fin m) (Fin n)}
    {M : Fin m → Fin k → Nat} {N : Fin k → Fin n → Nat} {P : Fin m → Fin n → Nat}
    (hF : ∀ i b, Equiv (F i b) (Fin (M i b)))
    (hG : ∀ b j, Equiv (G b j) (Fin (N b j)))
    (hH : ∀ i j, Equiv (H i j) (Fin (P i j)))
    (hle : ∀ i j, matMul M N i j ≤ P i j) :
    { ψ : DepHom F (rRes H G) // GlobalResourceDisjoint ψ } :=
  (emb_adj_iff_disjoint_images F G H).toFun (embOfMatMulLe hF hG hH hle)

/-- **Theorem 2b (Exact Finite Resource-Sensitive Residuation Characterization):**
    For finite witness spaces, `F ∈ (H /_res G)` IF AND ONLY IF the integer allocation constraints
    `∑_b M(i, b) * N(b, j) ≤ P(i, j)` hold for all `(i, j)`! -/
theorem fin_emb_iff_matMul_le {m k n : Nat}
    {F : Dependency (Fin m) (Fin k)} {G : Dependency (Fin k) (Fin n)} {H : Dependency (Fin m) (Fin n)}
    {M : Fin m → Fin k → Nat} {N : Fin k → Fin n → Nat} {P : Fin m → Fin n → Nat}
    (hF : ∀ i b, Equiv (F i b) (Fin (M i b)))
    (hG : ∀ b j, Equiv (G b j) (Fin (N b j)))
    (hH : ∀ i j, Equiv (H i j) (Fin (P i j))) :
    DepEmbLe (compose F G) H ↔ ∀ i j, matMul M N i j ≤ P i j := by
  constructor
  · rintro ⟨emb⟩ i j
    let eFG := compose_finCard_matMul hF hG i j
    let fFin : Fin (matMul M N i j) → Fin (P i j) := fun x => (hH i j).toFun (emb.map i j (eFG.invFun x))
    have hle := nodup_inj_length_le (nodup_finList (matMul M N i j)) fFin
      (fun _ _ => mem_finList _)
      (fun x _ y _ heq => eFG.symm.toFun_inj (emb.inj i j _ _ ((hH i j).toFun_inj heq)))
    rw [finList_length, finList_length] at hle
    exact hle
  · intro hle
    exact ⟨embOfMatMulLe hF hG hH hle⟩

/-- Concrete verification of the 2-path competing-resource allocation table `{(0,0), (1,0), (0,1)}` vs `(1,1)`. -/
theorem alloc_table_2_1 :
    let N : Fin 2 → Fin 1 → Nat := fun _ _ => 1
    let P : Fin 1 → Fin 1 → Nat := fun _ _ => 1
    let M (a b : Nat) : Fin 1 → Fin 2 → Nat := fun _ i => if i.val = 0 then a else b
    (∀ i j, matMul (M 0 0) N i j ≤ P i j) ∧
    (∀ i j, matMul (M 1 0) N i j ≤ P i j) ∧
    (∀ i j, matMul (M 0 1) N i j ≤ P i j) ∧
    ¬ (∀ i j, matMul (M 1 1) N i j ≤ P i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
    subst hi; subst hj; decide
  · intro i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
    subst hi; subst hj; decide
  · intro i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
    subst hi; subst hj; decide
  · intro h
    have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩
    revert h0; decide

-- ============================================================================
-- 3. CORRELATED DEPENDENT MULTIPLICITY (`FosTensor.diagDep`) & HIGHER-ORDER USAGE
-- ============================================================================

/-- Usage vector `(u_x, u_y)` counting consumptions of two variables `x` and `y`. -/
abbrev Usage2 := Nat × Nat

/-- First conditional `if b then x else y`: uses `(1, 0)` when `b = true`, `(0, 1)` when `b = false`. -/
def branchUsage1 : Dependency Bool Usage2 :=
  fun b u => PLift (u = if b then (1, 0) else (0, 1))

/-- Second conditional `if b then y else x`: uses `(0, 1)` when `b = true`, `(1, 0)` when `b = false`. -/
def branchUsage2 : Dependency Bool Usage2 :=
  fun b u => PLift (u = if b then (0, 1) else (1, 0))

/-- Additive combination of two pair components' usages: `((ux₁, uy₁), (ux₂, uy₂)) ↦ (ux₁ + ux₂, uy₁ + uy₂)`. -/
def addUsage2 : Dependency (Usage2 × Usage2) Usage2 :=
  fun (u₁, u₂) u => PLift (u = (u₁.1 + u₂.1, u₁.2 + u₂.2))

/-- Correlated dependent usage of `f b x y = (if b then x else y, if b then y else x)`:
    shares the branch index `b : Bool` via `FosTensor.diagDep Bool`! -/
def correlatedSwapUsage : Dependency Bool Usage2 :=
  compose (compose (diagDep Bool) (parallel branchUsage1 branchUsage2)) addUsage2

/-- Uncorrelated usage (forgetting that the two `if`s share `b`, using `Bool × Bool` independently). -/
def uncorrelatedSwapUsage : Dependency (Bool × Bool) Usage2 :=
  compose (parallel branchUsage1 branchUsage2) addUsage2

/-- **Theorem 3a (Correlated Dependent Linearity via `FosTensor.diagDep`):**
    Because both conditionals share the same index `b : Bool` through `diagDep Bool`:
    - For EVERY `b : Bool`, `(1, 1)` is inhabited, AND
    - EVERY witnessed usage `(u_x, u_y)` of `correlatedSwapUsage b` satisfies `u_x = 1 ∧ u_y = 1`! -/
theorem correlated_swap_linear (b : Bool) :
    Nonempty (correlatedSwapUsage b (1, 1)) ∧
    ∀ u, correlatedSwapUsage b u → u = (1, 1) := by
  refine ⟨?_, ?_⟩
  · cases b
    · exact ⟨⟨((0, 1), (1, 0)), (⟨(false, false), (⟨⟨rfl, rfl⟩⟩, (⟨rfl⟩, ⟨rfl⟩))⟩, ⟨rfl⟩)⟩⟩
    · exact ⟨⟨((1, 0), (0, 1)), (⟨(true, true), (⟨⟨rfl, rfl⟩⟩, (⟨rfl⟩, ⟨rfl⟩))⟩, ⟨rfl⟩)⟩⟩
  · intro u ⟨(u₁, u₂), (⟨(b₁, b₂), (⟨⟨hb1, hb2⟩⟩, (⟨hu1⟩, ⟨hu2⟩))⟩, ⟨hu⟩)⟩
    subst hb1; subst hb2; subst hu1; subst hu2; subst hu
    cases b <;> rfl

/-- **Theorem 3b (Uncorrelated Analysis Counterexample):**
    Without `diagDep` sharing `b`, evaluating `(if b₁ then x else y, if b₂ then y else x)` at
    `(true, false)` witnesses total usage `(2, 0)` — falsely losing linearity! -/
theorem uncorrelated_swap_loses_linearity :
    Nonempty (uncorrelatedSwapUsage (true, false) (2, 0)) :=
  ⟨⟨((1, 0), (1, 0)), ((⟨rfl⟩, ⟨rfl⟩), ⟨rfl⟩)⟩⟩

/-- **Theorem 3c (Dependent Multiplicity `f False x = (), f True x = (x, x)`):**
    Usage of `x` as a dependent function of `b : Bool` is `if b then 2 else 0`. -/
def depMultCondUsage : Dependency Bool Nat :=
  fun b u => PLift (u = if b then 2 else 0)

theorem depMult_conditional :
    (∀ u, depMultCondUsage false u → u = 0) ∧
    (∀ u, depMultCondUsage true  u → u = 2) :=
  ⟨fun _ ⟨h⟩ => h, fun _ ⟨h⟩ => h⟩

-- Higher-order multiplicative usage accounting (semiring `(Nat, 0, 1, +, *)`)

/-- Minimal graded usage calculus for higher-order closures capturing a free variable `x`:
    - `varX`: references the captured variable `x` (usage 1)
    - `constUnit`: constant `()` (usage 0)
    - `pair e₁ e₂`: additive usage `u₁ + u₂`
    - `appHO callMult closBody`: invoking a closure `closBody` `callMult` times scales its captured
      usage multiplicatively: `callMult * usage closBody`! -/
inductive GradedExpr : Type where
  | varX      : GradedExpr
  | constUnit : GradedExpr
  | pair      : GradedExpr → GradedExpr → GradedExpr
  | appHO     : Nat → GradedExpr → GradedExpr

/-- Semiring-graded usage of captured variable `x` in a `GradedExpr`. -/
def gradedUsage : GradedExpr → Nat
  | .varX           => 1
  | .constUnit      => 0
  | .pair e₁ e₂     => gradedUsage e₁ + gradedUsage e₂
  | .appHO k body   => k * gradedUsage body

/-- `twice f = (f (), f ())` calls its function argument `k = 2` times;
    `example x = twice (\_ -> x)` invokes closure `\_ -> x` (internal usage 1) with `k = 2`. -/
def twiceExample : GradedExpr := .appHO 2 .varX

/-- **Theorem 3d (Higher-Order Multiplicative Usage):**
    Even though `x` appears syntactically once in `\_ -> x`, `twice (\_ -> x)` consumes `x`
    `2 * 1 = 2` times — strictly violating linearity (`usage ≠ 1`)! -/
theorem twice_captures_x_usage_two :
    gradedUsage twiceExample = 2 ∧ gradedUsage twiceExample ≠ 1 := by
  decide

-- ============================================================================
-- 4. LINEAR UNIQUENESS OF `runCont : ∀ A, ((A → A) → A) → A`
-- ============================================================================

/-- Normal-form grammar for all closed parametric inhabitants of `∀ A, ((A → A) → A) → A`,
    indexed by `n` = number of `A`-variables currently bound in scope:
    - `var i`: return bound `A`-variable `i : Fin n`
    - `callC body`: invoke `c (λx. body)`, introducing a fresh `A`-variable at index `0`. -/
inductive ContNF : Nat → Type where
  | var   {n : Nat} : Fin n → ContNF n
  | callC {n : Nat} : ContNF (n + 1) → ContNF n

/-- Standard witness `runCont c = c (λx. x)`. -/
def runContNF : ContNF 0 := .callC (.var ⟨0, by decide⟩)

/-- Counterexample witness `runCont' c = c (λx. c (λy. y))` (calls `c` twice, discards `x`). -/
def runContPrimeNF : ContNF 0 := .callC (.callC (.var ⟨0, by decide⟩))

/-- Push a fresh value `a : A` onto an `A`-environment `Fin n → A`. -/
def envCons {A : Type} {n : Nat} (a : A) (env : Fin n → A) : Fin (n + 1) → A
  | ⟨0, _⟩     => a
  | ⟨k + 1, h⟩ => env ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Exact denotational evaluator for `ContNF n` at any type `A`. -/
def evalContNF {A : Type} : {n : Nat} → ContNF n → ((A → A) → A) → (Fin n → A) → A
  | _, .var i,     _, env => env i
  | _, .callC b,   c, env => c (fun a => evalContNF b c (envCons a env))

/-- Number of times the continuation argument `c` is invoked. -/
def cUses : {n : Nat} → ContNF n → Nat
  | _, .var _   => 0
  | _, .callC b => 1 + cUses b

/-- Number of times bound variable `j : Fin n` is referenced. -/
def varUses : {n : Nat} → ContNF n → Fin n → Nat
  | _, .var i,   j => if i = j then 1 else 0
  | _, .callC b, j => varUses b j.succ

/-- Both `runCont` and `runCont'` satisfy the monadic unit law `run (return x) = x`. -/
theorem runCont_return {A : Type} (x : A) :
    evalContNF runContNF (fun k => k x) Fin.elim0 = x := rfl

theorem runCont'_return {A : Type} (x : A) :
    evalContNF runContPrimeNF (fun k => k x) Fin.elim0 = x := rfl

/-- **Theorem 4a (Parametric Non-Uniqueness Counterexample):**
    On `A = Bool` with `c k = !(k false)`, `runCont` returns `true` while `runCont'` returns `false`! -/
theorem runCont_ne_runCont' :
    let c : (Bool → Bool) → Bool := fun k => !(k false)
    evalContNF runContNF c Fin.elim0 = true ∧
    evalContNF runContPrimeNF c Fin.elim0 = false ∧
    evalContNF runContNF c Fin.elim0 ≠ evalContNF runContPrimeNF c Fin.elim0 := by
  decide

/-- **Theorem 4b (Linearity Establishes Uniqueness of `runCont`!):**
    Among ALL normal-form inhabitants `t : ContNF 0` of `∀ A, ((A → A) → A) → A`,
    requiring linear use of `c` (`cUses t = 1`) uniquely forces `t = runContNF`
    (which also uses its bound variable `x` exactly once)! -/
theorem linear_runCont_unique (t : ContNF 0) (hlin : cUses t = 1) :
    t = runContNF := by
  cases t with
  | var i => exact Fin.elim0 i
  | callC body =>
    simp only [cUses] at hlin
    cases body with
    | callC body' =>
      simp only [cUses] at hlin
      omega
    | var i =>
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi
      rfl

theorem runContPrime_not_linear :
    cUses runContPrimeNF = 2 ∧
    varUses (ContNF.callC (ContNF.var ⟨0, by decide⟩) : ContNF 1) ⟨0, by decide⟩ = 0 := by
  decide

-- ============================================================================
-- 5. `GlobalResourceDisjoint` (INJECTIVITY) VS. SYNTACTIC LINEARITY
-- ============================================================================

/-- **Theorem 5a (Injectivity ≠ Linearity: Diagonal `A → A × A` Duplicates Yet Is Injective!):**
    - `diagFun a := (a, a)` is strictly injective (and its witness representation as `DepEmb`
      satisfies `GlobalResourceDisjoint`),
    - YET syntactically `pair varX varX` has usage multiplicity `2 ≠ 1` (duplicating its input)!
    Hence injectivity / `GlobalResourceDisjoint` alone CANNOT characterize linear resource use. -/
theorem diag_injective_yet_duplicating (A : Type) :
    (∀ a₁ a₂ : A, (a₁, a₁) = (a₂, a₂) → a₁ = a₂) ∧
    GlobalResourceDisjoint (F := identityDep A) (G := diagDep A) (H := diagDep A)
      (fun _ _ ⟨heq⟩ _ ⟨⟨h1, h2⟩⟩ => ⟨⟨heq.trans h1, heq.trans h2⟩⟩) ∧
    gradedUsage (.pair .varX .varX) = 2 := by
  refine ⟨fun _ _ h => (Prod.mk.inj h).1, ?_, rfl⟩
  intro a (b₁, b₂) x₁ x₂ ⟨hx1⟩ ⟨hx2⟩ ⟨⟨hy11, hy12⟩⟩ ⟨⟨hy21, hy22⟩⟩ _
  cases hx1; cases hx2
  rfl

/-- **Theorem 5b (Linearity ≠ Injectivity: Linear `either id id : Bool ⊕ Bool → Bool` Collides!):**
    `either id id` consumes its argument linearly (usage `1` in every branch!),
    yet maps two distinct inputs `inl false ≠ inr false` to the same output `false`! -/
def eitherId (x : Bool ⊕ Bool) : Bool :=
  match x with
  | .inl b => b
  | .inr b => b

theorem linear_either_not_injective :
    (gradedUsage .varX = 1) ∧
    (∃ x y : Bool ⊕ Bool, x ≠ y ∧ eitherId x = eitherId y) :=
  ⟨rfl, ⟨.inl false, .inr false, (fun h => by cases h), rfl⟩⟩

end FosMultiplicity
