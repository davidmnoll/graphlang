/-
  FosTensor.lean — Witness-Valued Tensor Contraction Semantics for Graphlang
  ==========================================================================
  Parallel experimental formalization (independent of the production kernel).
  Imports `FosOrder` and `FosCarry`, reusing core Lean 4.36 (`Lean.Order`).

  Core Model:
  - `Dependency A B := A → B → Type` (witness-bearing profunctors / spans / Type-valued matrices)
  - `compose`     : dependent summation `Σ b : B, f a b × g b c` (tensor contraction retaining witnesses)
  - `identityDep` : `PLift (a = b)` (Kronecker delta)
  - `parallel`    : `f a b × g c d` (tensor product / independent composition)
  - `alternative` : `Sum (f a b) (g a b)` (direct sum / coproduct)
  - `diagDep`     : diagonal/copy tensor `Δ : A → A × A` (shared occurrence)
  - `unitDep` / `counitDep` : compact-closed coevaluation/evaluation (scoped var intro & cancellation)
  - `partialContract`       : partial contraction (partial evaluation with free indices retained)

  Machine-checked results (zero `sorry`s):
  1. Bicategorical / monoidal laws up to witness-preserving `DepEquiv`:
     - `compose_assoc`, `compose_id_left`, `compose_id_right`
     - `parallel_compose_interchange` (functoriality of tensor product)
     - `snake_left` (compact-closed cancellation of scoped pair `unitDep` with `counitDep`)
  2. Distributivity over alternatives:
     - `parallel_alternative_left`, `parallel_alternative_right`
     - `compose_alternative_left`, `compose_alternative_right`
  3. Existential truncation recovers relational composition:
     - `trunc_compose`, `trunc_identity`, `trunc_parallel`, `trunc_alternative`
  4. Finite cardinality recovers natural-number matrix multiplication:
     - `compose_finCard_matMul`: `|compose f g i j| = ∑_b |f i b| · |g b j|`
     - `identityDep_finCard` (Kronecker δ), `parallel_finCard` (Kronecker product),
       `alternative_finCard` (entrywise sum)
  5. Complete witness-bearing functions:
     - `CompleteSection R := ∀ a : A, Σ b : B, R a b`
     - `completeSection_equiv_fun_with_proof`: `(∀ a, Σ b, R a b) ≃ Σ (φ : A → B), ∀ a, R a (φ a)`
     - `completeSection_compose` (closed under witness-retaining contraction)
     - `completeSection_finCard`: `|∏_{a : Fin m} ∑_{b : Fin k} R(a, b)| = ∏_a ∑_b |R(a, b)|`
  6. Carry/borrow reindexing preserves contraction coherently (`FosCarry` integration):
     - `compose_reindex_equiv`: contraction invariant under ANY bijection `e : Equiv B B'`
     - `compose_reindex_coherence_trans` & `compose_reindex_coherence_refl`
     - `compose_carryInsert_invariance`, `compose_carry_borrow_roundtrip`, `compose_commIso_invariance`
  7. Linear duality vs. Intuitionistic Heyting negation:
     - `dual_invol`: linear transpose `dual (dual f) = f` is strictly involutive and witness-preserving.
     - `doubleNegDep_intro`, `tripleNegDep_elim`, and COUNTEREXAMPLE `doubleNegDep_not_equiv_bool`:
       `¬¬(Bool)` is a subsingleton (size 1) whereas `Bool` has size 2 — Heyting `¬¬` destroys witness
       multiplicity and is NOT equivalent to `id` even on finite decidable types!
  8. Compatibility with `FosOrder` & ideal/chain limits:
     - `compose_mono_emb`, `compose_mono_trunc`, `parallel_mono_emb`, `alternative_mono_emb`
     - `hNegDep_antitone_trunc` (antitone, matching `FosOrder.H3.hNeg_antitone`)
     - `relComp_sup_left` / `relComp_sup_right` (Scott continuity of relational contraction in `ImplicationOrder`)
     - COUNTEREXAMPLE `solSpace_exists_inf_fails_nat`: for reverse-inclusion `SolSpace` over an
       infinite intermediate index `Nat`, descending-chain intersection does NOT commute with `∃ b : Nat`
       (contraction loses continuity over infinite indices under narrowing unless index domain is finite/compact!).
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry

namespace FosTensor

open Lean.Order
open FosOrder
open FosCarry

-- ============================================================================
-- 0. CORE DEFINITIONS (WITNESS-VALUED TENSORS / DEPENDENCIES)
-- ============================================================================

/-- A witness-valued dependency (Type-valued matrix / profunctor) from input index `A` to output index `B`. -/
abbrev Dependency (A B : Type) := A → B → Type

/-- Tensor contraction (dependent summation): retains both intermediate index `b` and component witnesses. -/
def compose {A B C : Type} (f : Dependency A B) (g : Dependency B C) : Dependency A C :=
  fun a c => Σ b : B, f a b × g b c

/-- Identity dependency (Kronecker delta): witness of index equality `a = b`. -/
def identityDep (A : Type) : Dependency A A :=
  fun a b => PLift (a = b)

/-- Independent composition (tensor product): pairs of witnesses across independent indices. -/
def parallel {A B C D : Type} (f : Dependency A B) (g : Dependency C D) :
    Dependency (A × C) (B × D) :=
  fun (a, c) (b, d) => f a b × g c d

/-- Alternative / choice (direct sum / coproduct of witness spaces). -/
def alternative {A B : Type} (f g : Dependency A B) : Dependency A B :=
  fun a b => Sum (f a b) (g a b)

/-- Zero dependency (empty witness space, additive identity for `alternative`). -/
def zeroDep (A B : Type) : Dependency A B :=
  fun _ _ => PEmpty

/-- Shared occurrence (diagonal / copy tensor `Δ : A → A × A`). -/
def diagDep (A : Type) : Dependency A (A × A) :=
  fun a (b₁, b₂) => PLift (a = b₁ ∧ a = b₂)

/-- Codiagonal / equality merge tensor (`∇ : A × A → A`). -/
def codiagDep (A : Type) : Dependency (A × A) A :=
  fun (a₁, a₂) b => PLift (a₁ = b ∧ a₂ = b)

/-- Scoped variable introduction (`0 → -A + A`): compact-closed coevaluation creating a shared free index. -/
def unitDep (A : Type) : Dependency Unit (A × A) :=
  fun _ (a₁, a₂) => PLift (a₁ = a₂)

/-- Dependency cancellation (`-A + A → 0`): compact-closed evaluation contracting matching indices. -/
def counitDep (A : Type) : Dependency (A × A) Unit :=
  fun (a₁, a₂) _ => PLift (a₁ = a₂)

/-- Partial evaluation = partial contraction over a single shared index `B`, retaining free indices `A, C, D, E`. -/
def partialContract {A B C D E : Type}
    (f : Dependency A (B × C)) (g : Dependency (B × D) E) :
    Dependency (A × D) (C × E) :=
  fun (a, d) (c, e) => Σ b : B, f a (b, c) × g (b, d) e

/-- Pointwise witness-preserving equivalence (2-isomorphism in the bicategory of `Dependency`s). -/
abbrev DepEquiv {A B : Type} (f g : Dependency A B) : Type :=
  ∀ a b, Equiv (f a b) (g a b)

namespace DepEquiv

def refl {A B : Type} (f : Dependency A B) : DepEquiv f f :=
  fun a b => Equiv.refl (f a b)

def symm {A B : Type} {f g : Dependency A B} (e : DepEquiv f g) : DepEquiv g f :=
  fun a b => (e a b).symm

def trans {A B : Type} {f g h : Dependency A B} (e₁ : DepEquiv f g) (e₂ : DepEquiv g h) :
    DepEquiv f h :=
  fun a b => (e₁ a b).trans (e₂ a b)

end DepEquiv

-- ============================================================================
-- 1. ASSOCIATIVITY, IDENTITY, INTERCHANGE, & COMPACT-CLOSED SNAKE IDENTITY
-- ============================================================================

/-- **Theorem 1a:** Associativity of witness-valued tensor contraction up to `DepEquiv`. -/
def compose_assoc {A B C D : Type}
    (f : Dependency A B) (g : Dependency B C) (h : Dependency C D) :
    DepEquiv (compose (compose f g) h) (compose f (compose g h)) :=
  fun _ _ =>
    { toFun := fun ⟨c, ⟨⟨b, ⟨fab, gbc⟩⟩, hcd⟩⟩ => ⟨b, ⟨fab, ⟨c, ⟨gbc, hcd⟩⟩⟩⟩
      invFun := fun ⟨b, ⟨fab, ⟨c, ⟨gbc, hcd⟩⟩⟩⟩ => ⟨c, ⟨⟨b, ⟨fab, gbc⟩⟩, hcd⟩⟩
      left_inv := fun ⟨_, ⟨⟨_, ⟨_, _⟩⟩, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩ => rfl }

/-- **Theorem 1b:** Left identity law `identityDep A ; f ≃ f`. -/
def compose_id_left {A B : Type} (f : Dependency A B) :
    DepEquiv (compose (identityDep A) f) f :=
  fun a b =>
    { toFun := fun ⟨a', ⟨⟨heq⟩, fa'b⟩⟩ => heq ▸ fa'b
      invFun := fun fab => ⟨a, ⟨⟨rfl⟩, fab⟩⟩
      left_inv := fun ⟨a', ⟨⟨heq⟩, fa'b⟩⟩ => by cases heq; rfl
      right_inv := fun _ => rfl }

/-- **Theorem 1c:** Right identity law `f ; identityDep B ≃ f`. -/
def compose_id_right {A B : Type} (f : Dependency A B) :
    DepEquiv (compose f (identityDep B)) f :=
  fun a b =>
    { toFun := fun ⟨b', ⟨fab', ⟨heq⟩⟩⟩ => heq ▸ fab'
      invFun := fun fab => ⟨b, ⟨fab, ⟨rfl⟩⟩⟩
      left_inv := fun ⟨b', ⟨fab', ⟨heq⟩⟩⟩ => by cases heq; rfl
      right_inv := fun _ => rfl }

/-- **Theorem 1d (Monoidal Interchange Law):**
    Parallel tensor product commutes with sequential contraction up to witness-preserving equivalence. -/
def parallel_compose_interchange {A B C D E F : Type}
    (f₁ : Dependency A B) (f₂ : Dependency B C)
    (g₁ : Dependency D E) (g₂ : Dependency E F) :
    DepEquiv (compose (parallel f₁ g₁) (parallel f₂ g₂))
             (parallel (compose f₁ f₂) (compose g₁ g₂)) :=
  fun _ _ =>
    { toFun := fun ⟨(b, e), ⟨⟨fab, gde⟩, ⟨fbc, gef⟩⟩⟩ => ⟨⟨b, ⟨fab, fbc⟩⟩, ⟨e, ⟨gde, gef⟩⟩⟩
      invFun := fun ⟨⟨b, ⟨fab, fbc⟩⟩, ⟨e, ⟨gde, gef⟩⟩⟩ => ⟨(b, e), ⟨⟨fab, gde⟩, ⟨fbc, gef⟩⟩⟩
      left_inv := fun ⟨(_, _), ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }

/-- **Theorem 1e (Compact-Closed Snake Identity):**
    Introducing a scoped variable pair (`unitDep : Unit → A × A`) and contracting one side with
    `counitDep : A × A → Unit` recovers `identityDep A` up to witness-preserving equivalence! -/
def snake_left (A : Type) :
    DepEquiv
      (fun a₁ a₂ =>
        Σ x : A × (A × A),
          (identityDep A a₁ x.1 × unitDep A () x.2) ×
          (counitDep A (x.1, x.2.1) () × identityDep A x.2.2 a₂))
      (identityDep A) :=
  fun a₁ a₂ =>
    { toFun := fun ⟨(_, (_, _)), ⟨⟨⟨h1⟩, ⟨h2⟩⟩, ⟨⟨h3⟩, ⟨h4⟩⟩⟩⟩ =>
        ⟨h1.trans (h3.trans (h2.trans h4))⟩
      invFun := fun ⟨h⟩ =>
        ⟨(a₁, (a₁, a₁)), ⟨⟨⟨rfl⟩, ⟨rfl⟩⟩, ⟨⟨rfl⟩, ⟨h⟩⟩⟩⟩
      left_inv := fun ⟨(x1, (x2, x3)), ⟨⟨⟨h1⟩, ⟨h2⟩⟩, ⟨⟨h3⟩, ⟨h4⟩⟩⟩⟩ => by
        cases h1; cases h3; cases h2; cases h4; rfl
      right_inv := fun ⟨h⟩ => by cases h; rfl }

/-- Full contraction is the special case of `partialContract` when outer free indices `C = D = Unit`. -/
def partialContract_full_equiv {A B E : Type}
    (f : Dependency A B) (g : Dependency B E) :
    DepEquiv
      (fun a e => partialContract (fun a (b, _) => f a b) (fun (b, _) e => g b e) (a, ()) ((), e))
      (compose f g) :=
  fun _ _ => Equiv.refl _

-- ============================================================================
-- 2. DISTRIBUTIVITY OF PARALLEL & SEQUENTIAL COMPOSITION OVER ALTERNATIVES
-- ============================================================================

/-- **Theorem 2a:** Left distributivity `(f₁ ⊕ f₂) ⊗ g ≃ (f₁ ⊗ g) ⊕ (f₂ ⊗ g)`. -/
def parallel_alternative_left {A B C D : Type}
    (f₁ f₂ : Dependency A B) (g : Dependency C D) :
    DepEquiv (parallel (alternative f₁ f₂) g)
             (alternative (parallel f₁ g) (parallel f₂ g)) :=
  fun _ _ =>
    { toFun
        | (.inl w₁, wg) => .inl (w₁, wg)
        | (.inr w₂, wg) => .inr (w₂, wg)
      invFun
        | .inl (w₁, wg) => (.inl w₁, wg)
        | .inr (w₂, wg) => (.inr w₂, wg)
      left_inv
        | (.inl _, _) => rfl
        | (.inr _, _) => rfl
      right_inv
        | .inl (_, _) => rfl
        | .inr (_, _) => rfl }

/-- **Theorem 2b:** Right distributivity `f ⊗ (g₁ ⊕ g₂) ≃ (f ⊗ g₁) ⊕ (f ⊗ g₂)`. -/
def parallel_alternative_right {A B C D : Type}
    (f : Dependency A B) (g₁ g₂ : Dependency C D) :
    DepEquiv (parallel f (alternative g₁ g₂))
             (alternative (parallel f g₁) (parallel f g₂)) :=
  fun _ _ =>
    { toFun
        | (wf, .inl w₁) => .inl (wf, w₁)
        | (wf, .inr w₂) => .inr (wf, w₂)
      invFun
        | .inl (wf, w₁) => (wf, .inl w₁)
        | .inr (wf, w₂) => (wf, .inr w₂)
      left_inv
        | (_, .inl _) => rfl
        | (_, .inr _) => rfl
      right_inv
        | .inl (_, _) => rfl
        | .inr (_, _) => rfl }

/-- **Theorem 2c:** Left distributivity of contraction over alternatives `(f₁ ⊕ f₂) ; g ≃ (f₁ ; g) ⊕ (f₂ ; g)`. -/
def compose_alternative_left {A B C : Type}
    (f₁ f₂ : Dependency A B) (g : Dependency B C) :
    DepEquiv (compose (alternative f₁ f₂) g)
             (alternative (compose f₁ g) (compose f₂ g)) :=
  fun _ _ =>
    { toFun
        | ⟨b, (.inl w₁, wg)⟩ => .inl ⟨b, (w₁, wg)⟩
        | ⟨b, (.inr w₂, wg)⟩ => .inr ⟨b, (w₂, wg)⟩
      invFun
        | .inl ⟨b, (w₁, wg)⟩ => ⟨b, (.inl w₁, wg)⟩
        | .inr ⟨b, (w₂, wg)⟩ => ⟨b, (.inr w₂, wg)⟩
      left_inv
        | ⟨_, (.inl _, _)⟩ => rfl
        | ⟨_, (.inr _, _)⟩ => rfl
      right_inv
        | .inl ⟨_, (_, _)⟩ => rfl
        | .inr ⟨_, (_, _)⟩ => rfl }

/-- **Theorem 2d:** Right distributivity of contraction over alternatives `f ; (g₁ ⊕ g₂) ≃ (f ; g₁) ⊕ (f ; g₂)`. -/
def compose_alternative_right {A B C : Type}
    (f : Dependency A B) (g₁ g₂ : Dependency B C) :
    DepEquiv (compose f (alternative g₁ g₂))
             (alternative (compose f g₁) (compose f g₂)) :=
  fun _ _ =>
    { toFun
        | ⟨b, (wf, .inl w₁)⟩ => .inl ⟨b, (wf, w₁)⟩
        | ⟨b, (wf, .inr w₂)⟩ => .inr ⟨b, (wf, w₂)⟩
      invFun
        | .inl ⟨b, (wf, w₁)⟩ => ⟨b, (wf, .inl w₁)⟩
        | .inr ⟨b, (wf, w₂)⟩ => ⟨b, (wf, .inr w₂)⟩
      left_inv
        | ⟨_, (_, .inl _)⟩ => rfl
        | ⟨_, (_, .inr _)⟩ => rfl
      right_inv
        | .inl ⟨_, (_, _)⟩ => rfl
        | .inr ⟨_, (_, _)⟩ => rfl }

-- ============================================================================
-- 3. EXISTENTIAL TRUNCATION RECOVERS RELATIONAL COMPOSITION
-- ============================================================================

/-- Propositional (existential) truncation of a witness-valued dependency to a binary relation. -/
def trunc {A B : Type} (f : Dependency A B) : A → B → Prop :=
  fun a b => Nonempty (f a b)

/-- Ordinary relational composition. -/
def relComp {A B C : Type} (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b : B, R a b ∧ S b c

/-- **Theorem 3a:** Existential truncation turns tensor contraction into relational composition. -/
theorem trunc_compose {A B C : Type} (f : Dependency A B) (g : Dependency B C) (a : A) (c : C) :
    trunc (compose f g) a c ↔ relComp (trunc f) (trunc g) a c :=
  ⟨fun ⟨⟨b, ⟨fab, gbc⟩⟩⟩ => ⟨b, ⟨fab⟩, ⟨gbc⟩⟩,
   fun ⟨b, ⟨fab⟩, ⟨gbc⟩⟩ => ⟨⟨b, ⟨fab, gbc⟩⟩⟩⟩

theorem trunc_identity {A : Type} (a b : A) :
    trunc (identityDep A) a b ↔ a = b :=
  ⟨fun ⟨⟨h⟩⟩ => h, fun h => ⟨⟨h⟩⟩⟩

theorem trunc_parallel {A B C D : Type} (f : Dependency A B) (g : Dependency C D)
    (a : A) (c : C) (b : B) (d : D) :
    trunc (parallel f g) (a, c) (b, d) ↔ trunc f a b ∧ trunc g c d :=
  ⟨fun ⟨⟨fab, gcd⟩⟩ => ⟨⟨fab⟩, ⟨gcd⟩⟩,
   fun ⟨⟨fab⟩, ⟨gcd⟩⟩ => ⟨⟨fab, gcd⟩⟩⟩

theorem trunc_alternative {A B : Type} (f g : Dependency A B) (a : A) (b : B) :
    trunc (alternative f g) a b ↔ trunc f a b ∨ trunc g a b :=
  ⟨fun ⟨w⟩ => w.elim (fun w₁ => .inl ⟨w₁⟩) (fun w₂ => .inr ⟨w₂⟩),
   fun h => h.elim (fun ⟨w₁⟩ => ⟨.inl w₁⟩) (fun ⟨w₂⟩ => ⟨.inr w₂⟩)⟩

-- ============================================================================
-- 4. FINITE CARDINALITY RECOVERS NATURAL-NUMBER MATRIX MULTIPLICATION
-- ============================================================================

/-- Finite sum `∑_{b : Fin k} c(b)`. -/
def finSum : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, c => finSum k (fun i => c i.castSucc) + c (Fin.last k)

/-- Finite product `∏_{a : Fin m} c(a)`. -/
def finProd : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 1
  | m + 1, c => finProd m (fun i => c i.castSucc) * c (Fin.last m)

/-- Natural-number matrix multiplication `(M · N)_{i,j} = ∑_{b : Fin k} M_{i,b} · N_{b,j}`. -/
def matMul {m k n : Nat} (M : Fin m → Fin k → Nat) (N : Fin k → Fin n → Nat) :
    Fin m → Fin n → Nat :=
  fun i j => finSum k (fun b => M i b * N b j)

/-- Explicit bijection `Fin a ⊕ Fin b ≃ Fin (a + b)`. -/
def finSumEquiv (a b : Nat) : Equiv (Fin a ⊕ Fin b) (Fin (a + b)) where
  toFun
    | .inl i => ⟨i.val, by have := i.isLt; omega⟩
    | .inr j => ⟨a + j.val, by have := j.isLt; omega⟩
  invFun k :=
    if h : k.val < a then
      .inl ⟨k.val, h⟩
    else
      .inr ⟨k.val - a, by have := k.isLt; omega⟩
  left_inv
    | .inl i => by
        have hlt : i.val < a := i.isLt
        simp only [hlt, dite_true]
    | .inr j => by
        have hnot : ¬ (a + j.val < a) := by omega
        simp only [hnot, dite_false]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    by_cases h : k.val < a
    · simp only [h, dite_true]
    · simp only [h, dite_false]
      exact Fin.ext (by dsimp only; have := k.isLt; omega)

/-- Explicit bijection `Fin a × Fin b ≃ Fin (a * b)`. -/
def finProdEquiv (a b : Nat) : Equiv (Fin a × Fin b) (Fin (a * b)) where
  toFun := fun (i, j) =>
    ⟨i.val * b + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩
  invFun k :=
    (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ k.isLt)⟩,
     ⟨k.val % b, Nat.mod_lt _ (by
       cases b with
       | zero =>
         have hk := k.isLt; simp at hk
       | succ _ => exact Nat.zero_lt_succ _)⟩)
  left_inv := fun (i, j) => by
    have hbpos : 0 < b := by have := j.isLt; omega
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.val b

/-- Cardinality of disjoint union: `X ≃ Fin a, Y ≃ Fin b → (X ⊕ Y) ≃ Fin (a + b)`. -/
def finCard_sum {X Y : Type} {a b : Nat} (eX : Equiv X (Fin a)) (eY : Equiv Y (Fin b)) :
    Equiv (X ⊕ Y) (Fin (a + b)) :=
  (Equiv.sumCongr eX eY).trans (finSumEquiv a b)

/-- Cardinality of product: `X ≃ Fin a, Y ≃ Fin b → (X × Y) ≃ Fin (a * b)`. -/
def finCard_prod {X Y : Type} {a b : Nat} (eX : Equiv X (Fin a)) (eY : Equiv Y (Fin b)) :
    Equiv (X × Y) (Fin (a * b)) :=
  { toFun := fun (x, y) => (finProdEquiv a b).toFun (eX.toFun x, eY.toFun y)
    invFun := fun k =>
      (eX.invFun ((finProdEquiv a b).invFun k).1, eY.invFun ((finProdEquiv a b).invFun k).2)
    left_inv := fun (x, y) => by
      dsimp only
      rw [(finProdEquiv a b).left_inv]
      simp [eX.left_inv, eY.left_inv]
    right_inv := fun k => by
      dsimp only
      simp only [eX.right_inv, eY.right_inv]
      exact (finProdEquiv a b).right_inv k }

/-- Cardinality of dependent sum `Σ b : Fin k, P b`: `|Σ b, P b| = ∑_b |P b|`. -/
def finCard_sigma : (k : Nat) → {P : Fin k → Type} → {c : Fin k → Nat} →
    (∀ b : Fin k, Equiv (P b) (Fin (c b))) →
    Equiv (Σ b : Fin k, P b) (Fin (finSum k c))
  | 0, _, _, _ =>
      { toFun := fun ⟨b, _⟩ => Fin.elim0 b
        invFun := Fin.elim0
        left_inv := fun ⟨b, _⟩ => Fin.elim0 b
        right_inv := fun i => Fin.elim0 i }
  | k + 1, P, c, hP =>
      let ih := finCard_sigma k (P := fun i => P i.castSucc) (c := fun i => c i.castSucc)
                  (fun i => hP i.castSucc)
      let split : Equiv (Σ b : Fin (k + 1), P b) ((Σ i : Fin k, P i.castSucc) ⊕ P (Fin.last k)) :=
        { toFun := fun ⟨b, pb⟩ =>
            if h : b.val < k then
              .inl ⟨⟨b.val, h⟩, by
                have heq : (⟨b.val, h⟩ : Fin k).castSucc = b := Fin.ext rfl
                exact heq.symm ▸ pb⟩
            else
              .inr (by
                have heq : Fin.last k = b := Fin.ext (by have := b.isLt; simp [Fin.last]; omega)
                exact heq.symm ▸ pb)
          invFun
            | .inl ⟨i, pi⟩ => ⟨i.castSucc, pi⟩
            | .inr plast => ⟨Fin.last k, plast⟩
          left_inv := fun ⟨b, pb⟩ => by
            dsimp only
            by_cases h : b.val < k
            · simp only [h, dite_true]
              have heq : (⟨b.val, h⟩ : Fin k).castSucc = b := Fin.ext rfl
              cases heq
              rfl
            · simp only [h, dite_false]
              have heq : Fin.last k = b := Fin.ext (by have := b.isLt; simp [Fin.last]; omega)
              cases heq
              rfl
          right_inv
            | .inl ⟨i, pi⟩ => by
                have hlt : i.castSucc.val < k := i.isLt
                simp only [hlt, dite_true]
                cases i; rfl
            | .inr plast => by
                have hnot : ¬ ((Fin.last k).val < k) := by simp [Fin.last]
                simp only [hnot, dite_false] }
      split.trans (finCard_sum ih (hP (Fin.last k)))

/-- Cardinality of dependent product `∀ a : Fin m, Q a`: `|∏ a, Q a| = ∏_a |Q a|`. -/
def finCard_pi : (m : Nat) → {Q : Fin m → Type} → {c : Fin m → Nat} →
    (∀ a : Fin m, Equiv (Q a) (Fin (c a))) →
    Equiv (∀ a : Fin m, Q a) (Fin (finProd m c))
  | 0, _, _, _ =>
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ a => Fin.elim0 a
        left_inv := fun f => funext fun a => Fin.elim0 a
        right_inv := fun ⟨v, hv⟩ => by
          dsimp only [finProd] at hv
          exact Fin.ext (by dsimp only; omega) }
  | m + 1, Q, c, hQ =>
      let ih := finCard_pi m (Q := fun i => Q i.castSucc) (c := fun i => c i.castSucc)
                  (fun i => hQ i.castSucc)
      let split : Equiv (∀ a : Fin (m + 1), Q a) ((∀ i : Fin m, Q i.castSucc) × Q (Fin.last m)) :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
          invFun := fun (g, qlast) a =>
            if h : a.val < m then
              have heq : (⟨a.val, h⟩ : Fin m).castSucc = a := Fin.ext rfl
              heq ▸ g ⟨a.val, h⟩
            else
              have heq : Fin.last m = a := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
              heq ▸ qlast
          left_inv := fun f => by
            funext a
            dsimp only
            by_cases h : a.val < m
            · simp only [h, dite_true]
              have heq : (⟨a.val, h⟩ : Fin m).castSucc = a := Fin.ext rfl
              cases heq
              rfl
            · simp only [h, dite_false]
              have heq : Fin.last m = a := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
              cases heq
              rfl
          right_inv := fun (g, qlast) => by
            apply Prod.ext
            · funext i
              have hlt : i.castSucc.val < m := i.isLt
              simp only [hlt, dite_true]
              cases i; rfl
            · have hnot : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
              simp only [hnot, dite_false] }
      split.trans (finCard_prod ih (hQ (Fin.last m)))

/-- **Theorem 4a (Matrix Multiplication Decategorification):**
    Finite witness-valued tensor contraction recovers ordinary natural-number matrix multiplication:
    `compose f g i j ≃ Fin (∑_b M(i, b) * N(b, j))`! -/
def compose_finCard_matMul {m k n : Nat}
    {f : Dependency (Fin m) (Fin k)} {g : Dependency (Fin k) (Fin n)}
    {M : Fin m → Fin k → Nat} {N : Fin k → Fin n → Nat}
    (hf : ∀ i b, Equiv (f i b) (Fin (M i b)))
    (hg : ∀ b j, Equiv (g b j) (Fin (N b j)))
    (i : Fin m) (j : Fin n) :
    Equiv (compose f g i j) (Fin (matMul M N i j)) :=
  finCard_sigma k (fun b => finCard_prod (hf i b) (hg b j))

/-- **Theorem 4b:** `identityDep (Fin n)` decategorifies to the Kronecker delta matrix `δ_{i,j}`. -/
def identityDep_finCard (n : Nat) (i j : Fin n) :
    Equiv (identityDep (Fin n) i j) (Fin (if i = j then 1 else 0)) := by
  by_cases h : i = j
  · simp only [h, ite_true]
    exact
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ⟨rfl⟩
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun ⟨v, hv⟩ => Fin.ext (by omega) }
  · simp only [h, ite_false]
    exact
      { toFun := fun ⟨heq⟩ => absurd heq h
        invFun := Fin.elim0
        left_inv := fun ⟨heq⟩ => absurd heq h
        right_inv := fun x => Fin.elim0 x }

/-- **Theorem 4c:** `parallel` decategorifies to the Kronecker / tensor product of matrices. -/
def parallel_finCard {A B C D : Type}
    {f : Dependency A B} {g : Dependency C D}
    {M : A → B → Nat} {N : C → D → Nat}
    (hf : ∀ a b, Equiv (f a b) (Fin (M a b)))
    (hg : ∀ c d, Equiv (g c d) (Fin (N c d)))
    (ac : A × C) (bd : B × D) :
    Equiv (parallel f g ac bd) (Fin (M ac.1 bd.1 * N ac.2 bd.2)) :=
  finCard_prod (hf ac.1 bd.1) (hg ac.2 bd.2)

/-- **Theorem 4d:** `alternative` decategorifies to entrywise matrix addition. -/
def alternative_finCard {A B : Type}
    {f g : Dependency A B} {M N : A → B → Nat}
    (hf : ∀ a b, Equiv (f a b) (Fin (M a b)))
    (hg : ∀ a b, Equiv (g a b) (Fin (N a b)))
    (a : A) (b : B) :
    Equiv (alternative f g a b) (Fin (M a b + N a b)) :=
  finCard_sum (hf a b) (hg a b)

-- ============================================================================
-- 5. COMPLETE WITNESS-BEARING FUNCTIONS `∏_{a : A} ∑_{b : B} R(a, b)`
-- ============================================================================

/-- Complete witness-bearing functions satisfying a dependency relation `R`:
    for every input `a : A`, supplies an output `b : B` together with a proof/witness `R a b`. -/
abbrev CompleteSection {A B : Type} (R : Dependency A B) : Type :=
  ∀ a : A, Σ b : B, R a b

/-- **Theorem 5a (Type-Theoretic Choice Equivalence):**
    `∏_{a : A} ∑_{b : B} R(a, b)` is canonically equivalent to a total function `φ : A → B`
    paired with pointwise witnesses `∀ a, R a (φ a)`. -/
def completeSection_equiv_fun_with_proof {A B : Type} (R : Dependency A B) :
    Equiv (CompleteSection R) (Σ φ : A → B, ∀ a : A, R a (φ a)) where
  toFun s := ⟨fun a => (s a).1, fun a => (s a).2⟩
  invFun := fun ⟨φ, hφ⟩ a => ⟨φ a, hφ a⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- **Theorem 5b:** Complete sections compose cleanly under witness-retaining contraction. -/
def completeSection_compose {A B C : Type} {R : Dependency A B} {S : Dependency B C}
    (s₁ : CompleteSection R) (s₂ : CompleteSection S) :
    CompleteSection (compose R S) :=
  fun a =>
    let ⟨b, rab⟩ := s₁ a
    let ⟨c, sbc⟩ := s₂ b
    ⟨c, ⟨b, (rab, sbc)⟩⟩

/-- **Theorem 5c (Cardinality of Complete Witness-Bearing Functions):**
    For finite `A = Fin m`, `B = Fin k`, `|∏_{a : A} ∑_{b : B} R(a, b)| = ∏_a ∑_b |R(a, b)|`! -/
def completeSection_finCard {m k : Nat} {R : Dependency (Fin m) (Fin k)}
    {M : Fin m → Fin k → Nat}
    (hR : ∀ a b, Equiv (R a b) (Fin (M a b))) :
    Equiv (CompleteSection R) (Fin (finProd m (fun a => finSum k (fun b => M a b)))) :=
  finCard_pi m (fun a => finCard_sigma k (fun b => hR a b))

-- ============================================================================
-- 6. CARRY/BORROW REINDEXING PRESERVES CONTRACTION COHERENTLY (`FosCarry`)
-- ============================================================================

/-- Transport a dependency's output index along a bijection `e : Equiv B B'`. -/
abbrev reindexR {A B B' : Type} (f : Dependency A B) (e : Equiv B B') : Dependency A B' :=
  fun a b' => f a (e.invFun b')

/-- Transport a dependency's input index along a bijection `e : Equiv B B'`. -/
abbrev reindexL {B B' C : Type} (e : Equiv B B') (g : Dependency B C) : Dependency B' C :=
  fun b' c => g (e.invFun b') c

private theorem sigma_cast_pair {B : Type} (P Q : B → Type) {b₁ b₂ : B} (h : b₁ = b₂)
    (p : P b₁) (q : Q b₁) :
    (⟨b₂, (Eq.ndrec p h, Eq.ndrec q h)⟩ : Σ b : B, P b × Q b) = ⟨b₁, (p, q)⟩ := by
  subst h; rfl

/-- **Theorem 6a (Contraction Invariance Under Index Reparameterization):**
    Reparameterizing the contracted intermediate index along ANY bijection `e : B ≃ B'`
    preserves contraction up to canonical witness-preserving equivalence! -/
def compose_reindex_equiv {A B B' C : Type}
    (f : Dependency A B) (g : Dependency B C) (e : Equiv B B') :
    DepEquiv (compose (reindexR f e) (reindexL e g)) (compose f g) :=
  fun a c =>
    { toFun := fun ⟨b', ⟨fab', gb'c⟩⟩ => ⟨e.invFun b', ⟨fab', gb'c⟩⟩
      invFun := fun ⟨b, ⟨fab, gbc⟩⟩ =>
        ⟨e.toFun b, ⟨Eq.ndrec (motive := fun x => f a x) fab (e.left_inv b).symm,
                     Eq.ndrec (motive := fun x => g x c) gbc (e.left_inv b).symm⟩⟩
      left_inv := fun ⟨b', ⟨fab', gb'c⟩⟩ => by
        dsimp only
        refine Sigma.ext (e.right_inv b') ?_
        have haux : ∀ (x y : B') (hxy : x = y) (hl : e.invFun x = e.invFun y)
            (u : f a (e.invFun y)) (v : g (e.invFun y) c),
            HEq (⟨Eq.ndrec (motive := fun z => f a z) u hl.symm,
                  Eq.ndrec (motive := fun z => g z c) v hl.symm⟩ : f a (e.invFun x) × g (e.invFun x) c)
                (⟨u, v⟩ : f a (e.invFun y) × g (e.invFun y) c) := by
          intro x y hxy _ u v
          subst hxy
          rfl
        exact haux (e.toFun (e.invFun b')) b' (e.right_inv b') (e.left_inv (e.invFun b')) fab' gb'c
      right_inv := fun ⟨b, ⟨fab, gbc⟩⟩ => by
        dsimp only
        exact sigma_cast_pair (f a) (fun x => g x c) (e.left_inv b).symm fab gbc }

/-- **Theorem 6b (Identity Coherence):** Reindexing along `Equiv.refl` induces the identity witness map. -/
theorem compose_reindex_coherence_refl {A B C : Type}
    (f : Dependency A B) (g : Dependency B C) :
    compose_reindex_equiv f g (Equiv.refl B) = DepEquiv.refl (compose f g) := by
  funext a c
  apply Equiv.ext
  intro ⟨b, ⟨fab, gbc⟩⟩
  rfl

/-- **Theorem 6c (Composition Coherence):**
    Successive index reparameterizations `e₁ : B ≃ B'` and `e₂ : B' ≃ B''` transport contraction
    witnesses identically to a single reparameterization along `e₁.trans e₂`! -/
theorem compose_reindex_coherence_trans {A B B' B'' C : Type}
    (f : Dependency A B) (g : Dependency B C)
    (e₁ : Equiv B B') (e₂ : Equiv B' B'') (a : A) (c : C) :
    ((compose_reindex_equiv (reindexR f e₁) (reindexL e₁ g) e₂ a c).trans
      (compose_reindex_equiv f g e₁ a c))
    =
    compose_reindex_equiv f g (e₁.trans e₂) a c := by
  apply Equiv.ext
  intro ⟨b'', ⟨fab'', gb''c⟩⟩
  rfl

/-- **Theorem 6d (Carry Insertion Contraction Invariance):**
    Reindexing a contracted `WAddr n ⊕ Unit` index via `FosCarry.carryInsertEquiv n` to `WAddr (n + 1)`
    preserves tensor contraction with explicit witness transport! -/
def compose_carryInsert_invariance {A C : Type} (n : Nat)
    (f : Dependency A (WAddr n ⊕ Unit)) (g : Dependency (WAddr n ⊕ Unit) C) :
    DepEquiv (compose (reindexR f (carryInsertEquiv n)) (reindexL (carryInsertEquiv n) g))
             (compose f g) :=
  compose_reindex_equiv f g (carryInsertEquiv n)

/-- **Theorem 6e (Carry-Then-Borrow Roundtrip Coherence):**
    Reindexing via carry insertion and then borrowing back transports every contraction witness
    back to the exact same intermediate index and component proofs (matching `Equiv.refl`)! -/
theorem compose_carry_borrow_roundtrip {A C : Type} (n : Nat)
    (f : Dependency A (WAddr n ⊕ Unit)) (g : Dependency (WAddr n ⊕ Unit) C) (a : A) (c : C)
    (w : compose f g a c) :
    (compose_reindex_equiv f g (carryInsertEquiv n) a c).toFun
      ((compose_reindex_equiv
          (reindexR f (carryInsertEquiv n))
          (reindexL (carryInsertEquiv n) g)
          (carryInsertEquiv n).symm a c).toFun
        ((compose_reindex_equiv
            (reindexR f (carryInsertEquiv n))
            (reindexL (carryInsertEquiv n) g)
            (carryInsertEquiv n).symm a c).invFun
          ((compose_reindex_equiv f g (carryInsertEquiv n) a c).invFun w)))
    = w := by
  rw [(compose_reindex_equiv _ _ (carryInsertEquiv n).symm a c).right_inv,
      (compose_reindex_equiv f g (carryInsertEquiv n) a c).right_inv]

/-- **Theorem 6f (Symmetric Braiding Contraction Invariance):**
    Reindexing a contracted `WAddr (m + n)` index via `FosCarry.commIso m n` preserves contraction! -/
def compose_commIso_invariance {A C : Type} (m n : Nat)
    (f : Dependency A (WAddr (m + n))) (g : Dependency (WAddr (m + n)) C) :
    DepEquiv (compose (reindexR f (commIso m n)) (reindexL (commIso m n) g))
             (compose f g) :=
  compose_reindex_equiv f g (commIso m n)

-- ============================================================================
-- 7. LINEAR DUALITY (INVOLUTIVE TRANSPOSE) VS. INTUITIONISTIC HEYTING NEGATION
-- ============================================================================

/-- Linear duality (tensor transpose / swapping input and output polarities). -/
def dual {A B : Type} (f : Dependency A B) : Dependency B A :=
  fun b a => f a b

/-- **Theorem 7a:** Linear duality is STRICTLY involutive and witness-preserving. -/
theorem dual_invol {A B : Type} (f : Dependency A B) : dual (dual f) = f := rfl

/-- Linear duality reverses contraction order up to witness-preserving equivalence. -/
def dual_compose {A B C : Type} (f : Dependency A B) (g : Dependency B C) :
    DepEquiv (dual (compose f g)) (compose (dual g) (dual f)) :=
  fun _ _ =>
    { toFun := fun ⟨b, ⟨fab, gbc⟩⟩ => ⟨b, ⟨gbc, fab⟩⟩
      invFun := fun ⟨b, ⟨gbc, fab⟩⟩ => ⟨b, ⟨fab, gbc⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }

/-- Intuitionistic Heyting negation on witness-valued dependencies: `¬f(a, b) := f(a, b) → ∅`. -/
def hNegDep {A B : Type} (f : Dependency A B) : Dependency A B :=
  fun a b => f a b → PEmpty

/-- `A → ¬¬A` is always constructively inhabited (continuation passing). -/
def doubleNegDep_intro {A B : Type} {f : Dependency A B} {a : A} {b : B}
    (w : f a b) : hNegDep (hNegDep f) a b :=
  fun k => k w

/-- `¬¬¬A → ¬A` is always constructively inhabited. -/
def tripleNegDep_elim {A B : Type} {f : Dependency A B} {a : A} {b : B}
    (w : hNegDep (hNegDep (hNegDep f)) a b) : hNegDep f a b :=
  fun x => w (fun k => k x)

/-- **Theorem 7b (Proof-Relevant Separation of Heyting `¬¬` from Linear Duality):**
    Even on a finite decidable witness space `Bool` (size 2), `¬¬Bool = (Bool → ∅) → ∅` is a
    subsingleton (all inhabitants are equal, size ≤ 1), so NO witness-preserving equivalence
    `Bool ≃ ¬¬Bool` can exist — even classically! Heyting negation destroys witness multiplicity,
    whereas linear duality (`dual_invol`) preserves it exactly. -/
theorem doubleNegDep_not_equiv_bool :
    let f : Dependency Unit Unit := fun _ _ => Bool
    ¬ Nonempty (Equiv (f () ()) (hNegDep (hNegDep f) () ())) := by
  intro f
  rintro ⟨e⟩
  have hsub : ∀ p q : hNegDep (hNegDep f) () (), p = q := by
    intro p q
    funext k
    exact PEmpty.elim (p k)
  have heq : e.toFun false = e.toFun true := hsub _ _
  have hft : false = true := e.toFun_inj heq
  cases hft

-- ============================================================================
-- 8. COMPATIBILITY WITH `FosOrder`: MONOTONICITY, SCOTT CONTINUITY, & LIMITS
-- ============================================================================

/-- Witness-embedding morphism `f ↪ g` (pointwise injective witness transport). -/
structure DepEmb {A B : Type} (f g : Dependency A B) : Type where
  map : ∀ a b, f a b → g a b
  inj : ∀ a b x y, map a b x = map a b y → x = y

/-- **Theorem 8a:** Contraction `compose` is monotone in BOTH arguments under witnessed embeddings! -/
def compose_mono_emb {A B C : Type}
    {f₁ f₂ : Dependency A B} {g₁ g₂ : Dependency B C}
    (ef : DepEmb f₁ f₂) (eg : DepEmb g₁ g₂) :
    DepEmb (compose f₁ g₁) (compose f₂ g₂) where
  map a c := fun ⟨b, ⟨fab, gbc⟩⟩ => ⟨b, ⟨ef.map a b fab, eg.map b c gbc⟩⟩
  inj a c := by
    intro ⟨b₁, ⟨f1, g1⟩⟩ ⟨b₂, ⟨f2, g2⟩⟩ heq
    have hb : b₁ = b₂ := congrArg Sigma.fst heq
    subst hb
    have hp : (ef.map a b₁ f1, eg.map b₁ c g1) = (ef.map a b₁ f2, eg.map b₁ c g2) :=
      eq_of_heq (Sigma.mk.inj heq).2
    have hf := ef.inj a b₁ f1 f2 (Prod.mk.inj hp).1
    have hg := eg.inj b₁ c g1 g2 (Prod.mk.inj hp).2
    subst hf; subst hg; rfl

/-- Parallel composition is monotone under witnessed embeddings. -/
def parallel_mono_emb {A B C D : Type}
    {f₁ f₂ : Dependency A B} {g₁ g₂ : Dependency C D}
    (ef : DepEmb f₁ f₂) (eg : DepEmb g₁ g₂) :
    DepEmb (parallel f₁ g₁) (parallel f₂ g₂) where
  map _ _ := fun (wf, wg) => (ef.map _ _ wf, eg.map _ _ wg)
  inj _ _ := fun (f1, g1) (f2, g2) heq => by
    have hf := ef.inj _ _ f1 f2 (Prod.mk.inj heq).1
    have hg := eg.inj _ _ g1 g2 (Prod.mk.inj heq).2
    subst hf; subst hg; rfl

/-- Alternative composition is monotone under witnessed embeddings. -/
def alternative_mono_emb {A B : Type}
    {f₁ f₂ g₁ g₂ : Dependency A B}
    (ef : DepEmb f₁ f₂) (eg : DepEmb g₁ g₂) :
    DepEmb (alternative f₁ g₁) (alternative f₂ g₂) where
  map a b
    | .inl wf => .inl (ef.map a b wf)
    | .inr wg => .inr (eg.map a b wg)
  inj a b x y heq := by
    cases x <;> cases y
    · exact congrArg Sum.inl (ef.inj a b _ _ (Sum.inl.inj heq))
    · cases heq
    · cases heq
    · exact congrArg Sum.inr (eg.inj a b _ _ (Sum.inr.inj heq))

/-- Truncated ordering `f ≤_trunc g ↔ ∀ a b, trunc f a b → trunc g a b`. -/
def TruncLe {A B : Type} (f g : Dependency A B) : Prop :=
  ∀ a b, trunc f a b → trunc g a b

theorem compose_mono_trunc {A B C : Type}
    {f₁ f₂ : Dependency A B} {g₁ g₂ : Dependency B C}
    (hf : TruncLe f₁ f₂) (hg : TruncLe g₁ g₂) :
    TruncLe (compose f₁ g₁) (compose f₂ g₂) := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := (trunc_compose f₁ g₁ a c).mp h
  exact (trunc_compose f₂ g₂ a c).mpr ⟨b, hf a b h1, hg b c h2⟩

/-- Heyting negation is ANTITONE under truncated ordering (matching `FosOrder.H3.hNeg_antitone`). -/
theorem hNegDep_antitone_trunc {A B : Type} {f g : Dependency A B} (h : TruncLe f g) :
    TruncLe (hNegDep g) (hNegDep f) := by
  intro a b ⟨k⟩
  refine ⟨fun wf => False.elim ?_⟩
  obtain ⟨wg⟩ := h a b ⟨wf⟩
  exact PEmpty.elim (k wg)

/-- **Theorem 8b (Scott Continuity of Relational Contraction in `ImplicationOrder`):**
    Under additive witness growth (Datalog / least-fixed-point semantics), relational composition
    distributes over ARBITRARY unions (suprema), hence is Scott-continuous in both arguments! -/
theorem relComp_sup_left {A B C I : Type}
    (R : I → A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :
    relComp (fun x y => ∃ i : I, R i x y) S a c ↔ ∃ i : I, relComp (R i) S a c :=
  ⟨fun ⟨b, ⟨i, hR⟩, hS⟩ => ⟨i, b, hR, hS⟩,
   fun ⟨i, b, hR, hS⟩ => ⟨b, ⟨i, hR⟩, hS⟩⟩

theorem relComp_sup_right {A B C I : Type}
    (R : A → B → Prop) (S : I → B → C → Prop) (a : A) (c : C) :
    relComp R (fun y z => ∃ i : I, S i y z) a c ↔ ∃ i : I, relComp R (S i) a c :=
  ⟨fun ⟨b, hR, ⟨i, hS⟩⟩ => ⟨i, b, hR, hS⟩,
   fun ⟨i, b, hR, hS⟩ => ⟨b, hR, ⟨i, hS⟩⟩⟩

/-- **Theorem 8c (Ideal / Narrowing Limit Counterexample over Infinite Intermediate Index `Nat`):**
    Under `FosOrder.SolSpace` (reverse inclusion, where joins = intersections `⋂`),
    even along a **descending chain** `R₀ ⊇ R₁ ⊇ R₂ ⊇ …`, existential contraction over an
    **infinite** intermediate index `Nat` does NOT commute with the chain limit:
    `(∀ n, ∃ b : Nat, b ≥ n)` is `True`, whereas `(∃ b : Nat, ∀ n, b ≥ n)` is `False`!
    This identifies compactness/finiteness of contracted intermediate indices as a necessary condition
    for Scott continuity of contraction under constraint narrowing (`SolSpace`). -/
theorem solSpace_exists_inf_fails_nat :
    let R : Nat → Unit → Nat → Prop := fun n _ b => n ≤ b
    let S : Nat → Unit → Prop := fun _ _ => True
    (∀ n, relComp (R n) S () ()) ∧ ¬ relComp (fun a b => ∀ n, R n a b) S () () := by
  refine ⟨?_, ?_⟩
  · intro n; exact ⟨n, Nat.le_refl n, trivial⟩
  · rintro ⟨b, hb, _⟩
    have h := hb (b + 1)
    omega

end FosTensor
