/-
  FosResiduation.lean — Tensor Residuation, Node Semantics, and Five-Regime Analysis
  ==================================================================================
  Independent formalization (zero modifications to the production kernel).
  Builds directly on `FosOrder`, `FosCarry`, and `FosTensor` using Lean 4.36 core.

  Core Constructions:
  - `DepHom F G := ∀ a b, F a b → G a b` (pointwise witness transformations)
  - Right residual `(H / G)(a, b) := ∀ c : C, G b c → H a c` (`rRes H G`)
  - Left residual  `(F \ H)(b, c) := ∀ a : A, F a b → H a c` (`lRes F H`)

  Established Results (zero `sorry`s):
  1. Witness-Level Biclosed Adjunction (`DepHom` — Regime 1: Arbitrary Witness Transformations):
     - `rRes_adj_equiv : Equiv (DepHom (compose F G) H) (DepHom F (rRes H G))`
     - `lRes_adj_equiv : Equiv (DepHom (compose F G) H) (DepHom G (lRes F H))`
     - Evaluation counit `rRes_eval : DepHom (compose (rRes H G) G) H` (application / modus ponens)
     - Coevaluation unit `rRes_coeval : DepHom F (rRes (compose F G) G)` (abstraction)
     - Exact preservation of Heyting negation (`zeroDep / G ≃ hNegDep`) kept distinct from `dual`.
  2. Exact Recovery of Original Node Semantics `∑_i L_i^{R_i}` & Dependent `Σ`/`Π`:
     - Taking `H (*, i) = L i` and diagonal `G (i, j) = if i = j then R i else PEmpty`:
       * `diag_rRes_equiv`: `rRes H G () i ≃ (R i → L i)` (off-diagonal factors contract to `Unit`)
       * `nodeSemantics_from_rRes`: `(Σ i, rRes H G () i) ≃ (Σ i, R i → L i)`
       * `nodeSemantics_finCard`: `|Σ_{i : Fin k} rRes H G () i| = ∑_{i : Fin k} |L_i|^{|R_i|}`
         (including `0^0 = 1` when `L_i = R_i = PEmpty`!).
     - Taking rank-1 `G_pi ((), i) = Unit`:
       * `piSemantics_from_rRes`: `rRes H G_pi () () ≃ (∀ i : I, L i)` (dependent products `Π_i L_i`!).
     - Recovering `(T, W)` verification/application: a witness `W` of row `i` in `T` is literally
       `DepHom (compose (rowUnit i) G_T) H_T ≃ (R i → L i)`.
  3. Five-Regime Adjunction Survival Analysis:
     - [Regime 1 — Arbitrary `DepHom`]: SURVIVES as exact witness-level `Equiv` (`rRes_adj_equiv`).
     - [Regime 2 — Injective `DepEmb`]: FAILS!
       * `depEmb_rRes_counterexample`: `F((), b) = Unit`, `G(b, ()) = Unit`, `H((), ()) = Unit` on `B = Bool`:
         `DepEmb F (rRes H G)` holds, yet `DepEmb (compose F G) H` fails (`1 + 1 = 2 > 1`).
       * `no_pointwise_emb_residual`: IMPOSSIBILITY THEOREM — NO pointwise `R : Dependency A B`
         can satisfy `Nonempty (DepEmb (compose F G) H) ↔ Nonempty (DepEmb F R)` for all `F`!
     - [Regime 3 — Propositional Truncation `TruncLe` / Relations]: SURVIVES!
       * `relRRes_adj`: 100% constructive `Iff` on relational residual `∀ c, S b c → T a c`.
       * `trunc_rRes_adj_classical`: `TruncLe (compose F G) H ↔ TruncLe F (rRes H G)` (forward direction
         uses `Classical.choice`, reverse direction is constructive).
     - [Regime 4 — Multiplicity-Constrained / Global-Resource Transformations]:
       * `emb_adj_iff_disjoint_images`: under `rRes_adj_equiv`, a `DepHom (compose F G) H` is an embedding
         IFF its residual transpose `ψ : DepHom F (rRes H G)` satisfies the GLOBAL cross-path
         resource-disjointness constraint (`ψ a b₁ f₁ c g₁ = ψ a b₂ f₂ c g₂ → b₁ = b₂ ∧ f₁ = f₂ ∧ g₁ = g₂`).
       * `nat_mul_le_iff_le_div` & `single_path_mult_obstruction`: even for a single intermediate path
         (`B = Unit`), quantitative embedding `m * g ≤ h` is residuated by floor division `⌊h / g⌋`,
         NOT exponentiation `h^g` (`2 * 2 = 4 > 3`, yet `2 ≤ 3^2 = 9`).
     - [Regime 5 — Reverse-Inclusion Solution Spaces `FosOrder.SolSpace`]: POLARITY REVERSAL!
       * `solSpace_comp_no_right_adjoint`: in `SolSpace` (join = `⋂`), `solComp (-, G)` fails to
         preserve binary joins (`(F₁ ∩ F₂) ; G ≠ (F₁ ; G) ∩ (F₂ ; G)`), so NO right adjoint exists!
       * `solSpace_rRes_left_adjoint`: instead, `relRRes (-, G)` becomes the LEFT adjoint of
         `solComp (-, G)` (`relRRes H G ⊑_sol F ↔ H ⊑_sol solComp F G`).
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor

namespace FosResiduation

open Lean.Order
open FosOrder
open FosCarry
open FosTensor

-- ============================================================================
-- 1. WITNESS-LEVEL RESIDUATION ADJUNCTION (`DepHom` — REGIME 1)
-- ============================================================================

/-- Pointwise witness transformations `F ⇒ G` between witness-valued dependencies. -/
abbrev DepHom {A B : Type} (F G : Dependency A B) : Type :=
  ∀ a b, F a b → G a b

/-- Right residual `(H / G)(a, b) = ∏_{c : C} (G(b, c) → H(a, c))`. -/
def rRes {A B C : Type} (H : Dependency A C) (G : Dependency B C) : Dependency A B :=
  fun a b => ∀ c : C, G b c → H a c

/-- Left residual `(F \ H)(b, c) = ∏_{a : A} (F(a, b) → H(a, c))`. -/
def lRes {A B C : Type} (F : Dependency A B) (H : Dependency A C) : Dependency B C :=
  fun b c => ∀ a : A, F a b → H a c

/-- **Theorem 1a (Right Residual Witness-Level Adjunction):**
    Exact computable equivalence `DepHom (F ; G) H ≃ DepHom F (H / G)`. -/
def rRes_adj_equiv {A B C : Type}
    (F : Dependency A B) (G : Dependency B C) (H : Dependency A C) :
    Equiv (DepHom (compose F G) H) (DepHom F (rRes H G)) where
  toFun φ := fun a b fab c gbc => φ a c ⟨b, (fab, gbc)⟩
  invFun ψ := fun a c ⟨b, (fab, gbc)⟩ => ψ a b fab c gbc
  left_inv φ := by
    funext a c w
    cases w with | mk b fg =>
    cases fg with | mk fab gbc =>
    rfl
  right_inv _ := rfl

/-- **Theorem 1b (Left Residual Witness-Level Adjunction):**
    Exact computable equivalence `DepHom (F ; G) H ≃ DepHom G (F \ H)`. -/
def lRes_adj_equiv {A B C : Type}
    (F : Dependency A B) (G : Dependency B C) (H : Dependency A C) :
    Equiv (DepHom (compose F G) H) (DepHom G (lRes F H)) where
  toFun φ := fun b c gbc a fab => φ a c ⟨b, (fab, gbc)⟩
  invFun ψ := fun a c ⟨b, (fab, gbc)⟩ => ψ b c gbc a fab
  left_inv φ := by
    funext a c w
    cases w with | mk b fg =>
    cases fg with | mk fab gbc =>
    rfl
  right_inv _ := rfl

/-- Evaluation counit `(H / G) ; G ⇒ H` (function application / modus ponens). -/
def rRes_eval {A B C : Type} (H : Dependency A C) (G : Dependency B C) :
    DepHom (compose (rRes H G) G) H :=
  (rRes_adj_equiv (rRes H G) G H).invFun (fun _ _ f => f)

/-- Coevaluation unit `F ⇒ (F ; G) / G` (abstraction / currying). -/
def rRes_coeval {A B C : Type} (F : Dependency A B) (G : Dependency B C) :
    DepHom F (rRes (compose F G) G) :=
  (rRes_adj_equiv F G (compose F G)).toFun (fun _ _ w => w)

/-- Heyting negation emerges directly as right residuation into `zeroDep`:
    `(0 / G)((), ()) ≃ (G((), ()) → ∅) = hNegDep G () ()`, distinct from involutive `dual`. -/
def rRes_zero_equiv_hNeg (G : Dependency Unit Unit) :
    Equiv (rRes (zeroDep Unit Unit) G () ()) (hNegDep G () ()) where
  toFun φ g := φ () g
  invFun k _ g := k g
  left_inv φ := funext fun u => by cases u; rfl
  right_inv _ := rfl

/-- Linear duality `dual` remains strictly distinct from Heyting residual negation `0 / (0 / -)`:
    `dual (dual G) = G`, whereas `0 / (0 / Bool)` cannot be equivalent to `Bool`. -/
theorem rRes_double_neg_not_equiv_bool :
    let G : Dependency Unit Unit := fun _ _ => Bool
    ¬ Nonempty (Equiv (G () ()) (rRes (zeroDep Unit Unit) (rRes (zeroDep Unit Unit) G) () ())) := by
  intro G
  rintro ⟨e⟩
  have e1 : Equiv (rRes (zeroDep Unit Unit) G () ()) (hNegDep G () ()) := rRes_zero_equiv_hNeg G
  have e2 : Equiv (rRes (zeroDep Unit Unit) (rRes (zeroDep Unit Unit) G) () ())
                  (hNegDep (hNegDep G) () ()) :=
    { toFun := fun φ k => φ () (e1.invFun k)
      invFun := fun ψ _ r => ψ (e1.toFun r)
      left_inv := fun φ => funext fun u => by
        cases u; funext r; dsimp only; rw [e1.left_inv]
      right_inv := fun ψ => funext fun k => by
        dsimp only; rw [e1.right_inv] }
  exact doubleNegDep_not_equiv_bool ⟨e.trans e2⟩

-- ============================================================================
-- 2. EXACT RECOVERY OF NODE SEMANTICS `∑_i L_i^{R_i}` & DEPENDENT `Σ` / `Π`
-- ============================================================================

/-- Target dependency `H_rows (*, i) = L i` for a row-indexed family `L : I → Type`. -/
def rowTarget {I : Type} (L : I → Type) : Dependency Unit I :=
  fun _ i => L i

/-- Diagonal requirement dependency `G_rows (i, j) = PLift (i = j) × R i`
    (equals `R i` on the diagonal `i = j`, and is empty off-diagonal `i ≠ j` — zero `DecidableEq` needed!). -/
def rowDiag {I : Type} (R : I → Type) : Dependency I I :=
  fun i j => PLift (i = j) × R i

/-- **Theorem 2a (Diagonal Residual = Exponentiation `L_i^{R_i}`):**
    Every off-diagonal factor `j ≠ i` is vacuously contractible (`Unit`), leaving `(H / G)(*, i) ≃ (R i → L i)`. -/
def diag_rRes_equiv {I : Type} (L R : I → Type) (i : I) :
    Equiv (rRes (rowTarget L) (rowDiag R) () i) (R i → L i) where
  toFun φ r := φ i (⟨rfl⟩, r)
  invFun f _ := fun (⟨heq⟩, r) => heq ▸ f r
  left_inv φ := funext fun _ => funext fun (⟨heq⟩, _) => by cases heq; rfl
  right_inv _ := rfl

/-- **Theorem 2b (Node Semantics Recovery `∑_i (H / G)(*, i) ≃ ∑_i L_i^{R_i}`):**
    Taking the coproduct over row indices `i : I` recovers the exact recursive node semantics! -/
def nodeSemantics_from_rRes {I : Type} (L R : I → Type) :
    Equiv (Σ i : I, rRes (rowTarget L) (rowDiag R) () i) (Σ i : I, R i → L i) where
  toFun := fun ⟨i, φ⟩ => ⟨i, (diag_rRes_equiv L R i).toFun φ⟩
  invFun := fun ⟨i, f⟩ => ⟨i, (diag_rRes_equiv L R i).invFun f⟩
  left_inv := fun ⟨i, φ⟩ => by
    dsimp only
    rw [(diag_rRes_equiv L R i).left_inv]
  right_inv := fun ⟨i, f⟩ => by
    dsimp only
    rw [(diag_rRes_equiv L R i).right_inv]

/-- Cardinality of a finite function space `(Fin r → Fin l) ≃ Fin (l ^ r)`, including `0^0 = 1`. -/
def finCard_fun : (r l : Nat) → Equiv (Fin r → Fin l) (Fin (Nat.pow l r))
  | 0, l =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun ⟨v, hv⟩ => by simp at hv; exact Fin.ext (by dsimp only; omega) }
  | r + 1, l =>
      let ih := finCard_fun r l
      let split : Equiv (Fin (r + 1) → Fin l) ((Fin r → Fin l) × Fin l) :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last r))
          invFun := fun (g, last) i =>
            if h : i.val < r then g ⟨i.val, h⟩ else last
          left_inv := fun f => by
            funext i
            dsimp only
            by_cases h : i.val < r
            · simp only [h, dite_true]
              have heq : (⟨i.val, h⟩ : Fin r).castSucc = i := Fin.ext rfl
              rw [heq]
            · simp only [h, dite_false]
              have heq : Fin.last r = i := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
              rw [heq]
          right_inv := fun (g, last) => by
            apply Prod.ext
            · funext i
              have hlt : i.castSucc.val < r := i.isLt
              simp only [hlt, dite_true]
              cases i; rfl
            · have hnot : ¬ ((Fin.last r).val < r) := by simp [Fin.last]
              simp only [hnot, dite_false] }
      split.trans (finCard_prod ih (Equiv.refl (Fin l)))

/-- Lift `finCard_fun` to arbitrary finite types `R ≃ Fin r` and `L ≃ Fin l`. -/
def finCard_arrow {R L : Type} {r l : Nat} (eR : Equiv R (Fin r)) (eL : Equiv L (Fin l)) :
    Equiv (R → L) (Fin (Nat.pow l r)) :=
  let transport : Equiv (R → L) (Fin r → Fin l) :=
    { toFun := fun f i => eL.toFun (f (eR.invFun i))
      invFun := fun g x => eL.invFun (g (eR.toFun x))
      left_inv := fun f => funext fun x => by simp [eR.left_inv, eL.left_inv]
      right_inv := fun g => funext fun i => by simp [eR.right_inv, eL.right_inv] }
  transport.trans (finCard_fun r l)

/-- **Theorem 2c (Exact Cardinality Formula `|N| = ∑_i |L_i|^{|R_i|}`):**
    Decategorifying the coproduct of diagonal residuals recovers the original node cardinality formula,
    with `0^0 = 1` emerging automatically from `PEmpty → PEmpty ≃ Unit`! -/
def nodeSemantics_finCard {k : Nat} {L R : Fin k → Type}
    {lCard rCard : Fin k → Nat}
    (hL : ∀ i, Equiv (L i) (Fin (lCard i)))
    (hR : ∀ i, Equiv (R i) (Fin (rCard i))) :
    Equiv (Σ i : Fin k, rRes (rowTarget L) (rowDiag R) () i)
          (Fin (finSum k (fun i => Nat.pow (lCard i) (rCard i)))) :=
  (nodeSemantics_from_rRes L R).trans
    (finCard_sigma k (fun i => finCard_arrow (hR i) (hL i)))

/-- **Theorem 2d (Dependent Products `Π_i L_i` Also Emerge from `rRes`):**
    Taking rank-1 `G_pi ((), i) = Unit` yields `(H / G_pi)((), ()) ≃ ∀ i : I, L i`! -/
def piSemantics_from_rRes {I : Type} (L : I → Type) :
    Equiv (rRes (rowTarget L) (fun (_ : Unit) (_ : I) => Unit) () ()) (∀ i : I, L i) where
  toFun φ i := φ i ()
  invFun f i _ := f i
  left_inv φ := funext fun i => funext fun u => by cases u; rfl
  right_inv _ := rfl

/-- **Theorem 2e (Recovering `(T, W)` Inhabitation as Residuation):**
    A witness for row `i` of `T` (represented by `rowUnit i : Unit → I`) satisfies
    `DepHom (rowUnit i ; G_T) H_T ≃ (R i → L i)`. -/
def rowUnit {I : Type} (i : I) : Dependency Unit I :=
  fun _ j => PLift (i = j)

def row_witness_equiv_depHom {I : Type} (L R : I → Type) (i : I) :
    Equiv (DepHom (compose (rowUnit i) (rowDiag R)) (rowTarget L)) (R i → L i) :=
  (rRes_adj_equiv (rowUnit i) (rowDiag R) (rowTarget L)).trans
    { toFun := fun ψ => (diag_rRes_equiv L R i).toFun (ψ () i ⟨rfl⟩)
      invFun := fun f u j ⟨heq⟩ => by
        cases u; cases heq
        exact (diag_rRes_equiv L R i).invFun f
      left_inv := fun ψ => by
        funext u j h
        cases u; cases h with | up heq =>
        cases heq
        exact (diag_rRes_equiv L R i).left_inv (ψ () i ⟨rfl⟩)
      right_inv := fun f => (diag_rRes_equiv L R i).right_inv f }

-- ============================================================================
-- 3. REGIME 2: WITNESS EMBEDDINGS (`DepEmb`) — COUNTEREXAMPLE & IMPOSSIBILITY
-- ============================================================================

/-- **Theorem 3a (Two-Path Counterexample for `DepEmb` + `rRes`):**
    With `B = Bool`, two intermediate paths each produce 1 witness (`F = Unit`, `G = Unit`),
    while target `H = Unit` has only 1 witness (`1 + 1 = 2 > 1`):
    - `DepEmb F (rRes H G)` IS inhabited (each path embeds individually into `Unit → Unit`),
    - `DepEmb (compose F G) H` is EMPTY (cannot inject 2 paths into 1 target witness!). -/
theorem depEmb_rRes_counterexample :
    let F : Dependency Unit Bool := fun _ _ => Unit
    let G : Dependency Bool Unit := fun _ _ => Unit
    let H : Dependency Unit Unit := fun _ _ => Unit
    Nonempty (DepEmb F (rRes H G)) ∧ ¬ Nonempty (DepEmb (compose F G) H) := by
  intro F G H
  refine ⟨?_, ?_⟩
  · exact ⟨{ map := fun _ _ _ _ _ => ()
             inj := fun _ _ x y _ => by cases x; cases y; rfl }⟩
  · rintro ⟨emb⟩
    have heq : emb.map () () ⟨false, ((), ())⟩ = emb.map () () ⟨true, ((), ())⟩ := rfl
    have hft := emb.inj () () ⟨false, ((), ())⟩ ⟨true, ((), ())⟩ heq
    have hbool : false = true := congrArg Sigma.fst hft
    cases hbool

/-- **Theorem 3b (Impossibility of ANY Pointwise Embedding Residual):**
    For the same `G : Dependency Bool Unit` and `H : Dependency Unit Unit`, there exists NO
    pointwise `R : Dependency Unit Bool` whatsoever such that
    `∀ F, Nonempty (DepEmb (compose F G) H) ↔ Nonempty (DepEmb F R)`!
    Proof: testing `F₀` (`false ↦ 1, true ↦ 0`) forces `|R((), false)| ≥ 1`;
    testing `F₁` (`false ↦ 0, true ↦ 1`) forces `|R((), true)| ≥ 1`;
    then `F₀₁` (`false ↦ 1, true ↦ 1`) embeds into `R`, yet `F₀₁ ; G` (size 2) cannot embed into `H` (size 1)! -/
theorem no_pointwise_emb_residual :
    let G : Dependency Bool Unit := fun _ _ => Unit
    let H : Dependency Unit Unit := fun _ _ => Unit
    ¬ ∃ R : Dependency Unit Bool,
        ∀ F : Dependency Unit Bool,
          Nonempty (DepEmb (compose F G) H) ↔ Nonempty (DepEmb F R) := by
  intro G H
  rintro ⟨R, hiff⟩
  -- Test F₀: witness only on `false`
  let F0 : Dependency Unit Bool := fun _ b => if b then PEmpty else Unit
  have h0_emb : Nonempty (DepEmb (compose F0 G) H) :=
    ⟨{ map := fun _ _ _ => ()
       inj := fun _ _ ⟨b₁, (x₁, y₁)⟩ ⟨b₂, (x₂, y₂)⟩ _ => by
         cases b₁ <;> cases b₂
         · cases x₁; cases x₂; cases y₁; cases y₂; rfl
         · exact PEmpty.elim x₂
         · exact PEmpty.elim x₁
         · exact PEmpty.elim x₁ }⟩
  obtain ⟨e0⟩ := (hiff F0).mp h0_emb
  let rFalse : R () false := e0.map () false ()
  -- Test F₁: witness only on `true`
  let F1 : Dependency Unit Bool := fun _ b => if b then Unit else PEmpty
  have h1_emb : Nonempty (DepEmb (compose F1 G) H) :=
    ⟨{ map := fun _ _ _ => ()
       inj := fun _ _ ⟨b₁, (x₁, y₁)⟩ ⟨b₂, (x₂, y₂)⟩ _ => by
         cases b₁ <;> cases b₂
         · exact PEmpty.elim x₁
         · exact PEmpty.elim x₁
         · exact PEmpty.elim x₂
         · cases x₁; cases x₂; cases y₁; cases y₂; rfl }⟩
  obtain ⟨e1⟩ := (hiff F1).mp h1_emb
  let rTrue : R () true := e1.map () true ()
  -- Now F₀₁ embeds into R pointwise, contradicting `¬ DepEmb (F₀₁ ; G) H`!
  let F01 : Dependency Unit Bool := fun _ _ => Unit
  have h01_R : Nonempty (DepEmb F01 R) :=
    ⟨{ map := fun _ b _ => match b with | false => rFalse | true => rTrue
       inj := fun _ _ x y _ => by cases x; cases y; rfl }⟩
  have h01_comp : Nonempty (DepEmb (compose F01 G) H) := (hiff F01).mpr h01_R
  exact depEmb_rRes_counterexample.2 h01_comp

-- ============================================================================
-- 4. REGIME 3: PROPOSITIONAL TRUNCATION & RELATIONAL RESIDUATION (SURVIVES)
-- ============================================================================

/-- Purely propositional relational right residual `(T /_rel S)(a, b) := ∀ c, S b c → T a c`. -/
def relRRes {A B C : Type} (T : A → C → Prop) (S : B → C → Prop) : A → B → Prop :=
  fun a b => ∀ c : C, S b c → T a c

/-- **Theorem 4a (Constructive Relational Residuation):**
    Zero classical axioms needed for purely propositional relational residuation! -/
theorem relRRes_adj {A B C : Type}
    (R : A → B → Prop) (S : B → C → Prop) (T : A → C → Prop) :
    (∀ a c, relComp R S a c → T a c) ↔ (∀ a b, R a b → relRRes T S a b) :=
  ⟨fun h a b hab c hbc => h a c ⟨b, hab, hbc⟩,
   fun h a c ⟨b, hab, hbc⟩ => h a b hab c hbc⟩

/-- **Theorem 4b (Truncation of Witness Residual):**
    Reverse direction is constructive; forward direction holds via `Classical.choice`! -/
theorem trunc_rRes_adj_rev {A B C : Type}
    (F : Dependency A B) (G : Dependency B C) (H : Dependency A C) :
    TruncLe F (rRes H G) → TruncLe (compose F G) H := by
  intro h a c ⟨⟨b, (fab, gbc)⟩⟩
  obtain ⟨φ⟩ := h a b ⟨fab⟩
  exact ⟨φ c gbc⟩

theorem trunc_rRes_adj_classical {A B C : Type}
    (F : Dependency A B) (G : Dependency B C) (H : Dependency A C) :
    TruncLe (compose F G) H ↔ TruncLe F (rRes H G) := by
  constructor
  · intro h a b ⟨fab⟩
    exact ⟨fun c gbc => Classical.choice (h a c ⟨⟨b, (fab, gbc)⟩⟩)⟩
  · exact trunc_rRes_adj_rev F G H

-- ============================================================================
-- 5. REGIME 4: MULTIPLICITY-CONSTRAINED / GLOBAL RESOURCE DISJOINTNESS
-- ============================================================================

/-- Global resource-disjointness predicate on a residual map `ψ : DepHom F (rRes H G)`:
    distinct intermediate paths `(b₁, f₁, g₁) ≠ (b₂, f₂, g₂)` must map to DISTINCT target witnesses in `H a c`. -/
def GlobalResourceDisjoint {A B C : Type}
    {F : Dependency A B} {G : Dependency B C} {H : Dependency A C}
    (ψ : DepHom F (rRes H G)) : Prop :=
  ∀ a c (b₁ b₂ : B) (f₁ : F a b₁) (f₂ : F a b₂) (g₁ : G b₁ c) (g₂ : G b₂ c),
    ψ a b₁ f₁ c g₁ = ψ a b₂ f₂ c g₂ →
    (⟨b₁, (f₁, g₁)⟩ : compose F G a c) = ⟨b₂, (f₂, g₂)⟩

/-- **Theorem 5a (Exact Multiplicity-Constrained Adjunction):**
    A `DepHom` `φ : DepHom (F ; G) H` is a witness embedding (`DepEmb`) IF AND ONLY IF its
    residual transpose `ψ := rRes_adj_equiv.toFun φ` satisfies `GlobalResourceDisjoint ψ`! -/
def emb_adj_iff_disjoint_images {A B C : Type}
    (F : Dependency A B) (G : Dependency B C) (H : Dependency A C) :
    Equiv (DepEmb (compose F G) H) { ψ : DepHom F (rRes H G) // GlobalResourceDisjoint ψ } where
  toFun emb :=
    ⟨(rRes_adj_equiv F G H).toFun emb.map,
     fun a c b₁ b₂ f₁ f₂ g₁ g₂ heq => emb.inj a c ⟨b₁, (f₁, g₁)⟩ ⟨b₂, (f₂, g₂)⟩ heq⟩
  invFun := fun ⟨ψ, hdisj⟩ =>
    { map := (rRes_adj_equiv F G H).invFun ψ
      inj := fun a c ⟨b₁, (f₁, g₁)⟩ ⟨b₂, (f₂, g₂)⟩ heq => hdisj a c b₁ b₂ f₁ f₂ g₁ g₂ heq }
  left_inv emb := by
    cases emb with | mk m hinj =>
    have hm : (rRes_adj_equiv F G H).invFun ((rRes_adj_equiv F G H).toFun m) = m :=
      (rRes_adj_equiv F G H).left_inv m
    simp only [hm]
  right_inv := fun ⟨ψ, _⟩ => by
    apply Subtype.ext
    exact (rRes_adj_equiv F G H).right_inv ψ

/-- **Theorem 5b (Single-Path Quantitative Residuation = Floor Division, NOT Exponentiation):**
    For a single intermediate path (`B = Unit`) with positive factor `g > 0`,
    quantitative multiplicity budget `m * g ≤ h` is residuated by floor division `m ≤ h / g`. -/
theorem nat_mul_le_iff_le_div {m g h : Nat} (hg : 0 < g) :
    m * g ≤ h ↔ m ≤ h / g := by
  constructor
  · intro hle
    exact (Nat.le_div_iff_mul_le hg).mpr hle
  · intro hle
    exact (Nat.le_div_iff_mul_le hg).mp hle

/-- **Theorem 5c (Single-Path Multiplicative Obstruction to `rRes` under `DepEmb`):**
    Even with ONE intermediate path (`B = Unit`), `|F| = 2, |G| = 2, |H| = 3` gives
    `2 * 2 = 4 > 3` (`¬ DepEmb (F ; G) H`), yet `|rRes H G| = 3^2 = 9 ≥ 2` (`DepEmb F (rRes H G)` holds)! -/
theorem single_path_mult_obstruction :
    let F : Dependency Unit Unit := fun _ _ => Fin 2
    let G : Dependency Unit Unit := fun _ _ => Fin 2
    let H : Dependency Unit Unit := fun _ _ => Fin 3
    Nonempty (DepEmb F (rRes H G)) ∧ ¬ Nonempty (DepEmb (compose F G) H) := by
  intro F G H
  refine ⟨?_, ?_⟩
  · -- Embed `Fin 2` into `rRes H G () () = Unit → Fin 2 → Fin 3` via constant functions `0` and `1`.
    refine ⟨{ map := fun _ _ i _ _ => ⟨i.val, by have := i.isLt; omega⟩
              inj := fun _ _ x y heq => ?_ }⟩
    have hval := congrArg (fun φ => (φ () ⟨0, by decide⟩).val) heq
    exact Fin.ext hval
  · -- Cannot inject `compose F G () () ≃ Fin 4` into `H () () = Fin 3` by finite pigeonhole!
    rintro ⟨emb⟩
    let inj4 : Fin 4 → Fin 3 := fun i => emb.map () () ⟨(), (finProdEquiv 2 2).invFun i⟩
    have hle := nodup_inj_length_le (nodup_finList 4) inj4
      (fun _ _ => mem_finList _)
      (fun x _ y _ heq => by
        have hsig := emb.inj () () _ _ heq
        have hpair : (finProdEquiv 2 2).invFun x = (finProdEquiv 2 2).invFun y :=
          eq_of_heq (Sigma.mk.inj hsig).2
        exact (finProdEquiv 2 2).symm.toFun_inj hpair)
    rw [finList_length, finList_length] at hle
    omega

-- ============================================================================
-- 6. REGIME 5: REVERSE-INCLUSION SOLUTION SPACES (`FosOrder.SolSpace`)
-- ============================================================================

/-- Relational dependency ordered by `FosOrder.SolSpace` (reverse inclusion: `R ⊑_sol S ↔ S ⊆ R`). -/
structure SolRel (A B : Type) where
  mem : A → B → Prop

namespace SolRel

@[ext] theorem ext {A B : Type} {R S : SolRel A B} (h : ∀ a b, R.mem a b ↔ S.mem a b) : R = S := by
  cases R; cases S; simp only [mk.injEq]; funext a b; exact propext (h a b)

instance {A B : Type} : PartialOrder (SolRel A B) where
  rel R S := ∀ a b, S.mem a b → R.mem a b
  rel_refl {_} _ _ h := h
  rel_trans h1 h2 a b h := h1 a b (h2 a b h)
  rel_antisymm h1 h2 := ext fun a b => ⟨h2 a b, h1 a b⟩

instance {A B : Type} : CompleteLattice (SolRel A B) where
  has_sup C :=
    ⟨⟨fun a b => ∀ R, C R → R.mem a b⟩, fun _ =>
      ⟨fun hsup R hCR a b h => hsup a b h R hCR,
       fun hall a b h R hCR => hall R hCR a b h⟩⟩

def comp {A B C : Type} (R : SolRel A B) (S : SolRel B C) : SolRel A C :=
  ⟨relComp R.mem S.mem⟩

def rRes {A B C : Type} (T : SolRel A C) (S : SolRel B C) : SolRel A B :=
  ⟨relRRes T.mem S.mem⟩

/-- Composition is monotone in `SolRel` (narrowing factors narrows the composed solution set). -/
theorem comp_mono_left {A B C : Type} (S : SolRel B C) :
    monotone (fun R : SolRel A B => comp R S) :=
  fun _ _ hR _ _ ⟨b, h1, h2⟩ => ⟨b, hR _ _ h1, h2⟩

/-- **Theorem 6a (No Right Adjoint for Composition in `SolSpace`):**
    Because joins in `SolSpace` are intersections (`⋂`), `comp (-, S)` FAILS to preserve binary joins:
    `(F₁ ∩ F₂) ; S` is empty while `(F₁ ; S) ∩ (F₂ ; S)` is nonempty!
    Hence NO right adjoint `G` can satisfy `comp F S ⊑_sol H ↔ F ⊑_sol G H` in `SolSpace`. -/
theorem solSpace_comp_no_right_adjoint :
    let S : SolRel Bool Unit := ⟨fun _ _ => True⟩
    ¬ ∃ G : SolRel Unit Unit → SolRel Unit Bool,
        ∀ (F : SolRel Unit Bool) (H : SolRel Unit Unit),
          (comp F S ⊑ H) ↔ (F ⊑ G H) := by
  intro S
  rintro ⟨G, hadj⟩
  let F1 : SolRel Unit Bool := ⟨fun _ b => b = false⟩
  let F2 : SolRel Unit Bool := ⟨fun _ b => b = true⟩
  let H  : SolRel Unit Unit := ⟨fun _ _ => True⟩
  -- Both `F1 ; S` and `F2 ; S` contain `((), ())`, so `comp F1 S ⊑ H` and `comp F2 S ⊑ H`.
  have h1 : comp F1 S ⊑ H := fun _ _ _ => ⟨false, rfl, trivial⟩
  have h2 : comp F2 S ⊑ H := fun _ _ _ => ⟨true, rfl, trivial⟩
  have hG1 : F1 ⊑ G H := (hadj F1 H).mp h1
  have hG2 : F2 ⊑ G H := (hadj F2 H).mp h2
  -- Therefore `G H` must be contained in `F1 ∩ F2 = ∅`, i.e., `F_empty ⊑ G H`!
  let Fempty : SolRel Unit Bool := ⟨fun _ _ => False⟩
  have hGempty : Fempty ⊑ G H := by
    intro u b hgb
    have hf1 : b = false := hG1 u b hgb
    have hf2 : b = true  := hG2 u b hgb
    rw [hf1] at hf2
    cases hf2
  -- By the adjunction, `comp Fempty S ⊑ H`, which forces `∃ b, False` — contradiction!
  have hbad : comp Fempty S ⊑ H := (hadj Fempty H).mpr hGempty
  obtain ⟨_, hf, _⟩ := hbad () () trivial
  exact hf

/-- **Theorem 6b (Polarity Reversal — `rRes` Becomes the LEFT Adjoint in `SolSpace`):**
    Under reverse inclusion, `rRes (-, S) ⊣ comp (-, S)`! -/
theorem solSpace_rRes_left_adjoint {A B C : Type}
    (F : SolRel A B) (S : SolRel B C) (H : SolRel A C) :
    (rRes H S ⊑ F) ↔ (H ⊑ comp F S) :=
  ⟨fun h a c ⟨b, hfab, hsbc⟩ => h a b hfab c hsbc,
   fun h a b hfab c hsbc => h a c ⟨b, hfab, hsbc⟩⟩

end SolRel

end FosResiduation
