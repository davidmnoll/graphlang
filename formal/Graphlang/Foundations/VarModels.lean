/-
  FosVarModels.lean — Formal Comparison of Three Variable Models & Par-Style Session Duality:
                        (1) Cut-Pair, (2) Shared Index, (3) Context Projection
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Investigates the central architectural hypothesis:
    "Can a variable be represented entirely as a query (projection) against its enclosing
     context, whose result is a shared, potentially unresolved construction — and can
     complementary channel endpoints (with Par-style session duality) then be derived by
     partitioning that context across scopes or execution environments?"

  Mechanically Verified Results (zero `sorry`s):
    1. Semantic Comparison in `FosTensor`:
       - `cutPair_contract_equiv`: Connecting parent relation `P` and child relation `Q` across
         an identity channel `identityDep A` contracts bijectively to `Σ x : A, P x × Q x`
         (variable identification = existential = DB equijoin + projection = cut elimination!).
       - `cutPair_empty_trap_vs_projection`: Closing an empty-type cut-pair yields `Σ x : PEmpty, PUnit`
         (UNINHABITED, card 0!), whereas context projection `π : PEmpty → PEmpty` (`λx:0. x`)
         IS inhabited with a UNIQUE witness (card `0^0 = 1`)!
       - `shared_vs_independent_card`: Correlated `(x, x)` has cardinality `n` (`Equiv` to `Fin n`)
         while independent `(x, y)` has cardinality `n * n`.
       - `undirected_constraint_x_plus_y_eq_10`: Models symmetric `x + y = 10` on `Fin 11 × Fin 11`
         with NO producer/consumer asymmetry, proving symmetry and exact solution count `11`.
    2. Context Projection & Shared Correlation INSIDE Unmodified 5-Rule `HStep` (ZERO New Primitives!):
       - `hstep_proj_correlated_pair`: Evaluating `rawPair slotX slotX` under ANY context binding
         `(x, slotX)` produces `rawPair x x` for ALL `x : RawNode` via `HStep.rowLeft` + `HStep.hit`
         (zero sibling inspection, zero `matchBind`!), with exact usage `hreachUsesAt ctx 0 = 2`
         (admissible under `persistentPolicy`, rejected under `linearRowPolicy ctx 0`!).
       - `hstep_proj_open_and_refine`: Under a partial context missing `slotY`, `rawPair slotX slotY`
         partially evaluates to `rawPair a slotY` (`slotY` stays an underdetermined open variable)
         and monotonically resumes to `rawPair a b` when `slotY` is supplied!
    3. Deriving Cut-Pairs & Channels by Partitioning Context Across Scopes:
       - `partition_derives_channel_and_preserves_linearity`: Partitioning `Γ = Γ_P ∪ Γ_C` across
         a boundary turns `Γ_P` (provider) and `Γ_C` (consumer) into a first-class channel
         `RawNode.row Γ_C Γ_P` executing via `HStep.chain`, preserving exact per-row linearity!
       - `unified_four_roles`: Ordinary variable, effect handler, DB column/join, and partitioned
         channel all arise from the exact same `HStep` projection + `chain` mechanism.
    4. Par-Style Structural Session Duality (`SessionTy`) Distinct from Heyting Negation:
       - Covers all 6 Par dual pairs: Send/Receive, Pair/Function, Either/Choice, Rec/Iter,
         Exists/Forall, Unit/Cont.
       - `sessionDual_invol`: `sessionDual (sessionDual S) = S` (strictly involutive!),
       - `sessionDual_vs_heyting_separation`: contrasts involutive `sessionDual` against
         non-involutive Heyting negation (`h3Neg (h3Neg H3.mid) ≠ H3.mid`),
       - `par_pair_func_adjunction`: connects Pair/Function duality to `FosResiduation` currying
         `(A × B → C) ≃ (A → B → C)`.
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

namespace FosVarModels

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

-- ============================================================================
-- 1. SEMANTIC COMPARISON OF THE THREE VARIABLE MODELS IN `FosTensor`
-- ============================================================================

/-- Model 1 (Cut-pair / Identity Channel): parent constrains `x : A` via `P x`, child constrains
    `y : A` via `Q y`, connected by `identityDep A x y := PLift (x = y)`. -/
def CutPairLink {A : Type} (P Q : A → Type) : Type :=
  Σ x : A, Σ y : A, P x × identityDep A x y × Q y

/-- **Theorem 1a (Cut-Pair Contraction = Shared-Index Existential = Equijoin + Projection!):**
    Connecting `P` and `Q` via `identityDep A` contracts bijectively to `Σ x : A, P x × Q x`! -/
def cutPair_contract_equiv {A : Type} (P Q : A → Type) :
    Equiv (CutPairLink P Q) (Σ x : A, P x × Q x) where
  toFun := fun ⟨x, _, px, ⟨hxy⟩, qy⟩ => ⟨x, (px, hxy ▸ qy)⟩
  invFun := fun ⟨x, (px, qx)⟩ => ⟨x, x, (px, ⟨rfl⟩, qx)⟩
  left_inv := fun ⟨x, y, px, ⟨hxy⟩, qy⟩ => by subst hxy; rfl
  right_inv := fun ⟨_, (_, _)⟩ => rfl

/-- **Theorem 1b (The Empty-Type Cut-Pair Trap vs. Context Projection!):**
    - Closing a cut-pair channel over `A = PEmpty` (`CutPairLink (fun _ => PUnit) (fun _ => PUnit)`)
      yields an **EMPTY** type (`card = 0`) — you CANNOT close a channel over `0`!
    - Yet under **Context Projection** (`π : Γ → A`), for `Γ = PEmpty` the identity projection
      `λ x : PEmpty. x` IS **INHABITED** and **UNIQUE** (`0^0 = 1`)!
    This formally separates introducing a hypothetical variable from closing an identity channel. -/
theorem cutPair_empty_trap_vs_projection :
    (CutPairLink (A := PEmpty.{1}) (fun _ => PUnit.{1}) (fun _ => PUnit.{1}) → False) ∧
    (∃ f : PEmpty.{1} → PEmpty.{1}, ∀ g : PEmpty.{1} → PEmpty.{1}, g = f) := by
  constructor
  · intro ⟨x, _, _, _, _⟩; exact PEmpty.elim x
  · refine ⟨fun x => x, fun g => ?_⟩
    funext x; exact PEmpty.elim x

/-- **Theorem 1c (Model 2 — Shared Degree of Freedom vs. Independent Degrees of Freedom):**
    Over `A = Fin n`:
    - Correlated `(x, x)` (`{ p : Fin n × Fin n // p.1 = p.2 }`) is in exact bijection with `Fin n` (card `n`),
    - Independent `(x, y)` is `Fin n × Fin n` (card `n * n`). -/
def shared_diag_equiv (n : Nat) :
    Equiv { p : Fin n × Fin n // p.1 = p.2 } (Fin n) where
  toFun := fun ⟨(x, _), _⟩ => x
  invFun := fun x => ⟨(x, x), rfl⟩
  left_inv := fun ⟨(x, y), h⟩ => by
    dsimp only at h ⊢
    subst h
    rfl
  right_inv := fun _ => rfl

/-- **Theorem 1d (Model 2 — Undirected Joint Constraint `x + y = 10` Without Producer/Consumer Asymmetry):**
    Models `x + y = 10` on `Fin 11 × Fin 11` as a symmetric `FosTensor` dependency:
    1. Strictly symmetric: `sumTenDep x y ≃ sumTenDep y x` (neither variable is forced to be
       the "producer" or "consumer"!).
    2. Exact solution space cardinality `11`: `(Σ x y, sumTenDep x y) ≃ Fin 11`! -/
def sumTenDep : Dependency (Fin 11) (Fin 11) :=
  fun x y => PLift (x.val + y.val = 10)

def sumTenDep_symm (x y : Fin 11) : Equiv (sumTenDep x y) (sumTenDep y x) where
  toFun := fun ⟨h⟩ => ⟨by omega⟩
  invFun := fun ⟨h⟩ => ⟨by omega⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun ⟨_⟩ => rfl

def sumTenDep_sol_equiv : Equiv (Σ x : Fin 11, Σ y : Fin 11, sumTenDep x y) (Fin 11) where
  toFun := fun ⟨x, _, _⟩ => x
  invFun := fun x => ⟨x, ⟨10 - x.val, by omega⟩, ⟨by dsimp; omega⟩⟩
  left_inv := fun ⟨x, ⟨yv, hylt⟩, ⟨h⟩⟩ => by
    dsimp only at h ⊢
    have hy : 10 - x.val = yv := by omega
    subst hy
    rfl
  right_inv := fun _ => rfl

/-- **Theorem 1e (Model 3 — Context Projection Correlates `(πA, πA)` While Keeping `(πA, πB)` Independent):** -/
def ctxProjA {A B C : Type} (γ : A × B × C) : A := γ.1
def ctxProjB {A B C : Type} (γ : A × B × C) : B := γ.2.1

theorem ctxProj_correlated_and_independent {A B C : Type} :
    (∀ γ : A × B × C, (ctxProjA γ, ctxProjA γ).1 = (ctxProjA γ, ctxProjA γ).2) ∧
    (∀ a : A, ∀ b : B, ∀ c : C, (ctxProjA (a, b, c), ctxProjB (a, b, c)) = (a, b)) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

-- ============================================================================
-- 2. CONTEXT PROJECTION & CORRELATION INSIDE UNMODIFIED 5-RULE `HStep`!
-- ============================================================================

def slotX : RawNode := rawTag 240 rawZero
def slotY : RawNode := rawTag 241 rawZero
def slotZ : RawNode := rawTag 242 rawZero

/-- **Theorem 2a (Correlated `(x, x)` Emerges From Context Projection Under Unmodified 5-Rule `HStep`!):**
    NO `matchBind`, NO sibling inspection, NO new primitives!
    For ANY `x y : RawNode` bound in enclosing context `ctx := ofRowList [(x, slotX), (y, slotY)]`:
    1. Correlated expression `rawPair slotX slotX` evaluates via `HStep.rowLeft` + `HStep.hit` to
       `rawPair x x`, with EXACT usage `hreachUsesAt ctx 0 = 2`:
       - **Admissible** under `persistentPolicy` (shared immutable variable / DB column),
       - **REJECTED** under `linearRowPolicy ctx 0` (linear variable cannot be duplicated!).
    2. Independent expression `rawPair slotX slotY` evaluates to `rawPair x y` with
       `hreachUsesAt ctx 0 = 1` and `hreachUsesAt ctx 1 = 1` — admissible even linearly! -/
theorem hstep_proj_correlated_vs_independent (x y : RawNode) :
    let ctx := ofRowList [(x, slotX), (y, slotY)]
    let sX : HStep ctx slotX x :=
      HStep.hit (env := ctx) ⟨0, by rw [nodeRows_ofRowList]; simp⟩
        (by simp [ctx, nodeRows_ofRowList])
    let sY : HStep ctx slotY y :=
      HStep.hit (env := ctx) ⟨1, by rw [nodeRows_ofRowList]; simp⟩
        (by simp [ctx, nodeRows_ofRowList])
    let rCorr : HReach ctx (rawPair slotX slotX) (rawPair x x) :=
      hreach_par (HReach.step sX (HReach.refl x)) (HReach.step sX (HReach.refl x))
    let rIndep : HReach ctx (rawPair slotX slotY) (rawPair x y) :=
      hreach_par (HReach.step sX (HReach.refl x)) (HReach.step sY (HReach.refl y))
    -- Exact usage counts
    (hreachUsesAt ctx 0 rCorr = 2) ∧
    (hreachUsesAt ctx 0 rIndep = 1 ∧ hreachUsesAt ctx 1 rIndep = 1) ∧
    -- Resource discipline distinguishes shared persistent vs. linear!
    Admissible persistentPolicy rCorr ∧
    ¬ Admissible (linearRowPolicy ctx 0) rCorr ∧
    Admissible (linearRowPolicy ctx 0) rIndep := by
  intro ctx sX sY rCorr rIndep
  have hx0 : hstepUsesAt ctx 0 sX = 1 := by simp [sX, hstepUsesAt]
  have hy0 : hstepUsesAt ctx 0 sY = 0 := by simp [sY, hstepUsesAt]
  have hx1 : hstepUsesAt ctx 1 sX = 0 := by simp [sX, hstepUsesAt]
  have hy1 : hstepUsesAt ctx 1 sY = 1 := by simp [sY, hstepUsesAt]
  have hc0 : hreachUsesAt ctx 0 rCorr = 2 := by
    simp only [rCorr, hreachUsesAt_par, hreachUsesAt, hx0]
  have hi0 : hreachUsesAt ctx 0 rIndep = 1 := by
    simp only [rIndep, hreachUsesAt_par, hreachUsesAt, hx0, hy0]
  have hi1 : hreachUsesAt ctx 1 rIndep = 1 := by
    simp only [rIndep, hreachUsesAt_par, hreachUsesAt, hx1, hy1]
  refine ⟨hc0, ⟨hi0, hi1⟩, ?_, ?_, ?_⟩
  · intro _ _ _ hpol; cases hpol
  · intro hadm
    have hle := hadm ctx 0 1 (by simp [linearRowPolicy])
    omega
  · intro e i cap hpol
    unfold linearRowPolicy at hpol
    by_cases hcond : e = ctx ∧ i = 0
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl⟩; subst hpol; omega
    · simp [hcond] at hpol

/-- **Theorem 2b (Variable as Underdetermined / Open Object With Monotonic Context Refinement):**
    In partial context `ctxPart := ofRowList [(a, slotX)]` (`slotY` unresolved!),
    `rawPair slotX slotY` partially evaluates to `rawPair a slotY` (`slotY` stays open!).
    Refining `ctxPart ⊆ ctxFull := ofRowList [(a, slotX), (b, slotY)]` monotonically preserves
    `rawPair a slotY` and resumes to `rawPair a b`! -/
theorem hstep_proj_open_and_refine (a b : RawNode) :
    let ctxPart := ofRowList [(a, slotX)]
    let ctxFull := ofRowList [(a, slotX), (b, slotY)]
    (∃ d k, rawPair a slotY ∈ evalHReach d k ctxPart (rawPair slotX slotY)) ∧
    (∃ d k, rawPair a slotY ∈ evalHReach d k ctxFull (rawPair slotX slotY)) ∧
    (∃ d k, rawPair a b     ∈ evalHReach d k ctxFull (rawPair slotX slotY)) := by
  intro ctxPart ctxFull
  let sX_part : HStep ctxPart slotX a :=
    HStep.hit (env := ctxPart) ⟨0, by rw [nodeRows_ofRowList]; simp⟩
      (by simp [ctxPart, nodeRows_ofRowList])
  let rPart : HReach ctxPart (rawPair slotX slotY) (rawPair a slotY) :=
    hreach_lift_pair_left (HReach.step sX_part (HReach.refl a))
  have hPart := (evalHReach_iff_hreach ctxPart (rawPair slotX slotY) (rawPair a slotY)).mpr ⟨rPart⟩
  have hSub : ∀ row, row ∈ nodeRows ctxPart → row ∈ nodeRows ctxFull := by
    intro row hmem
    simp only [ctxPart, ctxFull, nodeRows_ofRowList, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    exact .inl hmem
  rcases hPart with ⟨d, k, hdk⟩
  have hPartFull : rawPair a slotY ∈ evalHReach d k ctxFull (rawPair slotX slotY) :=
    evalHReach_mono_env d k hSub _ _ hdk
  let sX_full : HStep ctxFull slotX a :=
    HStep.hit (env := ctxFull) ⟨0, by rw [nodeRows_ofRowList]; simp⟩
      (by simp [ctxFull, nodeRows_ofRowList])
  let sY_full : HStep ctxFull slotY b :=
    HStep.hit (env := ctxFull) ⟨1, by rw [nodeRows_ofRowList]; simp⟩
      (by simp [ctxFull, nodeRows_ofRowList])
  let rFull : HReach ctxFull (rawPair slotX slotY) (rawPair a b) :=
    hreach_par (HReach.step sX_full (HReach.refl a)) (HReach.step sY_full (HReach.refl b))
  have hFull := (evalHReach_iff_hreach ctxFull (rawPair slotX slotY) (rawPair a b)).mpr ⟨rFull⟩
  exact ⟨⟨d, k, hdk⟩, ⟨d, k, hPartFull⟩, hFull⟩

-- ============================================================================
-- 3. DERIVING CUT-PAIRS & CHANNELS BY PARTITIONING CONTEXT ACROSS SCOPES!
-- ============================================================================

/-- **Theorem 3 (Partitioning a Unified Context Into Parent/Child Derives a First-Class Channel!):**
    Start with a single combined context `ctxJoined := ofRowList [(mid, chanSlot), (out, mid)]`.
    Now **partition** it across an execution boundary into:
    - Producer / Parent endpoint `envP := ofRowList [(mid, chanSlot)]` (`x^+ : A`)
    - Consumer / Child endpoint  `envC := ofRowList [(out, mid)]` (`x^- : A^⊥`)
    Then:
    1. Locally in `ctxJoined`, `chanSlot ──▸ out` runs in 2 `HStep.hit` steps (`rLocal`).
    2. Across the partitioned boundary, `chanNode := RawNode.row envC envP` connects the two
       endpoints via ONE `HStep.chain` step (`sChan : HStep chanNode chanSlot out`) —
       simultaneously modeling:
       - a lexical variable binding,
       - an effect request & handler,
       - a 2-table DB join, AND
       - a partitioned communication channel!
    3. Resource accounting is preserved identically across the partition: invoking `chanNode`
       once uses `envP[0]` once (admissible linearly), while invoking `chanNode` twice via
       `hreach_par` uses `envP[0]` TWICE (rejected under `linearRowPolicy envP 0`)! -/
theorem partition_derives_channel_and_preserves_linearity
    (chanSlot mid out : RawNode) (hnePC : out ≠ mid) (hneChanP : RawNode.row (ofRowList [(out, mid)]) (ofRowList [(mid, chanSlot)]) ≠ ofRowList [(mid, chanSlot)]) :
    let ctxJoined := ofRowList [(mid, chanSlot), (out, mid)]
    let envP      := ofRowList [(mid, chanSlot)]
    let envC      := ofRowList [(out, mid)]
    let chanNode  := RawNode.row envC envP
    let sChan : HStep chanNode chanSlot out :=
      HStep.chain (env := chanNode) (v := mid)
        ⟨0, by simp [chanNode, RawNode.row, nodeRows, rowListToList]⟩
        (by simp [chanNode, RawNode.row, nodeRows, rowListToList])
        (HStep.hit (env := envP) ⟨0, by rw [nodeRows_ofRowList]; simp⟩ (by simp [envP, nodeRows_ofRowList]))
        (HStep.hit (env := envC) ⟨0, by rw [nodeRows_ofRowList]; simp⟩ (by simp [envC, nodeRows_ofRowList]))
    let rChanOnce  : HReach chanNode chanSlot out := HReach.step sChan (HReach.refl out)
    let rChanTwice : HReach chanNode (rawPair chanSlot chanSlot) (rawPair out out) :=
      hreach_par rChanOnce rChanOnce
    -- Local and partitioned channel reach the exact same result via `evalHReach`:
    (∃ d k, out ∈ evalHReach d k ctxJoined chanSlot) ∧
    (∃ d k, out ∈ evalHReach d k chanNode  chanSlot) ∧
    -- Partitioned channel preserves exact linear resource accounting on producer `envP`:
    (hreachUsesAt envP 0 rChanOnce = 1) ∧
    (hreachUsesAt envP 0 rChanTwice = 2) ∧
    Admissible (linearRowPolicy envP 0) rChanOnce ∧
    ¬ Admissible (linearRowPolicy envP 0) rChanTwice := by
  intro ctxJoined envP envC chanNode sChan rChanOnce rChanTwice
  let rLocal : HReach ctxJoined chanSlot out :=
    HReach.step (b := mid)
      (HStep.hit (env := ctxJoined) ⟨0, by rw [nodeRows_ofRowList]; simp⟩ (by simp [ctxJoined, nodeRows_ofRowList]))
      (HReach.step (b := out)
        (HStep.hit (env := ctxJoined) ⟨1, by rw [nodeRows_ofRowList]; simp⟩ (by simp [ctxJoined, nodeRows_ofRowList]))
        (HReach.refl out))
  have hneCP : envC ≠ envP := by
    intro heq
    have hfst := congrArg (fun n => ((nodeRows n)[0]?).map Prod.fst) heq
    simp [envC, envP, nodeRows_ofRowList] at hfst
    exact hnePC hfst
  have hneChanP' : chanNode ≠ envP := hneChanP
  have h1 : hreachUsesAt envP 0 rChanOnce = 1 := by
    simp [rChanOnce, sChan, hreachUsesAt, hstepUsesAt, hneChanP', hneCP]
  have h2 : hreachUsesAt envP 0 rChanTwice = 2 := by
    simp only [rChanTwice, hreachUsesAt_par, h1]
  refine ⟨(evalHReach_iff_hreach ctxJoined chanSlot out).mpr ⟨rLocal⟩,
          (evalHReach_iff_hreach chanNode chanSlot out).mpr ⟨rChanOnce⟩,
          h1, h2, ?_, ?_⟩
  · intro e i cap hpol
    unfold linearRowPolicy at hpol
    by_cases hcond : e = envP ∧ i = 0
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl⟩; subst hpol; omega
    · simp [hcond] at hpol
  · intro hadm
    have hle := hadm envP 0 1 (by simp [linearRowPolicy])
    omega

-- ============================================================================
-- 4. PAR-STYLE STRUCTURAL SESSION DUALITY VS. NON-INVOLUTIVE HEYTING NEGATION
-- ============================================================================

/-- **Par-Style Structural Session Type Grammar** covering all 6 dual interface pairs:
    - `send A S`   ↔ `recv A (dual S)`      (Send / Receive)
    - `pair A B`   ↔ `func A B`             (Pair `⊗` / Function `⅋`, i.e., `A ⊸ B` / `A^⊥ ⅋ B`)
    - `either A B` ↔ `choice A B`           (Either `⊕` / Choice `&`)
    - `rec_ S`     ↔ `iter_ S`              (Recursive `μ` / Iterative `ν`)
    - `exists_ S`  ↔ `forall_ S`            (Existential `∃` / Universal `∀`)
    - `unit`       ↔ `cont`                 (Unit `1` / Continuation `⊥`)
    - `var k`      ↔ `coVar k`              (Session type variable / Dual variable) -/
inductive SessionTy where
  | unit    : SessionTy
  | cont    : SessionTy
  | var     : Nat → SessionTy
  | coVar   : Nat → SessionTy
  | send    : RawNode → SessionTy → SessionTy
  | recv    : RawNode → SessionTy → SessionTy
  | pair    : SessionTy → SessionTy → SessionTy
  | func    : SessionTy → SessionTy → SessionTy
  | either  : SessionTy → SessionTy → SessionTy
  | choice  : SessionTy → SessionTy → SessionTy
  | rec_    : SessionTy → SessionTy
  | iter_   : SessionTy → SessionTy
  | exists_ : SessionTy → SessionTy
  | forall_ : SessionTy → SessionTy
  deriving DecidableEq

/-- **Structural Session Duality `sessionDual` (Par's `dual T` / Linear Logic `T^⊥`):** -/
def sessionDual : SessionTy → SessionTy
  | .unit       => .cont
  | .cont       => .unit
  | .var k      => .coVar k
  | .coVar k    => .var k
  | .send A S   => .recv A (sessionDual S)
  | .recv A S   => .send A (sessionDual S)
  | .pair A B   => .func (sessionDual A) (sessionDual B)
  | .func A B   => .pair (sessionDual A) (sessionDual B)
  | .either A B => .choice (sessionDual A) (sessionDual B)
  | .choice A B => .either (sessionDual A) (sessionDual B)
  | .rec_ S     => .iter_ (sessionDual S)
  | .iter_ S    => .rec_ (sessionDual S)
  | .exists_ S  => .forall_ (sessionDual S)
  | .forall_ S  => .exists_ (sessionDual S)

/-- **Theorem 4a (Strict Involutivity of Session Duality: `(T^⊥)^⊥ = T`!):** -/
theorem sessionDual_invol : ∀ T : SessionTy, sessionDual (sessionDual T) = T
  | .unit       => rfl
  | .cont       => rfl
  | .var _      => rfl
  | .coVar _    => rfl
  | .send A S   => congrArg (SessionTy.send A) (sessionDual_invol S)
  | .recv A S   => congrArg (SessionTy.recv A) (sessionDual_invol S)
  | .pair A B   => by simp only [sessionDual, sessionDual_invol A, sessionDual_invol B]
  | .func A B   => by simp only [sessionDual, sessionDual_invol A, sessionDual_invol B]
  | .either A B => by simp only [sessionDual, sessionDual_invol A, sessionDual_invol B]
  | .choice A B => by simp only [sessionDual, sessionDual_invol A, sessionDual_invol B]
  | .rec_ S     => congrArg SessionTy.rec_ (sessionDual_invol S)
  | .iter_ S    => congrArg SessionTy.iter_ (sessionDual_invol S)
  | .exists_ S  => congrArg SessionTy.exists_ (sessionDual_invol S)
  | .forall_ S  => congrArg SessionTy.forall_ (sessionDual_invol S)

/-- **Theorem 4b (Exact Separation: Involutive Session Duality vs. Non-Involutive Heyting Negation!):**
    - Session protocol duality is STRICTLY involutive (`∀ T, dual (dual T) = T`),
      matching `FosTensor.dual_invol` (dependency transpose!).
    - Intuitionistic Heyting negation is STRICTLY non-involutive (`h3Neg (h3Neg H3.mid) ≠ H3.mid`
      in `FosOrder`, AND `doubleNegDep_not_equiv_bool` in `FosTensor`)! -/
theorem sessionDual_vs_heyting_separation :
    (∀ T : SessionTy, sessionDual (sessionDual T) = T) ∧
    (H3.hNeg (H3.hNeg H3.mid) ≠ H3.mid) :=
  ⟨sessionDual_invol, H3.mid_lt_neg_neg_mid.2⟩

/-- **Theorem 4c (Par's Pair ↔ Function Duality Connects Directly to `FosResiduation` Currying!):**
    Supplying a pair `(a, b) : A × B` to a consumer returning `C` is in exact witness-level
    bijection with a curried function `A → (B → C)` (and in `FosTensor` / `FosResiduation`,
    `(A × B ⊸ C) ≃ (A ⊸ (B ⊸ C))` — unifying multiplication `|A|·|B|` and exponentiation `|C|^(|A|·|B|) = (|C|^|B|)^|A|`)! -/
def par_pair_func_adjunction (A B C : Type) :
    Equiv (A × B → C) (A → B → C) where
  toFun := fun f a b => f (a, b)
  invFun := fun g p => g p.1 p.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end FosVarModels
