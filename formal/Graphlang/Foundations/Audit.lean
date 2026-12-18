/-
  FosAudit.lean — Correspondence-Strength Audit, Counterexamples, & Minimal Higher-Order Prototype
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Mechanically verifies all 6 correspondence-strength audit questions:
    1. Reachability completeness vs. type-inhabitation completeness:
       - Empty workspace `Γ = []` test on `0→0`, `0→1`, `1→0`, `1→2`, `2→2`, `(2→2)→2`.
       - Exact failure of the reverse direction of `pathDep_to_rRes` (two distinct counterexamples:
         vacuous domain `1→0` / unreachable `R`, and common-ancestor `a ← 0 → b`).
    2. `Deriv.par` reachability gap:
       - `Deriv.par` inhabits `Deriv G (rawPair a₁ a₂) (rawPair b₁ b₂)` while `evalReachable`
         NEVER reaches `rawPair b₁ b₂` for any step budget `k : Nat`.
    3. `Graph := List (RawNode × RawNode)` vs. unordered set semantics:
       - Reachability (`evalReachable`, `solveRows`) IS permutation- and duplicate-invariant.
       - Witness `pathDep` IS permutation-invariant up to explicit `Equiv`.
       - Witness `pathDep` is NOT duplicate-invariant (multiset semantics: `1 ≠ 2` witnesses).
    4. Workflow reachability vs. true session fidelity:
       - Double consumption counterexample in bare `Deriv` vs. rejection by `Deriv.IsAffine`.
       - Concurrent session hijack counterexample when untagged vs. universal `∀ k` isolation
         when scoped by distinct session capabilities `rawPair sid state`.
       - Incompatible protocol handler rejection (universal `∀ k`).
       - Completed session quiescence (`stepFrontier = []`) vs. monotonic extension vulnerability
         (proving why closure requires linearity or an owner-controlled grant).
    5. First-class queries & node-as-workspace prototype (`HStep` on pure `RawNode`):
       - Minimal 5-constructor higher-order witness calculus `HStep` unifying `FosKernel.Step`
         with `FosCore` witness indices:
         * `HStep.chain` makes ANY `RawNode` an active workspace, closure, or first-class query.
         * Proves a first-class join node `rawJoin db2 db1 := RawNode.row db2 db1` executes
           `EmployeeDepartment ⋈ DepartmentManager` across TWO distinct databases with zero
           `Graph` stratification.
         * Derives `par` on `rawPair` as a theorem from `rowLeft` (no hardcoded `par` rule).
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

namespace FosAudit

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

-- ============================================================================
-- 1. REACHABILITY COMPLETENESS VS. TYPE-INHABITATION COMPLETENESS
-- ============================================================================

/-- Type encodings in pure `RawNode` using cardinality semantics `|N| = ∑ |L|^|R|`. -/
def tyZero   : RawNode := rawZero                              -- |0| = 0
def tyOne    : RawNode := rawOne                               -- |1| = 1
def tyTwo    : RawNode := rawBool                              -- |2| = 2
def ty2to2   : RawNode := RawNode.row tyTwo tyTwo              -- |2→2| = 2^2 = 4

theorem ty_cards :
    tyZero.card = 0 ∧ tyOne.card = 1 ∧ tyTwo.card = 2 ∧ ty2to2.card = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ty_expected_arrow_cards :
    (RawNode.row tyZero tyZero).card = 1 ∧
    (RawNode.row tyOne  tyZero).card = 1 ∧
    (RawNode.row tyZero tyOne).card  = 0 ∧
    (RawNode.row tyTwo  tyOne).card  = 2 ∧
    (RawNode.row tyTwo  tyTwo).card  = 4 ∧
    (RawNode.row tyTwo  ty2to2).card = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In an empty workspace `[]`, `evalReachable [] k a` can ONLY ever contain `a`. -/
theorem evalReachable_empty_eq (a y : RawNode) (k : Nat) :
    y ∈ evalReachable [] k a ↔ y = a := by
  induction k with
  | zero => simp [evalReachable]
  | succ k ih =>
    simp only [evalReachable, List.mem_append, ih, mem_stepFrontier_iff,
               List.not_mem_nil, and_false, exists_false, or_false]

/-- In an empty workspace `[]`, `pathDep [] a b` is inhabited iff `a = b`, and when `a = b`
    it has a UNIQUE witness `⟨0, ⟨rfl⟩⟩`! -/
theorem pathDep_empty_only_zero {a b : RawNode} (w : pathDep [] a b) :
    w.1 = 0 ∧ a = b := by
  rcases w with ⟨k, wk⟩
  cases k with
  | zero => exact ⟨rfl, wk.down⟩
  | succ k' =>
    rcases wk with ⟨_, _, ⟨i, _⟩⟩
    exact Fin.elim0 i

theorem pathDep_empty_unique (a : RawNode) (w₁ w₂ : pathDep [] a a) : w₁ = w₂ := by
  rcases w₁ with ⟨k₁, u₁⟩
  rcases w₂ with ⟨k₂, u₂⟩
  cases k₁ with
  | succ _ => rcases u₁ with ⟨_, _, ⟨i, _⟩⟩; exact Fin.elim0 i
  | zero =>
    cases k₂ with
    | succ _ => rcases u₂ with ⟨_, _, ⟨i, _⟩⟩; exact Fin.elim0 i
    | zero =>
      rcases u₁ with ⟨h1⟩
      rcases u₂ with ⟨h2⟩
      rfl

/-- Helper: `solveRows [] k [(L, R)]` finds row `0` iff `L = R`! -/
theorem solveRows_empty_iff (L R : RawNode) (k : Nat) :
    ⟨0, by simp⟩ ∈ solveRows [] k [(L, R)] ↔ L = R := by
  unfold solveRows
  simp only [List.mem_filter, decide_eq_true_eq, evalReachable_empty_eq]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨mem_finList _, h⟩

/-- **Audit Theorem 1a (Reachability vs. Type Inhabitation Table over Empty Workspace `Γ = []`):**
    Compares `solveRows [] k [(L, R)]` and `pathDep [] R L` against extensional cardinalities `|L|^|R|`:
    - `0 → 0` (card 1): found (`L = R = 0`), unique witness.
    - `0 → 1` (card 1): **MISSED** (`∀ k`, not solved — no exfalso / empty-domain elimination!).
    - `1 → 0` (card 0): correctly uninhabited (`∀ k`, not solved).
    - `1 → 2` (card 2): **MISSED** (`∀ k`, not solved — cannot project elements of `2`!).
    - `2 → 2` (card 4): finds **ONLY 1** witness (`id 2`), missing `const False`, `const True`, `not`!
    - `(2→2) → 2` (card 16): **MISSED** (`∀ k`, not solved — no higher-order evaluation!). -/
theorem audit_empty_workspace_inhabitation_gaps :
    -- 0 → 0 (expected 1): solved
    (⟨0, by decide⟩ ∈ solveRows [] 0 [(tyZero, tyZero)]) ∧
    -- 0 → 1 (expected 1): MISSED for all k!
    (∀ k, ⟨0, by decide⟩ ∉ solveRows [] k [(tyOne, tyZero)]) ∧
    -- 1 → 0 (expected 0): uninhabited for all k
    (∀ k, ⟨0, by decide⟩ ∉ solveRows [] k [(tyZero, tyOne)]) ∧
    -- 1 → 2 (expected 2): MISSED for all k!
    (∀ k, ⟨0, by decide⟩ ∉ solveRows [] k [(tyTwo, tyOne)]) ∧
    -- 2 → 2 (expected 4): solved, but UNIQUE witness (1 ≠ 4)!
    (⟨0, by decide⟩ ∈ solveRows [] 0 [(tyTwo, tyTwo)] ∧
      ∀ w₁ w₂ : pathDep [] tyTwo tyTwo, w₁ = w₂) ∧
    -- (2→2) → 2 (expected 16): MISSED for all k!
    (∀ k, ⟨0, by decide⟩ ∉ solveRows [] k [(tyTwo, ty2to2)]) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (solveRows_empty_iff tyZero tyZero 0).mpr rfl
  · intro k h; have heq := (solveRows_empty_iff tyOne tyZero k).mp h
    have hc := congrArg RawNode.card heq; cases hc
  · intro k h; have heq := (solveRows_empty_iff tyZero tyOne k).mp h
    have hc := congrArg RawNode.card heq; cases hc
  · intro k h; have heq := (solveRows_empty_iff tyTwo tyOne k).mp h
    have hc := congrArg RawNode.card heq; cases hc
  · exact (solveRows_empty_iff tyTwo tyTwo 0).mpr rfl
  · exact pathDep_empty_unique tyTwo
  · intro k h; have heq := (solveRows_empty_iff tyTwo ty2to2 k).mp h
    have hc := congrArg RawNode.card heq; cases hc

/-- **Audit Theorem 1b (Missing Reverse Direction of `pathDep_to_rRes` — Counterexample 1: Vacuous Domain):**
    In `Γ = []` with target row `T = [(tyZero, tyOne)]` (`1 → 0`):
    - `rRes` at base `rawZero` IS inhabited (because `pathDep [] rawZero tyOne` is empty!),
    - YET `pathDep [] tyOne tyZero` is EMPTY!
    Hence `pathDep_to_rRes` has NO converse in general. -/
theorem rRes_inhabited_but_pathDep_empty :
    let Γ : Graph := []
    let T : Graph := [(tyZero, tyOne)]
    Nonempty (rRes (rowTarget (fun j : Fin T.length => pathDep Γ rawZero (T[j]).1))
                   (rowDiag   (fun j : Fin T.length => pathDep Γ rawZero (T[j]).2)) () ⟨0, by decide⟩) ∧
    (pathDep Γ tyOne tyZero → False) := by
  constructor
  · refine ⟨(diag_rRes_equiv (fun j : Fin [(tyZero, tyOne)].length => pathDep [] rawZero ([(tyZero, tyOne)][j]).1)
                             (fun j : Fin [(tyZero, tyOne)].length => pathDep [] rawZero ([(tyZero, tyOne)][j]).2)
                             ⟨0, by decide⟩).invFun fun r => ?_⟩
    have ⟨_, heq⟩ := pathDep_empty_only_zero r
    exact False.elim (rawZero_ne_rawOne heq)
  · intro w
    have ⟨_, heq⟩ := pathDep_empty_only_zero w
    exact rawZero_ne_rawOne heq.symm

/-- **Audit Theorem 1c (Missing Reverse Direction of `pathDep_to_rRes` — Counterexample 2: Inhabited Domain!):**
    Even when BOTH `R` and `L` ARE inhabited from `rawZero`!
    Take `Γ = [(a, rawZero), (b, rawZero)]` with `a ≠ b`, and target `T = [(b, a)]`:
    - `pathDep Γ rawZero a` and `pathDep Γ rawZero b` are BOTH inhabited,
      so `rRes` IS inhabited (constant function returning `0 ──▸ b`),
    - YET `pathDep Γ a b` is EMPTY (no directed edge `a ──▸ b`, only common ancestor `rawZero`)! -/
theorem rRes_const_witness_not_pathDep :
    let a := rawTag 50 rawZero
    let b := rawTag 51 rawZero
    let Γ : Graph := [(a, rawZero), (b, rawZero)]
    let T : Graph := [(b, a)]
    Nonempty (pathDep Γ rawZero a) ∧
    Nonempty (pathDep Γ rawZero b) ∧
    Nonempty (rRes (rowTarget (fun j : Fin T.length => pathDep Γ rawZero (T[j]).1))
                   (rowDiag   (fun j : Fin T.length => pathDep Γ rawZero (T[j]).2)) () ⟨0, by decide⟩) ∧
    (pathDep Γ a b → False) := by
  intro a b Γ T
  have h0a : pathDep Γ rawZero a :=
    (canonPaths_equiv_pathDep Γ rawZero a).toFun
      ⟨1, CanonPath.snoc (CanonPath.nil rawZero) ⟨0, by decide⟩ rfl⟩
  have h0b : pathDep Γ rawZero b :=
    (canonPaths_equiv_pathDep Γ rawZero b).toFun
      ⟨1, CanonPath.snoc (CanonPath.nil rawZero) ⟨1, by decide⟩ rfl⟩
  refine ⟨⟨h0a⟩, ⟨h0b⟩,
    ⟨(diag_rRes_equiv (fun j : Fin T.length => pathDep Γ rawZero (T[j]).1)
                      (fun j : Fin T.length => pathDep Γ rawZero (T[j]).2)
                      ⟨0, by decide⟩).invFun (fun _ => h0b)⟩, fun w => ?_⟩
  have hreach : ∃ k, b ∈ evalReachable Γ k a := (eval_iff_pathDep Γ a b).mpr ⟨w⟩
  rcases hreach with ⟨k, hk⟩
  have hinv := evalReachable_invariant Γ (fun x => x = a) a rfl (by
    intro L R hmem hR
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · dsimp only [a, rawTag, RawNode.row, rawZero, RawNode.zero] at hR; cases hR
    · dsimp only [a, rawTag, RawNode.row, rawZero, RawNode.zero] at hR; cases hR)
  exact rawTag_ne_of_ne (by decide : 51 ≠ 50) (hinv k b hk)

-- ============================================================================
-- 2. AUDIT OF `Deriv.par` REACHABILITY GAP
-- ============================================================================

/-- **Audit Theorem 2 (`Deriv.par` Is NOT Covered by `evalReachable` Completeness!):**
    In `G := [(b₁, a₁), (b₂, a₂)]`:
    - `Deriv G (rawPair a₁ a₂) (rawPair b₁ b₂)` IS inhabited via `Deriv.par (.row 0) (.row 1)`.
    - YET `rawPair b₁ b₂ ∉ evalReachable G k (rawPair a₁ a₂)` for EVERY step budget `k : Nat`!
    Because `stepFrontier` never descends into `rawPair` components. -/
theorem deriv_par_missed_by_evalReachable :
    let a₁ := rawTag 60 rawZero
    let a₂ := rawTag 61 rawZero
    let b₁ := rawTag 62 rawZero
    let b₂ := rawTag 63 rawZero
    let G : Graph := [(b₁, a₁), (b₂, a₂)]
    Nonempty (Deriv G (rawPair a₁ a₂) (rawPair b₁ b₂)) ∧
    (∀ k, rawPair b₁ b₂ ∉ evalReachable G k (rawPair a₁ a₂)) := by
  intro a₁ a₂ b₁ b₂ G
  constructor
  · exact ⟨Deriv.par (Deriv.row ⟨0, by decide⟩) (Deriv.row ⟨1, by decide⟩)⟩
  · have hinv := evalReachable_invariant G (fun x => x = rawPair a₁ a₂) (rawPair a₁ a₂) rfl (by
      intro L R hmem hR
      simp only [G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have htl := (RowList.cons.inj (RawNode.mk.inj hR)).2.2; cases htl
      · have htl := (RowList.cons.inj (RawNode.mk.inj hR)).2.2; cases htl)
    intro k hmem
    have heq := hinv k (rawPair b₁ b₂) hmem
    exact rawTag_ne_of_ne (by decide : 62 ≠ 60) (rawPair_inj heq).1

-- ============================================================================
-- 3. `Graph := List (RawNode × RawNode)` VS. UNORDERED SET SEMANTICS
-- ============================================================================

/-- **Audit Theorem 3a (Reachability & Solver ARE Permutation- AND Duplicate-Invariant):**
    Whenever `G₁` and `G₂` have the same underlying set of rows (`∀ r, r ∈ G₁ ↔ r ∈ G₂`),
    `evalReachable` and `solveRows` agree identically! -/
theorem evalReachable_set_invariant {G₁ G₂ : Graph} (heq : ∀ r, r ∈ G₁ ↔ r ∈ G₂)
    (k : Nat) (a y : RawNode) :
    y ∈ evalReachable G₁ k a ↔ y ∈ evalReachable G₂ k a :=
  ⟨evalReachable_mono_graph (fun r h => (heq r).mp h) k a y,
   evalReachable_mono_graph (fun r h => (heq r).mpr h) k a y⟩

theorem solveRows_set_invariant {G₁ G₂ : Graph} (heq : ∀ r, r ∈ G₁ ↔ r ∈ G₂)
    (k : Nat) (T : Graph) (i : Fin T.length) :
    i ∈ solveRows G₁ k T ↔ i ∈ solveRows G₂ k T := by
  simp only [solveRows_iff_bounded]
  constructor
  · intro ⟨bp⟩
    exact evalReachable_sound G₂ k _ _ ((evalReachable_set_invariant heq k _ _).mp (evalReachable_complete G₁ bp))
  · intro ⟨bp⟩
    exact evalReachable_sound G₁ k _ _ ((evalReachable_set_invariant heq k _ _).mpr (evalReachable_complete G₂ bp))

/-- **Audit Theorem 3b (Witness `pathDep` IS Permutation-Invariant up to Exact `Equiv`):**
    Any row-preserving index bijection `σ : Fin G₁.length ≃ Fin G₂.length` induces a
    witness-preserving equivalence `CanonPath G₁ k a b ≃ CanonPath G₂ k a b` and
    `pathDep G₁ a b ≃ pathDep G₂ a b`! -/
private def mapCanonPath {G₁ G₂ : Graph} (f : Fin G₁.length → Fin G₂.length)
    (hf : ∀ i, G₂[f i] = G₁[i]) : {k : Nat} → {a b : RawNode} →
    CanonPath G₁ k a b → CanonPath G₂ k a b
  | _, _, _, .nil a => .nil a
  | _, _, _, .snoc p i hrow => .snoc (mapCanonPath f hf p) (f i) ((hf i).trans hrow)

private theorem mapCanonPath_comp {G₁ G₂ : Graph}
    (σ : Equiv (Fin G₁.length) (Fin G₂.length))
    (hσ : ∀ i, G₂[σ.toFun i] = G₁[i])
    (hσinv : ∀ j, G₁[σ.invFun j] = G₂[j]) :
    ∀ {k : Nat} {a b : RawNode} (p : CanonPath G₁ k a b),
      mapCanonPath σ.invFun hσinv (mapCanonPath σ.toFun hσ p) = p
  | _, _, _, .nil _ => rfl
  | _, _, _, .snoc p i hrow => by
    dsimp only [mapCanonPath]
    have ih := mapCanonPath_comp σ hσ hσinv p
    have hi : σ.invFun (σ.toFun i) = i := σ.left_inv i
    rw [ih]
    have hcongr : ∀ (j : Fin G₁.length) (hj : j = i) (hr : G₁[j] = (_, _)),
        CanonPath.snoc p j hr = CanonPath.snoc p i hrow := by
      intro j hj hr; subst hj; rfl
    exact hcongr (σ.invFun (σ.toFun i)) hi _

def pathDep_perm_equiv {G₁ G₂ : Graph}
    (σ : Equiv (Fin G₁.length) (Fin G₂.length))
    (hσ : ∀ i, G₂[σ.toFun i] = G₁[i]) :
    ∀ a b, Equiv (pathDep G₁ a b) (pathDep G₂ a b) := by
  have hσinv : ∀ j, G₁[σ.invFun j] = G₂[j] := fun j => by
    have h1 := hσ (σ.invFun j)
    have h2 : G₂[σ.toFun (σ.invFun j)] = G₂[j] := by simp only [σ.right_inv j]
    exact h1.symm.trans h2
  have cEquiv : ∀ a b, Equiv (Σ k, CanonPath G₁ k a b) (Σ k, CanonPath G₂ k a b) := fun a b =>
    { toFun := fun ⟨k, p⟩ => ⟨k, mapCanonPath σ.toFun hσ p⟩
      invFun := fun ⟨k, p⟩ => ⟨k, mapCanonPath σ.invFun hσinv p⟩
      left_inv := fun ⟨k, p⟩ => by
        dsimp only
        rw [mapCanonPath_comp σ hσ hσinv p]
      right_inv := fun ⟨k, p⟩ => by
        dsimp only
        have hback := mapCanonPath_comp (Equiv.symm σ) hσinv hσ p
        exact congrArg (Sigma.mk k) hback }
  intro a b
  exact Equiv.trans (Equiv.symm (canonPaths_equiv_pathDep G₁ a b))
          (Equiv.trans (cEquiv a b) (canonPaths_equiv_pathDep G₂ a b))

/-- **Audit Theorem 3c (Witness `pathDep` is NOT Duplicate-Invariant — Multiset Semantics!):**
    `G₁ = [(b, a)]` and `G₂ = [(b, a), (b, a)]` have the SAME underlying row set (`∀ r, r ∈ G₁ ↔ r ∈ G₂`)
    and IDENTICAL `evalReachable` sets, YET `tensorIter G₁ 1 a b` has a UNIQUE witness while
    `tensorIter G₂ 1 a b` has TWO STRICTLY DISTINCT witnesses! -/
theorem graph_duplicate_changes_witness_multiplicity :
    let a := rawTag 70 rawZero
    let b := rawTag 71 rawZero
    let G₁ : Graph := [(b, a)]
    let G₂ : Graph := [(b, a), (b, a)]
    (∀ r, r ∈ G₁ ↔ r ∈ G₂) ∧
    (∀ w₁ w₂ : tensorIter G₁ 1 a b, w₁ = w₂) ∧
    (∃ w₁ w₂ : tensorIter G₂ 1 a b, w₁ ≠ w₂) := by
  intro a b G₁ G₂
  refine ⟨?_, ?_, ?_⟩
  · intro r; simp [G₁, G₂]
  · intro w₁ w₂
    rcases w₁ with ⟨m₁, ⟨hm1⟩, ⟨i₁, hr1⟩⟩
    rcases w₂ with ⟨m₂, ⟨hm2⟩, ⟨i₂, hr2⟩⟩
    subst hm1; subst hm2
    have hi : i₁ = i₂ := Fin.ext (by
      have h1 : i₁.val < 1 := i₁.isLt
      have h2 : i₂.val < 1 := i₂.isLt
      omega)
    subst hi
    rfl
  · refine ⟨⟨a, ⟨rfl⟩, ⟨⟨0, by decide⟩, rfl⟩⟩,
            ⟨a, ⟨rfl⟩, ⟨⟨1, by decide⟩, rfl⟩⟩, ?_⟩
    intro heq
    have hidx := congrArg (fun w : tensorIter G₂ 1 a b => w.2.2.1.val) heq
    cases hidx

-- ============================================================================
-- 4. WORKFLOW REACHABILITY VS. TRUE SESSION FIDELITY
-- ============================================================================

def stReq      : RawNode := rawTag 80 rawZero
def stWaitAuth : RawNode := rawTag 81 rawZero
def stAuthed   : RawNode := rawTag 82 rawZero
def stApprove  : RawNode := rawTag 83 rawZero
def stReject   : RawNode := rawTag 84 rawZero
def stExec     : RawNode := rawTag 85 rawZero
def stCancel   : RawNode := rawTag 86 rawZero
def stDone     : RawNode := rawTag 87 rawZero
def stWrong    : RawNode := rawTag 88 rawZero

def sid1 : RawNode := rawTag 90 rawZero
def sid2 : RawNode := rawTag 91 rawZero

/-- **Audit Theorem 4a (Double Consumption Allowed in Bare `Deriv`, Rejected by `Deriv.IsAffine`):**
    In a workflow workspace with ONE authorization row `(stAuthed, stWaitAuth)`:
    - Bare `Deriv` allows consuming that authorization TWICE (`edgeUses 0 = 2`).
    - Adding `Deriv.IsAffine` provably REJECTS double consumption while admitting single use! -/
theorem session_double_consumption_vs_affine :
    let G : Graph := [(stAuthed, stWaitAuth), (stExec, stAuthed)]
    let wSingle : Deriv G stWaitAuth stExec :=
      Deriv.cut (Deriv.row ⟨0, by decide⟩) (Deriv.row ⟨1, by decide⟩)
    let wDouble : Deriv G (rawPair stWaitAuth stWaitAuth) (rawPair stExec stExec) :=
      Deriv.par wSingle wSingle
    wSingle.IsAffine ∧ ¬ wDouble.IsAffine ∧ wDouble.edgeUses ⟨0, by decide⟩ = 2 := by
  intro G wSingle wDouble
  refine ⟨?_, ?_, rfl⟩
  · intro i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => simp [wSingle, Deriv.edgeUses]
    | 1 => simp [wSingle, Deriv.edgeUses]
  · intro haff
    have h0 := haff ⟨0, by decide⟩
    have h2 : wDouble.edgeUses ⟨0, by decide⟩ = 2 := rfl
    omega

/-- **Audit Theorem 4b (Concurrent Session Hijack Counterexample When Unscoped!):**
    Two simultaneous workflow instances `req1 → stWaitAuth` and `req2 → stWaitAuth` sharing
    an unscoped state `stWaitAuth`: authorizing ONLY instance 1 via `(stAuthed, stWaitAuth)`
    allows instance 2 to HIJACK that authorization and execute! -/
theorem concurrent_unscoped_session_hijack :
    let req1 := rawTag 92 rawZero
    let req2 := rawTag 93 rawZero
    let G_hijack : Graph :=
      [(stWaitAuth, req1), (stWaitAuth, req2), (stAuthed, stWaitAuth), (stExec, stAuthed)]
    stExec ∈ evalReachable G_hijack 3 req2 :=
  evalReachable_complete _
    (BoundedPath.snoc
      (BoundedPath.snoc
        (BoundedPath.snoc (BoundedPath.nil 0 (rawTag 93 rawZero)) ⟨1, by decide⟩ rfl rfl)
        ⟨2, by decide⟩ rfl rfl)
      ⟨3, by decide⟩ rfl rfl)

/-- **Audit Theorem 4c (Concurrent Session Isolation via Scoped Capability Pairing `rawPair sid state`):**
    When each concurrent instance tags its states with its session capability (`rawPair sid state`):
    - Authorizing instance 1 (`(rawPair sid1 stAuthed, rawPair sid1 stWaitAuth)`) allows instance 1
      to execute (`rawPair sid1 stExec ∈ evalReachable`),
    - Instance 2 CANNOT consume instance 1's authorization for ANY step budget `k : Nat`! -/
def gConcurrentScoped : Graph :=
  [ (rawPair sid1 stWaitAuth, rawPair sid1 stReq),
    (rawPair sid1 stAuthed,   rawPair sid1 stWaitAuth),
    (rawPair sid1 stExec,     rawPair sid1 stAuthed),
    (rawPair sid2 stWaitAuth, rawPair sid2 stReq),
    (rawPair sid2 stExec,     rawPair sid2 stAuthed) ]

theorem concurrent_scoped_session_isolated :
    rawPair sid1 stExec ∈ evalReachable gConcurrentScoped 3 (rawPair sid1 stReq) ∧
    (∀ k, rawPair sid2 stExec ∉ evalReachable gConcurrentScoped k (rawPair sid2 stReq)) := by
  constructor
  · exact evalReachable_complete gConcurrentScoped
      (BoundedPath.snoc
        (BoundedPath.snoc
          (BoundedPath.snoc (BoundedPath.nil 0 (rawPair sid1 stReq)) ⟨0, by decide⟩ rfl rfl)
          ⟨1, by decide⟩ rfl rfl)
        ⟨2, by decide⟩ rfl rfl)
  · have hinv := evalReachable_invariant gConcurrentScoped
      (fun x => x = rawPair sid2 stReq ∨ x = rawPair sid2 stWaitAuth)
      (rawPair sid2 stReq) (.inl rfl) (by
        intro L R hmem hR
        simp only [gConcurrentScoped, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hR with h | h
          · exact absurd (rawPair_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · exact absurd (rawPair_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
        · rcases hR with h | h
          · exact absurd (rawPair_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · exact absurd (rawPair_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
        · rcases hR with h | h
          · exact absurd (rawPair_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · exact absurd (rawPair_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
        · exact .inr rfl
        · rcases hR with h | h
          · exact absurd (rawPair_inj h).2 (rawTag_ne_of_ne (by decide : 82 ≠ 80))
          · exact absurd (rawPair_inj h).2 (rawTag_ne_of_ne (by decide : 82 ≠ 81)))
    intro k hmem
    rcases hinv k (rawPair sid2 stExec) hmem with h | h
    · exact rawTag_ne_of_ne (by decide : 85 ≠ 80) (rawPair_inj h).2
    · exact rawTag_ne_of_ne (by decide : 85 ≠ 81) (rawPair_inj h).2

/-- **Audit Theorem 4d (Incompatible Protocol Handler & Completed Session Quiescence vs. Monotonicity):**
    1. Connecting a handler producing `stWrong` instead of `stAuthed` NEVER reaches `stExec` (`∀ k`).
    2. Once completed at `stDone`, `stepFrontier gSessionDone [stDone] = []` (quiescent),
       YET because `evalReachable` is monotonic, appending a rogue transition `(stExec, stDone)`
       CAN resume a completed session — proving that irrevocable session closure cannot come from
       plain monotonic set union alone (it requires linear token consumption or an owner grant!). -/
theorem session_incompatible_and_completion_boundary :
    let gBadHandler : Graph := [(stWaitAuth, stReq), (stWrong, stWaitAuth), (stExec, stAuthed)]
    let gDone       : Graph := [(stDone, stExec)]
    let gRogue      : Graph := gDone ++ [(stExec, stDone)]
    (∀ k, stExec ∉ evalReachable gBadHandler k stReq) ∧
    (stepFrontier gDone [stDone] = []) ∧
    (stExec ∈ evalReachable gRogue 1 stDone) := by
  intro gBadHandler gDone gRogue
  refine ⟨?_, ?_, ?_⟩
  · have hinv := evalReachable_invariant gBadHandler
      (fun x => x = stReq ∨ x = stWaitAuth ∨ x = stWrong) stReq (.inl rfl) (by
        intro L R hmem hR
        simp only [gBadHandler, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · rcases hR with h | h | h
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide)))
    intro k hmem
    rcases hinv k stExec hmem with h | h | h
    · exact rawTag_ne_of_ne (by decide : 85 ≠ 80) h
    · exact rawTag_ne_of_ne (by decide : 85 ≠ 81) h
    · exact rawTag_ne_of_ne (by decide : 85 ≠ 88) h
  · simp only [stepFrontier, gDone, List.flatMap_cons, List.flatMap_nil, List.append_nil,
               List.filterMap_cons, List.filterMap_nil]
    have hne : stExec ≠ stDone := rawTag_ne_of_ne (by decide)
    simp [hne]
  · exact evalReachable_complete gRogue
      (BoundedPath.snoc (BoundedPath.nil 0 stDone) ⟨1, by decide⟩ rfl rfl)

-- ============================================================================
-- 5. MINIMAL HIGHER-ORDER REFLECTION PROTOTYPE (`HStep` ON PURE `RawNode`!)
-- ============================================================================
-- Combines `FosKernel.Step` (`chain` + `rowLeft`/`rowRight`, unifying `Node` and workspace!)
-- with `FosCore`'s witness-relevant row indices (`Fin (nodeRows env).length`)!

/-- Extract the row list of a pure `RawNode`. -/
def nodeRows : RawNode → List (RawNode × RawNode)
  | .mk rs => rowListToList rs

/-- Build a pure `RawNode` from a list of rows. -/
def ofRowList (rs : List (RawNode × RawNode)) : RawNode :=
  .mk (listToRowList rs)

theorem nodeRows_ofRowList (rs : List (RawNode × RawNode)) :
    nodeRows (ofRowList rs) = rs := by
  induction rs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨L, R⟩
    simp only [ofRowList, nodeRows, listToRowList, rowListToList] at ih ⊢
    exact congrArg ((L, R) :: ·) ih

/-- Pure-node row replacement at exact index `k` (witness-bearing counterpart of `FosKernel.Replaces`). -/
def replaceAt (rs : List (RawNode × RawNode)) (k : Nat) (row : RawNode × RawNode) :
    List (RawNode × RawNode) :=
  match rs, k with
  | [], _ => []
  | _ :: tl, 0 => row :: tl
  | hd :: tl, k + 1 => hd :: replaceAt tl k row

/-- **Minimal Higher-Order Witness-Bearing Calculus `HStep env x out`:**
    NO separate `Graph` type — `env : RawNode` IS an ordinary node!
    5 constructors:
    - `hit`: direct row lookup in `env` at exact index `i`.
    - `id`: unit-gated identity (`(0,0) ∈ env`, preserving `emptyStep`).
    - `chain`: **Reflection!** A row `(head, proj)` in `env` executes `proj` on `x` and `head` on `v`.
    - `rowLeft` / `rowRight`: structural descent inside any row of a compound `body : RawNode`
      (replaces hardcoded `Deriv.par`!). -/
inductive HStep : RawNode → RawNode → RawNode → Type where
  | hit {env x out : RawNode} (i : Fin (nodeRows env).length)
      (hrow : (nodeRows env)[i] = (out, x)) : HStep env x out
  | id {env x : RawNode} (i : Fin (nodeRows env).length)
      (hunit : (nodeRows env)[i] = (rawZero, rawZero)) : HStep env x x
  | chain {env head proj x v out : RawNode} (i : Fin (nodeRows env).length)
      (hrow : (nodeRows env)[i] = (head, proj))
      (s₁ : HStep proj x v) (s₂ : HStep head v out) : HStep env x out
  | rowLeft {env body l r l' : RawNode} (k : Fin (nodeRows body).length)
      (hget : (nodeRows body)[k] = (l, r))
      (s : HStep env l l') :
      HStep env body (ofRowList (replaceAt (nodeRows body) k.val (l', r)))
  | rowRight {env body l r r' : RawNode} (k : Fin (nodeRows body).length)
      (hget : (nodeRows body)[k] = (l, r))
      (s : HStep env r r') :
      HStep env body (ofRowList (replaceAt (nodeRows body) k.val (l, r')))

/-- Multi-step transitive closure `HReach env a b` (witness-bearing!). -/
inductive HReach (env : RawNode) : RawNode → RawNode → Type where
  | refl (a : RawNode) : HReach env a a
  | step {a b c : RawNode} : HStep env a b → HReach env b c → HReach env a c

/-- **Prototype Theorem 5a (`par` Derived as a Theorem — NO Hardcoded `par` Constructor!):**
    In `HReach`, parallel evaluation on `rawPair a₁ a₂` emerges directly from TWO `HStep.rowLeft`
    steps at indices `0` and `1`! -/
def hreach_derives_par {env a₁ b₁ a₂ b₂ : RawNode}
    (s₁ : HStep env a₁ b₁) (s₂ : HStep env a₂ b₂) :
    HReach env (rawPair a₁ a₂) (rawPair b₁ b₂) :=
  let step1 : HStep env (rawPair a₁ a₂) (rawPair b₁ a₂) :=
    HStep.rowLeft (body := rawPair a₁ a₂) ⟨0, by simp [rawPair, nodeRows, rowListToList]⟩ rfl s₁
  let step2 : HStep env (rawPair b₁ a₂) (rawPair b₁ b₂) :=
    HStep.rowLeft (body := rawPair b₁ a₂) ⟨1, by simp [rawPair, nodeRows, rowListToList]⟩ rfl s₂
  HReach.step step1 (HReach.step step2 (HReach.refl _))

/-- **Prototype Theorem 5b (First-Class Join Query as a Pure `RawNode` Applied to TWO Different DBs!):**
    The relational join `R₁ ⋈ R₂` is literally the single-row pure node `rawJoin R₂ R₁ := RawNode.row R₂ R₁`!
    Passing TWO different `(EmpDept, DeptMgr)` databases as ordinary `RawNode` values evaluates the
    join directly via `HStep.chain` — zero `DB_JOIN` opcode, zero separate `Graph` layer! -/
def rawJoin (rel2 rel1 : RawNode) : RawNode :=
  RawNode.row rel2 rel1

def qEmp1 : RawNode := rawTag 100 rawZero
def qEmp2 : RawNode := rawTag 101 rawZero
def qDep1 : RawNode := rawTag 102 rawZero
def qDep2 : RawNode := rawTag 103 rawZero
def qMgr1 : RawNode := rawTag 104 rawZero
def qMgr2 : RawNode := rawTag 105 rawZero

def dbA_empDept : RawNode := ofRowList [(qDep1, qEmp1)]
def dbA_deptMgr : RawNode := ofRowList [(qMgr1, qDep1)]

def dbB_empDept : RawNode := ofRowList [(qDep2, qEmp2)]
def dbB_deptMgr : RawNode := ofRowList [(qMgr2, qDep2)]

/-- Apply the SAME first-class join combinator `rawJoin` to Database A and Database B! -/
def hstep_first_class_join_A : HStep (rawJoin dbA_deptMgr dbA_empDept) qEmp1 qMgr1 :=
  HStep.chain ⟨0, by decide⟩ rfl
    (HStep.hit ⟨0, by decide⟩ rfl)
    (HStep.hit ⟨0, by decide⟩ rfl)

def hstep_first_class_join_B : HStep (rawJoin dbB_deptMgr dbB_empDept) qEmp2 qMgr2 :=
  HStep.chain ⟨0, by decide⟩ rfl
    (HStep.hit ⟨0, by decide⟩ rfl)
    (HStep.hit ⟨0, by decide⟩ rfl)

/-- **Prototype Theorem 5c (Nested Higher-Order Handler Installation via `HStep.chain`):**
    A handler node `hInstall := RawNode.row dbA_deptMgr dbA_empDept` can itself be nested inside an
    outer coordinator node `outer := RawNode.row (ofRowList [(qMgr2, qMgr1)]) hInstall` and executed
    in ONE reflected `HStep.chain`! -/
def hstep_nested_handler_install :
    HStep (RawNode.row (ofRowList [(qMgr2, qMgr1)]) (rawJoin dbA_deptMgr dbA_empDept)) qEmp1 qMgr2 :=
  HStep.chain ⟨0, by decide⟩ rfl
    hstep_first_class_join_A
    (HStep.hit ⟨0, by decide⟩ rfl)

end FosAudit
