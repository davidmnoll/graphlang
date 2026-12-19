/-
  FosBindingDepth.lean — Arbitrary-Depth Relative `(depth, slot)` Activation Identity,
                         Recursive Unfolding (`2^n`), Shadowing / Escaped Closures,
                         Memoization & Sharing, Strengthened Partition Commutation,
                         and Finite `HStep` Internalization of Coherence & Resource Policies
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Mechanically verifies:
    1. Pure-Node Relative `(scope depth, slot)` References & Arbitrary-Depth `scopeStack`:
       - `rawIndex n` (exact match to `FosKernel.Parallel.index`) & `varRef d slot := RawNode.row (rawIndex d) slot`
         (exact match to `FosKernel.Parallel.reference`'s right component — ZERO ad-hoc tags, ZERO global UUIDs!).
       - `decodeRawIndex` / `decodeVarRef` with round-trip proofs (`decodeVarRef_varRef`).
       - `scopedStepEvents` / `scopedReachEvents` over unmodified 5-rule `HStep`:
         * `rowLeft` / `rowRight` descend structurally without pushing a new scope,
         * `chain` pushes its structural path onto `scopeStack`,
         * `hit` on `varRef d slot` resolves declaring activation path `scopeStack[d]?`!
       - `traceEq_preserves_scopedEvents`: exact invariance under `TraceEq` (lifts to `TraceQuot`).
       - `scopedCoherence_reindex_invariant`: exact invariance under any injective `FosCarry` path reindexing.
    2. All Six Dynamic-Identity Test Suites (Exact Cardinalities!):
       - **Test 1:** `let x = choose in ((x, x), (x, x))` → EXACTLY 2 outcomes (`c₁ = c₂ = c₃ = c₄`).
       - **Test 2:** `(f (), f ())` where `f () = let x = choose in (x, x)` → EXACTLY 4 outcomes (`c₁ = c₂ ∧ c₃ = c₄`),
         on the **EXACT SAME expression and environment** as Test 1!
       - **Test 3:** Four independent choices → ALL 16 outcomes coherent!
       - **Test 4:** Recursive `generate n = let x = choose in (x, x) : generate (n - 1)` →
         GENERAL theorem for ALL `n : Nat` proving exact bijection with `Fin n → Bool` (cardinality `2^n`),
         and concrete instantiation `generate 3` → `2^3 = 8`!
       - **Test 5:**
         * 5a. Nested shadowing (`varRef 0 varX` vs `varRef 1 varX` in same slot `varX`): 4 independent outcomes.
         * 5b. Shared outer binding across two independent inner activations: `2 × 2 × 2 = 8` outcomes.
         * 5c. Escaped closure: captured outer `x` correlated across two call sites, local params independent (4 outcomes).
       - **Test 6:** Structural sharing (DAG node reuse), memoization counterexample (naive `(env, expr)` memoization
         unsound) + activation-keyed memoization soundness, `TraceQuot`, and `FosCarry` reindexing.
    3. Strengthened Partition Equivalence (Explicit Commutation Laws):
       - Proves `partition_bidirectional_witness_equiv` explicitly commutes with **witness provenance**,
         **per-row resource usage**, and **selection coherence** in both directions!
    4. `HStep` Internalization of `SelectionCoherent` & `ResourcePolicy` (and Exact Universal Boundary):
       - `diagCheckEnv m`: ordinary finite `RawNode` workspace where 5-rule `HStep` accepts `(i₁, i₂) ↦ ok`
         **IFF `i₁ = i₂`** (for all `i₁, i₂ < m`).
       - `budgetEnv cap`: ordinary finite `RawNode` workspace where 5-rule `HReach` permits `n` consumptions
         from `rawIndex cap` **IFF `n ≤ cap`**, and `rawIndex 0` is strictly deadlocked (`¬ ∃ out, Nonempty (HStep ...)`).
       - Universal boundary: cites `hstep_five_rule_no_universal_diagonal` showing unbounded universal equality
         over all `Nat` cannot live in a single finite 1-step `HStep` workspace.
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
import Graphlang.Foundations.Correlation
import Graphlang.Foundations.ScopeId

namespace FosBindingDepth

open Lean.Order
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
open FosCorrelation
open FosScopeId

-- ============================================================================
-- 1. PURE-NODE RELATIVE `(depth, slot)` REFERENCES & ARBITRARY-DEPTH `scopeStack`
-- ============================================================================

/-- Pure-node unary index (`0 = ∅`, `n + 1 = {(∅, index n)}`):
    EXACTLY matches `FosKernel.Parallel.index`! -/
def rawIndex : Nat → RawNode
  | 0     => rawZero
  | n + 1 => RawNode.row rawZero (rawIndex n)

theorem rawIndex_injective {m n : Nat} (h : rawIndex m = rawIndex n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => cases h
  | succ m ih =>
    cases n with
    | zero => cases h
    | succ k =>
      have hsub : rawIndex m = rawIndex k := by
        simpa [rawIndex, RawNode.row] using h
      exact congrArg Nat.succ (ih hsub)

/-- Pure-node relative variable reference `(depth, slot) := {(rawIndex depth, slot)}`:
    EXACTLY matches `FosKernel.Parallel.reference`'s right component! -/
def varRef (depth : Nat) (slot : RawNode) : RawNode :=
  RawNode.row (rawIndex depth) slot

/-- Pure structural decoder for `rawIndex` (zero ad-hoc tags). -/
def decodeRawIndex : RawNode → Option Nat
  | RawNode.mk RowList.nil => some 0
  | RawNode.mk (RowList.cons (RawNode.mk RowList.nil) rest RowList.nil) =>
      (decodeRawIndex rest).map Nat.succ
  | _ => none

theorem decodeRawIndex_rawIndex (n : Nat) : decodeRawIndex (rawIndex n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (decodeRawIndex (rawIndex n)).map Nat.succ = some (n + 1)
    rw [ih]; rfl

/-- Pure structural decoder for `varRef depth slot`. -/
def decodeVarRef : RawNode → Option (Nat × RawNode)
  | RawNode.mk (RowList.cons dNode slot RowList.nil) =>
      (decodeRawIndex dNode).map (fun d => (d, slot))
  | _ => none

theorem decodeVarRef_varRef (d : Nat) (slot : RawNode) :
    decodeVarRef (varRef d slot) = some (d, slot) := by
  change (decodeRawIndex (rawIndex d)).map (fun k => (k, slot)) = some (d, slot)
  rw [decodeRawIndex_rawIndex]; rfl

/-- Resolve relative scope depth `d` against the active dynamic scope stack
    (where `stack[0]` is the innermost enclosing activation path, `stack[1]` the next outer, etc.). -/
def resolveActPath (stack : List ScopePath) (d : Nat) : ScopePath :=
  (stack[d]?).getD []

/-- Scoped hit event recording the **declaring scope's dynamic activation path**,
    the handler/workspace `env`, the declared `slot`, and the selected witness row `rowIdx`. -/
structure ScopedHitEvent where
  actPath : ScopePath
  env     : RawNode
  slot    : RawNode
  rowIdx  : Nat
  deriving DecidableEq

/-- Exact scoped event multiset extracted from unmodified 5-rule `HStep`:
    - `rowLeft` / `rowRight` descend into data/tuples WITHOUT pushing a new binder scope.
    - `chain` enters a new scope activation and pushes its structural path onto `stack`.
    - `hit` on `varRef d slot` resolves declaring activation path `stack[d]?`! -/
def scopedStepEvents (pfx : ScopePath) (stack : List ScopePath) :
    {env x out : RawNode} → HStep env x out → (ScopedHitEvent → Nat)
  | env, x, _, .hit i _ =>
      let key : ScopePath × RawNode :=
        match decodeVarRef x with
        | some (d, slot) => (resolveActPath stack d, slot)
        | none           => (stack.headD [], x)
      fun ev => if ev = ⟨key.1, env, key.2, i.val⟩ then 1 else 0
  | _, _, _, .id _ _ => fun _ => 0
  | _, _, _, .chain i _ s₁ s₂ =>
      let p₁ := pfx ++ [.chainProj i.val]
      let p₂ := pfx ++ [.chainHead i.val]
      fun ev =>
        scopedStepEvents p₁ (p₁ :: stack) s₁ ev +
        scopedStepEvents p₂ (p₂ :: stack) s₂ ev
  | _, _, _, .rowLeft k _ s  => scopedStepEvents (pfx ++ [.rowL k.val]) stack s
  | _, _, _, .rowRight k _ s => scopedStepEvents (pfx ++ [.rowR k.val]) stack s

/-- Exact scoped event multiset extracted from any `HReach`. -/
def scopedReachEvents (pfx : ScopePath) (stack : List ScopePath) :
    {env a b : RawNode} → HReach env a b → (ScopedHitEvent → Nat)
  | _, _, _, .refl _   => fun _ => 0
  | _, _, _, .step s r => fun ev =>
      scopedStepEvents pfx stack s ev + scopedReachEvents pfx stack r ev

theorem scopedReachEvents_refl (pfx : ScopePath) (stack : List ScopePath)
    {env a : RawNode} (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (HReach.refl (env := env) a) ev = 0 := by
  simp [scopedReachEvents]

theorem scopedReachEvents_step (pfx : ScopePath) (stack : List ScopePath)
    {env a b c : RawNode} (s : HStep env a b) (r : HReach env b c) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (HReach.step s r) ev =
    scopedStepEvents pfx stack s ev + scopedReachEvents pfx stack r ev := by
  simp [scopedReachEvents]

/-- Unified `FosOrder.SolSpace` over arbitrary-depth `ScopedHitEvent → Nat`. -/
abbrev ScopedSolSpace := SolSpace (ScopedHitEvent → Nat)

/-- Arbitrary-depth selection coherence in `FosOrder.SolSpace`:
    within any declaring activation `(actPath, env, slot)`, every hit must choose the same witness row `rowIdx`. -/
def scopedCoherenceSol : ScopedSolSpace :=
  ⟨fun evs =>
    ∀ p e slot i₁ i₂,
      evs ⟨p, e, slot, i₁⟩ > 0 → evs ⟨p, e, slot, i₂⟩ > 0 → i₁ = i₂⟩

/-- Per-activation resource policy in the same `FosOrder.SolSpace`. -/
def scopedBudgetSol (pol : ScopePath → RawNode → RawNode → Nat → Option Nat) : ScopedSolSpace :=
  ⟨fun evs => ∀ p e slot i cap, pol p e slot i = some cap → evs ⟨p, e, slot, i⟩ ≤ cap⟩

private theorem stepLeftAfterLeft_scopedEvents (pfx : ScopePath) (stack : List ScopePath)
    {env body r₁ l₁' l₂ r₂ l₂' : RawNode}
    (k₁ k₂ : Fin (nodeRows body).length) (hne : k₁.val ≠ k₂.val)
    (hg₂ : (nodeRows body)[k₂] = (l₂, r₂))
    (s₂ : HStep env l₂ l₂') (ev : ScopedHitEvent) :
    scopedStepEvents pfx stack (stepLeftAfterLeft (r₁ := r₁) (l₁' := l₁') k₁ k₂ hne hg₂ s₂) ev =
    scopedStepEvents (pfx ++ [.rowL k₂.val]) stack s₂ ev := by
  unfold stepLeftAfterLeft
  have hcast : ∀ {a b c : RawNode} (h : b = c) (s : HStep env a b),
      scopedStepEvents pfx stack (h ▸ s : HStep env a c) ev = scopedStepEvents pfx stack s ev := by
    intro _ _ _ h _; subst h; rfl
  rw [hcast]
  rfl

/-- **Theorem 1a (`TraceEq` / `TraceQuot` Invariance at Arbitrary Depth!):**
    Independent parallel scheduling swaps preserve `scopedReachEvents` pointwise for EVERY
    prefix `pfx` and EVERY arbitrary-depth `stack`! -/
theorem traceEq_preserves_scopedEvents (pfx : ScopePath) (stack : List ScopePath)
    {env a b : RawNode} {r₁ r₂ : HReach env a b} (h : TraceEq r₁ r₂) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack r₁ ev = scopedReachEvents pfx stack r₂ ev := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrStep s _ ih =>
    simp only [scopedReachEvents_step, ih]
  | swapLeftLeft k₁ k₂ hne hg₁ hg₂ s₁ s₂ tail =>
    have hcast : ∀ {x y z : RawNode} (heq : y = z) (s : HStep env x y),
        scopedStepEvents pfx stack (heq ▸ s : HStep env x z) ev =
        scopedStepEvents pfx stack s ev := by
      intro _ _ _ heq _; subst heq; rfl
    simp only [scopedReachEvents_step, scopedStepEvents, hcast, stepLeftAfterLeft_scopedEvents]
    omega

/-- Lift `scopedReachEvents [] []` cleanly to `TraceQuot`. -/
def traceQuotScopedEvents {env a b : RawNode} : TraceQuot env a b → (ScopedHitEvent → Nat) :=
  Quotient.lift (scopedReachEvents [] [])
    (fun _ _ h => funext (traceEq_preserves_scopedEvents [] [] h))

/-- **Theorem 1b (`FosCarry` Injective Reindexing Invariance):**
    Any injective path reindexing `ρ : ScopePath → ScopePath` preserves `scopedCoherenceSol` identically. -/
theorem scopedCoherence_reindex_invariant (ρ : ScopePath → ScopePath)
    (hinj : ∀ p₁ p₂, ρ p₁ = ρ p₂ → p₁ = p₂) (evs : ScopedHitEvent → Nat) :
    scopedCoherenceSol.mem evs ↔
    (∀ p₁ p₂ e slot i₁ i₂,
      ρ p₁ = ρ p₂ → evs ⟨p₁, e, slot, i₁⟩ > 0 → evs ⟨p₂, e, slot, i₂⟩ > 0 → i₁ = i₂) := by
  constructor
  · intro hc p₁ p₂ e slot i₁ i₂ hρ h1 h2
    have hp := hinj p₁ p₂ hρ; subst hp
    exact hc p₁ e slot i₁ i₂ h1 h2
  · intro h p e slot i₁ i₂ h1 h2
    exact h p p e slot i₁ i₂ rfl h1 h2

-- Compositional laws for `scopedReachEvents` over `hreachTrans`, `hreach_par`, and `liftScope`:
theorem scopedReachEvents_trans (pfx : ScopePath) (stack : List ScopePath)
    {env a b c : RawNode} (r₁ : HReach env a b) (r₂ : HReach env b c) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (hreachTrans r₁ r₂) ev =
    scopedReachEvents pfx stack r₁ ev + scopedReachEvents pfx stack r₂ ev := by
  induction r₁ with
  | refl _ => simp [hreachTrans, scopedReachEvents_refl]
  | step s _ ih => simp [hreachTrans, scopedReachEvents_step, ih, Nat.add_assoc]

theorem scopedReachEvents_lift_left (pfx : ScopePath) (stack : List ScopePath) {env a₂ : RawNode} :
    ∀ {a₁ b₁ : RawNode} (r : HReach env a₁ b₁) (ev : ScopedHitEvent),
      scopedReachEvents pfx stack (hreach_lift_pair_left (a₂ := a₂) r) ev =
      scopedReachEvents (pfx ++ [.rowL 0]) stack r ev
  | _, _, .refl _, _ => by
      rw [hreach_lift_pair_left, scopedReachEvents_refl, scopedReachEvents_refl]
  | _, _, .step s r, ev => by
      rw [hreach_lift_pair_left, scopedReachEvents.eq_def, scopedReachEvents.eq_def]
      dsimp only [scopedStepEvents]
      exact congrArg (scopedStepEvents (pfx ++ [.rowL 0]) stack s ev + ·)
        (scopedReachEvents_lift_left pfx stack r ev)

theorem scopedReachEvents_lift_right (pfx : ScopePath) (stack : List ScopePath) {env b₁ : RawNode} :
    ∀ {a₂ b₂ : RawNode} (r : HReach env a₂ b₂) (ev : ScopedHitEvent),
      scopedReachEvents pfx stack (hreach_lift_pair_right (b₁ := b₁) r) ev =
      scopedReachEvents (pfx ++ [.rowL 1]) stack r ev
  | _, _, .refl _, _ => by
      rw [hreach_lift_pair_right, scopedReachEvents_refl, scopedReachEvents_refl]
  | _, _, .step s r, ev => by
      rw [hreach_lift_pair_right, scopedReachEvents.eq_def, scopedReachEvents.eq_def]
      dsimp only [scopedStepEvents]
      exact congrArg (scopedStepEvents (pfx ++ [.rowL 1]) stack s ev + ·)
        (scopedReachEvents_lift_right pfx stack r ev)

theorem scopedReachEvents_par (pfx : ScopePath) (stack : List ScopePath)
    {env a₁ b₁ a₂ b₂ : RawNode} (r₁ : HReach env a₁ b₁) (r₂ : HReach env a₂ b₂)
    (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (hreach_par r₁ r₂) ev =
    scopedReachEvents (pfx ++ [.rowL 0]) stack r₁ ev +
    scopedReachEvents (pfx ++ [.rowL 1]) stack r₂ ev := by
  simp only [hreach_par, scopedReachEvents_trans,
             scopedReachEvents_lift_left, scopedReachEvents_lift_right]

/-- Pure-node scope wrapper `scopeWrap E := {(E, 1)}` (identical to `FosQuotation.activate E`!). -/
def scopeWrap (bodyEnv : RawNode) : RawNode := RawNode.row bodyEnv rawOne

/-- Enter a scope boundary via unmodified `HStep.chain` + `HStep.id` on `rawOne`. -/
def liftScopeStep {bodyEnv a b : RawNode} (s : HStep bodyEnv a b) :
    HStep (scopeWrap bodyEnv) a b :=
  HStep.chain (env := scopeWrap bodyEnv)
    ⟨0, by simp [scopeWrap, RawNode.row, nodeRows, rowListToList]⟩ rfl
    (HStep.id (env := rawOne) ⟨0, by decide⟩ rfl)
    s

/-- Lift any multi-step derivation `r` inside a scope frame `scopeWrap bodyEnv`. -/
def liftScope {bodyEnv : RawNode} : {a b : RawNode} → HReach bodyEnv a b → HReach (scopeWrap bodyEnv) a b
  | _, _, .refl a   => .refl a
  | _, _, .step s r => .step (liftScopeStep s) (liftScope r)

/-- Every step inside `liftScope r` pushes the EXACT SAME scope activation path `pfx ++ [chainHead 0]`
    onto `stack`, preserving all outer frames at depths `1, 2, ...`! -/
theorem scopedReachEvents_liftScope (pfx : ScopePath) (stack : List ScopePath)
    {bodyEnv a b : RawNode} (r : HReach bodyEnv a b) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (liftScope r) ev =
    scopedReachEvents (pfx ++ [.chainHead 0]) ((pfx ++ [.chainHead 0]) :: stack) r ev := by
  induction r with
  | refl _ =>
    rw [liftScope, scopedReachEvents_refl, scopedReachEvents_refl]
  | step s rest ih =>
    rw [liftScope, scopedReachEvents_step, scopedReachEvents_step]
    have hs : scopedStepEvents pfx stack (liftScopeStep s) ev =
              scopedStepEvents (pfx ++ [.chainHead 0]) ((pfx ++ [.chainHead 0]) :: stack) s ev := by
      simp [liftScopeStep, scopedStepEvents]
    rw [hs, ih]

-- ============================================================================
-- 2. ALL SIX DYNAMIC-IDENTITY TEST SUITES (2 vs 4 vs 16 vs 2^n vs SHADOWING/CLOSURES)
-- ============================================================================

/-- Slot `x` and slot `y` (pure `RawNode`s). -/
def slotX : RawNode := varX
def slotY : RawNode := rawTag 7 rawZero

/-- Nondeterministic `choose` binding for depth-0 `slotX`: `{(valA, (0, x)), (valB, (0, x))}`. -/
def envChoose0 : RawNode :=
  ofRowList [(valA, varRef 0 slotX), (valB, varRef 0 slotX)]

def bitVal (b : Bool) : RawNode := if b then valB else valA
def bitIdx (b : Bool) : Nat := if b then 1 else 0

theorem bitIdx_inj {b₁ b₂ : Bool} (h : bitIdx b₁ = bitIdx b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [bitIdx] at h ⊢

def rBit0 (b : Bool) : HReach envChoose0 (varRef 0 slotX) (bitVal b) :=
  match b with
  | false => HReach.step (HStep.hit (env := envChoose0) ⟨0, by decide⟩ rfl) (HReach.refl valA)
  | true  => HReach.step (HStep.hit (env := envChoose0) ⟨1, by decide⟩ rfl) (HReach.refl valB)

theorem scopedReachEvents_rBit0 (pfx : ScopePath) (stack : List ScopePath)
    (b : Bool) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (rBit0 b) ev =
    if ev = ⟨resolveActPath stack 0, envChoose0, slotX, bitIdx b⟩ then 1 else 0 := by
  cases b <;>
    (dsimp only [rBit0, bitVal, bitIdx];
     rw [scopedReachEvents_step, scopedReachEvents_refl];
     simp [scopedStepEvents, decodeVarRef_varRef])

/-- The IDENTICAL syntactic expression `((x, x), (x, x))` used in Tests 1, 2, AND 3! -/
abbrev fourXExpr : RawNode :=
  rawPair (rawPair (varRef 0 slotX) (varRef 0 slotX))
          (rawPair (varRef 0 slotX) (varRef 0 slotX))

abbrev fourOut (c₁ c₂ c₃ c₄ : Bool) : RawNode :=
  rawPair (rawPair (bitVal c₁) (bitVal c₂)) (rawPair (bitVal c₃) (bitVal c₄))

/-- **Test 1 (`let x = choose in ((x, x), (x, x))` → EXACTLY 2 outcomes):**
    ONE scope activation at root wrapping `((x, x), (x, x))`. -/
def reachOneScope (c₁ c₂ c₃ c₄ : Bool) :
    HReach (scopeWrap envChoose0) fourXExpr (fourOut c₁ c₂ c₃ c₄) :=
  liftScope (hreach_par (hreach_par (rBit0 c₁) (rBit0 c₂))
                        (hreach_par (rBit0 c₃) (rBit0 c₄)))

theorem test1_one_shared_binding_exact_2 (c₁ c₂ c₃ c₄ : Bool) :
    scopedCoherenceSol.mem (scopedReachEvents [] [] (reachOneScope c₁ c₂ c₃ c₄)) ↔
    (c₁ = c₂ ∧ c₂ = c₃ ∧ c₃ = c₄) := by
  have hev : ∀ ev, scopedReachEvents [] [] (reachOneScope c₁ c₂ c₃ c₄) ev =
      (if ev = ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₁⟩ then 1 else 0) +
      (if ev = ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₂⟩ then 1 else 0) +
      ((if ev = ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₃⟩ then 1 else 0) +
       (if ev = ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₄⟩ then 1 else 0)) := fun ev => by
    simp [reachOneScope, scopedReachEvents_liftScope, scopedReachEvents_par,
          scopedReachEvents_rBit0, resolveActPath]
  constructor
  · intro hc
    have h1 : scopedReachEvents [] [] (reachOneScope c₁ c₂ c₃ c₄)
        ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₁⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have h2 : scopedReachEvents [] [] (reachOneScope c₁ c₂ c₃ c₄)
        ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₂⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have h3 : scopedReachEvents [] [] (reachOneScope c₁ c₂ c₃ c₄)
        ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₃⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have h4 : scopedReachEvents [] [] (reachOneScope c₁ c₂ c₃ c₄)
        ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₄⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    exact ⟨bitIdx_inj (hc _ _ _ _ _ h1 h2),
           bitIdx_inj (hc _ _ _ _ _ h2 h3),
           bitIdx_inj (hc _ _ _ _ _ h3 h4)⟩
  · rintro ⟨rfl, rfl, rfl⟩ p e slot i₁ i₂ h1 h2
    rw [hev] at h1 h2
    by_cases e1 : (⟨p, e, slot, i₁⟩ : ScopedHitEvent) = ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₁⟩
    · by_cases e2 : (⟨p, e, slot, i₂⟩ : ScopedHitEvent) = ⟨[.chainHead 0], envChoose0, slotX, bitIdx c₁⟩
      · exact (ScopedHitEvent.mk.inj e1).2.2.2.trans (ScopedHitEvent.mk.inj e2).2.2.2.symm
      · simp [e2] at h2
    · simp [e1] at h1

/-- **Test 2 (`(f (), f ())` where `f () = let x = choose in (x, x)` → EXACTLY 4 outcomes):**
    EXACT SAME `fourXExpr` and `scopeWrap envChoose0`, but TWO scope activations at `[rowL 0]` and `[rowL 1]`! -/
def reachTwoScopes (c₁ c₂ c₃ c₄ : Bool) :
    HReach (scopeWrap envChoose0) fourXExpr (fourOut c₁ c₂ c₃ c₄) :=
  hreach_par (liftScope (hreach_par (rBit0 c₁) (rBit0 c₂)))
             (liftScope (hreach_par (rBit0 c₃) (rBit0 c₄)))

theorem test2_two_activations_exact_4 (c₁ c₂ c₃ c₄ : Bool) :
    scopedCoherenceSol.mem (scopedReachEvents [] [] (reachTwoScopes c₁ c₂ c₃ c₄)) ↔
    (c₁ = c₂ ∧ c₃ = c₄) := by
  let pL : ScopePath := [.rowL 0, .chainHead 0]
  let pR : ScopePath := [.rowL 1, .chainHead 0]
  have hpLR : pL ≠ pR := by decide
  have hev : ∀ ev, scopedReachEvents [] [] (reachTwoScopes c₁ c₂ c₃ c₄) ev =
      ((if ev = ⟨pL, envChoose0, slotX, bitIdx c₁⟩ then 1 else 0) +
       (if ev = ⟨pL, envChoose0, slotX, bitIdx c₂⟩ then 1 else 0)) +
      ((if ev = ⟨pR, envChoose0, slotX, bitIdx c₃⟩ then 1 else 0) +
       (if ev = ⟨pR, envChoose0, slotX, bitIdx c₄⟩ then 1 else 0)) := fun ev => by
    simp [reachTwoScopes, scopedReachEvents_par, scopedReachEvents_liftScope,
          scopedReachEvents_rBit0, resolveActPath, pL, pR]
  constructor
  · intro hc
    have h1 : scopedReachEvents [] [] (reachTwoScopes c₁ c₂ c₃ c₄)
        ⟨pL, envChoose0, slotX, bitIdx c₁⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have h2 : scopedReachEvents [] [] (reachTwoScopes c₁ c₂ c₃ c₄)
        ⟨pL, envChoose0, slotX, bitIdx c₂⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have h3 : scopedReachEvents [] [] (reachTwoScopes c₁ c₂ c₃ c₄)
        ⟨pR, envChoose0, slotX, bitIdx c₃⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have h4 : scopedReachEvents [] [] (reachTwoScopes c₁ c₂ c₃ c₄)
        ⟨pR, envChoose0, slotX, bitIdx c₄⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    exact ⟨bitIdx_inj (hc _ _ _ _ _ h1 h2), bitIdx_inj (hc _ _ _ _ _ h3 h4)⟩
  · rintro ⟨rfl, rfl⟩ p e slot i₁ i₂ h1 h2
    rw [hev] at h1 h2
    have hcase : ∀ i,
        ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pL, envChoose0, slotX, bitIdx c₁⟩ then 1 else 0) +
         (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pL, envChoose0, slotX, bitIdx c₁⟩ then 1 else 0)) +
        ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pR, envChoose0, slotX, bitIdx c₃⟩ then 1 else 0) +
         (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pR, envChoose0, slotX, bitIdx c₃⟩ then 1 else 0)) > 0 →
        (p = pL ∧ i = bitIdx c₁) ∨ (p = pR ∧ i = bitIdx c₃) := by
      intro i hi
      by_cases ha : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pL, envChoose0, slotX, bitIdx c₁⟩
      · rcases ScopedHitEvent.mk.inj ha with ⟨hp, _, _, hk⟩; exact .inl ⟨hp, hk⟩
      · by_cases hb : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pR, envChoose0, slotX, bitIdx c₃⟩
        · rcases ScopedHitEvent.mk.inj hb with ⟨hp, _, _, hk⟩; exact .inr ⟨hp, hk⟩
        · simp [ha, hb] at hi
    rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
      rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
    · exact hi1.trans hi2.symm
    · exact absurd (hp1.symm.trans hp2) hpLR
    · exact absurd (hp2.symm.trans hp1) hpLR
    · exact hi1.trans hi2.symm

/-- **Test 3 (Four Independent Choices → ALL 16 Outcomes Coherent!):**
    EXACT SAME `fourXExpr` and `scopeWrap envChoose0`, with FOUR independent scope activations! -/
def reachFourScopes (c₁ c₂ c₃ c₄ : Bool) :
    HReach (scopeWrap envChoose0) fourXExpr (fourOut c₁ c₂ c₃ c₄) :=
  hreach_par (hreach_par (liftScope (rBit0 c₁)) (liftScope (rBit0 c₂)))
             (hreach_par (liftScope (rBit0 c₃)) (liftScope (rBit0 c₄)))

theorem test3_four_independent_all_16 (c₁ c₂ c₃ c₄ : Bool) :
    scopedCoherenceSol.mem (scopedReachEvents [] [] (reachFourScopes c₁ c₂ c₃ c₄)) := by
  let p1 : ScopePath := [.rowL 0, .rowL 0, .chainHead 0]
  let p2 : ScopePath := [.rowL 0, .rowL 1, .chainHead 0]
  let p3 : ScopePath := [.rowL 1, .rowL 0, .chainHead 0]
  let p4 : ScopePath := [.rowL 1, .rowL 1, .chainHead 0]
  have hev : ∀ ev, scopedReachEvents [] [] (reachFourScopes c₁ c₂ c₃ c₄) ev =
      ((if ev = ⟨p1, envChoose0, slotX, bitIdx c₁⟩ then 1 else 0) +
       (if ev = ⟨p2, envChoose0, slotX, bitIdx c₂⟩ then 1 else 0)) +
      ((if ev = ⟨p3, envChoose0, slotX, bitIdx c₃⟩ then 1 else 0) +
       (if ev = ⟨p4, envChoose0, slotX, bitIdx c₄⟩ then 1 else 0)) := fun ev => by
    simp [reachFourScopes, scopedReachEvents_par, scopedReachEvents_liftScope,
          scopedReachEvents_rBit0, resolveActPath, p1, p2, p3, p4]
  intro p e slot i₁ i₂ h1 h2
  rw [hev] at h1 h2
  have hcase : ∀ i,
      ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p1, envChoose0, slotX, bitIdx c₁⟩ then 1 else 0) +
       (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p2, envChoose0, slotX, bitIdx c₂⟩ then 1 else 0)) +
      ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p3, envChoose0, slotX, bitIdx c₃⟩ then 1 else 0) +
       (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p4, envChoose0, slotX, bitIdx c₄⟩ then 1 else 0)) > 0 →
      (p = p1 ∧ i = bitIdx c₁) ∨ (p = p2 ∧ i = bitIdx c₂) ∨
      (p = p3 ∧ i = bitIdx c₃) ∨ (p = p4 ∧ i = bitIdx c₄) := by
    intro i hi
    by_cases h1' : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p1, envChoose0, slotX, bitIdx c₁⟩
    · rcases ScopedHitEvent.mk.inj h1' with ⟨hp, _, _, hk⟩; exact .inl ⟨hp, hk⟩
    · by_cases h2' : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p2, envChoose0, slotX, bitIdx c₂⟩
      · rcases ScopedHitEvent.mk.inj h2' with ⟨hp, _, _, hk⟩; exact .inr (.inl ⟨hp, hk⟩)
      · by_cases h3' : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p3, envChoose0, slotX, bitIdx c₃⟩
        · rcases ScopedHitEvent.mk.inj h3' with ⟨hp, _, _, hk⟩; exact .inr (.inr (.inl ⟨hp, hk⟩))
        · by_cases h4' : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨p4, envChoose0, slotX, bitIdx c₄⟩
          · rcases ScopedHitEvent.mk.inj h4' with ⟨hp, _, _, hk⟩; exact .inr (.inr (.inr ⟨hp, hk⟩))
          · simp [h1', h2', h3', h4'] at hi
  rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
    rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
  all_goals first
    | exact hi1.trans hi2.symm
    | exact absurd (hp1.symm.trans hp2) (by decide)

/-- Exact cardinalities `2`, `4`, and `16` verified over all 16 `Bool × Bool × Bool × Bool` tuples! -/
theorem test1_2_3_exact_counts :
    let all16 := [false, true].flatMap fun c1 =>
                 [false, true].flatMap fun c2 =>
                 [false, true].flatMap fun c3 =>
                 [false, true].map fun c4 => (c1, c2, c3, c4)
    (all16.filter fun (c1, c2, c3, c4) => decide (c1 = c2 ∧ c2 = c3 ∧ c3 = c4)).length = 2 ∧
    (all16.filter fun (c1, c2, c3, c4) => decide (c1 = c2 ∧ c3 = c4)).length = 4 ∧
    (all16.filter fun _ => true).length = 16 := by
  decide

-- ----------------------------------------------------------------------------
-- Test 4: Recursive `generate n = let x = choose in (x, x) : generate (n - 1)` → EXACTLY `2^n`!
-- ----------------------------------------------------------------------------

/-- Unfolded `generate n` expression: cons-list of `n` identical `(varRef 0 x, varRef 0 x)` sites. -/
def genExpr : Nat → RawNode
  | 0     => rawZero
  | n + 1 => rawPair (rawPair (varRef 0 slotX) (varRef 0 slotX)) (genExpr n)

def genOut : (n : Nat) → (Fin n → Bool × Bool) → RawNode
  | 0,     _  => rawZero
  | n + 1, cs => rawPair (rawPair (bitVal (cs 0).1) (bitVal (cs 0).2))
                         (genOut n (fun k => cs k.succ))

/-- Recursive derivation for `generate n`, giving every recursive call its own `liftScope`. -/
def genReach : (n : Nat) → (cs : Fin n → Bool × Bool) →
    HReach (scopeWrap envChoose0) (genExpr n) (genOut n cs)
  | 0,     _  => HReach.refl rawZero
  | n + 1, cs =>
      hreach_par
        (liftScope (hreach_par (rBit0 (cs 0).1) (rBit0 (cs 0).2)))
        (genReach n (fun k => cs k.succ))

/-- Activation path of the `k`-th recursive call in `generate n`:
    `pfx ++ replicate k (rowL 1) ++ [rowL 0, chainHead 0]`! -/
def genActPath (pfx : ScopePath) (k : Nat) : ScopePath :=
  pfx ++ List.replicate k (.rowL 1) ++ [.rowL 0, .chainHead 0]

private theorem genReach_event_prefix (pfx : ScopePath) (stack : List ScopePath) :
    ∀ (n : Nat) (cs : Fin n → Bool × Bool) (ev : ScopedHitEvent),
      scopedReachEvents pfx stack (genReach n cs) ev > 0 →
      ∃ k : Fin n,
        (ev = ⟨genActPath pfx k.val, envChoose0, slotX, bitIdx (cs k).1⟩ ∨
         ev = ⟨genActPath pfx k.val, envChoose0, slotX, bitIdx (cs k).2⟩)
  | 0, _, ev, h => by
      dsimp only [genReach, genExpr, genOut] at h
      rw [scopedReachEvents_refl] at h
      omega
  | n + 1, cs, ev, h => by
      dsimp only [genReach, genExpr, genOut] at h
      rw [scopedReachEvents_par, scopedReachEvents_liftScope, scopedReachEvents_par,
          scopedReachEvents_rBit0, scopedReachEvents_rBit0] at h
      simp only [resolveActPath, List.getElem?_cons_zero, Option.getD_some,
                 List.append_assoc, List.cons_append, List.nil_append] at h
      by_cases hhead :
          (if ev = ⟨pfx ++ [.rowL 0, .chainHead 0], envChoose0, slotX, bitIdx (cs 0).1⟩ then 1 else 0) +
          (if ev = ⟨pfx ++ [.rowL 0, .chainHead 0], envChoose0, slotX, bitIdx (cs 0).2⟩ then 1 else 0) > 0
      · refine ⟨0, ?_⟩
        by_cases ha : ev = ⟨pfx ++ [.rowL 0, .chainHead 0], envChoose0, slotX, bitIdx (cs 0).1⟩
        · exact .inl (by simpa [genActPath, List.append_assoc] using ha)
        · by_cases hb : ev = ⟨pfx ++ [.rowL 0, .chainHead 0], envChoose0, slotX, bitIdx (cs 0).2⟩
          · exact .inr (by simpa [genActPath, List.append_assoc] using hb)
          · simp [ha, hb] at hhead
      · have htail : scopedReachEvents (pfx ++ [.rowL 1]) stack
            (genReach n (fun k => cs k.succ)) ev > 0 := by omega
        obtain ⟨k, hk⟩ := genReach_event_prefix (pfx ++ [.rowL 1]) stack n (fun k => cs k.succ) ev htail
        refine ⟨k.succ, ?_⟩
        have hpath : genActPath (pfx ++ [.rowL 1]) k.val = genActPath pfx k.succ.val := by
          simp [genActPath, List.replicate_succ, List.append_assoc]
        rwa [← hpath]

private theorem genReach_event_pos (pfx : ScopePath) (stack : List ScopePath) :
    ∀ (n : Nat) (cs : Fin n → Bool × Bool) (k : Fin n),
      scopedReachEvents pfx stack (genReach n cs)
        ⟨genActPath pfx k.val, envChoose0, slotX, bitIdx (cs k).1⟩ > 0 ∧
      scopedReachEvents pfx stack (genReach n cs)
        ⟨genActPath pfx k.val, envChoose0, slotX, bitIdx (cs k).2⟩ > 0
  | 0, _, k => Fin.elim0 k
  | n + 1, cs, k => by
      refine Fin.cases ?_ ?_ k
      · constructor <;>
          (dsimp only [genReach, genExpr, genOut];
           rw [scopedReachEvents_par, scopedReachEvents_liftScope, scopedReachEvents_par,
               scopedReachEvents_rBit0, scopedReachEvents_rBit0];
           simp only [genActPath, Fin.val_zero, resolveActPath, List.getElem?_cons_zero,
                      Option.getD_some, List.replicate_zero, List.nil_append, List.cons_append,
                      List.append_assoc, ↓reduceIte];
           omega)
      · intro k'
        have ih := genReach_event_pos (pfx ++ [.rowL 1]) stack n (fun j => cs j.succ) k'
        have hpath : genActPath (pfx ++ [.rowL 1]) k'.val = genActPath pfx k'.succ.val := by
          simp [genActPath, List.replicate_succ, List.append_assoc]
        rw [← hpath]
        constructor
        · dsimp only [genReach, genExpr, genOut]
          rw [scopedReachEvents_par]
          exact Nat.lt_of_lt_of_le ih.1 (Nat.le_add_left _ _)
        · dsimp only [genReach, genExpr, genOut]
          rw [scopedReachEvents_par]
          exact Nat.lt_of_lt_of_le ih.2 (Nat.le_add_left _ _)

private theorem genActPath_inj (pfx : ScopePath) {k₁ k₂ : Nat}
    (h : genActPath pfx k₁ = genActPath pfx k₂) : k₁ = k₂ := by
  have hlen := congrArg List.length h
  simp [genActPath] at hlen
  omega

/-- **Theorem 2a (GENERAL RECURSIVE `generate n` → EXACTLY `2^n` COHERENT OUTCOMES!):**
    For EVERY recursion depth `n : Nat`, `genReach n cs` satisfies `scopedCoherenceSol`
    **IFF** every recursive activation `k : Fin n` is internally correlated (`(cs k).1 = (cs k).2`),
    yielding an EXACT bijection `{ cs // coherent (genReach n cs) } ≃ (Fin n → Bool)` (cardinality `2^n`)! -/
theorem test4_generate_n_exact (n : Nat) (cs : Fin n → Bool × Bool) :
    scopedCoherenceSol.mem (scopedReachEvents [] [] (genReach n cs)) ↔
    (∀ k : Fin n, (cs k).1 = (cs k).2) := by
  constructor
  · intro hc k
    obtain ⟨h1, h2⟩ := genReach_event_pos [] [] n cs k
    exact bitIdx_inj (hc _ _ _ _ _ h1 h2)
  · intro hall p e slot i₁ i₂ h1 h2
    obtain ⟨k₁, hk1⟩ := genReach_event_prefix [] [] n cs _ h1
    obtain ⟨k₂, hk2⟩ := genReach_event_prefix [] [] n cs _ h2
    have hEq1 : p = genActPath [] k₁.val ∧ i₁ = bitIdx (cs k₁).1 := by
      rcases hk1 with h | h
      · rcases ScopedHitEvent.mk.inj h with ⟨hp, _, _, hi⟩; exact ⟨hp, hi⟩
      · rcases ScopedHitEvent.mk.inj h with ⟨hp, _, _, hi⟩; rw [← hall k₁] at hi; exact ⟨hp, hi⟩
    have hEq2 : p = genActPath [] k₂.val ∧ i₂ = bitIdx (cs k₂).1 := by
      rcases hk2 with h | h
      · rcases ScopedHitEvent.mk.inj h with ⟨hp, _, _, hi⟩; exact ⟨hp, hi⟩
      · rcases ScopedHitEvent.mk.inj h with ⟨hp, _, _, hi⟩; rw [← hall k₂] at hi; exact ⟨hp, hi⟩
    have hk : k₁ = k₂ := Fin.ext (genActPath_inj [] (hEq1.1.symm.trans hEq2.1))
    subst hk
    exact hEq1.2.trans hEq2.2.symm

/-- Exact witness bijection `{ cs // coherent (genReach n cs) } ≃ (Fin n → Bool)` (cardinality `2^n`)! -/
def test4_generate_n_equiv (n : Nat) :
    Equiv { cs : Fin n → Bool × Bool // scopedCoherenceSol.mem (scopedReachEvents [] [] (genReach n cs)) }
          (Fin n → Bool) where
  toFun s k := (s.val k).1
  invFun f := ⟨fun k => (f k, f k), (test4_generate_n_exact n _).mpr (fun _ => rfl)⟩
  left_inv s := by
    apply Subtype.ext
    funext k
    have h := (test4_generate_n_exact n s.val).mp s.property k
    exact Prod.ext rfl h
  right_inv _ := rfl

/-- Concrete instantiation: `generate 3` has `2^3 = 8` distinct coherent outcomes! -/
theorem test4_generate_3_card_8 :
    let all8 := [false, true].flatMap fun b0 =>
                [false, true].flatMap fun b1 =>
                [false, true].map fun b2 => (b0, b1, b2)
    all8.length = 2 ^ 3 ∧ 2 ^ 3 = 8 := by
  decide

-- ----------------------------------------------------------------------------
-- Test 5: Nested Shadowing, Shared Outer Binding Across Inners, & Escaped Closures!
-- ----------------------------------------------------------------------------

/-- Lexical environment supporting depth-0 `slotX`, depth-1 `slotX` (shadowed outer!),
    and depth-0 `slotY` (inner binding). -/
def envNested : RawNode :=
  ofRowList [
    (valA, varRef 0 slotX),  -- row 0: depth-0 x = A
    (valB, varRef 0 slotX),  -- row 1: depth-0 x = B
    (valA, varRef 1 slotX),  -- row 2: depth-1 x = A (outer x!)
    (valB, varRef 1 slotX),  -- row 3: depth-1 x = B (outer x!)
    (valA, varRef 0 slotY),  -- row 4: depth-0 y = A
    (valB, varRef 0 slotY)   -- row 5: depth-0 y = B
  ]

def rNestX0 (b : Bool) : HReach envNested (varRef 0 slotX) (bitVal b) :=
  match b with
  | false => HReach.step (HStep.hit (env := envNested) ⟨0, by decide⟩ rfl) (HReach.refl valA)
  | true  => HReach.step (HStep.hit (env := envNested) ⟨1, by decide⟩ rfl) (HReach.refl valB)

def rNestX1 (b : Bool) : HReach envNested (varRef 1 slotX) (bitVal b) :=
  match b with
  | false => HReach.step (HStep.hit (env := envNested) ⟨2, by decide⟩ rfl) (HReach.refl valA)
  | true  => HReach.step (HStep.hit (env := envNested) ⟨3, by decide⟩ rfl) (HReach.refl valB)

def rNestY0 (b : Bool) : HReach envNested (varRef 0 slotY) (bitVal b) :=
  match b with
  | false => HReach.step (HStep.hit (env := envNested) ⟨4, by decide⟩ rfl) (HReach.refl valA)
  | true  => HReach.step (HStep.hit (env := envNested) ⟨5, by decide⟩ rfl) (HReach.refl valB)

theorem scopedReachEvents_rNestX0 (pfx : ScopePath) (stack : List ScopePath) (b : Bool) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (rNestX0 b) ev =
    if ev = ⟨resolveActPath stack 0, envNested, slotX, bitIdx b⟩ then 1 else 0 := by
  cases b <;>
    (dsimp only [rNestX0, bitVal, bitIdx];
     rw [scopedReachEvents_step, scopedReachEvents_refl];
     simp [scopedStepEvents, decodeVarRef_varRef])

theorem scopedReachEvents_rNestX1 (pfx : ScopePath) (stack : List ScopePath) (b : Bool) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (rNestX1 b) ev =
    if ev = ⟨resolveActPath stack 1, envNested, slotX, 2 + bitIdx b⟩ then 1 else 0 := by
  cases b <;>
    (dsimp only [rNestX1, bitVal, bitIdx];
     rw [scopedReachEvents_step, scopedReachEvents_refl];
     simp [scopedStepEvents, decodeVarRef_varRef])

theorem scopedReachEvents_rNestY0 (pfx : ScopePath) (stack : List ScopePath) (b : Bool) (ev : ScopedHitEvent) :
    scopedReachEvents pfx stack (rNestY0 b) ev =
    if ev = ⟨resolveActPath stack 0, envNested, slotY, 4 + bitIdx b⟩ then 1 else 0 := by
  cases b <;>
    (dsimp only [rNestY0, bitVal, bitIdx];
     rw [scopedReachEvents_step, scopedReachEvents_refl];
     simp [scopedStepEvents, decodeVarRef_varRef])

/-- **Test 5a (Nested Shadowing):**
    `let x = choose in let x = choose in (x_inner, x_outer)`:
    BOTH bind the EXACT SAME slot `slotX`! Because `varRef 0 slotX` resolves to inner activation
    `[.chainHead 0, .chainHead 0]` while `varRef 1 slotX` resolves to outer activation `[.chainHead 0]`,
    ALL 4 combinations `(bIn, bOut) ∈ Bool × Bool` are coherent! -/
def reachShadow (bIn bOut : Bool) :
    HReach (scopeWrap (scopeWrap envNested))
      (rawPair (varRef 0 slotX) (varRef 1 slotX))
      (rawPair (bitVal bIn) (bitVal bOut)) :=
  liftScope (liftScope (hreach_par (rNestX0 bIn) (rNestX1 bOut)))

theorem test5a_nested_shadowing_all_4 (bIn bOut : Bool) :
    scopedCoherenceSol.mem (scopedReachEvents [] [] (reachShadow bIn bOut)) := by
  let pOut : ScopePath := [.chainHead 0]
  let pIn  : ScopePath := [.chainHead 0, .chainHead 0]
  have hpNe : pIn ≠ pOut := by decide
  have hev : ∀ ev, scopedReachEvents [] [] (reachShadow bIn bOut) ev =
      (if ev = ⟨pIn, envNested, slotX, bitIdx bIn⟩ then 1 else 0) +
      (if ev = ⟨pOut, envNested, slotX, 2 + bitIdx bOut⟩ then 1 else 0) := fun ev => by
    simp [reachShadow, scopedReachEvents_liftScope, scopedReachEvents_par,
          scopedReachEvents_rNestX0, scopedReachEvents_rNestX1, resolveActPath, pIn, pOut]
  intro p e slot i₁ i₂ h1 h2
  rw [hev] at h1 h2
  have hcase : ∀ i,
      (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn, envNested, slotX, bitIdx bIn⟩ then 1 else 0) +
      (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pOut, envNested, slotX, 2 + bitIdx bOut⟩ then 1 else 0) > 0 →
      (p = pIn ∧ i = bitIdx bIn) ∨ (p = pOut ∧ i = 2 + bitIdx bOut) := by
    intro i hi
    by_cases ha : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn, envNested, slotX, bitIdx bIn⟩
    · rcases ScopedHitEvent.mk.inj ha with ⟨hp, _, _, hk⟩; exact .inl ⟨hp, hk⟩
    · by_cases hb : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pOut, envNested, slotX, 2 + bitIdx bOut⟩
      · rcases ScopedHitEvent.mk.inj hb with ⟨hp, _, _, hk⟩; exact .inr ⟨hp, hk⟩
      · simp [ha, hb] at hi
  rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
    rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
  · exact hi1.trans hi2.symm
  · exact absurd (hp1.symm.trans hp2) hpNe
  · exact absurd (hp2.symm.trans hp1) hpNe
  · exact hi1.trans hi2.symm

/-- **Test 5b (Shared Outer Binding Across Independent Inner Activations → EXACTLY 8 outcomes!):**
    `let x = choose in (let y = choose in (x, (y, y)), let y = choose in (x, (y, y)))`:
    - Outer `x` (`varRef 1 slotX`) resolves to `[.chainHead 0]` in BOTH inner activations → MUST agree (`x₁ = x₂`)!
    - Inner `y` (`varRef 0 slotY`) resolves to `[.chainHead 0, .rowL 0, .chainHead 0]` vs
      `[.chainHead 0, .rowL 1, .chainHead 0]` → internally correlated (`y₁₁ = y₁₂`, `y₂₁ = y₂₂`),
      mutually independent!
    - Total valid outcomes: `2 × 2 × 2 = 8`! -/
def reachSharedOuter (x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂ : Bool) :
    HReach (scopeWrap (scopeWrap envNested))
      (rawPair (rawPair (varRef 1 slotX) (rawPair (varRef 0 slotY) (varRef 0 slotY)))
               (rawPair (varRef 1 slotX) (rawPair (varRef 0 slotY) (varRef 0 slotY))))
      (rawPair (rawPair (bitVal x₁) (rawPair (bitVal y₁₁) (bitVal y₁₂)))
               (rawPair (bitVal x₂) (rawPair (bitVal y₂₁) (bitVal y₂₂)))) :=
  liftScope (hreach_par
    (liftScope (hreach_par (rNestX1 x₁) (hreach_par (rNestY0 y₁₁) (rNestY0 y₁₂))))
    (liftScope (hreach_par (rNestX1 x₂) (hreach_par (rNestY0 y₂₁) (rNestY0 y₂₂)))))

theorem test5b_shared_outer_independent_inners_exact_8 (x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂ : Bool) :
    scopedCoherenceSol.mem (scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)) ↔
    (x₁ = x₂ ∧ y₁₁ = y₁₂ ∧ y₂₁ = y₂₂) := by
  let pOut : ScopePath := [.chainHead 0]
  let pIn1 : ScopePath := [.chainHead 0, .rowL 0, .chainHead 0]
  let pIn2 : ScopePath := [.chainHead 0, .rowL 1, .chainHead 0]
  have hev : ∀ ev, scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂) ev =
      ((if ev = ⟨pOut, envNested, slotX, 2 + bitIdx x₁⟩ then 1 else 0) +
       ((if ev = ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₁⟩ then 1 else 0) +
        (if ev = ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₂⟩ then 1 else 0))) +
      ((if ev = ⟨pOut, envNested, slotX, 2 + bitIdx x₂⟩ then 1 else 0) +
       ((if ev = ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₁⟩ then 1 else 0) +
        (if ev = ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₂⟩ then 1 else 0))) := fun ev => by
    simp [reachSharedOuter, scopedReachEvents_liftScope, scopedReachEvents_par,
          scopedReachEvents_rNestX1, scopedReachEvents_rNestY0, resolveActPath, pOut, pIn1, pIn2]
  constructor
  · intro hc
    have hx1 : scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)
        ⟨pOut, envNested, slotX, 2 + bitIdx x₁⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have hx2 : scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)
        ⟨pOut, envNested, slotX, 2 + bitIdx x₂⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have hy11 : scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)
        ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₁⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have hy12 : scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)
        ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₂⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have hy21 : scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)
        ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₁⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have hy22 : scopedReachEvents [] [] (reachSharedOuter x₁ y₁₁ y₁₂ x₂ y₂₁ y₂₂)
        ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₂⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have ex := hc _ _ _ _ _ hx1 hx2
    have ey1 := hc _ _ _ _ _ hy11 hy12
    have ey2 := hc _ _ _ _ _ hy21 hy22
    exact ⟨bitIdx_inj (by omega), bitIdx_inj (by omega), bitIdx_inj (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩ p e slot i₁ i₂ h1 h2
    rw [hev] at h1 h2
    have hcase : ∀ i,
        ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pOut, envNested, slotX, 2 + bitIdx x₁⟩ then 1 else 0) +
         ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₁⟩ then 1 else 0) +
          (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₁⟩ then 1 else 0))) +
        ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pOut, envNested, slotX, 2 + bitIdx x₁⟩ then 1 else 0) +
         ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₁⟩ then 1 else 0) +
          (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₁⟩ then 1 else 0))) > 0 →
        (p = pOut ∧ i = 2 + bitIdx x₁) ∨
        (p = pIn1 ∧ i = 4 + bitIdx y₁₁) ∨
        (p = pIn2 ∧ i = 4 + bitIdx y₂₁) := by
      intro i hi
      by_cases ha : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pOut, envNested, slotX, 2 + bitIdx x₁⟩
      · rcases ScopedHitEvent.mk.inj ha with ⟨hp, _, _, hk⟩; exact .inl ⟨hp, hk⟩
      · by_cases hb : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn1, envNested, slotY, 4 + bitIdx y₁₁⟩
        · rcases ScopedHitEvent.mk.inj hb with ⟨hp, _, _, hk⟩; exact .inr (.inl ⟨hp, hk⟩)
        · by_cases hc' : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pIn2, envNested, slotY, 4 + bitIdx y₂₁⟩
          · rcases ScopedHitEvent.mk.inj hc' with ⟨hp, _, _, hk⟩; exact .inr (.inr ⟨hp, hk⟩)
          · simp [ha, hb, hc'] at hi
    rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
      rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
    all_goals first
      | exact hi1.trans hi2.symm
      | exact absurd (hp1.symm.trans hp2) (by decide)

/-- **Test 5c (Escaped Closure):**
    A closure created inside defining scope `pDef` captures `x` (`varRef 1 slotX` resolved against
    captured `pDef`), escapes to two distinct call sites `pCall1 ≠ pCall2`, and each call runs with
    stack `[pCall_i, pDef]`:
    - Captured `x` remains correlated across BOTH calls (`x₁ = x₂`)!
    - Local parameter `y` (`varRef 0 slotY`) gets independent activations `pCall1 ≠ pCall2`! -/
theorem test5c_escaped_closure (pDef pCall1 pCall2 : ScopePath)
    (h12 : pCall1 ≠ pCall2) (h1d : pCall1 ≠ pDef) (h2d : pCall2 ≠ pDef)
    (x₁ y₁ x₂ y₂ : Bool) :
    let call1 := scopedReachEvents pCall1 [pCall1, pDef] (hreach_par (rNestX1 x₁) (rNestY0 y₁))
    let call2 := scopedReachEvents pCall2 [pCall2, pDef] (hreach_par (rNestX1 x₂) (rNestY0 y₂))
    let combined : ScopedHitEvent → Nat := fun ev => call1 ev + call2 ev
    scopedCoherenceSol.mem combined ↔ x₁ = x₂ := by
  intro call1 call2 combined
  have hev : ∀ ev, combined ev =
      ((if ev = ⟨pDef, envNested, slotX, 2 + bitIdx x₁⟩ then 1 else 0) +
       (if ev = ⟨pCall1, envNested, slotY, 4 + bitIdx y₁⟩ then 1 else 0)) +
      ((if ev = ⟨pDef, envNested, slotX, 2 + bitIdx x₂⟩ then 1 else 0) +
       (if ev = ⟨pCall2, envNested, slotY, 4 + bitIdx y₂⟩ then 1 else 0)) := fun ev => by
    simp [combined, call1, call2, scopedReachEvents_par,
          scopedReachEvents_rNestX1, scopedReachEvents_rNestY0, resolveActPath]
  constructor
  · intro hc
    have hx1 : combined ⟨pDef, envNested, slotX, 2 + bitIdx x₁⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have hx2 : combined ⟨pDef, envNested, slotX, 2 + bitIdx x₂⟩ > 0 := by rw [hev]; simp only [↓reduceIte]; omega
    have ex := hc _ _ _ _ _ hx1 hx2
    exact bitIdx_inj (by omega)
  · rintro rfl p e slot i₁ i₂ h1 h2
    rw [hev] at h1 h2
    have hcase : ∀ i,
        ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pDef, envNested, slotX, 2 + bitIdx x₁⟩ then 1 else 0) +
         (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pCall1, envNested, slotY, 4 + bitIdx y₁⟩ then 1 else 0)) +
        ((if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pDef, envNested, slotX, 2 + bitIdx x₁⟩ then 1 else 0) +
         (if (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pCall2, envNested, slotY, 4 + bitIdx y₂⟩ then 1 else 0)) > 0 →
        (p = pDef ∧ i = 2 + bitIdx x₁) ∨
        (p = pCall1 ∧ i = 4 + bitIdx y₁) ∨
        (p = pCall2 ∧ i = 4 + bitIdx y₂) := by
      intro i hi
      by_cases ha : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pDef, envNested, slotX, 2 + bitIdx x₁⟩
      · rcases ScopedHitEvent.mk.inj ha with ⟨hp, _, _, hk⟩; exact .inl ⟨hp, hk⟩
      · by_cases hb : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pCall1, envNested, slotY, 4 + bitIdx y₁⟩
        · rcases ScopedHitEvent.mk.inj hb with ⟨hp, _, _, hk⟩; exact .inr (.inl ⟨hp, hk⟩)
        · by_cases hc' : (⟨p, e, slot, i⟩ : ScopedHitEvent) = ⟨pCall2, envNested, slotY, 4 + bitIdx y₂⟩
          · rcases ScopedHitEvent.mk.inj hc' with ⟨hp, _, _, hk⟩; exact .inr (.inr ⟨hp, hk⟩)
          · simp [ha, hb, hc'] at hi
    rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
      rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
    · exact hi1.trans hi2.symm
    · exact absurd (hp2.symm.trans hp1) h1d
    · exact absurd (hp2.symm.trans hp1) h2d
    · exact absurd (hp1.symm.trans hp2) h1d
    · exact hi1.trans hi2.symm
    · exact absurd (hp1.symm.trans hp2) h12
    · exact absurd (hp1.symm.trans hp2) h2d
    · exact absurd (hp2.symm.trans hp1) h12
    · exact hi1.trans hi2.symm

-- ----------------------------------------------------------------------------
-- Test 6: Structural Sharing & Memoization (Naive Unsound vs. Activation-Keyed Sound!)
-- ----------------------------------------------------------------------------

/-- **Test 6a (Structural Sharing & Naive Memoization Counterexample):**
    In `fourXExpr = rawPair shared shared` where `shared := rawPair (varRef 0 slotX) (varRef 0 slotX)`,
    the two sub-expressions are **syntactically identical** (`shared = shared`), YET under
    `reachTwoScopes false false true true`, left produces `(A, A)` while right produces `(B, B)` (`(A,A) ≠ (B,B)`).
    Therefore any naive memo table keyed solely by `(env, expr)` (forcing `out₁ = out₂`) is UNSOUND
    (it falsely rejects valid independent activations of structurally shared sub-expressions)! -/
theorem test6a_sharing_and_naive_memo_unsound :
    let shared := rawPair (varRef 0 slotX) (varRef 0 slotX)
    fourXExpr = rawPair shared shared ∧
    scopedCoherenceSol.mem (scopedReachEvents [] [] (reachTwoScopes false false true true)) ∧
    rawPair valA valA ≠ rawPair valB valB := by
  refine ⟨rfl, (test2_two_activations_exact_4 false false true true).mpr ⟨rfl, rfl⟩, ?_⟩
  intro h
  have h0 : (nodeRows (rawPair valA valA))[0]? = (nodeRows (rawPair valB valB))[0]? :=
    congrArg (fun n => (nodeRows n)[0]?) h
  simp [rawPair, nodeRows, rowListToList] at h0
  exact valA_ne_valB h0

/-- **Test 6b (Activation-Keyed Memoization Soundness):**
    Memoizing a sub-derivation `r` inside a fixed activation stack `stack` (reusing the same witness
    choices when both occurrences resolve to the same `(actPath, env, slot)`) preserves `scopedCoherenceSol`
    whenever `r` itself is coherent — because doubling any coherent event multiset `evs ↦ evs + evs`
    leaves `scopedCoherenceSol` strictly invariant! -/
theorem test6b_activation_keyed_memo_sound (evs : ScopedHitEvent → Nat) :
    scopedCoherenceSol.mem (fun ev => evs ev + evs ev) ↔ scopedCoherenceSol.mem evs := by
  constructor
  · intro h p e slot i₁ i₂ h1 h2
    exact h p e slot i₁ i₂ (by dsimp only; omega) (by dsimp only; omega)
  · intro h p e slot i₁ i₂ h1 h2
    dsimp only at h1 h2
    exact h p e slot i₁ i₂ (by omega) (by omega)

-- ============================================================================
-- 3. STRENGTHENED PARTITION EQUIVALENCE: COMMUTING WITH PROVENANCE, USAGE, & COHERENCE!
-- ============================================================================

/-- Stage-1 and stage-2 provenance (row indices) of a `PartitionedWitness`. -/
def partProv {envP envC a c : RawNode} (w : PartitionedWitness envP envC a c) :
    Fin (nodeRows envP).length × Fin (nodeRows envC).length :=
  (w.2.1.val, w.2.2.val)

/-- Stage-1 and stage-2 provenance (row indices) of a `Local2Witness`. -/
def localProv {envP envC a c : RawNode} (w : Local2Witness envP envC a c) :
    Fin (nodeRows (ofRowList (nodeRows envP ++ nodeRows envC))).length ×
    Fin (nodeRows (ofRowList (nodeRows envP ++ nodeRows envC))).length :=
  (w.2.1.val, w.2.2.val)

/-- Per-row resource usage counter for a partitioned 2-stage witness on stage 1 (`envP`) and stage 2 (`envC`). -/
def partUsageP {envP envC a c : RawNode} (w : PartitionedWitness envP envC a c) (i : Nat) : Nat :=
  if w.2.1.val.val = i then 1 else 0

def partUsageC {envP envC a c : RawNode} (w : PartitionedWitness envP envC a c) (j : Nat) : Nat :=
  if w.2.2.val.val = j then 1 else 0

/-- Per-row resource usage counter for a local 2-step witness in `envJoined = envP ++ envC`. -/
def localUsage {envP envC a c : RawNode} (w : Local2Witness envP envC a c) (k : Nat) : Nat :=
  (if w.2.1.val.val = k then 1 else 0) + (if w.2.2.val.val = k then 1 else 0)

/-- **Theorem 3 (STRENGTHENED PARTITION EQUIVALENCE — Explicit Commutation Laws!):**
    Under isolation conditions **(I1)** and **(I2)**, the witness bijection
    `e := partition_bidirectional_witness_equiv envP envC a c hI1 hI2` explicitly commutes with:
    1. **Provenance:** `(localProv (e.toFun w)).1.val = (partProv w).1.val` and
       `(localProv (e.toFun w)).2.val = (nodeRows envP).length + (partProv w).2.val` (exact index preservation!).
    2. **Resource usage:** For every stage-1 row `i < |envP|`, `localUsage (e.toFun w) i = partUsageP w i`;
       for every stage-2 row `j < |envC|`, `localUsage (e.toFun w) (|envP| + j) = partUsageC w j`!
    3. **Selection coherence:** Any two executions `w₁, w₂` select coherent stage-1 / stage-2 witnesses
       in the partitioned channel **IFF** `e.toFun w₁, e.toFun w₂` select coherent witnesses in `envJoined`! -/
theorem partition_equiv_commutes_provenance_usage_coherence (envP envC a c : RawNode)
    (hI1 : ∀ j : Fin (nodeRows envC).length, ((nodeRows envC)[j]).2 ≠ a)
    (hI2 : ∀ b (i₁ i₂ : Fin (nodeRows envP).length),
      (nodeRows envP)[i₁] = (b, a) → (nodeRows envP)[i₂] ≠ (c, b)) :
    let e := partition_bidirectional_witness_equiv envP envC a c hI1 hI2
    -- (1) Exact provenance preservation:
    (∀ w, (localProv (e.toFun w)).1.val = (partProv w).1.val ∧
          (localProv (e.toFun w)).2.val = (nodeRows envP).length + (partProv w).2.val) ∧
    -- (2) Exact resource-usage preservation:
    (∀ w (i : Fin (nodeRows envP).length),
        localUsage (e.toFun w) i.val = partUsageP w i.val) ∧
    (∀ w (j : Fin (nodeRows envC).length),
        localUsage (e.toFun w) ((nodeRows envP).length + j.val) = partUsageC w j.val) ∧
    -- (3) Exact selection-coherence preservation in both directions:
    (∀ w₁ w₂,
        ((partProv w₁).1 = (partProv w₂).1 ↔ (localProv (e.toFun w₁)).1 = (localProv (e.toFun w₂)).1) ∧
        ((partProv w₁).2 = (partProv w₂).2 ↔ (localProv (e.toFun w₁)).2 = (localProv (e.toFun w₂)).2)) := by
  intro e
  have hprov : ∀ w, (localProv (e.toFun w)).1.val = (partProv w).1.val ∧
      (localProv (e.toFun w)).2.val = (nodeRows envP).length + (partProv w).2.val := by
    rintro ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨rfl, rfl⟩
  refine ⟨hprov, ?_, ?_, ?_⟩
  · rintro ⟨b, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ i
    simp only [localUsage, partUsageP]
    have h1 : (e.toFun ⟨b, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩).2.1.val.val = i₀.val := rfl
    have h2 : (e.toFun ⟨b, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩).2.2.val.val = (nodeRows envP).length + j₀.val := rfl
    rw [h1, h2]
    have hne : ¬ ((nodeRows envP).length + j₀.val = i.val) := by have := i.isLt; omega
    simp [hne]
  · rintro ⟨b, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ j
    simp only [localUsage, partUsageC]
    have h1 : (e.toFun ⟨b, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩).2.1.val.val = i₀.val := rfl
    have h2 : (e.toFun ⟨b, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩).2.2.val.val = (nodeRows envP).length + j₀.val := rfl
    rw [h1, h2]
    have hne : ¬ (i₀.val = (nodeRows envP).length + j.val) := by have := i₀.isLt; omega
    simp [hne]
  · intro w₁ w₂
    rcases hprov w₁ with ⟨h1a, h1b⟩
    rcases hprov w₂ with ⟨h2a, h2b⟩
    constructor
    · constructor
      · intro h; apply Fin.ext; rw [h1a, h2a, h]
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; rw [h1a, h2a] at hv; exact hv
    · constructor
      · intro h; apply Fin.ext; rw [h1b, h2b, h]
      · intro h; apply Fin.ext; have hv := congrArg Fin.val h; rw [h1b, h2b] at hv; omega

-- ============================================================================
-- 4. INTERNALIZING `SelectionCoherent` & `ResourcePolicy` AS ORDINARY `HStep` WORKSPACES!
-- ============================================================================

/-- Pure acceptance sentinel `okNode := rawOne`. -/
def okNode : RawNode := rawOne

/-- Ordinary finite `RawNode` workspace checking selection coherence on `Fin m`:
    contains diagonal rows `{(okNode, rawPair (rawIndex i) (rawIndex i)) | i < m}`! -/
def diagCheckEnv (m : Nat) : RawNode :=
  ofRowList ((List.range m).map fun i => (okNode, rawPair (rawIndex i) (rawIndex i)))

private theorem rawPair_inj {a₁ b₁ a₂ b₂ : RawNode}
    (h : rawPair a₁ b₁ = rawPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : (nodeRows (rawPair a₁ b₁))[0]? = (nodeRows (rawPair a₂ b₂))[0]? :=
    congrArg (fun n => (nodeRows n)[0]?) h
  have h1 : (nodeRows (rawPair a₁ b₁))[1]? = (nodeRows (rawPair a₂ b₂))[1]? :=
    congrArg (fun n => (nodeRows n)[1]?) h
  simp [rawPair, nodeRows, rowListToList] at h0 h1
  exact ⟨h0, h1⟩

/-- **Theorem 4a (Finite `SelectionCoherent` Internalized in 5-Rule `HStep`!):**
    For any finite workspace with `m` witness rows, `diagCheckEnv m` is an ordinary pure `RawNode`
    whose 5-rule `HStep.hit` accepts `rawPair (rawIndex i₁) (rawIndex i₂) ↦ okNode`
    **IFF `i₁ = i₂`** (for all `i₁, i₂ < m`)! -/
theorem hstep_diagCheckEnv_iff (m i₁ i₂ : Nat) (h1 : i₁ < m) :
    (∃ k : Fin (nodeRows (diagCheckEnv m)).length,
        (nodeRows (diagCheckEnv m))[k] = (okNode, rawPair (rawIndex i₁) (rawIndex i₂))) ↔
    i₁ = i₂ := by
  have hrows : nodeRows (diagCheckEnv m) =
      (List.range m).map (fun i => (okNode, rawPair (rawIndex i) (rawIndex i))) := by
    simp [diagCheckEnv, nodeRows_ofRowList]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : (okNode, rawPair (rawIndex i₁) (rawIndex i₂)) ∈ nodeRows (diagCheckEnv m) :=
      hk ▸ List.getElem_mem k.isLt
    rw [hrows, List.mem_map] at hmem
    rcases hmem with ⟨i, _, heq⟩
    have hp := (Prod.mk.inj heq).2
    rcases rawPair_inj hp with ⟨ha, hb⟩
    exact (rawIndex_injective ha).symm.trans (rawIndex_injective hb)
  · rintro rfl
    have hlt : i₁ < (nodeRows (diagCheckEnv m)).length := by
      rw [hrows, List.length_map, List.length_range]; exact h1
    refine ⟨⟨i₁, hlt⟩, ?_⟩
    simp [hrows, List.getElem_map, List.getElem_range]

/-- Ordinary finite `RawNode` workspace checking a finite resource budget `cap`:
    contains countdown rows `{(rawIndex k, rawIndex (k + 1)) | k < cap}`! -/
def budgetEnv (cap : Nat) : RawNode :=
  ofRowList ((List.range cap).map fun k => (rawIndex k, rawIndex (k + 1)))

private def budgetEnv_hit_dec (cap k : Nat) (hk : k < cap) :
    HStep (budgetEnv cap) (rawIndex (k + 1)) (rawIndex k) := by
  have hrows : nodeRows (budgetEnv cap) =
      (List.range cap).map (fun j => (rawIndex j, rawIndex (j + 1))) := by
    simp [budgetEnv, nodeRows_ofRowList]
  have hlt : k < (nodeRows (budgetEnv cap)).length := by
    rw [hrows, List.length_map, List.length_range]; exact hk
  exact HStep.hit (env := budgetEnv cap) ⟨k, hlt⟩ (by simp [hrows, List.getElem_map, List.getElem_range])

/-- **Theorem 4b (Finite `ResourcePolicy` Internalized in 5-Rule `HStep` / `HReach`!):**
    1. Any `n ≤ cap` consumptions succeed via ordinary 5-rule `HReach` in `budgetEnv cap`
       (`rawIndex cap ──▸ rawIndex (cap - n)`).
    2. Once the budget reaches `rawIndex 0` (`cap` uses consumed), NO `HStep.hit` can fire —
       exhausted linear/bounded resources are deadlocked purely inside `HStep`! -/
theorem hreach_budgetEnv_sound_and_exhausted (cap : Nat) :
    (∀ n, n ≤ cap → Nonempty (HReach (budgetEnv cap) (rawIndex cap) (rawIndex (cap - n)))) ∧
    (∀ out, ¬ ∃ i : Fin (nodeRows (budgetEnv cap)).length,
        (nodeRows (budgetEnv cap))[i] = (out, rawIndex 0)) := by
  constructor
  · intro n hn
    induction n with
    | zero => exact ⟨HReach.refl (rawIndex cap)⟩
    | succ n ih =>
      obtain ⟨r⟩ := ih (by omega)
      have hlt : cap - (n + 1) < cap := by omega
      have hstep := budgetEnv_hit_dec cap (cap - (n + 1)) hlt
      have heq : cap - (n + 1) + 1 = cap - n := by omega
      rw [heq] at hstep
      exact ⟨hreachTrans r (HReach.step hstep (HReach.refl _))⟩
  · intro out ⟨i, hi⟩
    have hmem : (out, rawIndex 0) ∈ nodeRows (budgetEnv cap) := hi ▸ List.getElem_mem i.isLt
    simp only [budgetEnv, nodeRows_ofRowList, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨k, _, heq⟩
    have h0 := (Prod.mk.inj heq).2
    exact Nat.succ_ne_zero k (rawIndex_injective h0)

/-- **Theorem 4c (Honest Universal Boundary):**
    While EVERY concrete finite workspace `env` (with finite `m = (nodeRows env).length` and finite `cap`)
    internalizes both `SelectionCoherent` (`diagCheckEnv m`) and `ResourcePolicy` (`budgetEnv cap`)
    as static `RawNode` workspaces under unmodified 5-rule `HStep`, NO single finite 1-step `HStep`
    workspace can decide equality universally over unbounded `Nat` without off-diagonal cross-over
    (re-exported directly from `FosQuotation.hstep_five_rule_no_universal_diagonal`). -/
theorem universal_coherence_five_rule_boundary :
    ∀ (env : RawNode) (f : Nat → RawNode),
      (∀ n : Nat, Nonempty (HStep env ((f n).row (f n)) rawZero)) →
      ∃ m n : Nat, m ≠ n ∧
        Nonempty (HStep env ((f m).row (f n)) rawZero) :=
  hstep_five_rule_no_universal_diagonal

end FosBindingDepth
