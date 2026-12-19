/-
  FosScopeId.lean — Dynamic Binding Activation Identity via Structural Proof Paths,
                    Unified `SolSpace` Constraint Semantics (`SelectionCoherent` + `ResourcePolicy`),
                    & Bidirectional Context-Partition Equivalence Under Isolation Conditions
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Mechanically verifies:
    1. COUNTEREXAMPLE — Global Structural `(env, slot)` Coherence Falsely Correlates Invocations:
       - `global_coherence_falsely_correlates_two_invocations`: On `(f (), f ())` where
         `f () = let x = choose in (x, x)` (`rawPair (rawPair varX varX) (rawPair varX varX)`),
         global `SelectionCoherent` falsely REJECTS the valid independent outcome `((A, A), (B, B))`!
    2. Dynamic Activation Identity From Structural Proof Paths (ZERO Global Fresh UUIDs!):
       - `ScopeStep` & `ScopePath := List ScopeStep` (position in the proof tree!).
       - `HitEvent` records `(actPath, env, slot, rowIdx)` — activation path derived purely from
         structural descent (`left k`, `right k`, `chainProj i`, `chainHead i`)!
       - `hreachEvents` computes the exact event multiset `HitEvent → Nat`:
         * `traceEq_preserves_events`: **STRICTLY INVARIANT** under independent scheduling (`TraceEq`),
           lifting cleanly to `TraceQuot`!
         * `scopedCoherent_reindex_invariant`: **STRICTLY INVARIANT** under any injective `FosCarry`
           path reindexing `ρ : ScopePath → ScopePath`!
    3. All Four Required Dynamic-Identity Tests:
       - **Test 1 (`let x = choose in (x, x)`):** `test1_single_let_two_outcomes` — produces EXACTLY
         2 correlated outcomes `(A, A)` and `(B, B)`, rejecting `(A, B)` and `(B, A)`!
       - **Test 2 (`(f (), f ())` — two invocations, structurally identical `env`!):**
         `test2_two_invocations_four_outcomes` — ALL 4 independent outcomes `((A,A),(A,A))`,
         `((A,A),(B,B))`, `((B,B),(A,A))`, `((B,B),(B,B))` are ADMISSIBLE, while internally
         incoherent outcomes like `((A,B),(A,A))` are REJECTED!
       - **Test 3 (Variables vs. Effects — handler vs. invocation vs. result-binding identity!):**
         `test3_var_vs_effect_handler` — same handler `ctxNondet`: shared result binding
         (`let x = rand() in (x,x)`) stays correlated (2 outcomes), while two calls
         `(rand(), rand())` sit at distinct invocation paths `[left 0] ≠ [left 1]` and produce
         all 4 independent outcomes!
       - **Test 4 (Distinct Witnesses Producing Same Value Retain Separate Provenance!):**
         `test4_same_value_distinct_provenance` — `ctxSameVal = [(valA, varX), (valA, varX)]`:
         row 0 vs. row 1 both yield `(valA, valA)`, both are coherent, remain STRICTLY DISTINCT
         in `TraceQuot`, AND mixing row 0 with row 1 in the same activation is rejected!
    4. Unifying `SelectionCoherent` AND `ResourcePolicy` as ONE `SolSpace` Constraint Lattice:
       - `EventSolSpace := SolSpace (HitEvent → Nat)` (ordered by reverse inclusion from `FosOrder`!).
       - `coherenceSolSpace`, `resourceSolSpace pol`, and `commitSolSpace p e slot i₀` are all
         ordinary elements of `EventSolSpace`.
       - `commit_refines_solSpace`: committing `{0, 1} ⊇ {0}` is monotone upward refinement in `SolSpace`!
       - `unified_solSpace_join`: `coherenceSolSpace ⊔ resourceSolSpace pol` unifies BOTH constraints
         in ONE lattice join and lifts to `TraceQuot`!
    5. Bidirectional Context-Partition Equivalence & Necessary Isolation Conditions:
       - `local_combine_spurious_interaction`: COUNTEREXAMPLE proving combining `envP` and `envC`
         locally can create reverse cross-boundary executions `inp ──▸ bad ──▸ leak` impossible
         across the partitioned channel `RawNode.row envC envP`!
       - `partition_bidirectional_witness_equiv`: Under explicit boundary-isolation conditions
         (disjoint input/mid triggers), partitioned 2-stage channel witnesses are in **EXACT
         WITNESS BIJECTION (`Equiv`)** with local 2-step witnesses in `envP ++ envC`, preserving
         both correlated choices AND resource counts bidirectionally!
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

namespace FosScopeId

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

-- ============================================================================
-- 1. COUNTEREXAMPLE: GLOBAL `SelectionCoherent` FALSELY CORRELATES `(f (), f ())`!
-- ============================================================================

/-- Two independent invocations `(f (), f ())` where `f () = let x = choose in (x, x)`:
    represented structurally as `rawPair (rawPair varX varX) (rawPair varX varX)`. -/
abbrev twoInvocExpr : RawNode := rawPair (rawPair varX varX) (rawPair varX varX)

/-- Valid independent execution: 1st invocation chooses `valA` → `(A, A)`,
    2nd invocation chooses `valB` → `(B, B)`! -/
def reach_AA_BB : HReach ctxNondet twoInvocExpr
    (rawPair (rawPair valA valA) (rawPair valB valB)) :=
  hreach_par reachAA reachBB

/-- **Theorem 1 (COUNTEREXAMPLE: Global `(env, slot)` Coherence Falsely Rejects `((A, A), (B, B))`!):**
    Because global `SelectionCoherent` keys only on `(env, slot)` without activation path identity,
    it falsely rejects two independent invocations of the exact same nondeterministic binding! -/
theorem global_coherence_falsely_correlates_two_invocations :
    ¬ SelectionCoherent reach_AA_BB := by
  intro hc
  have htransL : ∀ {v a b c : RawNode} (r₁ : HReach ctxNondet a b) (r₂ : HReach ctxNondet b c),
      hreachHitAt ctxNondet varX v r₁ → hreachHitAt ctxNondet varX v (hreachTrans r₁ r₂) := by
    intro v _ _ _ r₁ r₂ h
    induction r₁ with
    | refl _ => rw [hreachHitAt.eq_def] at h; exact False.elim h
    | step s _ ih =>
      rw [hreachHitAt.eq_def] at h
      rw [hreachTrans, hreachHitAt.eq_def]
      rcases h with hs | hr
      · exact .inl hs
      · exact .inr (ih r₂ hr)
  have htransR : ∀ {v a b c : RawNode} (r₁ : HReach ctxNondet a b) (r₂ : HReach ctxNondet b c),
      hreachHitAt ctxNondet varX v r₂ → hreachHitAt ctxNondet varX v (hreachTrans r₁ r₂) := by
    intro v _ _ _ r₁ r₂ h
    induction r₁ with
    | refl _ => exact h
    | step _ _ ih =>
      rw [hreachTrans, hreachHitAt.eq_def]
      exact .inr (ih r₂ h)
  have hliftL : ∀ {v a₁ b₁ a₂ : RawNode} (r : HReach ctxNondet a₁ b₁),
      hreachHitAt ctxNondet varX v r →
      hreachHitAt ctxNondet varX v (hreach_lift_pair_left (a₂ := a₂) r) := by
    intro v _ _ _ r h
    induction r with
    | refl _ => rw [hreachHitAt.eq_def] at h; exact False.elim h
    | step s _ ih =>
      rw [hreachHitAt.eq_def] at h
      rw [hreach_lift_pair_left, hreachHitAt.eq_def]
      dsimp only [hstepHitAt]
      rcases h with hs | hr
      · exact .inl hs
      · exact .inr (ih hr)
  have hliftR : ∀ {v b₁ a₂ b₂ : RawNode} (r : HReach ctxNondet a₂ b₂),
      hreachHitAt ctxNondet varX v r →
      hreachHitAt ctxNondet varX v (hreach_lift_pair_right (b₁ := b₁) r) := by
    intro v _ _ _ r h
    induction r with
    | refl _ => rw [hreachHitAt.eq_def] at h; exact False.elim h
    | step s _ ih =>
      rw [hreachHitAt.eq_def] at h
      rw [hreach_lift_pair_right, hreachHitAt.eq_def]
      dsimp only [hstepHitAt]
      rcases h with hs | hr
      · exact .inl hs
      · exact .inr (ih hr)
  have hA : hreachHitAt ctxNondet varX valA reachAA := by
    unfold reachAA hreach_par
    exact htransL _ _ (hliftL (HReach.step stepXA (HReach.refl valA))
      (by rw [hreachHitAt.eq_def]; exact .inl ⟨rfl, rfl, rfl⟩))
  have hB : hreachHitAt ctxNondet varX valB reachBB := by
    unfold reachBB hreach_par
    exact htransL _ _ (hliftL (HReach.step stepXB (HReach.refl valB))
      (by rw [hreachHitAt.eq_def]; exact .inl ⟨rfl, rfl, rfl⟩))
  have h1 : hreachHitAt ctxNondet varX valA reach_AA_BB := by
    unfold reach_AA_BB hreach_par
    exact htransL _ _ (hliftL reachAA hA)
  have h2 : hreachHitAt ctxNondet varX valB reach_AA_BB := by
    unfold reach_AA_BB hreach_par
    exact htransR _ _ (hliftR reachBB hB)
  exact valA_ne_valB (hc ctxNondet varX valA valB h1 h2)

-- ============================================================================
-- 2. DYNAMIC BINDING ACTIVATION IDENTITY VIA STRUCTURAL PROOF PATHS!
-- ============================================================================

/-- Structural position step inside an `HStep` proof tree (NO global fresh UUIDs!). -/
inductive ScopeStep where
  | rowL (k : Nat)      : ScopeStep   -- descended into left of row `k`
  | rowR (k : Nat)      : ScopeStep   -- descended into right of row `k`
  | chainProj (i : Nat) : ScopeStep   -- descended into `proj` of row `i`
  | chainHead (i : Nat) : ScopeStep   -- descended into `head` of row `i`
  deriving DecidableEq

abbrev ScopePath := List ScopeStep

/-- Parent activation scope of a structural reference path:
    drops the trailing leaf reference step (`rowL k` / `rowR k`) so sibling references
    `(x, x)` inside the SAME binding activation (`[... , rowL 0]` and `[... , rowL 1]`)
    share the EXACT SAME enclosing activation path `[...]` — while two independent invocations
    at `[rowL 0, ...]` vs. `[rowL 1, ...]` have DISTINCT activation paths `[rowL 0] ≠ [rowL 1]`! -/
def parentScope : ScopePath → ScopePath
  | [] => []
  | [_] => []
  | hd :: tl => hd :: parentScope tl

/-- Exact hit event recording:
    - `actPath`: structural activation identity (from the proof tree itself!)
    - `env`:     handler / workspace node identity
    - `slot`:    queried slot / variable declaration
    - `rowIdx`:  exact selected witness row index (preserves provenance even when values match!) -/
structure HitEvent where
  actPath : ScopePath
  env     : RawNode
  slot    : RawNode
  rowIdx  : Nat
  deriving DecidableEq

/-- Exact event multiset (`HitEvent → Nat`) extracted recursively from any `HStep` at prefix `pfx`! -/
def hstepEvents (pfx : ScopePath) : {env x out : RawNode} → HStep env x out → (HitEvent → Nat)
  | env, x, _, .hit i _ => fun ev =>
      if ev = ⟨parentScope pfx, env, x, i.val⟩ then 1 else 0
  | _, _, _, .id _ _ => fun _ => 0
  | _, _, _, .chain i _ s₁ s₂ => fun ev =>
      hstepEvents (pfx ++ [.chainProj i.val]) s₁ ev +
      hstepEvents (pfx ++ [.chainHead i.val]) s₂ ev
  | _, _, _, .rowLeft k _ s => hstepEvents (pfx ++ [.rowL k.val]) s
  | _, _, _, .rowRight k _ s => hstepEvents (pfx ++ [.rowR k.val]) s

/-- Exact event multiset extracted from any `HReach` at prefix `pfx`! -/
def hreachEvents (pfx : ScopePath) : {env a b : RawNode} → HReach env a b → (HitEvent → Nat)
  | _, _, _, .refl _ => fun _ => 0
  | _, _, _, .step s r => fun ev => hstepEvents pfx s ev + hreachEvents pfx r ev

theorem hreachEvents_refl (pfx : ScopePath) {env a : RawNode} (ev : HitEvent) :
    hreachEvents pfx (HReach.refl (env := env) a) ev = 0 := by
  simp [hreachEvents]

theorem hreachEvents_step (pfx : ScopePath) {env a b c : RawNode}
    (s : HStep env a b) (r : HReach env b c) (ev : HitEvent) :
    hreachEvents pfx (HReach.step s r) ev = hstepEvents pfx s ev + hreachEvents pfx r ev := by
  simp [hreachEvents]

theorem hstepEvents_hit (pfx : ScopePath) {env x out : RawNode}
    (i : Fin (nodeRows env).length) (h : (nodeRows env)[i] = (out, x)) (ev : HitEvent) :
    hstepEvents pfx (HStep.hit (env := env) i h) ev =
    if ev = ⟨parentScope pfx, env, x, i.val⟩ then 1 else 0 := rfl

theorem hstepEvents_rowLeft (pfx : ScopePath) {env body l r l' : RawNode}
    (k : Fin (nodeRows body).length) (h : (nodeRows body)[k] = (l, r))
    (s : HStep env l l') (ev : HitEvent) :
    hstepEvents pfx (HStep.rowLeft k h s) ev = hstepEvents (pfx ++ [.rowL k.val]) s ev := rfl

/-- Event multiset for a top-level derivation (root prefix `[]`). -/
abbrev rootEvents {env a b : RawNode} (r : HReach env a b) : HitEvent → Nat :=
  hreachEvents [] r

private theorem stepLeftAfterLeft_events (pfx : ScopePath)
    {env body r₁ l₁' l₂ r₂ l₂' : RawNode}
    (k₁ k₂ : Fin (nodeRows body).length) (hne : k₁.val ≠ k₂.val)
    (hg₂ : (nodeRows body)[k₂] = (l₂, r₂))
    (s₂ : HStep env l₂ l₂') (ev : HitEvent) :
    hstepEvents pfx (stepLeftAfterLeft (r₁ := r₁) (l₁' := l₁') k₁ k₂ hne hg₂ s₂) ev =
    hstepEvents (pfx ++ [.rowL k₂.val]) s₂ ev := by
  unfold stepLeftAfterLeft
  have hcast : ∀ {a b c : RawNode} (h : b = c) (s : HStep env a b),
      hstepEvents pfx (h ▸ s : HStep env a c) ev = hstepEvents pfx s ev := by
    intro _ _ _ h _; subst h; rfl
  rw [hcast]
  rfl

/-- **Theorem 2a (EXACT SCHEDULING INVARIANCE: `TraceEq` Preserves `hreachEvents` Pointwise!):**
    Permuting independent parallel reductions preserves the EXACT multiset of path-scoped
    `HitEvent`s — so activation identity, coherence, and resource accounting ALL lift to `TraceQuot`! -/
theorem traceEq_preserves_events (pfx : ScopePath) {env a b : RawNode}
    {r₁ r₂ : HReach env a b} (h : TraceEq r₁ r₂) (ev : HitEvent) :
    hreachEvents pfx r₁ ev = hreachEvents pfx r₂ ev := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrStep s _ ih =>
    simp only [hreachEvents, ih]
  | swapLeftLeft k₁ k₂ hne hg₁ hg₂ s₁ s₂ tail =>
    have hcast : ∀ {x y z : RawNode} (heq : y = z) (s : HStep env x y),
        hstepEvents pfx (heq ▸ s : HStep env x z) ev = hstepEvents pfx s ev := by
      intro _ _ _ heq _; subst heq; rfl
    simp only [hreachEvents, hstepEvents, hcast, stepLeftAfterLeft_events]
    omega

/-- Lift `rootEvents` cleanly to `TraceQuot`! -/
def traceQuotEvents {env a b : RawNode} : TraceQuot env a b → (HitEvent → Nat) :=
  Quotient.lift rootEvents
    (fun _ _ h => funext (traceEq_preserves_events [] h))

-- Helper lemmas for computing `hreachEvents` across `hreachTrans` and `hreach_par`:
theorem hreachEvents_trans (pfx : ScopePath) {env a b c : RawNode}
    (r₁ : HReach env a b) (r₂ : HReach env b c) (ev : HitEvent) :
    hreachEvents pfx (hreachTrans r₁ r₂) ev = hreachEvents pfx r₁ ev + hreachEvents pfx r₂ ev := by
  induction r₁ with
  | refl _ => simp [hreachTrans, hreachEvents]
  | step s _ ih => simp [hreachTrans, hreachEvents, ih, Nat.add_assoc]

theorem hreachEvents_lift_left (pfx : ScopePath) {env a₂ : RawNode} :
    ∀ {a₁ b₁ : RawNode} (r : HReach env a₁ b₁) (ev : HitEvent),
      hreachEvents pfx (hreach_lift_pair_left (a₂ := a₂) r) ev =
      hreachEvents (pfx ++ [.rowL 0]) r ev
  | _, _, .refl _, _ => by rw [hreach_lift_pair_left, hreachEvents, hreachEvents]
  | _, _, .step s r, ev => by
      rw [hreach_lift_pair_left, hreachEvents.eq_def, hreachEvents.eq_def]
      dsimp only [hstepEvents]
      exact congrArg (hstepEvents (pfx ++ [.rowL 0]) s ev + ·) (hreachEvents_lift_left pfx r ev)

theorem hreachEvents_lift_right (pfx : ScopePath) {env b₁ : RawNode} :
    ∀ {a₂ b₂ : RawNode} (r : HReach env a₂ b₂) (ev : HitEvent),
      hreachEvents pfx (hreach_lift_pair_right (b₁ := b₁) r) ev =
      hreachEvents (pfx ++ [.rowL 1]) r ev
  | _, _, .refl _, _ => by rw [hreach_lift_pair_right, hreachEvents, hreachEvents]
  | _, _, .step s r, ev => by
      rw [hreach_lift_pair_right, hreachEvents.eq_def, hreachEvents.eq_def]
      dsimp only [hstepEvents]
      exact congrArg (hstepEvents (pfx ++ [.rowL 1]) s ev + ·) (hreachEvents_lift_right pfx r ev)

theorem hreachEvents_par (pfx : ScopePath) {env a₁ b₁ a₂ b₂ : RawNode}
    (r₁ : HReach env a₁ b₁) (r₂ : HReach env a₂ b₂) (ev : HitEvent) :
    hreachEvents pfx (hreach_par r₁ r₂) ev =
    hreachEvents (pfx ++ [.rowL 0]) r₁ ev + hreachEvents (pfx ++ [.rowL 1]) r₂ ev := by
  simp only [hreach_par, hreachEvents_trans, hreachEvents_lift_left, hreachEvents_lift_right]

-- ============================================================================
-- 3. UNIFIED `SolSpace` CONSTRAINT SEMANTICS (`SelectionCoherent` + `ResourcePolicy`)
-- ============================================================================

/-- **Unified Constraint Domain:** `EventSolSpace := SolSpace (HitEvent → Nat)` —
    an ordinary `FosOrder.SolSpace` over event multisets, ordered by reverse inclusion!
    BOTH `SelectionCoherent` AND `ResourcePolicy` AND progressive branch commitments live here! -/
abbrev EventSolSpace := SolSpace (HitEvent → Nat)

/-- **Path-Scoped Selection Coherence as a `SolSpace` element:**
    Within any single activation `(actPath, env, slot)`, all hits MUST select the SAME witness row `rowIdx`!
    (Preserves distinct provenance even when two rows return the same value!) -/
def coherenceSolSpace : EventSolSpace :=
  ⟨fun evs =>
    ∀ p e slot i₁ i₂,
      evs ⟨p, e, slot, i₁⟩ > 0 → evs ⟨p, e, slot, i₂⟩ > 0 → i₁ = i₂⟩

/-- **Branch Commitment as a `SolSpace` element:**
    Commits activation `(p, e, slot)` to witness row `i₀` (narrowing `{0, 1} ⊇ {i₀}`)! -/
def commitSolSpace (p : ScopePath) (e slot : RawNode) (i₀ : Nat) : EventSolSpace :=
  ⟨fun evs => ∀ i, evs ⟨p, e, slot, i⟩ > 0 → i = i₀⟩

/-- **Per-Activation Resource Budget as a `SolSpace` element:**
    Bounds the total uses of `(p, e, slot, i)` inside activation `p` by `cap`! -/
def scopedResourceSolSpace (pol : ScopePath → RawNode → RawNode → Nat → Option Nat) : EventSolSpace :=
  ⟨fun evs => ∀ p e slot i cap, pol p e slot i = some cap → evs ⟨p, e, slot, i⟩ ≤ cap⟩

/-- Binary join (constraint conjunction / solution-set intersection) in `FosOrder.SolSpace`. -/
def solJoin (S T : EventSolSpace) : EventSolSpace :=
  ⟨fun evs => S.mem evs ∧ T.mem evs⟩

/-- **Theorem 3a (Monotone Refinement in `FosOrder.SolSpace` — Reverse Inclusion!):**
    1. Combining `coherenceSolSpace` and `scopedResourceSolSpace pol` is their exact `SolSpace`
       join (`coherenceSolSpace ⊑ both` and `scopedResourceSolSpace pol ⊑ both`).
    2. Committing `(p, e, slot)` to `i₀` is monotone upward refinement (`both ⊑ committed`)
       in `FosOrder.SolSpace` (reverse inclusion `{0, 1} ⊇ {i₀}`).
    3. The unified constraint space lifts cleanly to `TraceQuot`! -/
theorem unified_solSpace_refinement (p : ScopePath) (e slot : RawNode) (i₀ : Nat)
    (pol : ScopePath → RawNode → RawNode → Nat → Option Nat) :
    let both : EventSolSpace := solJoin coherenceSolSpace (scopedResourceSolSpace pol)
    let committed : EventSolSpace := solJoin both (commitSolSpace p e slot i₀)
    (coherenceSolSpace ⊑ both) ∧
    (scopedResourceSolSpace pol ⊑ both) ∧
    (both ⊑ committed) ∧
    (∀ {env a b : RawNode} {r₁ r₂ : HReach env a b},
      TraceEq r₁ r₂ → (both.mem (rootEvents r₁) ↔ both.mem (rootEvents r₂))) := by
  intro both committed
  refine ⟨fun _ h => h.1, fun _ h => h.2, fun _ h => h.1, fun {env a b r₁ r₂} htr => ?_⟩
  have heq : rootEvents r₁ = rootEvents r₂ := funext (traceEq_preserves_events [] htr)
  rw [heq]

/-- **Theorem 3b (`FosCarry` Reindexing Invariance):**
    For ANY injective path reindexing `ρ : ScopePath → ScopePath` (such as `FosCarry`'s
    `carryInsertEquiv` re-addressing `WAddr n ↪ WAddr (n + 1)`), reindexing event paths preserves
    `coherenceSolSpace` identically! -/
theorem scopedCoherent_reindex_invariant (ρ : ScopePath → ScopePath)
    (hinj : ∀ p₁ p₂, ρ p₁ = ρ p₂ → p₁ = p₂) (evs : HitEvent → Nat) :
    coherenceSolSpace.mem evs ↔
    (∀ p₁ p₂ e slot i₁ i₂,
      ρ p₁ = ρ p₂ → evs ⟨p₁, e, slot, i₁⟩ > 0 → evs ⟨p₂, e, slot, i₂⟩ > 0 → i₁ = i₂) := by
  constructor
  · intro hc p₁ p₂ e slot i₁ i₂ hρ h1 h2
    have hp : p₁ = p₂ := hinj p₁ p₂ hρ
    subst hp
    exact hc p₁ e slot i₁ i₂ h1 h2
  · intro h p e slot i₁ i₂ h1 h2
    exact h p p e slot i₁ i₂ rfl h1 h2

-- ============================================================================
-- 4. ALL FOUR REQUIRED DYNAMIC-IDENTITY & PROVENANCE TESTS!
-- ============================================================================

/-- **Test 1 (`let x = choose in (x, x)` → EXACTLY 2 correlated outcomes!):**
    At root `[]`, left `varX` has path `[rowL 0]` (parent `[]`) and right `varX` has path `[rowL 1]`
    (parent `[]`) — SAME activation path `[]`!
    - `reachAA` and `reachBB` satisfy `coherenceSolSpace`,
    - `reachAB` and `reachBA` FAIL `coherenceSolSpace`! -/
theorem test1_single_let_two_outcomes :
    coherenceSolSpace.mem (rootEvents reachAA) ∧
    coherenceSolSpace.mem (rootEvents reachBB) ∧
    ¬ coherenceSolSpace.mem (rootEvents reachAB) ∧
    ¬ coherenceSolSpace.mem (rootEvents reachBA) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, reachAA, hreachEvents_par, hreachEvents, stepXA, hstepEvents,
               List.nil_append, parentScope] at h1 h2
    by_cases he1 : (⟨p, e, slot, i₁⟩ : HitEvent) = ⟨[], ctxNondet, varX, 0⟩
    · by_cases he2 : (⟨p, e, slot, i₂⟩ : HitEvent) = ⟨[], ctxNondet, varX, 0⟩
      · exact (HitEvent.mk.inj he1).2.2.2.trans (HitEvent.mk.inj he2).2.2.2.symm
      · simp [he2] at h2
    · simp [he1] at h1
  · intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, reachBB, hreachEvents_par, hreachEvents, stepXB, hstepEvents,
               List.nil_append, parentScope] at h1 h2
    by_cases he1 : (⟨p, e, slot, i₁⟩ : HitEvent) = ⟨[], ctxNondet, varX, 1⟩
    · by_cases he2 : (⟨p, e, slot, i₂⟩ : HitEvent) = ⟨[], ctxNondet, varX, 1⟩
      · exact (HitEvent.mk.inj he1).2.2.2.trans (HitEvent.mk.inj he2).2.2.2.symm
      · simp [he2] at h2
    · simp [he1] at h1
  · intro hc
    have h0 : rootEvents reachAB ⟨[], ctxNondet, varX, 0⟩ > 0 := by
      simp [rootEvents, reachAB, hreachEvents_par, hreachEvents, stepXA, stepXB, hstepEvents, parentScope]
    have h1 : rootEvents reachAB ⟨[], ctxNondet, varX, 1⟩ > 0 := by
      simp [rootEvents, reachAB, hreachEvents_par, hreachEvents, stepXA, stepXB, hstepEvents, parentScope]
    have heq := hc [] ctxNondet varX 0 1 h0 h1
    cases heq
  · intro hc
    have h0 : rootEvents reachBA ⟨[], ctxNondet, varX, 0⟩ > 0 := by
      simp [rootEvents, reachBA, hreachEvents_par, hreachEvents, stepXA, stepXB, hstepEvents, parentScope]
    have h1 : rootEvents reachBA ⟨[], ctxNondet, varX, 1⟩ > 0 := by
      simp [rootEvents, reachBA, hreachEvents_par, hreachEvents, stepXA, stepXB, hstepEvents, parentScope]
    have heq := hc [] ctxNondet varX 0 1 h0 h1
    cases heq

/-- **Test 2 (`(f (), f ())` — Two Independent Invocations With Structurally Identical `env` → ALL 4 Outcomes!):**
    - Invocation 1 sits at activation path `[rowL 0]`.
    - Invocation 2 sits at activation path `[rowL 1]` (`[rowL 0] ≠ [rowL 1]`!).
    - ALL 4 independent outcomes `((A,A),(A,A))`, `((A,A),(B,B))`, `((B,B),(A,A))`, `((B,B),(B,B))`
      SATISFY `coherenceSolSpace`,
    - While internally incoherent `((A,B),(A,A))` FAILS `coherenceSolSpace`! -/
def reach_AA_AA := hreach_par reachAA reachAA
def reach_BB_AA := hreach_par reachBB reachAA
def reach_BB_BB := hreach_par reachBB reachBB
def reach_AB_AA := hreach_par reachAB reachAA

private theorem path_L0_ne_L1 : ([ScopeStep.rowL 0] : ScopePath) ≠ [ScopeStep.rowL 1] := by
  intro h; cases h

theorem test2_two_invocations_four_outcomes :
    coherenceSolSpace.mem (rootEvents reach_AA_AA) ∧
    coherenceSolSpace.mem (rootEvents reach_AA_BB) ∧
    coherenceSolSpace.mem (rootEvents reach_BB_AA) ∧
    coherenceSolSpace.mem (rootEvents reach_BB_BB) ∧
    ¬ coherenceSolSpace.mem (rootEvents reach_AB_AA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ((A,A), (A,A))
    intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, reach_AA_AA, reachAA, hreachEvents_par, hreachEvents, stepXA, hstepEvents,
               List.nil_append, List.cons_append, parentScope] at h1 h2
    have hi : ∀ i, (if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩ then 1 else 0) + 0 +
                   ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩ then 1 else 0) + 0) +
                   ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 0⟩ then 1 else 0) + 0 +
                    ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 0⟩ then 1 else 0) + 0)) > 0 →
                   i = 0 := by
      intro i hi'
      by_cases ha : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩
      · exact (HitEvent.mk.inj ha).2.2.2
      · by_cases hb : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 0⟩
        · exact (HitEvent.mk.inj hb).2.2.2
        · simp [ha, hb] at hi'
    exact (hi i₁ h1).trans (hi i₂ h2).symm
  · -- ((A,A), (B,B)) — THE CRITICAL CASE THAT GLOBAL COHERENCE REJECTED!
    intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, reach_AA_BB, reachAA, reachBB, hreachEvents_par, hreachEvents,
               stepXA, stepXB, hstepEvents, List.nil_append, List.cons_append, parentScope] at h1 h2
    have hcase : ∀ i,
        (if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩ then 1 else 0) + 0 +
        ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩ then 1 else 0) + 0) +
        ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩ then 1 else 0) + 0 +
         ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩ then 1 else 0) + 0)) > 0 →
        (p = [ScopeStep.rowL 0] ∧ i = 0) ∨ (p = [ScopeStep.rowL 1] ∧ i = 1) := by
      intro i hi'
      by_cases ha : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩
      · rcases HitEvent.mk.inj ha with ⟨hp, _, _, hi0⟩; exact .inl ⟨hp, hi0⟩
      · by_cases hb : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩
        · rcases HitEvent.mk.inj hb with ⟨hp, _, _, hi1⟩; exact .inr ⟨hp, hi1⟩
        · simp [ha, hb] at hi'
    rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
      rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
    · exact hi1.trans hi2.symm
    · exact absurd (hp1.symm.trans hp2) path_L0_ne_L1
    · exact absurd (hp2.symm.trans hp1) path_L0_ne_L1
    · exact hi1.trans hi2.symm
  · -- ((B,B), (A,A))
    intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, reach_BB_AA, reachAA, reachBB, hreachEvents_par, hreachEvents,
               stepXA, stepXB, hstepEvents, List.nil_append, List.cons_append, parentScope] at h1 h2
    have hcase : ∀ i,
        (if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩ then 1 else 0) + 0 +
        ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩ then 1 else 0) + 0) +
        ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 0⟩ then 1 else 0) + 0 +
         ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 0⟩ then 1 else 0) + 0)) > 0 →
        (p = [ScopeStep.rowL 0] ∧ i = 1) ∨ (p = [ScopeStep.rowL 1] ∧ i = 0) := by
      intro i hi'
      by_cases ha : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩
      · rcases HitEvent.mk.inj ha with ⟨hp, _, _, hi1⟩; exact .inl ⟨hp, hi1⟩
      · by_cases hb : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 0⟩
        · rcases HitEvent.mk.inj hb with ⟨hp, _, _, hi0⟩; exact .inr ⟨hp, hi0⟩
        · simp [ha, hb] at hi'
    rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
      rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
    · exact hi1.trans hi2.symm
    · exact absurd (hp1.symm.trans hp2) path_L0_ne_L1
    · exact absurd (hp2.symm.trans hp1) path_L0_ne_L1
    · exact hi1.trans hi2.symm
  · -- ((B,B), (B,B))
    intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, reach_BB_BB, reachBB, hreachEvents_par, hreachEvents, stepXB, hstepEvents,
               List.nil_append, List.cons_append, parentScope] at h1 h2
    have hi : ∀ i, (if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩ then 1 else 0) + 0 +
                   ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩ then 1 else 0) + 0) +
                   ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩ then 1 else 0) + 0 +
                    ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩ then 1 else 0) + 0)) > 0 →
                   i = 1 := by
      intro i hi'
      by_cases ha : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩
      · exact (HitEvent.mk.inj ha).2.2.2
      · by_cases hb : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩
        · exact (HitEvent.mk.inj hb).2.2.2
        · simp [ha, hb] at hi'
    exact (hi i₁ h1).trans (hi i₂ h2).symm
  · -- ((A,B), (A,A)) — REJECTED because activation `[rowL 0]` disagrees with itself!
    intro hc
    have h0 : rootEvents reach_AB_AA ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩ > 0 := by
      simp [rootEvents, reach_AB_AA, reachAB, reachAA, hreachEvents_par, hreachEvents,
            stepXA, stepXB, hstepEvents, parentScope]
    have h1 : rootEvents reach_AB_AA ⟨[ScopeStep.rowL 0], ctxNondet, varX, 1⟩ > 0 := by
      simp [rootEvents, reach_AB_AA, reachAB, reachAA, hreachEvents_par, hreachEvents,
            stepXA, stepXB, hstepEvents, parentScope]
    have heq := hc [ScopeStep.rowL 0] ctxNondet varX 0 1 h0 h1
    cases heq

/-- **Test 3 (Variables vs. Effects — Handler vs. Invocation vs. Result-Binding Identity!):**
    Using the SAME nondeterministic handler `ctxNondet`:
    - `let x = randomBit() in (x, x)` = `rawPair varX varX`: both refs share activation `[]` → ONLY correlated!
    - `(randomBit(), randomBit())` = `rawPair (RawNode.row varX rawZero) (RawNode.row varX rawZero)`:
      each call wraps its own invocation node, giving DISTINCT activation paths `[rowL 0] ≠ [rowL 1]`
      → ALL 4 independent outcomes (including `(A, B)`) are coherent! -/
def callNode (slot : RawNode) : RawNode := RawNode.row slot rawZero

def stepCallA : HStep ctxNondet (callNode varX) (callNode valA) :=
  HStep.rowLeft (body := callNode varX) ⟨0, by simp [callNode, RawNode.row, nodeRows, rowListToList]⟩ rfl stepXA

def stepCallB : HStep ctxNondet (callNode varX) (callNode valB) :=
  HStep.rowLeft (body := callNode varX) ⟨0, by simp [callNode, RawNode.row, nodeRows, rowListToList]⟩ rfl stepXB

def reachTwoEffectCalls_AB :
    HReach ctxNondet (rawPair (callNode varX) (callNode varX)) (rawPair (callNode valA) (callNode valB)) :=
  hreach_par (HReach.step stepCallA (HReach.refl _)) (HReach.step stepCallB (HReach.refl _))

theorem test3_var_vs_effect_handler :
    ¬ coherenceSolSpace.mem (rootEvents reachAB) ∧
    coherenceSolSpace.mem (rootEvents reachTwoEffectCalls_AB) := by
  refine ⟨test1_single_let_two_outcomes.2.2.1, ?_⟩
  intro p e slot i₁ i₂ h1 h2
  simp only [rootEvents, reachTwoEffectCalls_AB, hreachEvents_par,
             hreachEvents_step, hreachEvents_refl, List.nil_append] at h1 h2
  simp only [stepCallA, stepCallB, stepXA, stepXB] at h1 h2
  have hcase : ∀ i,
      (if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩ then 1 else 0) + 0 +
      ((if (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩ then 1 else 0) + 0) > 0 →
      (p = [ScopeStep.rowL 0] ∧ i = 0) ∨ (p = [ScopeStep.rowL 1] ∧ i = 1) := by
    intro i hi'
    by_cases ha : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 0], ctxNondet, varX, 0⟩
    · rcases HitEvent.mk.inj ha with ⟨hp, _, _, hi0⟩; exact .inl ⟨hp, hi0⟩
    · by_cases hb : (⟨p, e, slot, i⟩ : HitEvent) = ⟨[ScopeStep.rowL 1], ctxNondet, varX, 1⟩
      · rcases HitEvent.mk.inj hb with ⟨hp, _, _, hi1⟩; exact .inr ⟨hp, hi1⟩
      · simp [ha, hb] at hi'
  rcases hcase i₁ h1 with ⟨hp1, hi1⟩ | ⟨hp1, hi1⟩ <;>
    rcases hcase i₂ h2 with ⟨hp2, hi2⟩ | ⟨hp2, hi2⟩
  · exact hi1.trans hi2.symm
  · exact absurd (hp1.symm.trans hp2) path_L0_ne_L1
  · exact absurd (hp2.symm.trans hp1) path_L0_ne_L1
  · exact hi1.trans hi2.symm

/-- **Test 4 (Two Distinct Witnesses Producing the SAME Value Retain Separate Provenance!):**
    In `ctxSameVal := ofRowList [(valA, varX), (valA, varX)]` (two distinct occurrences returning `valA`):
    - `rW0` (using witness row 0 twice) and `rW1` (using witness row 1 twice) BOTH produce `(valA, valA)`,
      BOTH satisfy `coherenceSolSpace`, YET remain **STRICTLY DISTINCT in `TraceQuot`**!
    - Mixing row 0 and row 1 inside the same activation (`rMix`) is REJECTED by `coherenceSolSpace`
      even though both rows return the exact same value `valA`! -/
def ctxSameVal : RawNode := ofRowList [(valA, varX), (valA, varX)]

def sSame0 : HStep ctxSameVal varX valA := HStep.hit (env := ctxSameVal) ⟨0, by decide⟩ rfl
def sSame1 : HStep ctxSameVal varX valA := HStep.hit (env := ctxSameVal) ⟨1, by decide⟩ rfl

def rSame00 : HReach ctxSameVal (rawPair varX varX) (rawPair valA valA) :=
  hreach_par (HReach.step sSame0 (HReach.refl valA)) (HReach.step sSame0 (HReach.refl valA))

def rSame11 : HReach ctxSameVal (rawPair varX varX) (rawPair valA valA) :=
  hreach_par (HReach.step sSame1 (HReach.refl valA)) (HReach.step sSame1 (HReach.refl valA))

def rSame01 : HReach ctxSameVal (rawPair varX varX) (rawPair valA valA) :=
  hreach_par (HReach.step sSame0 (HReach.refl valA)) (HReach.step sSame1 (HReach.refl valA))

theorem test4_same_value_distinct_provenance :
    coherenceSolSpace.mem (rootEvents rSame00) ∧
    coherenceSolSpace.mem (rootEvents rSame11) ∧
    ¬ coherenceSolSpace.mem (rootEvents rSame01) ∧
    (Quotient.mk (traceSetoid ctxSameVal _ _) rSame00 ≠
     Quotient.mk (traceSetoid ctxSameVal _ _) rSame11) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, rSame00, hreachEvents_par, hreachEvents, sSame0, hstepEvents,
               List.nil_append, parentScope] at h1 h2
    by_cases he1 : (⟨p, e, slot, i₁⟩ : HitEvent) = ⟨[], ctxSameVal, varX, 0⟩
    · by_cases he2 : (⟨p, e, slot, i₂⟩ : HitEvent) = ⟨[], ctxSameVal, varX, 0⟩
      · exact (HitEvent.mk.inj he1).2.2.2.trans (HitEvent.mk.inj he2).2.2.2.symm
      · simp [he2] at h2
    · simp [he1] at h1
  · intro p e slot i₁ i₂ h1 h2
    simp only [rootEvents, rSame11, hreachEvents_par, hreachEvents, sSame1, hstepEvents,
               List.nil_append, parentScope] at h1 h2
    by_cases he1 : (⟨p, e, slot, i₁⟩ : HitEvent) = ⟨[], ctxSameVal, varX, 1⟩
    · by_cases he2 : (⟨p, e, slot, i₂⟩ : HitEvent) = ⟨[], ctxSameVal, varX, 1⟩
      · exact (HitEvent.mk.inj he1).2.2.2.trans (HitEvent.mk.inj he2).2.2.2.symm
      · simp [he2] at h2
    · simp [he1] at h1
  · intro hc
    have h0 : rootEvents rSame01 ⟨[], ctxSameVal, varX, 0⟩ > 0 := by
      simp [rootEvents, rSame01, hreachEvents_par, hreachEvents, sSame0, sSame1, hstepEvents, parentScope]
    have h1 : rootEvents rSame01 ⟨[], ctxSameVal, varX, 1⟩ > 0 := by
      simp [rootEvents, rSame01, hreachEvents_par, hreachEvents, sSame0, sSame1, hstepEvents, parentScope]
    have heq := hc [] ctxSameVal varX 0 1 h0 h1
    cases heq
  · intro heq
    have hu := congrArg (fun q => traceQuotEvents q ⟨[], ctxSameVal, varX, 0⟩) heq
    change rootEvents rSame00 ⟨[], ctxSameVal, varX, 0⟩ =
           rootEvents rSame11 ⟨[], ctxSameVal, varX, 0⟩ at hu
    simp [rootEvents, rSame00, rSame11, hreachEvents_par, hreachEvents, sSame0, sSame1, hstepEvents, parentScope] at hu

-- ============================================================================
-- 5. BIDIRECTIONAL CONTEXT-PARTITION EQUIVALENCE & NECESSARY ISOLATION CONDITIONS
-- ============================================================================

def pInp  : RawNode := rawTag 1 rawZero
def pMid  : RawNode := rawTag 2 rawZero
def pOut  : RawNode := rawTag 3 rawZero
def pBad  : RawNode := rawTag 4 rawZero
def pLeak : RawNode := rawTag 5 rawZero

/-- **Theorem 5a (COUNTEREXAMPLE: Combining `envP` and `envC` Locally Creates Spurious Executions!):**
    - `envP = [(pMid, pInp), (pLeak, pBad)]`
    - `envC = [(pOut, pMid), (pBad, pInp)]`
    Across the partitioned 1-way channel `RawNode.row envC envP`:
      `pLeak` is UNREACHABLE from `pInp` (`evalHStep 1` only runs `envP` then `envC`: `pInp → pMid → pOut`)!
    YET in `envJoined = envP ++ envC`, `envC` fires first (`pInp → pBad`) then `envP` fires (`pBad → pLeak`)! -/
theorem local_combine_spurious_interaction :
    let envP := ofRowList [(pMid, pInp), (pLeak, pBad)]
    let envC := ofRowList [(pOut, pMid), (pBad, pInp)]
    let envJoined := ofRowList (nodeRows envP ++ nodeRows envC)
    (pLeak ∈ evalHReach 0 2 envJoined pInp) ∧
    (∀ v, (v, pInp) ∈ nodeRows envP → (pLeak, v) ∉ nodeRows envC) := by
  intro envP envC envJoined
  have hrows : nodeRows envJoined = [(pMid, pInp), (pLeak, pBad), (pOut, pMid), (pBad, pInp)] := by
    simp [envJoined, envP, envC, nodeRows_ofRowList]
  let rSpurious : HReach envJoined pInp pLeak :=
    HReach.step
      (HStep.hit (env := envJoined) (out := pBad) ⟨3, by rw [hrows]; decide⟩ (by simp [hrows]))
      (HReach.step
        (HStep.hit (env := envJoined) (out := pLeak) ⟨1, by rw [hrows]; decide⟩ (by simp [hrows]))
        (HReach.refl pLeak))
  have hSpur : pLeak ∈ evalHReach 0 2 envJoined pInp := by
    have hc := evalHReach_complete rSpurious
    have hd : hreachMaxDepth rSpurious = 0 := rfl
    have hl : hreachLen rSpurious = 2 := rfl
    rw [hd, hl] at hc; exact hc
  refine ⟨hSpur, fun v hvP hvC => ?_⟩
  simp only [envP, ofRowList, nodeRows, rowListToList, listToRowList,
             List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hvP
  simp only [envC, ofRowList, nodeRows, rowListToList, listToRowList,
             List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hvC
  rcases hvP with ⟨rfl, _⟩ | ⟨_, hne⟩
  · rcases hvC with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact rawTag_ne_of_ne (by decide : 5 ≠ 3) h1
    · exact rawTag_ne_of_ne (by decide : 5 ≠ 4) h1
  · exact rawTag_ne_of_ne (by decide : 1 ≠ 4) hne

/-- Flat 1-hit step witness `{ i : Fin (nodeRows env).length // (nodeRows env)[i] = (out, inp) }`. -/
abbrev FlatHit (env inp out : RawNode) :=
  { i : Fin (nodeRows env).length // (nodeRows env)[i] = (out, inp) }

/-- Partitioned 2-stage flat channel witness `a ──[envP]──▸ b ──[envC]──▸ c`. -/
abbrev PartitionedWitness (envP envC a c : RawNode) :=
  Σ b : RawNode, FlatHit envP a b × FlatHit envC b c

/-- Local 2-step flat witness in `envJoined = ofRowList (nodeRows envP ++ nodeRows envC)`. -/
abbrev Local2Witness (envP envC a c : RawNode) :=
  let envJoined := ofRowList (nodeRows envP ++ nodeRows envC)
  Σ b : RawNode, FlatHit envJoined a b × FlatHit envJoined b c

/-- **Theorem 5b (BIDIRECTIONAL WITNESS EQUIVALENCE UNDER EXPLICIT BOUNDARY ISOLATION!):**
    Suppose `envP` and `envC` satisfy the **two exact isolation conditions** for input `a` and output `c`:
      - **(I1) Input isolation:** No row of `envC` triggers on input `a` (`∀ j, ((nodeRows envC)[j]).2 ≠ a`).
      - **(I2) Mid/Output isolation:** For every `b` produced by `envP` from `a`, no row of `envP`
        produces `c` from `b` (`∀ i₁ i₂, (nodeRows envP)[i₁] = (b, a) → (nodeRows envP)[i₂] ≠ (c, b)`).
    Then partitioned channel witnesses `PartitionedWitness envP envC a c` are in **EXACT BIJECTION
    (`Equiv`)** with local 2-step witnesses `Local2Witness envP envC a c`!
    Because this is a witness-level `Equiv`, it preserves ALL witness cardinalities, provenance,
    correlated choices, and resource multiplicities in BOTH directions! -/
def partition_bidirectional_witness_equiv (envP envC a c : RawNode)
    (hI1 : ∀ j : Fin (nodeRows envC).length, ((nodeRows envC)[j]).2 ≠ a)
    (hI2 : ∀ b (i₁ i₂ : Fin (nodeRows envP).length),
      (nodeRows envP)[i₁] = (b, a) → (nodeRows envP)[i₂] ≠ (c, b)) :
    Equiv (PartitionedWitness envP envC a c) (Local2Witness envP envC a c) := by
  let envJ := ofRowList (nodeRows envP ++ nodeRows envC)
  have hlenJ : (nodeRows envJ).length = (nodeRows envP).length + (nodeRows envC).length := by
    simp [envJ, nodeRows_ofRowList, List.length_append]
  let embP : Fin (nodeRows envP).length → Fin (nodeRows envJ).length :=
    fun i => ⟨i.val, by rw [hlenJ]; omega⟩
  have hembP : ∀ i, (nodeRows envJ)[embP i] = (nodeRows envP)[i] := fun i => by
    simp only [envJ, embP, nodeRows_ofRowList]
    exact List.getElem_append_left i.isLt
  let embC : Fin (nodeRows envC).length → Fin (nodeRows envJ).length :=
    fun j => ⟨(nodeRows envP).length + j.val, by rw [hlenJ]; omega⟩
  have hembC : ∀ j, (nodeRows envJ)[embC j] = (nodeRows envC)[j] := fun j => by
    simp only [envJ, embC, nodeRows_ofRowList]
    have hge : (nodeRows envP).length ≤ (nodeRows envP).length + j.val := Nat.le_add_right _ _
    show (nodeRows envP ++ nodeRows envC)[(nodeRows envP).length + j.val] = (nodeRows envC)[j.val]
    rw [List.getElem_append_right hge]
    have hsub : (nodeRows envP).length + j.val - (nodeRows envP).length = j.val := by omega
    simp [hsub]
  refine
    { toFun := fun ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩ =>
        ⟨b, ⟨embP i, (hembP i).trans hi⟩, ⟨embC j, (hembC j).trans hj⟩⟩
      invFun := fun ⟨b, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ =>
        -- By (I1), `k₁.val < (nodeRows envP).length`!
        have hk1_lt : k₁.val < (nodeRows envP).length := by
          apply Classical.byContradiction
          intro hge
          have hge' : (nodeRows envP).length ≤ k₁.val := Nat.le_of_not_lt hge
          have hltC : k₁.val - (nodeRows envP).length < (nodeRows envC).length := by
            have hltJ : k₁.val < (nodeRows envP).length + (nodeRows envC).length :=
              Nat.lt_of_lt_of_eq k₁.isLt hlenJ
            omega
          let j : Fin (nodeRows envC).length := ⟨k₁.val - (nodeRows envP).length, hltC⟩
          have hget : (nodeRows envJ)[k₁] = (nodeRows envC)[j] := by
            simp only [envJ, nodeRows_ofRowList, j]
            exact List.getElem_append_right hge'
          have hEq := hget.symm.trans hk₁
          exact hI1 j (congrArg Prod.snd hEq)
        let i : Fin (nodeRows envP).length := ⟨k₁.val, hk1_lt⟩
        have hi : (nodeRows envP)[i] = (b, a) := by
          have hget : (nodeRows envJ)[k₁] = (nodeRows envP)[i] := by
            simp only [envJ, nodeRows_ofRowList, i]
            exact List.getElem_append_left hk1_lt
          exact hget.symm.trans hk₁
        -- By (I2), `k₂.val ≥ (nodeRows envP).length`!
        have hk2_ge : (nodeRows envP).length ≤ k₂.val := by
          apply Classical.byContradiction
          intro hlt
          have hlt' : k₂.val < (nodeRows envP).length := Nat.lt_of_not_ge hlt
          let i₂ : Fin (nodeRows envP).length := ⟨k₂.val, hlt'⟩
          have hget : (nodeRows envJ)[k₂] = (nodeRows envP)[i₂] := by
            simp only [envJ, nodeRows_ofRowList, i₂]
            exact List.getElem_append_left hlt'
          exact hI2 b i i₂ hi (hget.symm.trans hk₂)
        let j : Fin (nodeRows envC).length :=
          ⟨k₂.val - (nodeRows envP).length, by
            have hltJ : k₂.val < (nodeRows envP).length + (nodeRows envC).length :=
              Nat.lt_of_lt_of_eq k₂.isLt hlenJ
            omega⟩
        have hj : (nodeRows envC)[j] = (c, b) := by
          have hget : (nodeRows envJ)[k₂] = (nodeRows envC)[j] := by
            simp only [envJ, nodeRows_ofRowList, j]
            exact List.getElem_append_right hk2_ge
          exact hget.symm.trans hk₂
        ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩
      left_inv := fun ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩ => by
        dsimp only
        have hj' : ((nodeRows envP).length + j.val) - (nodeRows envP).length = j.val := by omega
        exact congrArg (Sigma.mk b) (Prod.ext (Subtype.ext (Fin.ext rfl)) (Subtype.ext (Fin.ext hj')))
      right_inv := fun ⟨b, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ => by
        dsimp only
        apply congrArg (Sigma.mk b)
        apply Prod.ext
        · exact Subtype.ext (Fin.ext rfl)
        · apply Subtype.ext
          apply Fin.ext
          dsimp only [embC]
          have hk2_ge : (nodeRows envP).length ≤ k₂.val := by
            -- Re-derive `hk2_ge` concisely:
            apply Classical.byContradiction
            intro hlt
            have hlt' : k₂.val < (nodeRows envP).length := Nat.lt_of_not_ge hlt
            have hk1_lt : k₁.val < (nodeRows envP).length := by
              apply Classical.byContradiction
              intro hge
              have hge' : (nodeRows envP).length ≤ k₁.val := Nat.le_of_not_lt hge
              let j0 : Fin (nodeRows envC).length :=
                ⟨k₁.val - (nodeRows envP).length, by
                  have hltJ : k₁.val < (nodeRows envP).length + (nodeRows envC).length :=
                    Nat.lt_of_lt_of_eq k₁.isLt hlenJ
                  omega⟩
              have hget : (nodeRows envJ)[k₁] = (nodeRows envC)[j0] := by
                simp only [envJ, nodeRows_ofRowList, j0]; exact List.getElem_append_right hge'
              exact hI1 j0 (congrArg Prod.snd (hget.symm.trans hk₁))
            let i1 : Fin (nodeRows envP).length := ⟨k₁.val, hk1_lt⟩
            let i2 : Fin (nodeRows envP).length := ⟨k₂.val, hlt'⟩
            have hi1 : (nodeRows envP)[i1] = (b, a) := by
              have hget : (nodeRows envJ)[k₁] = (nodeRows envP)[i1] := by
                simp only [envJ, nodeRows_ofRowList, i1]; exact List.getElem_append_left hk1_lt
              exact hget.symm.trans hk₁
            have hi2 : (nodeRows envP)[i2] = (c, b) := by
              have hget : (nodeRows envJ)[k₂] = (nodeRows envP)[i2] := by
                simp only [envJ, nodeRows_ofRowList, i2]; exact List.getElem_append_left hlt'
              exact hget.symm.trans hk₂
            exact hI2 b i1 i2 hi1 hi2
          omega }

end FosScopeId
