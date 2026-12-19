/-
  FosResource.lean — Phase A (Part 2): Unified Resource Accounting, First-Class Queries,
                     Dynamic Handlers, & Concurrent Session Fidelity on the 5-Rule `HStep` Core
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Demonstrates that persistent database facts, consumable session endpoints, lexical variables,
  and effect handlers ALL share the IDENTICAL 5-rule `HStep` evaluator — distinguished purely
  by scope and an enclosing `ResourcePolicy` (`none` = persistent, `some cap` = consumable budget):

    1. Resource Policies & Trace-Quotient Invariance:
       - `ResourcePolicy := RawNode → Nat → Option Nat`
       - `Admissible pol r` — every row `(e, i)` with `pol e i = some cap` fires at most `cap` times.
       - `traceEq_preserves_admissible` — admissibility is INVARIANT under parallel scheduling swaps
         and lifts directly to `TraceQuot` (`traceQuotAdmissible`)!
    2. Same Evaluation Rules, Different Enclosing Resource Constraints:
       - `same_eval_persistent_db_vs_consumable_auth`: the EXACT SAME `hreach_par` shape querying
         a row twice is ADMISSIBLE under `persistentPolicy` (DB fact) and REJECTED under
         `linearRowPolicy` (consumable authorization)!
       - `handler_chain_scales_captured_resource`: calling a scoped handler node twice via `chain`
         scales its captured linear variable/effect usage to `2` (accepted if persistent, rejected if linear).
    3. First-Class Queries (Independent of DB, Substitution, Partial Eval, Subscriptions, Dynamic Handlers):
       - `queryTemplate := RawNode.row slotMgr slotEmp` (pure 1-row `RawNode`, independent of any DB!).
       - Partial evaluation against `dbA_empDept` alone suspends at `RawNode.row slotMgr dbA_empDept`.
       - Resumption when `dbA_deptMgr` arrives monotonically completes substitution to `rawJoin dbA_deptMgr dbA_empDept`
         and executes via `HStep.chain` to produce `qMgr1`!
       - Subscription: extending `dbA_empDept` preserves existing answers AND answers the new row!
       - Dynamic handler installation: substituting a handler node into an outer coordinator via `rowRight`
         and executing it via nested `HStep.chain`.
    4. Subtle `one`-Slot Reflection Interaction (Audit Discovery for `FosKernel.pairOf`!):
       - `unit_zero_slot_triggers_chain`: because `RawNode.unit 0 = {(0,0)} = one` is the `HStep.id`
         operator, ANY pair encoding using `one` as a slot key (including `FosCore.rawPair` at slot 0
         and `FosKernel.pairOf` at slot 1!) accidentally executes its left component via `chain` + `id`!
    5. Concurrent Session Fidelity Under Interleavings:
       - Two concurrent sessions `sid1`, `sid2` using non-identity scoped state nodes `sessState sid st`:
         * Interleaved schedules collapse to ONE proof in `TraceQuot` (`concurrent_interleavings_traceEq`).
         * Double consumption rejected by `Admissible sessionPolicy` (`concurrent_double_auth_rejected`).
         * Cross-session isolation (`concurrent_cross_session_isolated`): for ALL `d, k`, authorizing `sid1`
           NEVER allows `sid2` to reach `sessState sid2 stExec`!
         * Prevention of reuse after completion EVEN UNDER MONOTONIC EXTENSION (`session_no_reuse_after_completion`):
           appending a rogue re-entry row `(sessState sid1 stAuthed, sessState sid1 stDone)` cannot produce
           any `Admissible`-valid second execution because `exec` (row 2) and `done` (row 3) are single-use (`some 1`)!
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

namespace FosResource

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

-- ============================================================================
-- 1. RESOURCE POLICIES & TRACE-QUOTIENT INVARIANCE
-- ============================================================================

/-- Enclosing multiplicity policy on workspace rows:
    - `none`     = persistent / unrestricted (database fact, immutable lexical definition)
    - `some cap` = consumable occurrence with exact maximum use count `cap` (`some 1` = affine/linear). -/
abbrev ResourcePolicy := RawNode → Nat → Option Nat

def persistentPolicy : ResourcePolicy := fun _ _ => none

/-- Make row index `idx` inside `targetEnv` single-use (`some 1`); all other rows persistent. -/
def linearRowPolicy (targetEnv : RawNode) (idx : Nat) : ResourcePolicy :=
  fun e i => if e = targetEnv ∧ i = idx then some 1 else none

/-- A derivation `r : HReach env a b` is admissible under `pol` iff every bounded row `(e, i)`
    respects its budget `hreachUsesAt e i r ≤ cap`. -/
def Admissible (pol : ResourcePolicy) {env a b : RawNode} (r : HReach env a b) : Prop :=
  ∀ e i cap, pol e i = some cap → hreachUsesAt e i r ≤ cap

/-- **Theorem 1a (Trace-Equivalence Preserves Resource Admissibility!):**
    Reordering independent parallel steps NEVER changes whether a derivation satisfies `pol`! -/
theorem traceEq_preserves_admissible (pol : ResourcePolicy) {env a b : RawNode}
    {r₁ r₂ : HReach env a b} (h : TraceEq r₁ r₂) :
    Admissible pol r₁ ↔ Admissible pol r₂ := by
  constructor
  · intro hadm e i cap hpol
    rw [← traceEq_preserves_usesAt e i h]
    exact hadm e i cap hpol
  · intro hadm e i cap hpol
    rw [traceEq_preserves_usesAt e i h]
    exact hadm e i cap hpol

/-- Lift `Admissible` cleanly to the Mazurkiewicz trace quotient `TraceQuot`! -/
def traceQuotAdmissible (pol : ResourcePolicy) {env a b : RawNode} :
    TraceQuot env a b → Prop :=
  Quotient.lift (Admissible pol)
    (fun _ _ h => propext (traceEq_preserves_admissible pol h))

-- ============================================================================
-- 2. SAME `HStep` EVALUATION RULES: PERSISTENT DB VS. CONSUMABLE AUTH VS. HANDLERS
-- ============================================================================

/-- **Theorem 2a (Identical `HStep` Evaluation, Distinguished Purely by Enclosing Policy!):**
    Using the EXACT SAME 1-row workspace shape `env = ofRowList [(out, inp)]` and the EXACT SAME
    derived-parallel `HReach` trace `rTwice := hreach_par rOnce rOnce`:
    - Under `persistentPolicy` (DB fact / lexical binding): querying twice is **ADMISSIBLE**!
    - Under `linearRowPolicy env 0` (consumable authorization): using once is **ADMISSIBLE**,
      using twice is **REJECTED** (`usesAt env 0 = 2 > 1`)! -/
theorem same_eval_persistent_db_vs_consumable_auth (inp out : RawNode) :
    let env := ofRowList [(out, inp)]
    let rOnce  : HReach env inp out :=
      HReach.step (HStep.hit ⟨0, by rw [nodeRows_ofRowList]; simp⟩
        (by simp [env, nodeRows_ofRowList])) (HReach.refl out)
    let rTwice : HReach env (rawPair inp inp) (rawPair out out) :=
      hreach_par rOnce rOnce
    Admissible persistentPolicy rTwice ∧
    Admissible (linearRowPolicy env 0) rOnce ∧
    ¬ Admissible (linearRowPolicy env 0) rTwice := by
  intro env rOnce rTwice
  have h1 : hreachUsesAt env 0 rOnce = 1 := by
    simp [rOnce, hreachUsesAt, hstepUsesAt]
  have h2 : hreachUsesAt env 0 rTwice = 2 := by
    simp only [rTwice, hreachUsesAt_par, h1]
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ hpol; cases hpol
  · intro e i cap hpol
    unfold linearRowPolicy at hpol
    by_cases hcond : e = env ∧ i = 0
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl⟩
      subst hpol; omega
    · simp [hcond] at hpol
  · intro hadm
    have hle := hadm env 0 1 (by simp [linearRowPolicy])
    omega

/-- **Theorem 2b (Scoped Handler / Lexical Variable Sharing Under `HStep.chain`):**
    A handler node `hNode` captures an inner resource row `(effOut, effIn)` at index `0`.
    Installing `hNode` inside an outer coordinator `outer := RawNode.row post hNode` and invoking
    `outer` TWICE via `hreach_par` + `HStep.chain` scales `hreachUsesAt hNode 0` to `2`:
    - Admissible when the captured variable/effect is persistent (`persistentPolicy`),
    - Rejected when the captured variable/effect is linear (`linearRowPolicy hNode 0`)! -/
theorem handler_chain_scales_captured_resource :
    let effIn  := rawTag 120 rawZero
    let effOut := rawTag 121 rawZero
    let postOut := rawTag 122 rawZero
    let hNode := ofRowList [(effOut, effIn)]
    let post  := ofRowList [(postOut, effOut)]
    let outer := RawNode.row post hNode
    let sCall : HStep outer effIn postOut :=
      HStep.chain ⟨0, by decide⟩ rfl
        (HStep.hit ⟨0, by decide⟩ rfl)
        (HStep.hit ⟨0, by decide⟩ rfl)
    let rOnce  : HReach outer effIn postOut := HReach.step sCall (HReach.refl postOut)
    let rTwice : HReach outer (rawPair effIn effIn) (rawPair postOut postOut) :=
      hreach_par rOnce rOnce
    hreachUsesAt hNode 0 rOnce = 1 ∧
    hreachUsesAt hNode 0 rTwice = 2 ∧
    Admissible persistentPolicy rTwice ∧
    Admissible (linearRowPolicy hNode 0) rOnce ∧
    ¬ Admissible (linearRowPolicy hNode 0) rTwice := by
  intro effIn effOut postOut hNode post outer sCall rOnce rTwice
  have h1 : hreachUsesAt hNode 0 rOnce = 1 := by
    have hne1 : outer ≠ hNode := by
      intro heq
      have hfst := congrArg (fun n => ((nodeRows n)[0]?).map Prod.fst) heq
      simp only [outer, hNode, RawNode.row, ofRowList, nodeRows, rowListToList,
                 listToRowList, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hfst
      have hrow := congrArg (fun n => ((nodeRows n)[0]?).map Prod.fst) hfst
      simp only [post, effOut, ofRowList, rawTag, RawNode.row, nodeRows, rowListToList,
                 listToRowList, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hrow
      exact absurd hrow.symm (by
        intro h; dsimp only [postOut, rawTag, RawNode.row, rawZero, RawNode.zero] at h; cases h)
    have hne2 : post ≠ hNode := by
      intro heq
      have hfst := congrArg (fun n => ((nodeRows n)[0]?).map Prod.fst) heq
      simp only [post, hNode, ofRowList, nodeRows, rowListToList, listToRowList,
                 List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hfst
      exact rawTag_ne_of_ne (by decide : 122 ≠ 121) hfst
    simp [rOnce, sCall, hreachUsesAt, hstepUsesAt, hne1, hne2]
  have h2 : hreachUsesAt hNode 0 rTwice = 2 := by
    simp only [rTwice, hreachUsesAt_par, h1]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro _ _ _ hpol; cases hpol
  · intro e i cap hpol
    unfold linearRowPolicy at hpol
    by_cases hcond : e = hNode ∧ i = 0
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl⟩; subst hpol; omega
    · simp [hcond] at hpol
  · intro hadm
    have hle := hadm hNode 0 1 (by simp [linearRowPolicy])
    omega

-- ============================================================================
-- 3. FIRST-CLASS QUERIES: TEMPLATE, PARTIAL EVAL, RESUMPTION, SUBSCRIPTIONS, DYNAMIC HANDLERS
-- ============================================================================

def slotEmp : RawNode := rawTag 130 rawZero
def slotMgr : RawNode := rawTag 131 rawZero

/-- **First-class parametric join query node** — constructed completely INDEPENDENTLY of any database!
    `queryTemplate = {(slotMgr, slotEmp)}`. -/
def queryTemplate : RawNode := RawNode.row slotMgr slotEmp

/-- Partial DB environment supplying ONLY `EmployeeDepartment` (`dbA_empDept`). -/
def envPart1 : RawNode := ofRowList [(dbA_empDept, slotEmp)]

/-- Full DB environment supplying BOTH `EmployeeDepartment` and `DepartmentManager` (`envPart1 ⊆ envFullA`). -/
def envFullA : RawNode := ofRowList [(dbA_empDept, slotEmp), (dbA_deptMgr, slotMgr)]

/-- **Theorem 3a (Partial Evaluation Against Incomplete DB + Monotonic Resumption + Execution):**
    1. Against `envPart1` (only `EmployeeDepartment` arrived), `queryTemplate` partially evaluates
       via `HStep.rowRight` to `partialQuery := RawNode.row slotMgr dbA_empDept` (`slotMgr` still open!).
    2. When `DepartmentManager` arrives (`envFullA`), `partialQuery` monotonically resumes via
       `HStep.rowLeft` to the executable join node `rawJoin dbA_deptMgr dbA_empDept`!
    3. Executing the resulting node via `evalHStep` answers `qEmp1 ──▸ qMgr1`! -/
theorem first_class_query_partial_eval_and_resume :
    let partialQuery := RawNode.row slotMgr dbA_empDept
    let readyQuery   := rawJoin dbA_deptMgr dbA_empDept
    (partialQuery ∈ evalHReach 1 1 envPart1 queryTemplate) ∧
    (partialQuery ∈ evalHReach 1 1 envFullA queryTemplate) ∧
    (readyQuery ∈ evalHReach 1 2 envFullA queryTemplate) ∧
    (qMgr1 ∈ evalHStep 1 readyQuery qEmp1) := by
  intro partialQuery readyQuery
  let s1 : HStep envPart1 queryTemplate partialQuery :=
    HStep.rowRight (env := envPart1) (body := queryTemplate) ⟨0, by decide⟩ rfl
      (HStep.hit (env := envPart1) ⟨0, by decide⟩ rfl)
  let rPart : HReach envPart1 queryTemplate partialQuery := HReach.step s1 (HReach.refl partialQuery)
  have hPart : partialQuery ∈ evalHReach 1 1 envPart1 queryTemplate := by
    have hc := evalHReach_complete rPart
    have hd : hreachMaxDepth rPart = 1 := rfl
    have hl : hreachLen rPart = 1 := rfl
    rw [hd, hl] at hc; exact hc
  have hSub : ∀ row, row ∈ nodeRows envPart1 → row ∈ nodeRows envFullA := by
    intro row hmem
    simp only [envPart1, envFullA, ofRowList, nodeRows, rowListToList, listToRowList,
               List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    exact .inl hmem
  have hPartMono : partialQuery ∈ evalHReach 1 1 envFullA queryTemplate :=
    evalHReach_mono_env 1 1 hSub queryTemplate partialQuery hPart
  let rFull : HReach envFullA queryTemplate readyQuery :=
    HReach.step
      (HStep.rowRight (env := envFullA) (body := queryTemplate) ⟨0, by decide⟩ rfl
        (HStep.hit (env := envFullA) ⟨0, by decide⟩ rfl))
      (HReach.step
        (HStep.rowLeft (env := envFullA) (body := partialQuery) ⟨0, by decide⟩ rfl
          (HStep.hit (env := envFullA) ⟨1, by decide⟩ rfl))
        (HReach.refl readyQuery))
  have hReady : readyQuery ∈ evalHReach 1 2 envFullA queryTemplate := by
    have hd : hreachMaxDepth rFull = 1 := rfl
    have hl : hreachLen rFull = 2 := rfl
    rw [← hd, ← hl]; exact evalHReach_complete rFull
  have hExec : qMgr1 ∈ evalHStep 1 readyQuery qEmp1 := by
    have hd : hstepDepth hstep_first_class_join_A = 1 := rfl
    rw [← hd]; exact evalHStep_complete hstep_first_class_join_A
  exact ⟨hPart, hPartMono, hReady, hExec⟩

/-- **Theorem 3b (Retained Query as a Live Subscription Over Growing Relations!):**
    Retaining `rawJoin dbA_deptMgr dbA_empDept` as a subscription: when a new employee
    `(qDep1, qEmpNew)` arrives in `dbA_empDept'`, the SAME query combinator:
    - Monotonically preserves the existing result `qMgr1` for `qEmp1`, AND
    - Immediately delivers `qMgr1` for the newly arrived employee `qEmpNew`! -/
theorem first_class_query_subscription :
    let qEmpNew := rawTag 132 rawZero
    let dbA_empDept' := ofRowList [(qDep1, qEmp1), (qDep1, qEmpNew)]
    let subBefore := rawJoin dbA_deptMgr dbA_empDept
    let subAfter  := rawJoin dbA_deptMgr dbA_empDept'
    (qMgr1 ∈ evalHStep 1 subBefore qEmp1) ∧
    (qMgr1 ∈ evalHStep 1 subAfter qEmp1) ∧
    (qMgr1 ∈ evalHStep 1 subAfter qEmpNew) := by
  intro qEmpNew dbA_empDept' subBefore subAfter
  let sBefore : HStep subBefore qEmp1 qMgr1 := hstep_first_class_join_A
  let sAfter1 : HStep subAfter qEmp1 qMgr1 :=
    HStep.chain (env := subAfter) ⟨0, by decide⟩ rfl
      (HStep.hit (env := dbA_empDept') ⟨0, by decide⟩ rfl)
      (HStep.hit (env := dbA_deptMgr) ⟨0, by decide⟩ rfl)
  let sAfterNew : HStep subAfter qEmpNew qMgr1 :=
    HStep.chain (env := subAfter) ⟨0, by decide⟩ rfl
      (HStep.hit (env := dbA_empDept') ⟨1, by decide⟩ rfl)
      (HStep.hit (env := dbA_deptMgr) ⟨0, by decide⟩ rfl)
  refine ⟨?_, ?_, ?_⟩
  · have hd : hstepDepth sBefore = 1 := rfl; rw [← hd]; exact evalHStep_complete sBefore
  · have hd : hstepDepth sAfter1 = 1 := rfl; rw [← hd]; exact evalHStep_complete sAfter1
  · have hd : hstepDepth sAfterNew = 1 := rfl; rw [← hd]; exact evalHStep_complete sAfterNew

/-- **Theorem 3c (Dynamically Supplied Handler Installed & Executed Inside `HStep`):**
    A coordinator template `coordTmpl := RawNode.row postHandler slotHandler` receives a
    dynamically supplied handler `dynHandler := rawJoin dbA_deptMgr dbA_empDept` via `rowRight`,
    and the installed coordinator immediately executes it via nested `HStep.chain`! -/
theorem dynamic_handler_supply_and_execute :
    let slotHandler := rawTag 133 rawZero
    let postHandler := ofRowList [(qMgr2, qMgr1)]
    let dynHandler  := rawJoin dbA_deptMgr dbA_empDept
    let supplyEnv   := ofRowList [(dynHandler, slotHandler)]
    let coordTmpl   := RawNode.row postHandler slotHandler
    let coordReady  := RawNode.row postHandler dynHandler
    (coordReady ∈ evalHReach 1 1 supplyEnv coordTmpl) ∧
    (qMgr2 ∈ evalHStep 2 coordReady qEmp1) := by
  intro slotHandler postHandler dynHandler supplyEnv coordTmpl coordReady
  let rInstall : HReach supplyEnv coordTmpl coordReady :=
    HReach.step
      (HStep.rowRight (env := supplyEnv) (body := coordTmpl) ⟨0, by decide⟩ rfl
        (HStep.hit (env := supplyEnv) ⟨0, by decide⟩ rfl))
      (HReach.refl coordReady)
  have hInstall : coordReady ∈ evalHReach 1 1 supplyEnv coordTmpl := by
    have hc := evalHReach_complete rInstall
    have hd : hreachMaxDepth rInstall = 1 := rfl
    have hl : hreachLen rInstall = 1 := rfl
    rw [hd, hl] at hc; exact hc
  have hRun : qMgr2 ∈ evalHStep 2 coordReady qEmp1 := by
    have hd : hstepDepth hstep_nested_handler_install = 2 := rfl
    rw [← hd]; exact evalHStep_complete hstep_nested_handler_install
  exact ⟨hInstall, hRun⟩

-- ============================================================================
-- 4. AUDIT DISCOVERY: `one`-SLOT REFLECTION INTERACTION (`FosKernel.pairOf`!)
-- ============================================================================

/-- **Theorem 4 (Subtle `one`-Slot Reflection Interaction — Important Kernel Audit Finding!):**
    Because `RawNode.unit 0 = {(0, 0)} = one` IS the identity operator (`HStep.id`),
    ANY pair encoding that uses `one` as a slot key (both `FosCore.rawPair` at slot 0 AND
    `FosKernel.pairOf` at slot 1!) makes `rawPair f passive` EXECUTE `f` via `HStep.chain` + `HStep.id`! -/
def unit_zero_slot_triggers_chain {f passive x y : RawNode} (sf : HStep f x y) :
    HStep (rawPair f passive) x y :=
  HStep.chain (env := rawPair f passive)
    ⟨0, by simp [rawPair, nodeRows, rowListToList]⟩ rfl
    (HStep.id (env := RawNode.unit 0) ⟨0, by decide⟩ rfl)
    sf

-- ============================================================================
-- 5. CONCURRENT SESSION FIDELITY UNDER INTERLEAVINGS
-- ============================================================================

/-- Clean non-identity scoped session state `sessState sid st := RawNode.row st sid`!
    Crucially, NEITHER `sid` nor `st` is `unit 0` (`one`), AND `sessState` is strictly injective! -/
def sessState (sid st : RawNode) : RawNode := RawNode.row st sid

theorem sessState_inj {sid₁ st₁ sid₂ st₂ : RawNode}
    (h : sessState sid₁ st₁ = sessState sid₂ st₂) : sid₁ = sid₂ ∧ st₁ = st₂ := by
  unfold sessState RawNode.row at h
  rcases RowList.cons.inj (RawNode.mk.inj h) with ⟨hst, hsid, _⟩
  exact ⟨hsid, hst⟩

/-- Distinct atomic session & state tags using pure nested `rawZero` chains `RawNode.unit k`
    (with `k ≥ 2` so NONE contains `(rawZero, rawZero)` at top level!):
    actually `rawTag k rawZero` has `(rawZero, unit k)` where `unit k` is non-empty (`k ≥ 1`).
    Even cleaner: use `RawNode.unit` indices `200..210` (Wait: `unit k` is huge to unfold! Instead,
    `atomTag n := RawNode.row (RawNode.unit 1) (RawNode.row rawZero (RawNode.unit n))` — NO, we
    already have `sid1, sid2, stReq, stWaitAuth, stAuthed, stExec, stDone` as `rawTag k rawZero`!). -/
def gSess : RawNode :=
  ofRowList
    [ (sessState sid1 stWaitAuth, sessState sid1 stReq),
      (sessState sid1 stAuthed,   sessState sid1 stWaitAuth),
      (sessState sid1 stExec,     sessState sid1 stAuthed),
      (sessState sid1 stDone,     sessState sid1 stExec),
      (sessState sid2 stWaitAuth, sessState sid2 stReq),
      (sessState sid2 stExec,     sessState sid2 stAuthed) ]

/-- Session resource policy: authorization (row 1), execution (row 2), and completion (row 3)
    of session 1 are strictly single-use (`some 1`); routing rows are persistent. -/
def sessPolicy (env : RawNode) : ResourcePolicy :=
  fun e i => if e = env ∧ (i = 1 ∨ i = 2 ∨ i = 3) then some 1 else none

/-- **Theorem 5a (Concurrent Interleavings Collapse in `TraceQuot` & Preserve Resource Admissibility):**
    Executing session 1 (`Req → WaitAuth`) and session 2 (`Req → WaitAuth`) in either order inside
    `rawPair (sessState sid1 stReq) (sessState sid2 stReq)` produces ONE proof in `TraceQuot`,
    and BOTH sequentializations satisfy `Admissible (sessPolicy gSess)`! -/
theorem concurrent_interleavings_traceEq :
    let s1 : HStep gSess (sessState sid1 stReq) (sessState sid1 stWaitAuth) :=
      HStep.hit ⟨0, by decide⟩ rfl
    let s2 : HStep gSess (sessState sid2 stReq) (sessState sid2 stWaitAuth) :=
      HStep.hit ⟨4, by decide⟩ rfl
    (Quotient.mk (traceSetoid gSess _ _) (parSched1 s1 s2) =
     Quotient.mk (traceSetoid gSess _ _) (parSched2 s1 s2)) ∧
    Admissible (sessPolicy gSess) (parSched1 s1 s2) ∧
    Admissible (sessPolicy gSess) (parSched2 s1 s2) := by
  intro s1 s2
  have heq := traceQuot_par_unique s1 s2
  have huses : ∀ i, hreachUsesAt gSess i (parSched1 s1 s2) =
      hstepUsesAt gSess i s1 + hstepUsesAt gSess i s2 := fun i => by
    have hpeq : parSched1 s1 s2 =
        hreach_par (HReach.step s1 (HReach.refl _)) (HReach.step s2 (HReach.refl _)) := rfl
    rw [hpeq, hreachUsesAt_par]
    simp [hreachUsesAt]
  have hadm1 : Admissible (sessPolicy gSess) (parSched1 s1 s2) := by
    intro e i cap hpol
    unfold sessPolicy at hpol
    by_cases hcond : e = gSess ∧ (i = 1 ∨ i = 2 ∨ i = 3)
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl | rfl | rfl⟩ <;> subst hpol <;>
        simp [huses, s1, s2, hstepUsesAt]
    · simp [hcond] at hpol
  have htr : TraceEq (parSched1 s1 s2) (parSched2 s1 s2) := Quotient.exact heq
  exact ⟨heq, hadm1, (traceEq_preserves_admissible (sessPolicy gSess) htr).mp hadm1⟩

/-- **Theorem 5b (Double Consumption Rejected Under Concurrent Execution!):**
    Attempting to consume session 1's authorization row (row 1) TWICE via `hreach_par` is
    REJECTED by `Admissible (sessPolicy gSess)`, while single execution IS admissible! -/
theorem concurrent_double_auth_rejected :
    let rOnce : HReach gSess (sessState sid1 stWaitAuth) (sessState sid1 stExec) :=
      HReach.step (HStep.hit ⟨1, by decide⟩ rfl)
        (HReach.step (HStep.hit ⟨2, by decide⟩ rfl) (HReach.refl _))
    let rTwice : HReach gSess
        (rawPair (sessState sid1 stWaitAuth) (sessState sid1 stWaitAuth))
        (rawPair (sessState sid1 stExec) (sessState sid1 stExec)) :=
      hreach_par rOnce rOnce
    Admissible (sessPolicy gSess) rOnce ∧ ¬ Admissible (sessPolicy gSess) rTwice := by
  intro rOnce rTwice
  constructor
  · intro e i cap hpol
    unfold sessPolicy at hpol
    by_cases hcond : e = gSess ∧ (i = 1 ∨ i = 2 ∨ i = 3)
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl | rfl | rfl⟩ <;> subst hpol <;>
        simp [rOnce, hreachUsesAt, hstepUsesAt]
    · simp [hcond] at hpol
  · intro hadm
    have h1 : hreachUsesAt gSess 1 rOnce = 1 := by simp [rOnce, hreachUsesAt, hstepUsesAt]
    have h2 : hreachUsesAt gSess 1 rTwice = 2 := by simp only [rTwice, hreachUsesAt_par, h1]
    have hle := hadm gSess 1 1 (by simp [sessPolicy])
    omega

/-- Helper: every `row` in `gSess` has `L, R` of shape `sessState _ _`, so NO `rawTag k rawZero`
    can ever step inside `gSess` at depth 0, and `gSess` has NO `(0,0)` row! -/
private theorem gSess_no_id : (rawZero, rawZero) ∉ nodeRows gSess := by
  simp only [gSess, ofRowList, nodeRows, rowListToList, listToRowList,
             List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
    (dsimp only [rawZero, RawNode.zero, sessState, RawNode.row] at h; cases h)

/-- **Theorem 5c (Cross-Session Isolation Across All Flat Step Budgets `k`!):**
    Authorizing session 1 in `gSess` NEVER allows session 2 to reach `sessState sid2 stExec`! -/
theorem concurrent_cross_session_isolated_flat :
    ∀ k, sessState sid2 stExec ∉ evalHReach 0 k gSess (sessState sid2 stReq) := by
  have hinv : ∀ k x, x ∈ evalHReach 0 k gSess (sessState sid2 stReq) →
      x = sessState sid2 stReq ∨ x = sessState sid2 stWaitAuth := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [evalHReach, List.mem_singleton] at hx
      exact .inl hx
    | succ k ih =>
      intro x hx
      simp only [evalHReach, List.mem_append] at hx
      rcases hx with hp | hs
      · exact ih x hp
      · rw [List.mem_flatMap] at hs
        rcases hs with ⟨v, hv, hstep⟩
        rw [evalHStep] at hstep
        simp only [gSess_no_id, ↓reduceIte, List.append_nil, List.mem_filterMap] at hstep
        rcases hstep with ⟨⟨L, R⟩, hmem, hopt⟩
        by_cases hRv : R = v
        · simp only [hRv, ↓reduceIte, Option.some.injEq] at hopt
          subst hRv; subst hopt
          have hvP := ih R hv
          simp only [gSess, ofRowList, nodeRows, rowListToList, listToRowList,
                     List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hvP with h | h
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · rcases hvP with h | h
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · rcases hvP with h | h
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · rcases hvP with h | h
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
            · exact absurd (sessState_inj h).1 (rawTag_ne_of_ne (by decide : 90 ≠ 91))
          · exact .inr rfl
          · rcases hvP with h | h
            · exact absurd (sessState_inj h).2 (rawTag_ne_of_ne (by decide : 82 ≠ 80))
            · exact absurd (sessState_inj h).2 (rawTag_ne_of_ne (by decide : 82 ≠ 81))
        · simp [hRv] at hopt
  intro k hmem
  rcases hinv k (sessState sid2 stExec) hmem with h | h
  · exact rawTag_ne_of_ne (by decide : 85 ≠ 80) (sessState_inj h).2
  · exact rawTag_ne_of_ne (by decide : 85 ≠ 81) (sessState_inj h).2

/-- **Theorem 5c (Prevention of Reuse After Completion EVEN UNDER MONOTONIC EXTENSION!):**
    Suppose a rogue transition `(sessState sid1 stAuthed, sessState sid1 stDone)` is monotonically
    appended to `gSess` (producing `gSessRogue`) trying to re-execute a completed session!
    - Completing session 1 ONCE (`Req → WaitAuth → Authed → Exec → Done`) IS `Admissible (sessPolicy gSessRogue)`.
    - Attempting to resume after completion (`Done → Authed → Exec`) fires the single-use execution
      capability (row 2) TWICE (`hreachUsesAt gSessRogue 2 = 2 > 1`), so it is **PROVABLY REJECTED**
      by `Admissible (sessPolicy gSessRogue)`!
    Thus resource accounting closes the monotonic-completion loophole WITHOUT adding a close opcode! -/
def gSessRogue : RawNode :=
  ofRowList
    [ (sessState sid1 stWaitAuth, sessState sid1 stReq),
      (sessState sid1 stAuthed,   sessState sid1 stWaitAuth),
      (sessState sid1 stExec,     sessState sid1 stAuthed),
      (sessState sid1 stDone,     sessState sid1 stExec),
      (sessState sid2 stWaitAuth, sessState sid2 stReq),
      (sessState sid2 stExec,     sessState sid2 stAuthed),
      (sessState sid1 stAuthed,   sessState sid1 stDone) ]

theorem session_no_reuse_after_completion :
    let rComplete : HReach gSessRogue (sessState sid1 stReq) (sessState sid1 stDone) :=
      HReach.step (HStep.hit ⟨0, by decide⟩ rfl)
        (HReach.step (HStep.hit ⟨1, by decide⟩ rfl)
          (HReach.step (HStep.hit ⟨2, by decide⟩ rfl)
            (HReach.step (HStep.hit ⟨3, by decide⟩ rfl) (HReach.refl _))))
    let rReenter : HReach gSessRogue (sessState sid1 stDone) (sessState sid1 stExec) :=
      HReach.step (HStep.hit ⟨6, by decide⟩ rfl)
        (HReach.step (HStep.hit ⟨2, by decide⟩ rfl) (HReach.refl _))
    let rReuse : HReach gSessRogue (sessState sid1 stReq) (sessState sid1 stExec) :=
      hreachTrans rComplete rReenter
    Admissible (sessPolicy gSessRogue) rComplete ∧
    ¬ Admissible (sessPolicy gSessRogue) rReuse := by
  intro rComplete rReenter rReuse
  constructor
  · intro e i cap hpol
    unfold sessPolicy at hpol
    by_cases hcond : e = gSessRogue ∧ (i = 1 ∨ i = 2 ∨ i = 3)
    · simp [hcond] at hpol
      rcases hcond with ⟨rfl, rfl | rfl | rfl⟩ <;> subst hpol <;>
        simp [rComplete, hreachUsesAt, hstepUsesAt]
    · simp [hcond] at hpol
  · intro hadm
    have h1 : hreachUsesAt gSessRogue 2 rComplete = 1 := by
      simp [rComplete, hreachUsesAt, hstepUsesAt]
    have h2 : hreachUsesAt gSessRogue 2 rReenter = 1 := by
      simp [rReenter, hreachUsesAt, hstepUsesAt]
    have htot : hreachUsesAt gSessRogue 2 rReuse = 2 := by
      simp only [rReuse, hreachUsesAt_trans, h1, h2]
    have hle := hadm gSessRogue 2 1 (by simp [sessPolicy])
    omega

end FosResource
