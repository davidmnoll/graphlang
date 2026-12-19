/-
  FosApps.lean — Phase D of the Operational Bridge: Unified Application Goals
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Demonstrates ALL THREE original Graphlang application domains through the EXACT SAME
  4-constructor minimal evaluator from `FosCore` + `FosBridge` (`Deriv`, `substDeriv`,
  `evalReachable`, `solveRows`, `pathDep`) — with ZERO domain-specific evaluator primitives:

    1. Variables, Channels, Cuts, & Scoped Effect Handlers:
       - Unhandled effect / free variable isolation (`∀ k, vOut ∉ evalReachable gChild k rawZero`)
       - Channel send/receive via contraction (`evalReachable` & `solveRows`)
       - Scoped effect forwarding `-A + (A - B) = -B` and outer handler completion `-B + B = 0`
       - Multiplicative resource scaling `2 * 1 = 2` under duplicate effect invocation (`substDeriv`)

    2. Relational Database Queries, Joins, Projection, Provenance, & Recursive Reachability:
       - Shared-column multi-row tables (`EvalRelational` valid vs. `EvalFunctional` conflict)
       - Relational join `empDept ⋈ deptLoc` as 2-step contraction (zero `JOIN` opcode)
       - Tuple projection via pure `rawPair` + `Deriv.cut` (zero `PROJ` opcode)
       - Proof-relevant provenance: diamond DB query yields TWO STRICTLY DISTINCT witnesses
         `w₁ ≠ w₂ : pathDep dbDiamond nA nD` via `canonPaths_equiv_pathDep`
       - Multi-hop recursive reachability (transitive closure): not at `k = 2`, reached at `k = 3`

    3. Session-Typed Workflows (Suspension, Resumption, Branching, Completion):
       - Suspension: `sWaitAuth` reached at `k = 1`, while `sAuthed`/`sDoneOk`/`sDoneErr` are
         UNREACHABLE for ALL `k : Nat` when external auth token `(sAuthed, sWaitAuth)` is absent
       - Resumption: monotonic workspace extension `gWf ++ [(sAuthed, sWaitAuth)]` preserves
         the existing prefix (`evalReachable_mono_graph`) and unblocks progress
       - Branching: both `sBranchOk` and `sBranchErr` emerge under `EvalRelational`
       - Committed branch completion: restricting to the chosen branch restores `EvalFunctional`
         at `sAuthed`, reaches `sDoneOk`, and keeps `sDoneErr` unreachable for ALL `k : Nat`.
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

namespace FosApps

open FosOrder
open FosCarry
open FosTensor
open FosResiduation
open FosMultiplicity
open FosTotal
open FosRep
open FosCore
open FosBridge

-- ============================================================================
-- 0. GENERAL REACHABILITY INVARIANT LEMMA (FOR UNIVERSAL `∀ k` SAFETY PROOFS)
-- ============================================================================

/-- If predicate `P` holds at `a` and is preserved by every row `(L, R) ∈ G` (`P R → P L`),
    then `P` holds for EVERY node ever reached by `evalReachable G k a` at ANY step budget `k`! -/
theorem evalReachable_invariant (G : Graph) (P : RawNode → Prop) (a : RawNode)
    (hstart : P a)
    (hstep : ∀ L R, (L, R) ∈ G → P R → P L) :
    ∀ k x, x ∈ evalReachable G k a → P x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [evalReachable, List.mem_singleton] at hx
    exact hx ▸ hstart
  | succ k ih =>
    intro x hx
    simp only [evalReachable, List.mem_append] at hx
    rcases hx with hprev | hnew
    · exact ih x hprev
    · obtain ⟨y, hy, hmem⟩ := (mem_stepFrontier_iff G _ x).mp hnew
      exact hstep x y hmem (ih y hy)

-- ============================================================================
-- 1. VARIABLES, CHANNELS, CUTS, & SCOPED EFFECT HANDLERS
-- ============================================================================

/-- Pure `RawNode` labels for Application 1 (pure data via `rawTag`, NEVER inspected by evaluator). -/
def vEff   : RawNode := rawTag 1 rawZero
def vReq   : RawNode := rawTag 2 rawZero
def vOut   : RawNode := rawTag 3 rawZero
def vMsg   : RawNode := rawTag 4 rawZero
def vReply : RawNode := rawTag 5 rawZero
def vMid   : RawNode := rawTag 6 rawZero

private theorem rawZero_ne_tag (k : Nat) : rawZero ≠ rawTag k rawZero := by
  intro h
  cases h

/-- **1a. Scope Isolation (Open Variable / Unhandled Effect):**
    Child workspace `gChild = [(vOut, vEff)]` requires `vEff` to produce `vOut`.
    Without a handler supplying `vEff`, `vOut` is unreachable from `rawZero` at EVERY step budget `k`! -/
def gChild : Graph := [(vOut, vEff)]

theorem unhandled_effect_isolated :
    ∀ k, vOut ∉ evalReachable gChild k rawZero := by
  have hinv := evalReachable_invariant gChild (fun x => x = rawZero) rawZero rfl (by
    intro L R hmem hR
    simp only [gChild, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact absurd hR.symm (rawZero_ne_tag 1))
  intro k hmem
  exact rawZero_ne_tag 3 (hinv k vOut hmem).symm

/-- **1b. Channel Communication & Cut:**
    Sender supplies `(vMsg, rawZero)`, receiver transforms `(vReply, vMsg)`.
    In `gSend ++ gRecv`, contraction delivers `vReply` from `rawZero` and `solveRows` succeeds! -/
def gSend : Graph := [(vMsg, rawZero)]
def gRecv : Graph := [(vReply, vMsg)]
def gChan : Graph := gSend ++ gRecv

theorem channel_cut_reaches_reply :
    vReply ∈ evalReachable gChan 2 rawZero := by
  have hbp : BoundedPath gChan 2 rawZero vReply :=
    BoundedPath.snoc
      (BoundedPath.snoc (BoundedPath.nil 0 rawZero) ⟨0, by decide⟩ rfl rfl)
      ⟨1, by decide⟩ rfl rfl
  exact evalReachable_complete gChan hbp

theorem channel_cut_solves :
    ⟨0, by decide⟩ ∈ solveRows gChan 2 [(vReply, rawZero)] :=
  (solveRows_iff_bounded gChan 2 [(vReply, rawZero)] ⟨0, by decide⟩).mpr
    ⟨BoundedPath.snoc
      (BoundedPath.snoc (BoundedPath.nil 0 rawZero) ⟨0, by decide⟩ rfl rfl)
      ⟨1, by decide⟩ rfl rfl⟩

/-- **1c. Scoped Effect Forwarding (`-vEff + (vEff - vReq) = -vReq`) & Outer Discharge (`-vReq + vReq = 0`):**
    Handler `gHandler = [(vEff, vReq)]` handles `vEff` by transferring the obligation to `vReq`.
    In `gHandler ++ gChild`:
      (i)   `vOut` is STILL isolated from `rawZero` for all `k` (obligation `vReq` still open!),
      (ii)  `vOut` IS reachable from `vReq` (obligation forwarded outward!),
      (iii) Adding outer provider `gOuter = [(vReq, rawZero)]` completes `rawZero ──▸ vOut`! -/
def gHandler : Graph := [(vEff, vReq)]
def gOuter   : Graph := [(vReq, rawZero)]

theorem forwarded_effect_still_suspended :
    ∀ k, vOut ∉ evalReachable (gHandler ++ gChild) k rawZero := by
  have hinv := evalReachable_invariant (gHandler ++ gChild) (fun x => x = rawZero) rawZero rfl (by
    intro L R hmem hR
    simp only [gHandler, gChild, List.cons_append, List.nil_append,
               List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hR.symm (rawZero_ne_tag 2)
    · exact absurd hR.symm (rawZero_ne_tag 1))
  intro k hmem
  exact rawZero_ne_tag 3 (hinv k vOut hmem).symm

theorem forwarded_effect_propagates_to_req :
    vOut ∈ evalReachable (gHandler ++ gChild) 2 vReq := by
  have hbp : BoundedPath (gHandler ++ gChild) 2 vReq vOut :=
    BoundedPath.snoc
      (BoundedPath.snoc (BoundedPath.nil 0 vReq) ⟨0, by decide⟩ rfl rfl)
      ⟨1, by decide⟩ rfl rfl
  exact evalReachable_complete (gHandler ++ gChild) hbp

theorem outer_handler_completes_effect :
    vOut ∈ evalReachable (gOuter ++ gHandler ++ gChild) 3 rawZero := by
  have hbp : BoundedPath (gOuter ++ gHandler ++ gChild) 3 rawZero vOut :=
    BoundedPath.snoc
      (BoundedPath.snoc
        (BoundedPath.snoc (BoundedPath.nil 0 rawZero) ⟨0, by decide⟩ rfl rfl)
        ⟨1, by decide⟩ rfl rfl)
      ⟨2, by decide⟩ rfl rfl
  exact evalReachable_complete (gOuter ++ gHandler ++ gChild) hbp

/-- **1d. Higher-Order / Duplicate Effect Invocation (Multiplicative Resource Scaling):**
    A child computation `wChildTwice` invokes its scoped effect assumption `(vEff, vReq)` TWICE
    (via `Deriv.par`). Discharging that assumption with a 2-step handler `hTwoStep` via `substDeriv`
    scales every row of `hTwoStep` by `2 * 1 = 2` (exact `FosMultiplicity` law)! -/
def gHandlerTwo : Graph := [(vMid, vReq), (vEff, vMid)]

def hTwoStep : Deriv gHandlerTwo vReq vEff :=
  Deriv.cut (Deriv.row ⟨0, by decide⟩) (Deriv.row ⟨1, by decide⟩)

def wChildTwice : Deriv ((vEff, vReq) :: []) (rawPair vReq vReq) (rawPair vEff vEff) :=
  Deriv.par (Deriv.row ⟨0, by decide⟩) (Deriv.row ⟨0, by decide⟩)

theorem duplicate_effect_scales_handler_usage :
    let discharged := substDeriv hTwoStep wChildTwice
    discharged.edgeUses ⟨0, by decide⟩ = 2 ∧ discharged.edgeUses ⟨1, by decide⟩ = 2 := by
  constructor
  · exact substDeriv_edgeUses_handler hTwoStep wChildTwice ⟨0, by decide⟩
  · exact substDeriv_edgeUses_handler hTwoStep wChildTwice ⟨1, by decide⟩

-- ============================================================================
-- 2. RELATIONAL DATABASE QUERIES, JOINS, PROJECTION, PROVENANCE, & REACHABILITY
-- ============================================================================

/-- Pure `RawNode` data atoms for Application 2 (employees, departments, cities, graph nodes). -/
def dbAlice : RawNode := rawTag 10 rawZero
def dbBob   : RawNode := rawTag 11 rawZero
def dbEng   : RawNode := rawTag 12 rawZero
def dbSales : RawNode := rawTag 13 rawZero
def dbNyc   : RawNode := rawTag 14 rawZero
def dbSf    : RawNode := rawTag 15 rawZero

def nA  : RawNode := rawTag 20 rawZero
def nB1 : RawNode := rawTag 21 rawZero
def nB2 : RawNode := rawTag 22 rawZero
def nC  : RawNode := rawTag 23 rawZero
def nD  : RawNode := rawTag 24 rawZero

/-- Table `empDept`: Alice ∈ {Eng, Sales}, Bob ∈ {Eng}.
    Multiple employees share column value `Eng`, AND Alice has two rows with key `Alice`! -/
def dbEmpDept : Graph :=
  [(dbEng, dbAlice), (dbEng, dbBob), (dbSales, dbAlice)]

/-- Table `deptLoc`: Eng ↦ NYC, Sales ↦ SF. -/
def dbDeptLoc : Graph :=
  [(dbNyc, dbEng), (dbSf, dbSales)]

/-- Combined database workspace: relational join `empDept ⋈ deptLoc` is ordinary contraction! -/
def dbJoin : Graph := dbEmpDept ++ dbDeptLoc

/-- **2a. Shared-Key Superposition vs. Functional Constraint on a Database Table:**
    Alice belongs to both `Eng` and `Sales`:
    - Under `EvalRelational`, this multi-valued relation is VALID.
    - Under `EvalFunctional`, it is a CONFLICT (`dbEng ≠ dbSales`). -/
theorem db_alice_relational_valid_functional_conflict :
    EvalRelational (stepFrontier dbEmpDept [dbAlice]) ∧
    ¬ EvalFunctional (stepFrontier dbEmpDept [dbAlice]) := by
  constructor
  · trivial
  · intro hfun
    have h1 : dbEng ∈ stepFrontier dbEmpDept [dbAlice] :=
      (mem_stepFrontier_iff dbEmpDept [dbAlice] dbEng).mpr
        ⟨dbAlice, List.mem_cons_self, List.mem_cons_self⟩
    have h2 : dbSales ∈ stepFrontier dbEmpDept [dbAlice] :=
      (mem_stepFrontier_iff dbEmpDept [dbAlice] dbSales).mpr
        ⟨dbAlice, List.mem_cons_self,
         List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    exact rawTag_ne_of_ne (by decide : 12 ≠ 13) (hfun dbEng h1 dbSales h2)

/-- **2b. Relational Join (`empDept ⋈ deptLoc` = 2-step contraction!):**
    - Alice reaches BOTH `NYC` (via `Eng`) and `SF` (via `Sales`).
    - Bob reaches `NYC` (via `Eng`) and NEVER reaches `SF` for ANY step budget `k`! -/
theorem db_join_alice_both_cities :
    dbNyc ∈ evalReachable dbJoin 2 dbAlice ∧ dbSf ∈ evalReachable dbJoin 2 dbAlice := by
  constructor
  · exact evalReachable_complete dbJoin
      (BoundedPath.snoc
        (BoundedPath.snoc (BoundedPath.nil 0 dbAlice) ⟨0, by decide⟩ rfl rfl)
        ⟨3, by decide⟩ rfl rfl)
  · exact evalReachable_complete dbJoin
      (BoundedPath.snoc
        (BoundedPath.snoc (BoundedPath.nil 0 dbAlice) ⟨2, by decide⟩ rfl rfl)
        ⟨4, by decide⟩ rfl rfl)

theorem db_join_bob_only_nyc :
    dbNyc ∈ evalReachable dbJoin 2 dbBob ∧
    (∀ k, dbSf ∉ evalReachable dbJoin k dbBob) := by
  constructor
  · exact evalReachable_complete dbJoin
      (BoundedPath.snoc
        (BoundedPath.snoc (BoundedPath.nil 0 dbBob) ⟨1, by decide⟩ rfl rfl)
        ⟨3, by decide⟩ rfl rfl)
  · have hinv := evalReachable_invariant dbJoin
      (fun x => x = dbBob ∨ x = dbEng ∨ x = dbNyc) dbBob (.inl rfl) (by
        intro L R hmem hR
        simp only [dbJoin, dbEmpDept, dbDeptLoc, List.cons_append, List.nil_append,
                   List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hR with h | h | h
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide))
        · exact .inr (.inl rfl)
        · rcases hR with h | h | h
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide))
        · exact .inr (.inr rfl)
        · rcases hR with h | h | h
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide))
          · exact absurd h (rawTag_ne_of_ne (by decide)))
    intro k hmem
    rcases hinv k dbSf hmem with h | h | h
    · exact rawTag_ne_of_ne (by decide : 15 ≠ 11) h
    · exact rawTag_ne_of_ne (by decide : 15 ≠ 12) h
    · exact rawTag_ne_of_ne (by decide : 15 ≠ 14) h

/-- **2c. Projection (`π₂ : (emp, loc) ↦ loc`) via Pure `rawPair` + `Deriv.cut`:**
    Pairing `(id, emp ──▸ loc)` via `Deriv.par` builds `(alice, nyc)`, and contracting with
    a projection row `(nyc, rawPair alice nyc)` yields `nyc` — zero `PROJ` opcode! -/
def dbProj : Graph := dbJoin ++ [(dbNyc, rawPair dbAlice dbNyc)]

def db_join_and_project : Deriv dbProj (rawPair dbAlice dbAlice) dbNyc :=
  let dAliceLoc : Deriv dbProj dbAlice dbNyc :=
    Deriv.cut (Deriv.row ⟨0, by decide⟩) (Deriv.row ⟨3, by decide⟩)
  let dPair : Deriv dbProj (rawPair dbAlice dbAlice) (rawPair dbAlice dbNyc) :=
    Deriv.par (Deriv.id dbAlice) dAliceLoc
  Deriv.cut dPair (Deriv.row ⟨5, by decide⟩)

/-- **2d. Proof-Relevant Provenance (Diamond DB Query Retains Distinct Witnesses!):**
    In `dbDiamond` (`A → B1 → D` and `A → B2 → D`), the two derivations produce
    STRICTLY DISTINCT `FosTensor` provenance witnesses `w₁ ≠ w₂ : pathDep dbDiamond nA nD`! -/
def dbDiamond : Graph :=
  [(nB1, nA), (nB2, nA), (nD, nB1), (nD, nB2)]

def provPath1 : CanonPath dbDiamond 2 nA nD :=
  CanonPath.snoc (CanonPath.snoc (CanonPath.nil nA) ⟨0, by decide⟩ rfl) ⟨2, by decide⟩ rfl

def provPath2 : CanonPath dbDiamond 2 nA nD :=
  CanonPath.snoc (CanonPath.snoc (CanonPath.nil nA) ⟨1, by decide⟩ rfl) ⟨3, by decide⟩ rfl

def provWitness1 : pathDep dbDiamond nA nD :=
  (canonPaths_equiv_pathDep dbDiamond nA nD).toFun ⟨2, provPath1⟩

def provWitness2 : pathDep dbDiamond nA nD :=
  (canonPaths_equiv_pathDep dbDiamond nA nD).toFun ⟨2, provPath2⟩

theorem db_diamond_two_distinct_provenances :
    provWitness1 ≠ provWitness2 := by
  intro heq
  have hp : (⟨2, provPath1⟩ : Σ k, CanonPath dbDiamond k nA nD) = ⟨2, provPath2⟩ := by
    have h1 := congrArg (canonPaths_equiv_pathDep dbDiamond nA nD).invFun heq
    dsimp only [provWitness1, provWitness2] at h1
    rw [(canonPaths_equiv_pathDep dbDiamond nA nD).left_inv,
        (canonPaths_equiv_pathDep dbDiamond nA nD).left_inv] at h1
    exact h1
  have hstep := congrArg (fun x : Σ k, CanonPath dbDiamond k nA nD => x.2.edgeUses ⟨0, by decide⟩) hp
  simp [provPath1, provPath2, CanonPath.edgeUses] at hstep

/-- **2e. Recursive Reachability (Multi-Hop Transitive Closure):**
    In `dbChain` (`A → B1 → C → D`, length 3):
    - `nD` is NOT reachable in `≤ 2` steps (`nD ∉ evalReachable dbChain 2 nA`),
    - `nD` IS reachable in `3` steps (`nD ∈ evalReachable dbChain 3 nA`),
    - `solveRows dbChain 3 [(nD, nA)]` finds the query solution! -/
def dbChain : Graph :=
  [(nB1, nA), (nC, nB1), (nD, nC)]

theorem db_chain_not_at_step_2 :
    nD ∉ evalReachable dbChain 2 nA := by
  intro hmem
  obtain ⟨bp⟩ := evalReachable_sound dbChain 2 nA nD hmem
  cases bp with
  | snoc bp1 i1 hr1 hl1 =>
    have hidx1 : i1 = ⟨2, by decide⟩ := by
      rcases i1 with ⟨v, hv⟩
      match v with
      | 0 => exact absurd hl1 (rawTag_ne_of_ne (by decide : 21 ≠ 24))
      | 1 => exact absurd hl1 (rawTag_ne_of_ne (by decide : 23 ≠ 24))
      | 2 => rfl
    subst hidx1
    cases bp1 with
    | nil => exact rawTag_ne_of_ne (by decide : 23 ≠ 20) hr1
    | snoc bp2 i2 hr2 hl2 =>
      have hmid : (dbChain[i2]).1 = nC := hl2.trans hr1.symm
      have hidx2 : i2 = ⟨1, by decide⟩ := by
        rcases i2 with ⟨v, hv⟩
        match v with
        | 0 => exact absurd hmid (rawTag_ne_of_ne (by decide : 21 ≠ 23))
        | 1 => rfl
        | 2 => exact absurd hmid (rawTag_ne_of_ne (by decide : 24 ≠ 23))
      subst hidx2
      cases bp2 with
      | nil => exact rawTag_ne_of_ne (by decide : 21 ≠ 20) hr2

theorem db_chain_reaches_at_step_3 :
    nD ∈ evalReachable dbChain 3 nA ∧
    ⟨0, by decide⟩ ∈ solveRows dbChain 3 [(nD, nA)] := by
  have hbp : BoundedPath dbChain 3 nA nD :=
    BoundedPath.snoc
      (BoundedPath.snoc
        (BoundedPath.snoc (BoundedPath.nil 0 nA) ⟨0, by decide⟩ rfl rfl)
        ⟨1, by decide⟩ rfl rfl)
      ⟨2, by decide⟩ rfl rfl
  exact ⟨evalReachable_complete dbChain hbp,
         (solveRows_iff_bounded dbChain 3 [(nD, nA)] ⟨0, by decide⟩).mpr ⟨hbp⟩⟩

-- ============================================================================
-- 3. SESSION-TYPED WORKFLOWS (SUSPENSION, RESUMPTION, BRANCHING, COMPLETION)
-- ============================================================================

/-- Pure `RawNode` protocol states for Application 3 (pure data via `rawTag`). -/
def sInit      : RawNode := rawTag 30 rawZero
def sWaitAuth  : RawNode := rawTag 31 rawZero
def sAuthed    : RawNode := rawTag 32 rawZero
def sBranchOk  : RawNode := rawTag 33 rawZero
def sBranchErr : RawNode := rawTag 34 rawZero
def sDoneOk    : RawNode := rawTag 35 rawZero
def sDoneErr   : RawNode := rawTag 36 rawZero

/-- Partial workflow workspace `gWf`: lacks external auth event `(sAuthed, sWaitAuth)`. -/
def gWf : Graph :=
  [ (sWaitAuth, sInit),
    (sBranchOk, sAuthed),
    (sBranchErr, sAuthed),
    (sDoneOk, sBranchOk),
    (sDoneErr, sBranchErr) ]

/-- **3a. Suspension (Partial Progress + Universal Safety Across ALL `k`!):**
    - Workflow advances monotonically from `sInit` to `sWaitAuth` in 1 step.
    - Because `(sAuthed, sWaitAuth)` is absent, `sAuthed`, `sDoneOk`, and `sDoneErr` remain
      UNREACHABLE for EVERY step budget `k : Nat`! -/
theorem workflow_progresses_to_wait :
    sWaitAuth ∈ evalReachable gWf 1 sInit :=
  evalReachable_complete gWf
    (BoundedPath.snoc (BoundedPath.nil 0 sInit) ⟨0, by decide⟩ rfl rfl)

theorem workflow_suspended_without_auth :
    ∀ k, sAuthed ∉ evalReachable gWf k sInit ∧
         sDoneOk ∉ evalReachable gWf k sInit ∧
         sDoneErr ∉ evalReachable gWf k sInit := by
  have hinv := evalReachable_invariant gWf
    (fun x => x = sInit ∨ x = sWaitAuth) sInit (.inl rfl) (by
      intro L R hmem hR
      simp only [gWf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr rfl
      · rcases hR with h | h
        · exact absurd h (rawTag_ne_of_ne (by decide))
        · exact absurd h (rawTag_ne_of_ne (by decide))
      · rcases hR with h | h
        · exact absurd h (rawTag_ne_of_ne (by decide))
        · exact absurd h (rawTag_ne_of_ne (by decide))
      · rcases hR with h | h
        · exact absurd h (rawTag_ne_of_ne (by decide))
        · exact absurd h (rawTag_ne_of_ne (by decide))
      · rcases hR with h | h
        · exact absurd h (rawTag_ne_of_ne (by decide))
        · exact absurd h (rawTag_ne_of_ne (by decide)))
  intro k
  refine ⟨?_, ?_, ?_⟩
  · intro h; rcases hinv k sAuthed h with h1 | h2
    · exact rawTag_ne_of_ne (by decide : 32 ≠ 30) h1
    · exact rawTag_ne_of_ne (by decide : 32 ≠ 31) h2
  · intro h; rcases hinv k sDoneOk h with h1 | h2
    · exact rawTag_ne_of_ne (by decide : 35 ≠ 30) h1
    · exact rawTag_ne_of_ne (by decide : 35 ≠ 31) h2
  · intro h; rcases hinv k sDoneErr h with h1 | h2
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 30) h1
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 31) h2

/-- **3b. Resumption (Monotonic Workspace Extension):**
    Supplying the external auth message `(sAuthed, sWaitAuth)` extends `gWf` monotonically:
    - Existing prefix `sWaitAuth` is preserved directly by `evalReachable_mono_graph`!
    - Both session branches (`sBranchOk`, `sBranchErr`) and both completions (`sDoneOk`, `sDoneErr`)
      now become reachable from `sInit`! -/
def gWfResumed : Graph := gWf ++ [(sAuthed, sWaitAuth)]

theorem workflow_resumed_preserves_prefix :
    sWaitAuth ∈ evalReachable gWfResumed 1 sInit :=
  evalReachable_mono_graph (G₁ := gWf) (G₂ := gWfResumed)
    (fun _ hr => List.mem_append_left _ hr) 1 sInit sWaitAuth workflow_progresses_to_wait

theorem workflow_resumed_branches_and_completes :
    sBranchOk  ∈ evalReachable gWfResumed 3 sInit ∧
    sBranchErr ∈ evalReachable gWfResumed 3 sInit ∧
    sDoneOk    ∈ evalReachable gWfResumed 4 sInit ∧
    sDoneErr   ∈ evalReachable gWfResumed 4 sInit := by
  have hAuth : BoundedPath gWfResumed 2 sInit sAuthed :=
    BoundedPath.snoc
      (BoundedPath.snoc (BoundedPath.nil 0 sInit) ⟨0, by decide⟩ rfl rfl)
      ⟨5, by decide⟩ rfl rfl
  have hBrOk : BoundedPath gWfResumed 3 sInit sBranchOk :=
    BoundedPath.snoc hAuth ⟨1, by decide⟩ rfl rfl
  have hBrErr : BoundedPath gWfResumed 3 sInit sBranchErr :=
    BoundedPath.snoc hAuth ⟨2, by decide⟩ rfl rfl
  have hDoneOk : BoundedPath gWfResumed 4 sInit sDoneOk :=
    BoundedPath.snoc hBrOk ⟨3, by decide⟩ rfl rfl
  have hDoneErr : BoundedPath gWfResumed 4 sInit sDoneErr :=
    BoundedPath.snoc hBrErr ⟨4, by decide⟩ rfl rfl
  exact ⟨evalReachable_complete gWfResumed hBrOk,
         evalReachable_complete gWfResumed hBrErr,
         evalReachable_complete gWfResumed hDoneOk,
         evalReachable_complete gWfResumed hDoneErr⟩

/-- **3c. Branching vs. Committed Branch Completion:**
    At `sAuthed`:
    - In the open branching workspace `gWfResumed`, `¬ EvalFunctional (stepFrontier gWfResumed [sAuthed])`
      (both branches are active alternatives under `EvalRelational`).
    - In a committed single-branch workspace `gWfCommitOk`, `EvalFunctional (stepFrontier gWfCommitOk [sAuthed])`
      is RESTORED, `sDoneOk` completes via `solveRows`, and `sDoneErr` is unreachable for ALL `k`! -/
def gWfCommitOk : Graph :=
  [ (sWaitAuth, sInit),
    (sAuthed, sWaitAuth),
    (sBranchOk, sAuthed),
    (sDoneOk, sBranchOk) ]

theorem workflow_branch_vs_committed :
    (¬ EvalFunctional (stepFrontier gWfResumed [sAuthed])) ∧
    EvalFunctional (stepFrontier gWfCommitOk [sAuthed]) ∧
    ⟨0, by decide⟩ ∈ solveRows gWfCommitOk 4 [(sDoneOk, sInit)] ∧
    (∀ k, sDoneErr ∉ evalReachable gWfCommitOk k sInit) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hfun
    have h1 : sBranchOk ∈ stepFrontier gWfResumed [sAuthed] :=
      (mem_stepFrontier_iff gWfResumed [sAuthed] sBranchOk).mpr
        ⟨sAuthed, List.mem_cons_self,
         List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have h2 : sBranchErr ∈ stepFrontier gWfResumed [sAuthed] :=
      (mem_stepFrontier_iff gWfResumed [sAuthed] sBranchErr).mpr
        ⟨sAuthed, List.mem_cons_self,
         List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    exact rawTag_ne_of_ne (by decide : 33 ≠ 34) (hfun sBranchOk h1 sBranchErr h2)
  · intro y₁ h1 y₂ h2
    have hEq : ∀ y, y ∈ stepFrontier gWfCommitOk [sAuthed] → y = sBranchOk := by
      intro y hy
      obtain ⟨x, hx, hmem⟩ := (mem_stepFrontier_iff gWfCommitOk [sAuthed] y).mp hy
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [gWfCommitOk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
      · exact absurd h (rawTag_ne_of_ne (by decide))
      · exact absurd h (rawTag_ne_of_ne (by decide))
      · rfl
      · exact absurd h (rawTag_ne_of_ne (by decide))
    exact (hEq y₁ h1).trans (hEq y₂ h2).symm
  · exact (solveRows_iff_bounded gWfCommitOk 4 [(sDoneOk, sInit)] ⟨0, by decide⟩).mpr
      ⟨BoundedPath.snoc
        (BoundedPath.snoc
          (BoundedPath.snoc
            (BoundedPath.snoc (BoundedPath.nil 0 sInit) ⟨0, by decide⟩ rfl rfl)
            ⟨1, by decide⟩ rfl rfl)
          ⟨2, by decide⟩ rfl rfl)
        ⟨3, by decide⟩ rfl rfl⟩
  · have hinv := evalReachable_invariant gWfCommitOk
      (fun x => x = sInit ∨ x = sWaitAuth ∨ x = sAuthed ∨ x = sBranchOk ∨ x = sDoneOk)
      sInit (.inl rfl) (by
        intro L R hmem _
        simp only [gWfCommitOk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr rfl))))
    intro k hmem
    rcases hinv k sDoneErr hmem with h | h | h | h | h
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 30) h
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 31) h
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 32) h
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 33) h
    · exact rawTag_ne_of_ne (by decide : 36 ≠ 35) h

end FosApps
