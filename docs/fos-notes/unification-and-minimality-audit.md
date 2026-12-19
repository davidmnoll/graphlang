# FOS Unification, Operational Correspondence & Minimality Audit

> [!IMPORTANT]
> **Purpose:** Audit honestly what is **actually executed as ordinary FOS nodes** versus what currently exists only as a **separate Lean metatheory model alongside FOS**, correct overstated bounds, derive Paxos P2c operationally rather than assuming it, and list every privileged type, constructor, operation, and external assumption with concrete simplification paths.

## 1. Operational Correspondence Audit (All 5 Lean Modules + Rust Companion)

| Module | Executed as Ordinary FOS `FNode`s (`evalClassified` / `Step`) | Separate Lean Metatheory Model (NOT Yet Executed as Pure `FNode`s) | Gap / Action Needed to Unify |
|---|---|---|---|
| [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean) | `Core.Step` (5 rules: `hit`, `id`, `chain`, `rowLeft`, `rowRight`), `Core.Reach`, `Parallel` (`index`, `pairOf`, `reference`), `ObservationModel` | `Modality` / `Scope` / `Cubical` types defined as Lean structures on top of `Core` | Legacy kernel untouched; keep as stable baseline. |
| [FosSemantics.lean](file://fos/shared/kernel/FosSemantics.lean) | `data_isolation_zero/one`, `varAddr`, `diagCheckEnv`, `budgetEnv` (finite internalized workspaces!) | `SolSpace` (`CompleteLattice`), `TraceEq` / `TraceQuot` (quotient equivalence relation), `partition_witness_equiv` (metatheoretic bijection) | `TraceQuot` & `SolSpace` are legitimately *semantic specifications* of the evaluator rather than runtime objects. |
| [FosFinite.lean](file://fos/shared/kernel/FosFinite.lean) | `FNode`, `evalStepData` / `evalStepMode`, `evalClassified`, `ws1/ws2/ws3`, `exactLinearEnv`, `envBitsEq` (3-row bitstring equality), `fProj` (4-way projection), `modeOpaque/Structural/Workspace`, `spentSlot` | `FStep`/`FReach` proof terms (soundness/completeness target), `LinearPolicy` (host function `FNode → FNode → Option ResourceBounds`), `functionalSlots : List FNode` | **Simplification target:** internalize `LinearPolicy` bounds and `functionalSlots` declarations as ordinary rows inside a parent schema/policy workspace node! |
| [FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean) | `encodeWitnessNode` (`TraceOut → FNode`), `witnessDischargeFact`, `invBoundDischargeFact`, `escrow_10_split_6_4_partition_verified`, `paxosProposalSlot`/`paxosPromiseSlot`/`paxosVoteSlot` (all Paxos messages live in `s.ws : List (FNode × FNode)`!) | `EscrowState` (`List Nat` arithmetic model), `AuthTree` (synchronous tree model), `DistScopeState` (2-party scope closure state machine), `ExternalSystem` (crash/idempotency state machine), `PaxosState.promised : Fin n → Nat` (local durable WAL), `PaxosStep` transition guards | **Key honest finding:** `PaxosStep`'s messages ARE ordinary FOS rows (`s.ws`), and `QuorumLockedP2c` is now *derived* from `PaxosReach`, **but** the transition guards (`s.promised p < r`, `IsStrictMajority P`, max-round selection) are still Lean `PaxosStep` predicates / JS host orchestration in `integrated-runtime.mjs` rather than pure 5-rule `FStep` rewrites! |
| [FosStorage.lean](file://fos/shared/kernel/FosStorage.lean) | `wireTreeCodec` & `flatTapeCodec` serialize/deserialize exact `FNode`s; `store_opaque_lookup_sound` matches `evalStepMode .opaqueLookup` | `LawfulLens`, `GraphStore`, `LogStore`, `AddrStore`, `PagedIndex`, `CostProfile` | Legitimately lives **below** FOS semantics (storage implements FOS, not inside FOS). |
| [witness_eval.rs](file://fos/shared/kernel/witness_eval.rs) | 1-to-1 mirror of `FosFinite` (`eval_classified`, `eval_classified_mode_opt`, `decode_var_slot`, `decode_mode`, `f_proj`) | `DagArena` (`FnvMap` interning + structural cache), `EnvIndex`, `ParamEvalCache` (`ActRef`), `bits_eq_fast` / `bits_eq_fast_with_witness`, `fos_we_*` WASM FFI | Differentially checked 104/104 against Lean; optimization layer is unverified in Lean. |

## 2. Operational Paxos P2c Derivation & CFT vs. BFT Separation

Addressed directly in Section 9 of [FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean#L838-L1242):

- **P2c is now DERIVED, not assumed:**
  $$\text{PaxosReach (init } n\text{) } s \xrightarrow{\text{operational\_paxos\_derives\_p2c}} \text{RoundSingleProposal}(\text{HasVote } s) \land \text{QuorumLockedP2c}(\text{HasVote } s) \xrightarrow{\text{operational\_paxos\_agreement\_safety}} \forall qc_1\, qc_2,\; qc_1.\text{val} = qc_2.\text{val}$$
  - Every proposal, promise, and vote is stored in `s.ws : List (FNode × FNode)` via disjoint pure-node slots (`paxosProposalSlot`, `paxosPromiseSlot`, `paxosVoteSlot`).
  - `paxosStep_preserves_inv` proves by induction on `PaxosReach` that peer promise locks (`s.promised p ≤ r`) block backdated votes, preserving `PromiseHonest` forever across all future transitions.
- **Explicit CFT vs. BFT Separation:**
  - **CFT failure under Byzantine equivocation (`cft_strict_majority_fails_under_byzantine_equivocation`):** Concrete `n = 3, f = 1` counterexample where honest peers `0` and `2` strictly obey single-vote linearity, yet Byzantine peer `1` votes for both `pValA` and `pValB`, creating two strict-majority quorums (`{0, 1}` and `{1, 2}`) with `pValA ≠ pValB`.
  - **BFT safety (`bft_quorum_safety` via `list_pigeonhole_honest`):** When `countP isByz ≤ f` and both quorums satisfy `2 * |Q| > n + f` (e.g., `n = 3f + 1, |Q| = 2f + 1`), any two quorums intersect at an **HONEST** peer (`isByz p = false`), guaranteeing `qc₁.val = qc₂.val` despite arbitrary Byzantine equivocation.
  - **Liveness remains explicitly external** (FLP impossibility: requires partial synchrony / leader election).

## 3. Distributed Authority Reclamation & Constructive Scope Closure

Addressed in Section 10 of [FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean#L1244-L1318):

- **Counterexample (`unilateral_reclaim_double_spend_counterexample`):** Proves `treeReclaimHeadChild` (Section 8) is ONLY valid under synchronous/shared-memory ownership — under a network partition, parent unilaterally reclaiming `6A` and spending `6A` while disconnected child spends `6A` yields `12 > 6`.
- **Constructive Scope-Closure Resolution (`child_close_preserves_inv`, `parent_reclaim_with_witness_preserves_inv`, `witnessed_scope_closure_global_safety`):**
  - Distributed scope closure requires the child scope to durably close (`childClosed := true`, freezing `childQuota := childUsed`) and emit a constructive surrender witness (`inFlightSurrender := some (oldChildQuota - childUsed)`).
  - Parent reclamation is gated strictly on receiving that surrender witness, preserving `parentUsed + childUsed ≤ totalBudget` under arbitrary partitions, delayed messages, and stale-child attempts (verified live in [integrated-runtime.mjs](file://fos/shared/kernel/integrated-runtime.mjs) Stage 2, where a post-close spend at `US` returns `RejectedByConstraints`).

## 4. Corrected 5-Metric Storage Complexity & Disk-Backed Streaming Benchmark

Corrected in Section 3 of [FosStorage.lean](file://fos/shared/kernel/FosStorage.lean#L221-L320) and measured over real positional files (`/tmp` `File::seek`/`Read`) in [bench_disk_stream.rs](file://fos/shared/kernel/bench_disk_stream.rs):

- **Lean theorems:**
  - `flat_opaque_lookup_honest_costs`: explicitly proves that on an unindexed flat node of `R` rows, `nodesTouched = 1` YET `rowsInspected = R` and `tokensRead = 2 * R` (correcting the earlier overstatement!).
  - `paged_lookup_true_bounds`: proves that on a fixed-page-capacity (`≤ B`) height-`h` paged index, lookup touches `≤ h` pages, inspects `≤ h * B` rows, and holds `≤ B` peak buffer rows independent of total DB size.
- **Measured disk-backed positional file results (`bench_disk_stream.rs`, `50,000` serialized rows = `800,000` bytes):**

| Rows | Strategy | Logical Nodes/Pages | Rows Inspected | Bytes Read | Peak Buffer (B) | Retained Witness (B) | Wall Time (µs) |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1,000 | `eager_full` | 1 | 1,000 | 16,000 | 16,000 | 32 | 27.5 |
| 1,000 | `stream_1row` | 1 | 1,000 | 16,000 | **16** | 32 | 491.8 |
| 1,000 | `paged_B64` | 3 | **60** | **1,312** | **1,024** | 32 | **18.3** |
| 10,000 | `eager_full` | 1 | 10,000 | 160,000 | 160,000 | 32 | 53.8 |
| 10,000 | `stream_1row` | 1 | 10,000 | 160,000 | **16** | 32 | 4,677.1 |
| 10,000 | `paged_B64` | 3 | **69** | **2,096** | **1,024** | 32 | **17.5** |
| 50,000 | `eager_full` | 1 | 50,000 | 800,000 | 800,000 | 32 | 200.7 |
| 50,000 | `stream_1row` | 1 | 50,000 | 800,000 | **16** | 32 | 23,370.4 |
| 50,000 | `paged_B64` | 3 | **81** | **2,256** | **1,024** | 32 | **52.0** |

## 5. Integrated Single-Evaluator Runtime Scenario ([integrated-runtime.mjs](file://fos/shared/kernel/integrated-runtime.mjs))

Executed end-to-end through ONE compiled WASM evaluator (`fos_kernel_wasm.wasm`, `npm run demo:integrated`):
1. Persistent DB queries (`owner(release:v2)=alice`, `can_release=allowed`) via generalized `fProj` + pure-node `OpaqueLookup`.
2. Partitioned escrow (`10 → 6(US) ⊗ 4(EU)`): `usedUS=2`, `usedEU=3`; US closes and surrenders `4`; post-close stale US spend returns `RejectedByConstraints`.
3. Operational multi-round Paxos over pure FOS rows: Round 1 commits `plan:blue-green`; Round 2 competing proposal `plan:canary` is locked by P2c to `plan:blue-green`; Byzantine equivocation returns `InconsistentWorkspace`.
4. Invocation-bound witness commit + external deployment + simulated crash (`fos_we_reset()`) + idempotent `invId`-keyed retry (`deployCount = 1`) + competing invocation rejection (`InconsistentWorkspace`).

## 6. Minimality Audit: Privileged Primitives, External Assumptions & Elimination Paths

| Category | Item | Current Status | Can Be Eliminated / Simplified? |
|---|---|---|---|
| **Syntax primitive** | `FNode` (finite ordered list of `(FNode, FNode)` rows) | **Irreducible core** | No — this is the single recursive graph structure. |
| **Evaluator transitions** | 5 rules: `hit`, `id`, `chain`, `rowLeft`, `rowRight` | **Irreducible core** | No — minimal operational engine (proven sufficient for parallel eval, joins, and 3-row universal bitstring equality). |
| **Modal dispatch guard** | `EvalMode` (`OpaqueLookup` / `Structural` / `Workspace d`), selectable via pure node `fIndex 0 / 1 / d+1` | **Genuinely necessary evaluator guard** | Selector is already a pure node; guard itself CANNOT be eliminated without re-introducing Peano subterm leaks (`unmodified_fstep_context_cannot_shield`) and passive `chain` amplification. |
| **Scope boundary marker** | `scopeKey := {(1, 0)}` + `decodeVarSlot` | **Structural convention (1 special shape)** | Currently needed so `rowLeft` knows when to push an activation frame onto `stack` without confusing tuples/atoms with binders. **Elimination candidate:** unify binder frames with modal/contextual boxes so one contextual mechanism governs both opacity and scope boundaries! |
| **Constraint inputs** | `LinearPolicy` (`minUse`, `maxUse`) & `functionalSlots : List FNode` | **Currently host parameters** | **HIGH-VALUE SIMPLIFICATION:** Represent both policy bounds `(slot, (minUse, maxUse))` and functional declarations `(slot, functionalMarker)` as ordinary rows inside a parent **constraint-workspace node** passed alongside `env`, eliminating out-of-band Rust/Lean maps! |
| **Evaluator outcomes** | 5-way `EvalStatus` (`Terminated`, `Suspended`, `BudgetExhausted`, `RejectedByConstraints`, `InconsistentWorkspace`) | **Derived classification** | Already derived from `evalStepMode`, `checkCoherent`, `checkUpperBounds`, `checkLowerBounds`, `isVarRefNode`, `isInconsistentWorkspace` — zero extra rewrite rules. |
| **Protocol orchestration** | Paxos quorum-counting & max-round selection (`PaxosStep` / JS driver) | **Host/metatheory orchestration** | **Simplification candidate:** arithmetic/counting (`countP`, `max`) can be expressed as pure FOS recursive workspaces (like `envBitsEq`), leaving ONLY durable WAL writes and network I/O external. |
| **External assumptions (irreducible)** | (1) Cryptographic signature verification, (2) Fault bound (`< n/2` CFT or `< n/3` BFT), (3) Partial synchrony / leader liveness, (4) Durable write-ahead local storage (preventing forgotten promises/debits across crashes), (5) External effect handler idempotency keyed by `invId` | **Fundamentally external** | Cannot be eliminated by any pure logical/graph calculus (cryptographic, CAP/FLP, and physical I/O boundaries). |
| **Performance accelerators** | `DagArena` hash-consing, `EnvIndex`, `ParamEvalCache`, `bits_eq_fast_with_witness`, positional `PagedIndex` | **Implementation layer** | Zero semantic primitives added — observationally equivalent to unoptimized `FosFinite` (verified 104/104 differentially). |

## 7. Verification Status
- **Lean 4:** `lake build` — **28/28 jobs**, zero warnings, zero `sorry`s, zero custom axioms.
- **Rust & WASM:** `cargo test` — **12/12 passed** (`0.05s`); `test-wasm.mjs` (`90,085` B), `demo-app.mjs`, `integrated-runtime.mjs`, and `bench_disk_stream.rs` all pass.
- **3-Way Differential Parity:** `test-diff.mjs` — **104/104 cases passed** (`Lean FosFinite == Unoptimized Rust == Optimized Rust`).
