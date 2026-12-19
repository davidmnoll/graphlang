# Rust Kernel Delta, Modalities, Generalized Projection & Persistent Linearity

> [!NOTE]
> Zero existing functions, data structures, or legacy `fos_*` WASM exports in [kernel.rs](file://fos/shared/kernel/kernel.rs) or [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean) were modified (`kernel.rs` adds only `pub mod witness_eval;` on [L19](file://fos/shared/kernel/kernel.rs#L19)). All 22/22 Lean build targets (zero warnings, zero `sorry`/axioms), 12/12 Rust unit tests, legacy WASM tests (`test-wasm.mjs`, `90,085` bytes), **104/104 3-way differential cases** (`test-diff.mjs`), and the full end-to-end WASM application (`demo-app.mjs`) pass cleanly.

## 1. `HitEvent.slot` Fix & Atom Slot Isolation (Verified in Lean & Rust)

- **Root cause fixed:** Previously `fstepEvents` / `evalHitIdData` / `eval_step` / `eval_step_param` called raw `decodeFVarRef x` (which matched any single-row `(fIndex d, slot)` including ordinary atoms `row(ONE, fIndex k)`), causing distinct atoms `row(fIndex d₁, fIndex k)` and `row(fIndex d₂, fIndex k)` to collide on inner `HitEvent.slot = fIndex k`.
- **Fix:** Unified variable detection and provenance slot extraction behind `decodeVarSlot` ([FosFinite.lean](file://fos/shared/kernel/FosFinite.lean#L335-L348)) / `DagArena::decode_var_slot` ([witness_eval.rs](file://fos/shared/kernel/witness_eval.rs#L165-L176)), requiring `(decodeFIndex slot).isNone && slot != scopeKey`.
- **Proved & tested:** `atom_slot_isolation` and `atom_isolation_no_shared_budget_or_commitment` in [FosFinite.lean](file://fos/shared/kernel/FosFinite.lean#L2581-L2631), Rust unit test `atom_slot_isolation_no_shared_budget_or_commitment`, differential case `atom_slot_isolation_distinct_budgets`, and [demo-app.mjs](file://fos/shared/kernel/demo-app.mjs) (`step 1` now records `slot=wf:deploy_start`).

## 2. Contextual Modalities (`Opaque ⊆ Structural ⊆ Workspace(d)`)

Formalized in Section 10.2 of [FosFinite.lean](file://fos/shared/kernel/FosFinite.lean#L2633-L2716) and exposed via pure-node WASM selector `fos_we_eval_mode_node(mode_node, fuel, env, expr)` ([witness_eval.rs](file://fos/shared/kernel/witness_eval.rs#L1429-L1458)):

| Mode | Pure-Node Selector | Active Rules | Inclusion & Semantics |
|---|---|---|---|
| `OpaqueLookup` | `fIndex 0` (`fZero`) | Whole-object `hit` only | Encoding-invariant identity lookup (`opaqueLookup_encoding_invariant`); immune to Peano subterm leaks. |
| `Structural` | `fIndex 1` (`fOne`) | `hit` + `id` + `rowLeft` + `rowRight` | `modal_inclusion_opaque_to_structural`: strict superset of `OpaqueLookup`; blocks passive `chain`-head amplification. |
| `Workspace(d)` | `fIndex (d + 1)` | Full 5 rules (`chain` depth `d`) | `modal_inclusion_structural_to_workspace`: strict superset of `Structural`; activates workspace composition. |

- **`same_node_three_modes`:** One node `fPair (fIndex 4) fOne` exhibits all three behaviors selected purely by `fIndex 0 / 1 / 2`.
- **What additional semantics is genuinely necessary:** Combined with `unmodified_fstep_context_cannot_shield` (Section 9), this establishes an exact boundary: **the mode selector can be an ordinary pure node**, but **enforcing opacity / non-activation genuinely requires one modal-dispatch guard in the step relation** (unmodified 5-rule `Step` descends through any syntactic wrapper unconditionally).

## 3. Generalized Context-Relative Projection (`fProj ctx attr := row(ctx, attr)`)

Formalized in Section 10.3 of [FosFinite.lean](file://fos/shared/kernel/FosFinite.lean#L2718-L2772), mirrored in [witness_eval.rs](file://fos/shared/kernel/witness_eval.rs#L183-L188), and verified end-to-end in [demo-app.mjs](file://fos/shared/kernel/demo-app.mjs) (`7b`):

| Concept | Unified Form `fProj(ctx, attr)` | Subject `ctx` | Disjointness / Behavior |
|---|---|---|---|
| **Lexical variable** | `fProj(fIndex d, slot)` | Relative scope depth `d` | Definitionally equal to `fVarRef d slot` (`fProj_unifies_var_and_handler`); activation bound to `stack[d]`. |
| **Effect / capability handler** | `fProj(fIndex d, req)` | Relative scope depth `d` | Identical to lexical variable; suspends when unhandled, fulfilled across scope boundary, subject to `LinearPolicy`. |
| **Entity attribute** | `fProj(entity, attr)` | Non-index entity node | `fProj_entity_disjoint_from_var`: keeps `entity` inert until projected; zero collision with variable slots. |
| **Database column** | `fProj(record, col)` | Non-index record node | Same mechanism; resolves cleanly alongside lexical vars & linear handlers (`generalized_projection_all_four_verified`). |

- **Exact ambiguity boundary (`projection_depth_entity_ambiguity`):** Using a raw Peano numeral `fIndex d` directly as `ctx` with a non-index `attr ≠ scopeKey` makes `fProj (fIndex d) attr` identical to `fVarRef d attr`. Therefore absolute entity/record subjects must either be non-index nodes or be resolved under `OpaqueLookup` mode.

## 4. `bits_eq_fast` Observation Boundary (Extensional vs. Witness Provenance)

Measured via [bench_witness.rs](file://fos/shared/kernel/bench_witness.rs) and unit-tested in `bits_eq_fast_observationally_equivalent_to_3_row_env` ([witness_eval.rs](file://fos/shared/kernel/witness_eval.rs#L1902-L1980)):

| Implementation (64-bit input) | Latency | Speedup vs. Unopt | Preserves Extensional Result? | Preserves Exact `HitEvent` Provenance & `LinearPolicy`? |
|---|---:|---:|---|---|
| `envBitsEq` (unopt 3-row `chain`) | 1,004.9 ms | 1× | Yes | Yes |
| `envBitsEq` (opt `ParamEvalCache` + `EnvIndex`) | 2.239 ms | **448.8×** | Yes | Yes (`5,515/8,321` cache hits) |
| **`bits_eq_fast_with_witness`** | **27 µs** | **37,200×** | Yes | **Yes** (bit-for-bit `canonical_witness_sigs` match + enforces per-bit `LinearPolicy` caps!) |
| `bits_eq_fast` | **583 ns** | **1,720,000×** | Yes | **No** (extensional boolean only; ignores per-bit `LinearPolicy` caps!) |

## 5. Persistent Linearity Across Concurrency, Replay, Restart & Replicas

Formalized in `persistent_linearity_conflict_verified` ([FosFinite.lean](file://fos/shared/kernel/FosFinite.lean#L2774-L2807)), differentially tested (`persist_lin_single_receipt_ok` / `persist_lin_double_receipt_conflict`), and exercised live in [demo-app.mjs](file://fos/shared/kernel/demo-app.mjs) (`7c(i)–(v)`):

- **Per-trace admissibility vs. global commitment:** Against snapshot `db₀`, concurrent workflows `wf_A` and `wf_B` BOTH independently derive valid `Terminated` proofs with `usage(auth_deploy) = 1 / 1` — confirming per-trace linearity cannot prevent cross-execution reuse alone.
- **Persistent proof-bearing receipts on functional `spentSlot(res)`:** Committing `(receiptId, spentSlot(auth_deploy))` with `functional_slots = [spentSlot(auth_deploy)]` uses the evaluator's existing `InconsistentWorkspace` machinery (zero new evaluator rules):
  1. **Atomic commit:** `wf_A` commits cleanly (`Terminated`); concurrent `wf_B` attempting a second receipt fails with `InconsistentWorkspace`.
  2. **Replay vs. fresh execution:** Idempotent replay of the identical `receipt_A` stays consistent; fresh independent execution `wf_C` (`receipt_C`) fails with `InconsistentWorkspace`.
  3. **Full WASM restart (`fos_we_reset()`):** Serializing committed receipts, wiping WASM memory completely, reloading the persisted receipt log, and retrying `wf_D` still fails with `InconsistentWorkspace`.
  4. **Simulated distributed replicas (network partition & CRDT merge):** Partitioned Replica 1 commits `wf_A` and Replica 2 commits `wf_B`; set-union merge deterministically triggers `InconsistentWorkspace`. This clarifies the exact distributed boundary: **conflict-free graph merge deterministically detects double-spends, while preventing double side effects before execution requires linearizable coordination on `spentSlot` commits**.

## 6. 3-Way Differential Parity & Unverified Rust Audit

- **104/104 differential cases passed** (`Lean FosFinite == Unoptimized Rust == Optimized Rust`, `terminated: 41`, `suspended: 32`, `rejectedByConstraints: 17`, `budgetExhausted: 10`, `inconsistentWorkspace: 4`).
- **Unverified Rust-only layers (no Lean proof, differentially tested):** `DagArena` (`FnvMap` interning + structural cache), `EnvIndex` + `ParamEvalCache` (`ActRef::lift`/`instantiate`) + `(fuel, cur, sorted_events)` trace-quotient dedup, `bits_eq_fast` / `bits_eq_fast_with_witness`, `fos_we_*` WASM FFI shims (`OnceLock<Mutex<WitnessEngine>>`), `try_ackermann_encode`, S-exp codec, `canonical_witness_sigs`, `LinearPolicyMap`, and untouched legacy `Kernel`.
