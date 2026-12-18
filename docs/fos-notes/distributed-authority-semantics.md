# FOS Kernel Distributed Agreement, Authority & Storage-Agnostic Semantics

> [!NOTE]
> **Guiding Principle:** FOS's kernel determines the semantics, and storage implements them. Pudding is treated solely as a source of reusable design patterns (`Lens`, `Store`/`Model`, append-only `Log`, canonical addressing, positional tape serialization) — **not** as a semantic constraint.
>
> All theorems and counterexamples below are mechanically proved in Lean 4 core (zero `sorry`, zero custom axioms, zero Mathlib dependencies) across [FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean) and [FosStorage.lean](file://fos/shared/kernel/FosStorage.lean) (`28/28` `lake build` jobs), on branch `dev` (recreated from `main` + `codex/unified-capability-interface`; prior `dev` preserved on `dev-old`). Legacy [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean) and [kernel.rs](file://fos/shared/kernel/kernel.rs) remain untouched.

## 1. Full Multi-Round Distributed Agreement Safety (Derived From FOS Primitives)

Extended [FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean#L600-L699) from single-round quorum intersection to **full multi-round agreement safety across arbitrary rounds `r₁, r₂ : Nat`** (Lamport Paxos P2c safety), derived directly from three FOS kernel primitives:

| Primitive | FOS Kernel Representation | Role |
|---|---|---|
| `RoundSingleProposal` | Exclusive linear ownership of round `r`'s proposal slot | At most one value proposed/voted per round |
| `PromiseHonest` | Durable local monotonic promise per peer | Truthfully reports highest prior vote `< r` |
| `QuorumLockedP2c` | Strict-majority promise quorum (`2 * count > n`) | Every vote `(r, v)` carries the highest-round reported vote in its intersecting quorum |

- **`multi_round_vote_locks_value`:** By strong induction on `r₂ ≥ qc₁.round` using finite pigeonhole (`list_pigeonhole_bool`), once ANY valid quorum certificate `qc₁` commits `qc₁.val` at `qc₁.round`, **every vote in every round `r₂ ≥ qc₁.round` MUST carry `qc₁.val`**.
- **`multi_round_agreement_safety`:** For **all** `n : Nat`, **all** rounds `r₁, r₂ : Nat`, and **all** valid quorum certificates `qc₁`, `qc₂`: **`qc₁.val = qc₂.val`**.
- **External assumptions explicitly isolated as theorem hypotheses:** (1) cryptographic peer authentication, (2) honest strict-majority quorum bound, (3) partial synchrony / leader liveness (FLP boundary), and (4) durable write-ahead local storage across crashes.

## 2. Hierarchical Scoped Authority Delegation & Reclamation (`AuthTree`)

Generalized flat escrow arrays (`EscrowState`, `10A → 6A ⊗ 4A`) to arbitrary-depth nested FOS authority scopes in Section 8 of [FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean#L747-L824):

- **`hierarchical_delegation_safety`:** In ANY nested `AuthTree` of arbitrary depth and branching factor satisfying `TreeInv` (`used + sum(child.quota) ≤ quota` at every scope), total consumption across the entire tree NEVER exceeds the root scope's quota (`treeTotalUsed t ≤ t.quota`).
- **`tree_delegate_preserves_inv`:** Splitting spare parent authority `δ` into a fresh child scope preserves `TreeInv` with zero cross-branch coordination.
- **`tree_reclaim_preserves_inv`:** Reclaiming unused quota from a finished child scope back into its parent preserves `TreeInv` AND conserves exact `treeTotalUsed`.
- Combined with Section 2 (`escrow_transfer_debit_preserves_inv`, `escrow_transfer_credit_preserves_inv`, `stale_replica_overspend_counterexample`) and Section 3 (`persistent_facts_iconfluent`, `shared_immutable_iconfluent`, `exclusive_linear_iconfluent`, `contested_linear_not_iconfluent`, `inferCoordRequirement`), scoping and resource multiplicity completely determine coordination requirements.

## 3. Witness-Derived Receipts, Five-Way Identity & Crash/Idempotency Boundary

- **Receipts from cancellation witnesses ([FosDistributed.lean](file://fos/shared/kernel/FosDistributed.lean#L105-L154)):** `encodeWitnessNode_injective` recovers full provenance with zero receipt primitives; `identical_proof_distinct_invocation_counterexample` proves bare structural witness union collapses distinct executions producing identical proofs unless paired with logical invocation identity (`invBoundDischargeFact`).
- **Five-way identity separation (`five_identities_separated`):** Pairwise independence of Declaration (`declId`), Activation (`actId`), Proof (`proofId`), Logical Invocation (`invId`), and Resource (`resId`).
- **Crash/ack-loss boundary (`crash_after_commit_before_ack_ambiguity`, `idempotent_handler_recovers_exactly_once`):** Local durable state `CommittedLocal invId` is indistinguishable between `0` and `1` external effects; durably keying external handlers by `invId` recovers exact-once in both histories.

## 4. Abstract Storage Semantics, Bounded Memory & Interchangeable Codecs ([FosStorage.lean](file://fos/shared/kernel/FosStorage.lean))

Cleanly separates FOS's semantic domain from concrete storage & serialization implementations:

| Component | Formalized Theorems | Semantic Guarantee |
|---|---|---|
| **Lawful Lenses (`LawfulLens`, `lensId`, `lensComp`)** | `get_set`, `set_get`, `set_set` preserved under composition; `rowLeftLens` / `rowRightLens` ([L24-L66](file://fos/shared/kernel/FosStorage.lean#L24-L66)) | Reusable bidirectional update algebra for nested FOS projections |
| **Abstract `GraphStore` & `LawfulStore`** | `get_put_self` (exact ordered multiplicity roundtrip), `get_put_mono` (append-only handle stability), `store_opaque_lookup_sound` ([L74-L220](file://fos/shared/kernel/FosStorage.lean#L74-L220)) | Any lawful storage backend faithfully implements FOS semantics without forced set-dedup collapse |
| **Verified Concrete Backends** | `logStore_lawful` (append-only positional log), `addrStore_lawful` + `addrStore_preserves_multiplicity_and_shares` ([L90-L179](file://fos/shared/kernel/FosStorage.lean#L90-L179)) | Deduplicates identical ordered row lists while keeping `[(0,0), (0,0)] ≠ [(0,0)]` distinct! |
| **Bounded-Memory Incremental Access** | `opaque_lookup_constant_working_set` ($O(1)$: `touched.length = 1`), `bounded_join_chain_working_set` ($O(k)$: `touched.length ≤ envs.length`) ([L222-L269](file://fos/shared/kernel/FosStorage.lean#L222-L269)) | Proves bounded working-set evaluation over lazy storage without eager full-graph loads |
| **Interchangeable Serialization (`NodeCodec`)** | `codec_format_independence` (identical `evalClassified` across any two lawful codecs), verified `wireTreeCodec` & linear positional `flatTapeCodec` (`openN`/`closeN`, `decodeTapeNode_encode_append`) ([L271-L435](file://fos/shared/kernel/FosStorage.lean#L271-L435)) | FOS evaluation is 100% independent of wire/file representation |

## 5. Verification Status
- **Lean 4:** `lake build` — **28/28 jobs**, zero warnings, zero `sorry`s, zero custom axioms.
- **Rust & WASM:** `cargo test` — **12/12 passed** (`0.07s`); `test-wasm.mjs` (`90,085` bytes) and `demo-app.mjs` pass.
- **3-Way Differential Parity:** `test-diff.mjs` — **104/104 cases passed** (`Lean FosFinite == Unoptimized Rust == Optimized Rust`).
