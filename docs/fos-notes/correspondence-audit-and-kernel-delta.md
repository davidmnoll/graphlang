# Correspondence-Strength Audit, Kernel Delta, & Minimal Higher-Order Extension

> [!IMPORTANT]
> Every counterexample, invariance theorem, session-fidelity test, and higher-order prototype below is mechanically verified in [FosAudit.lean](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean) (604 lines, Lean `v4.36.0`, zero `sorry`s, zero custom axioms, zero warnings). All production files in `fos/` remain untouched.

---

## 1. Executive Summary of the 6 Audit Findings

The audit confirms your suspicion: **`FosCore`/`FosBridge` established exact operational ↔ tensor-contraction correspondence for finite graph reachability, NOT type-inhabitation completeness or computational universality inside `RawNode`.** Meanwhile, inspecting [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean) reveals that the production kernel *already* contains the reflection rule (`Step.chain`) and structural descent (`Step.rowLeft`/`Step.rowRight`) that close the node-as-workspace gap — while lacking the exact formal pillars our semantic foundation established (`FosCarry` multiplicity, `FosMultiplicity` resource accounting, computable `FosTensor` witness bijections, `DownSet` resource-sensitive residuation, and `FosTotal` productivity).

| Audit Question | Verdict | Mechanically Verified Evidence |
|---|---|---|
| **1a. Type inhabitation over `Γ = []`** | **Reachability $\neq$ type inhabitation** | [`audit_empty_workspace_inhabitation_gaps`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L131): misses $0{\to}1$, $1{\to}2$, $(2{\to}2){\to}2$; finds only 1 of 4 inhabitants of $2{\to}2$ |
| **1b. Reverse of `pathDep_to_rRes`** | **False in general (2 distinct counterexamples)** | [`rRes_inhabited_but_pathDep_empty`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L163) (vacuous domain) & [`rRes_const_witness_not_pathDep`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L185) (inhabited domain, common ancestor) |
| **2. `Deriv.par` in `evalReachable`** | **Not covered (genuine gap)** | [`deriv_par_missed_by_evalReachable`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L225): `Deriv.par` inhabits `rawPair a₁ a₂ ──▸ rawPair b₁ b₂`, unreachable for all $k$ |
| **3. `Graph` list vs. unordered sets** | **Mixed: reachability = set; witnesses = multiset** | [`evalReachable_set_invariant`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L253), [`pathDep_perm_equiv`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L296), [`graph_duplicate_changes_witness_multiplicity`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L322) |
| **4. Workflow reachability vs. session fidelity** | **Bare reachability fails 4 of 6 properties** | [`session_double_consumption_vs_affine`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L370), [`concurrent_unscoped_session_hijack`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L393), [`concurrent_scoped_session_isolated`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L418), [`session_incompatible_and_completion_boundary`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L458) |
| **5 & 6. First-class queries & node-as-workspace** | **Blocked in `FosCore`; unlocked by `HStep.chain`** | [`HStep`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L529), [`hreach_derives_par`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L554), [`hstep_first_class_join_A`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L584), [`hstep_nested_handler_install`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L598) |

---

## 2. Detailed Audit & Verified Counterexamples

### 2.1 Reachability Completeness vs. Type Inhabitation Completeness

In `FosCore`/`FosBridge`, `solveRows [] k [(L, R)]` succeeds iff $L = R$ ([`solveRows_empty_iff`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L115)), and `pathDep [] a a` has a unique witness `⟨0, ⟨rfl⟩⟩` ([`pathDep_empty_unique`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L101)). Testing all 6 finite types over `Γ = []` ([`audit_empty_workspace_inhabitation_gaps`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L131)):

| Type $R \to L$ | Extensional $\|L\|^{\|R\|}$ | `solveRows [] k [(L, R)]` | Witnesses in `pathDep [] R L` | Gap Diagnosis |
|---|---:|---|---:|---|
| $0 \to 0$ | $0^0 = 1$ | Solved at $k = 0$ | $1$ (`id 0`) | Coincidentally matches ($L = R$) |
| $0 \to 1$ | $1^0 = 1$ | **Uninhabited** ($\forall k$) | **$0$ (missing $1$)** | No empty-type elimination (exfalso) |
| $1 \to 0$ | $0^1 = 0$ | Uninhabited ($\forall k$) | $0$ | Matches |
| $1 \to 2$ | $2^1 = 2$ | **Uninhabited** ($\forall k$) | **$0$ (missing $2$)** | Cannot intro/project rows of $2 = \{(0,0),(1,0)\}$ |
| $2 \to 2$ | $2^2 = 4$ | Solved at $k = 0$ | **$1$ (missing $3$)** | Finds `id`; misses `const False`, `const True`, `not` |
| $(2\to 2) \to 2$ | $2^4 = 16$ | **Uninhabited** ($\forall k$) | **$0$ (missing $16$)** | No higher-order evaluation / $\lambda$-abstraction |

**Why the reverse direction of `pathDep_to_rRes` fails:**
1. **Vacuous domain ([`rRes_inhabited_but_pathDep_empty`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L163)):** For $\Gamma = []$ and $T = [(0, 1)]$, `pathDep [] 0 1` is empty, so `rRes` (extensional functions `pathDep [] 0 1 → pathDep [] 0 0`) is inhabited vacuously while `pathDep [] 1 0` is empty.
2. **Inhabited domain with common ancestor ([`rRes_const_witness_not_pathDep`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L185)):** Even when BOTH `0 ──▸ a` and `0 ──▸ b` exist in $\Gamma = [(a, 0), (b, 0)]$ ($a \neq b$), `rRes` is inhabited by the constant map `fun _ => (0 ──▸ b)`, whereas `pathDep Γ a b` is empty because there is no directed edge $a \to b$.

> [!NOTE]
> `FosKernel.lean` shares this exact distinction: [`emptyStep`](file://fos/shared/kernel/FosKernel.lean#L136) proves `Step zero i o → False` and [`inverse_uninhabited_in_empty_scope`](file://fos/shared/kernel/FosKernel.lean#L326) proves no round-trip certificate exists in `zero`. **Operational reachability** checks derivations built from available context rows; **type inhabitation** additionally requires structural elimination/introduction over the internal row structure of $R$ and $L$.

### 2.2 `Deriv.par` Reachability Gap
- [`deriv_par_missed_by_evalReachable`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L225) proves that for $G = [(b_1, a_1), (b_2, a_2)]$, `Deriv.par` inhabits `Deriv G (rawPair a₁ a₂) (rawPair b₁ b₂)` while `rawPair b₁ b₂ ∉ evalReachable G k (rawPair a₁ a₂)` for every $k$.
- `evalReachable` only steps top-level rows and never descends into component rows. By contrast, `FosKernel.lean`'s [`Step.rowLeft`](file://fos/shared/kernel/FosKernel.lean#L61) / [`Step.rowRight`](file://fos/shared/kernel/FosKernel.lean#L62) step inside compound nodes and derive `pairOf_apply` ([`FosKernel.lean#L793`](file://fos/shared/kernel/FosKernel.lean#L793)) as a theorem.

### 2.3 `Graph := List (RawNode × RawNode)` vs. Unordered Set Semantics
- **Reachability (`evalReachable`, `solveRows`):** Strictly set-invariant — invariant under BOTH permutations and duplicate elimination ([`evalReachable_set_invariant`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L253), [`solveRows_set_invariant`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L259)).
- **Witness `pathDep` under permutation:** Strictly permutation-invariant up to explicit witness bijection `Equiv` ([`pathDep_perm_equiv`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L296)).
- **Witness `pathDep` under duplication:** **Multiset semantics, NOT set semantics** ([`graph_duplicate_changes_witness_multiplicity`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L322)): `[(b, a)]` yields 1 witness while `[(b, a), (b, a)]` yields 2 distinct witnesses.
- **Reconciliation with `FosKernel.lean` & `language-design.md`:** `language-design.md` line 14 and `FosKernel.lean`'s [`Core.ext`](file://fos/shared/kernel/FosKernel.lean#L10) / [`insert_replay`](file://fos/shared/kernel/FosKernel.lean#L553) specify **unordered sets with deduplication** — which preserves permutation invariance while *deliberately collapsing duplicate identical rows*. Multiple distinct occurrences of identical content must therefore be distinguished structurally via `FosCarry` bit-path indices (`WAddr`) or explicit occurrence keys (`language-design.md` line 461), NOT by accidental list position.

### 2.4 Workflow Reachability vs. True Session Fidelity

| Session Guarantee | Bare `evalReachable` / `Deriv` | What Enforces It | Verified Theorem |
|---|---|---|---|
| No execution before auth | **Holds** | Workspace isolation + invariant | `workflow_suspended_without_auth` ([`FosApps.lean#L407`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosApps.lean#L407)) |
| Auth cannot be consumed twice | **FAILS** (`edgeUses 0 = 2`) | `Deriv.IsAffine` (`∀ i, uses i ≤ 1`) | [`session_double_consumption_vs_affine`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L370) |
| Approve & Reject cannot both commit | **FAILS** (both reachable) | `EvalFunctional` at decision state | `workflow_branch_vs_committed` ([`FosApps.lean#L487`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosApps.lean#L487)) |
| Concurrent instances isolated | **FAILS** (instance 2 hijacks auth!) | Scoped session capability `rawPair sid state` | [`concurrent_unscoped_session_hijack`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L393) vs. [`concurrent_scoped_session_isolated`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L418) |
| Incompatible handler rejected | **Holds** | Type mismatch + universal `∀ k` safety | [`session_incompatible_and_completion_boundary`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L458) |
| Completed session cannot be resumed | **FAILS under monotonic extension** | Linear session token OR owner-serialized close grant (`language-design.md` L315) | [`session_incompatible_and_completion_boundary`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L458) |

> [!WARNING]
> The last row exposes a genuine semantic boundary: **monotonic set accumulation alone cannot enforce irrevocable session closure**, because appending a new transition `(stExec, stDone)` monotonically revives a quiescent state. Irrevocable closure strictly requires either **linear consumption** of a single-use continuation token (`IsAffine`) or an **owner-serialized acceptance transition** (matching [language-design.md](file://fos/docs/language-design.md#L26) & [L314-L316](file://fos/docs/language-design.md#L314-L316)).

### 2.5 First-Class Queries & Why a `RawNode` Could Not Become a Workspace in `FosCore`

Three exact barriers kept `RawNode` from serving as a workspace, closure, handler, or parametric query in `FosCore`:
1. **Stratification (`Graph ≠ RawNode`):** `evalReachable` took a meta-level `Graph := List (RawNode × RawNode)` instead of evaluating a `RawNode`'s internal rows directly.
2. **No reflection rule (`chain`):** A row `(head, proj)` could not execute `proj` as a nested evaluator on `x` and `head` as a nested evaluator on `v`.
3. **No structural descent (`rowLeft`/`rowRight`):** `evalReachable` could not descend into sub-rows of a node, preventing both `par` completeness and substituting concrete tables into a parametric query template `singleRow slot₂ slot₁`.

---

## 3. Correspondence Matrix: Operational Bridge vs. `FosKernel.lean` vs. `language-design.md`

| Dimension | `FosOrder`–`FosBridge` (Foundations + Bridge) | Production [FosKernel.lean](file://fos/shared/kernel/FosKernel.lean) | Target [language-design.md](file://fos/docs/language-design.md) | Delta to Close |
|---|---|---|---|---|
| **Syntax / Representation** | Inductive `RawNode` + faithful `RowKey` embedding (`FosRep`) | Axiomatic `Core` coalgebra + `ObservationModel` bisimulation quotient (`noncomputable`) | Immutable sets of `(L, R)` pairs + computed/implicit handlers (L9–14, L74–76) | Keep `Core` interface abstract for infinite/computed handlers, with computable `RawNode` finite model + `FosCarry` addressing |
| **Node-as-Workspace Reflection** | **Missing in `FosCore`** (prototyped in `FosAudit.HStep`) | **Present:** `Step.chain` (L59–60), `query` / `compose` (L585–602) | **Required:** modalities, closures, & queries are ordinary nodes (L101–103, L298–305) | Adopt witness-bearing `HStep.chain` over `RawNode` |
| **Parallel / Structural Congruence** | Hardcoded `Deriv.par` (missed by `evalReachable`) | **Present:** `Step.rowLeft`/`rowRight` (L61–62), `pairOf_apply` derived (L793–809) | **Required:** no privileged `par`/pair opcode (L102, L417–419) | Replace `Deriv.par` with witness-bearing `rowLeft`/`rowRight` |
| **Scoping & Variables** | External `substDeriv` + `rawPair sid state` | **Present:** De Bruijn `push` / `FrameAt` / `Bound` / `Fill` (L413–579) + `AtUse` / `Instantiates` (L644–694) | **Required:** scope = enclosing graph path, no global mutable table (L17, L48, L109) | Lift `FosBridge.substDeriv` + multiplicative scaling onto `FrameAt`/`Instantiates` |
| **Multiplicity & Linearity** | **Proven:** `FosCarry` `WAddr`, `Deriv.IsAffine`, multiplicative scaling `u(0)·u_h(j)`, `DownSet` allocation residuation | **Missing:** `Has` is `Prop` (persistent), `insert_replay` deduplicates (L553), no usage counter | **Required:** linear modality, single-use continuation grants, distinct witness occurrences (L299, L315, L461) | Add `HStep.uses` + `FosCarry` occurrence keys; keep deduplication at set level, multiplicity via carry keys |
| **Witness / Tensor Correspondence** | **Proven:** `CanonPath ≃ tensorIter`, `pathDep`, `rRes`, provenance separation | **Partially erased:** `Step`/`Reach` are `Type`, `Path`/`encode`/`replay` exist (L182–198), but `Answers`/`Through`/`Instantiates` erase to `Nonempty` (`Prop`) | **Required:** retain proof dependency graph & per-derivation provenance (L111–113, L129) | Preserve `Type`-valued witness trees (no premature `Nonempty` erasure) |
| **Superposition vs. Conflict** | **Proven:** uniform join + `IsFunctional`/`IsRelational` | `Bound` embeds inline uniqueness `∀ v, Has args v slot → v = value` (L470); `Answers` is relational | **Required:** retain alternatives until explicit choice/selection policy (L313, L332–337) | Decouple uniform relational accumulation from enclosing `Functional`/choice modality |
| **Type Inhabitation ($L^R$)** | **Gap proven** in `FosAudit` (`rRes` vs. `pathDep`) | **Same gap:** `Step zero` is empty (L136); `ChecksArgument` checks `Reach` certificates only | **Open:** exponent view & `solve` modality remain unselected (L391, L448–453) | Separate operational `HReach` from type-directed `Synth` (intro/elim over internal rows of $R, L$) |
| **Recursion / Productivity ($\mu/\nu$)** | **Proven semantically:** `DNode` ideal completion, Scott continuity, `PStream` observational productivity (`FosTotal`) | Raw coalgebraic `omega` (L946–976) without guardedness or `badStream` separation | **Required:** recursive scope allowed without blanket cycle ban; admissibility per modality (L110) | Bridge `HReach` approximations into `DNode` + observational productivity predicate |
| **Computable Evaluator** | **Present:** `evalReachable` + `solveRows` (computable, verified sound/complete) | **Missing in Lean** (`ObservationModel` uses `Classical.choose`); separate `kernel.rs`/`kernel.ts` exist | **Required:** single request-delivery contract (`CapabilityHandler.receive`, L38) | Write computable fuel-bounded `evalHStep` and prove soundness/completeness against `HReach` |

---

## 4. Smallest Higher-Order Extension Closing All Gaps

The minimal unified calculus — already prototyped and typechecked in [`FosAudit.lean#L529-L602`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L529-L602) — merges `FosKernel.Step`'s reflection with `FosCore`/`FosBridge`'s witness indexing, eliminating the separate `Graph` layer entirely:

```mermaid
flowchart LR
  RN["Pure RawNode (unified syntax + workspace + query + closure)"]
  HS["HStep env x out (5 rules: hit, id, chain, rowLeft, rowRight)"]
  W["Witness Tree + Usage Accounting (FosTensor + IsAffine + DownSet)"]
  C["Enclosing Modality / Constraint (Functional vs Relational, Session Scope, Type Synth)"]
  RN --> HS
  HS --> W
  W --> C
```

### The 5 Primitive Step Rules (`HStep : RawNode → RawNode → RawNode → Type`)
1. **`hit`** `(i : Fin (nodeRows env).length)` — direct row match `(out, x) = (nodeRows env)[i]`.
2. **`id`** `(i : Fin (nodeRows env).length)` with `(nodeRows env)[i] = (0, 0)` — unit-gated identity (`1 ⊆ env`).
3. **`chain` (Reflection!)** `(i : Fin (nodeRows env).length)` with `(head, proj) = (nodeRows env)[i]`, `HStep proj x v`, `HStep head v out` — **executes any ordinary `RawNode` as an active workspace, closure, handler, or first-class query**.
4. **`rowLeft` / `rowRight` (Structural Descent!)** — steps inside row `k` of a compound `body : RawNode`, deriving `par` on `rawPair` as a theorem ([`hreach_derives_par`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L554)) and enabling parametric substitution (`Instantiates`).

### What This Immediately Unlocks (Already Verified in `FosAudit.lean`)
- **First-class queries independent of the database:** `rawJoin rel2 rel1 := RawNode.row rel2 rel1` is a pure 1-row `RawNode`. Applying it to two distinct databases (`dbA`, `dbB`) executes `EmployeeDepartment ⋈ DepartmentManager` via `HStep.chain` ([`hstep_first_class_join_A`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L584), [`hstep_first_class_join_B`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L589)).
- **Dynamic nested handler installation:** Nesting a handler node inside an outer node executes both layers via nested `HStep.chain` ([`hstep_nested_handler_install`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L598)).
- **No hardcoded `par` constructor:** `par` on `rawPair` is derived cleanly from two `rowLeft` steps ([`hreach_derives_par`](file://.gemini/antigravity-cli/brain/75afd016-d5ae-4c9a-b7dd-9f86c734f624/scratch/lean/FosAudit.lean#L554)).

### Three Orthogonal Layers Needed Above `HStep` (Not Extra Step Opcodes!)
1. **Computable `evalHStep` + `FosTensor` correspondence:** Fuel-bounded executable evaluator over `RawNode` with `chain` + `rowLeft`/`rowRight`, proving `evalHStep` sound/complete for `HReach` and extending `canonPath_equiv_tensorIter` to nested higher-order witness trees.
2. **Resource & Session Layer (`HStep.uses` + `FosCarry` + linear continuation grants):** Recursive usage counter over `(env, i)` giving `IsAffine`, multiplicative scaling across `chain`, and scoped capability tokens (`rawPair sid state`) for concurrent session isolation and irrevocable closure.
3. **Type-Directed Synthesis (`Synth`, explicitly separate from `HReach`):** Structural intro/elim over internal rows of $R$ and $L$ so `Synth [] (L, R)` recovers the exact extensional inhabitants of $0{\to}1$ (1), $1{\to}2$ (2), $2{\to}2$ (4), and $(2{\to}2){\to}2$ (16), closing the reachability-vs-inhabitation gap without conflating type synthesis with runtime execution.
