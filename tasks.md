# Tasks

Status as of 2026-12-28. Branch `dev` (based on `5ffee08`, with uncommitted live-subscription,
draft-recovery, and pure-stream cache changes summarized in `current_state.md`).
Leave `sortlearn/` untracked and `/Users/dmn/main/fos` untouched.

## Active Roadmap: Unified Durable Execution & Consolidation

Unify long-running queries, live subscriptions (`depend`), cron schedules, disconnected
session callbacks, delegated services, and effect/transaction compensation onto **one durable
continuation frontier**, following `AGENTS.md` (consolidate in place, no new modules, keep
semantics on the graph and host primitives minimal).

### Guiding Semantics

- **One durable frontier:** every running or suspended process is a graph frame
  `((continuation, application), origin)` with a delivered prefix cursor and optional linear
  debit (`stock`/`take`/`spent` CAS), extending `Native.lean`'s `cron.log` runner.
- **`(StateDiff, EventLog)` as `(Type, Proof)`:** mutable-relation observations carry the
  net state diff `Δ` on the left (type/summary) and the causal rewrite log `L` on the right
  (proof/witness). Because rows are lazy cursors, UI/state consumers read only `Δ` while
  audit/replay consumers stream `L`.
- **Sessions as durable mailboxes + transient capability presence:** disconnecting withdraws
  presence for device-local capabilities without killing durable work. Pure steps and steps
  using online delegated capabilities keep churning; steps requiring an offline session
  capability park in that session's durable mailbox and drain on reconnect.
- **Linear claim → ack by default:** parked side-effecting callbacks use a linear claim and
  explicit receipt/ack so disconnect-between-claim-and-ack surfaces an `uncertain`
  reconciliation node rather than silently double-executing. Callbacks that want at-least-once
  semantics simply ack first and perform their effect offline.
- **Grants as required args → proof-carrying revocation errors → transaction unwind:**
  grants are threaded down the call stack as explicit required arguments. Revocation produces
  a first-class graph error node (`{kind: "grant_revoked", grant, revokedAt, revokedBy,
  revocationProof, frame}`) as early in the stack as the grant is required, emitting on the
  frame's `error` port to cancel sibling frames and enqueue reversion tasks into the same
  durable frontier.

---

### Phase 1 — Durable Frontier, `(Δ, L)` Observations & Disconnected Session Mailboxes
- [x] **Frontier & mailbox API** (`wasm/graphlang-wasm.mjs` + `formal/Native.lean`):
  - Represent durable suspended continuations in a shared graph frontier (`g.frontier()`)
    keyed by target capability/session principal, supporting:
    - pure & online-delegated branches continuing to churn while the session is disconnected,
    - `clock` capability (`after` / `at` / schedule) parking until `unixMs ≥ target` and firing once,
    - offline session callbacks parking in the session's durable mailbox instead of being
      dropped on disconnect (ephemeral frames still drop),
    - linear `claim` → `ack` delivery on reconnect (with explicit `uncertain` surfacing if a
      session drops mid-callback, `reconcile`, and opt-in ack-first support).
- [x] **`(StateDiff, EventLog)` observation pair:**
  - Exposed `(diff, proof)` = `(Δ, L)` via `g.observeDelta(...)` and `g.depend(..., {coalesce: true})`
    so a reconnecting consumer can read only the net diff `Δ` (additions/withdrawals, cancelling
    transient churn) or lazily walk the causal proof chain `L` of intermediate versions/events.
- [x] **Regression tests (`wasm/tests/test_wasm.mjs` & `wasm/test.sh`):**
  - Session disconnects while a workflow has both a delegated online service step and a
    session-local callback step → delegated step completes immediately while session callback
    parks in the mailbox, then fires on reconnect (surviving store close/reopen).
  - Scheduled callback (`clock` capability) fires at target time and parks if the session is
    offline until reconnect.
  - Crash/disconnect between callback claim and ack surfaces `uncertain` (no silent double
    execution); ack-first callback runs fire-and-forget.
  - Reconnecting to a mutated relation exposes both net `Δ` (left/type) and causal `L`
    (right/proof).

### Phase 2 — Required-Arg Grants, `grant_revoked` Graph Nodes & Transaction Unwind
- [x] **Required-arg grant checking & early stack propagation** (`formal/Native.lean`,
  `wasm/graphlang-wasm.mjs`):
  - Thread grant requirements explicitly through frame arguments (`grants`) and check revocation
    early at frame boundaries (both in `Native.lean` `cron` step and `g.frontier()`).
  - Produce first-class proof-carrying `grant_revoked` graph error nodes (`kind: "grant_revoked"`,
    `grant`, `revokedAt`, `revokedBy`, `revocationProof`, `frame`) on the frame's `error` port.
- [x] **Frontier-driven transaction unwind:**
  - Transaction cancellation on `grant_revoked` cancels parked sibling frames and enqueues
    reverse-order durable `revert` tasks into the same frontier (surviving store reopen until
    the reversal service is online).
- [x] **Regression tests:**
  - Parent invokes a workflow with a required grant; revoking the grant before a child step
    runs emits a `grant_revoked` error node (with `revokedAt`, `revokedBy`, proof), cancels
    unstarted sibling work, and creates/runs durable reversion tasks for already-completed effects.

### Phase 3 — Simplify `dispatchCore` Primitives & Unify Prefix Memoization
- [x] **Unify pure prefix memoization** (`formal/Native.lean`, `wasm/graphlang-wasm.mjs`):
  - Aligned WASM's pure query cache (`evaluate`) with `Native.lean`'s incremental prefix
    semantics (`{ prefix: WeakRef, exhausted, dependencies }`) so partial and exhausted streams
    share one cache semantics while preserving disk-damage invalidation.
- [x] **Consolidate `dispatchCore` handlers** (`formal/GraphlangWasm.lean`):
  - Consolidated `dispatchCore` onto 5 orthogonal primitives (`evaluate`/`bindFrame`,
    `projectRows` unifying `image`/`converse`/`observe`, `scan`/`walk`/`focus`,
    `each`, and `evalApply`/`collect`/`bindStream`), factored shared `optFibre`/`reqFibre`/
    `emitEach`/`StackFrame` and `storage` `decodePaged` helpers (shrinking `graphlang.wasm`
    by 22.5 KB while keeping `stdlib.rows` ABI and all tests green), and added an end-to-end
    native `cron` `grant_revoked` + `error`-port routing test in `wasm/test.sh`.

---

## Further Down the List

### 0. Native Lean on-graph auth & future `@vault` secret-confinement modality
- [x] **Native Lean `Store.Directory` library & CLI** (`formal/Graphlang.lean`, `formal/Native.lean`):
  - Added `Store.directoryAuth` (`register`, `login`, `issue`, `addClient`, `authenticate`,
    `revoke`, `rotatePassword`, `deleteAccount`, `createApp`, `grantApp`, `revokeApp`,
    `hasMembership`) calling Graphlang's existing on-graph `stdlib.directory` programs directly
    from native Lean, using native `graphlang_sha256` + OpenSSL `ARGON2ID` (`m=19456, t=2, p=1`)
    and `gl1.` bearer credentials—byte-for-byte compatible with `wasm/graphlang-wasm.mjs` and
    requiring zero Node/WASM/npm dependencies in native Lean servers like Pudding.
  - Verified native lifecycle and cross-runtime native-Lean ↔ JS/WASM `authenticate` interop
    in `wasm/test.sh` and `wasm/tests/test_wasm.mjs`.
- [ ] **Confinement (`@vault`) modality for on-graph secrets:**
  - Model secrets as a separate imported Graphlang DB carrying a spatial/confinement modality
    that keeps secret nodes pinned to the local vault store (never copied/replicated into the
    main DB) while still invoking native fast-crypto capabilities (`sha256`, `argon2id`,
    `sign`/`verify`) on demand.

### 1. Structural embeddings & proximity queries (`sortlearn/`)
- [x] **Zero-float Haar / Walsh-Hadamard structural DAG embeddings & k-NN proximity**
  (`formal/GraphlangWasm.lean`, `formal/Native.lean`, `wasm/graphlang-wasm.mjs`):
  - Implemented deterministic zero-float 64-dim Walsh-Hadamard (`H_64 / 8`) + discrete
    Clifford/Haar right-rotor bottom-up DAG embeddings (`embedNode`, `sig64`, `lcp64`,
    `hamming64`, `cosinePermille`, `rankNear`) in Lean, compiled to both native CLI
    (`embed`, `near`) and WASM (`g.embed`, `g.near`).
  - Cached lazily by node CID in an ordinary graph scope (`graphlang.embeddings`) so
    shared subgraphs are never re-traversed and cached embeddings persist across store
    close/reopen; supports progressive Matryoshka `minLcp` / `maxHamming` filtering and
    exact integer cosine reranking.
  - Verified byte-for-byte native/WASM parity, polarity asymmetry `(A, B) ≠ (B, A)`,
    key-value binding sensitivity, subtree cache reuse, and progressive k-NN locality
    in `wasm/tests/test_wasm.mjs` and `wasm/test.sh`.
- [ ] **Optional next step**: Quotient-DAG learned/conflict-grown Haar basis refinement
  (`sortlearn/QuotDAG`) and persistent prefix-trie index over `sig64` for sub-linear
  approximate k-NN over large graphs.

### 2. First real application: Robo1 station routing, bounded FIFO / WebRTC streams, then bookings and wallets
- [x] **Bounded FIFO continuation, async on-graph transducers & zero-copy WebRTC adapter**
  (`wasm/graphlang-wasm.mjs`, `wasm/tests/test_wasm.mjs`):
  - Added `g.fifo({ capacity, overflow, durable, branch, transducer })` representing a fixed-length
    FIFO queue as an ordinary graph continuation node (`capacity`, `len`, `dropped`, `overflow`,
    `items`), supporting `dropOldest`, `dropNewest`, `dropNonKeyframe`, and `backpressure`,
    asynchronous on-graph transducer evaluation (`evaluate(txProgram, itemNode)` for 0/1/N outputs),
    durable reopen persistence, `bridgeToFrontier`, and an `@ephemeral` zero-copy payload pool
    bounded strictly by `capacity`.
  - Added `g.webrtc(fifo)` with `bindDataChannel` (`RTCDataChannel` inbound/outbound) and
    `bindEncodedTrack` (WebRTC Insertable Streams `ReadableStream`/`WritableStream` + `pushFrame`
    for `RTCEncodedVideoFrame`/`AudioFrame`), keeping raw media buffers zero-copy off `graph.pack`
    while routing tiny descriptor nodes on-graph.
- [ ] **Fast `@ephemeral` content addressing** (non-crypto hash-consed arena / `LtHash`-style
  $O(1)$ incremental set hash promoting to SHA-256 `GLDATA02` only at persistence/network boundaries)
  for high-rate on-graph transducers.
- [ ] Persist Robo1 station routing rules in Graphlang; watch live session capabilities and drive
  WebRTC track/data-channel routing on join, leave, and restart; then graduate to tasks,
  votes, bookings, and wallets.

### 3. Formal work & semantics research
- [ ] Revisit the semantics of a single row `(L, R)`. Both sides are nodes. In context, the
  same shape may read as `(type, term)`, `(constructor, arguments)`, `(capability, payload)`,
  `(function, input)`, `(value, key)`, or `(StateDiff, EventLog)`. Work out which readings
  preserve composition and witnesses, and give counterexamples where they differ. Compare
  `∑ |L|^|R|` with polynomial positions and directions in **Poly**, and check how dependent
  lens forward/backward maps relate to evaluation and updates.
  - [Algebraic Databases in Lean — blueprint](https://doomdagadiggiedahdah.github.io/algebraic-databases-lean/blueprint/)
  - [Joseph Goguen — Algebraic Semiotics](https://cseweb.ucsd.edu/~goguen/projs/semio.html)
  - [Theory and Applications of Categories, vol. 44, no. 15 (PDF)](http://www.tac.mta.ca/tac/volumes/44/15/44-15.pdf)
  - [Dynamical Systems as Dependent Lenses](https://www.cambridge.org/core/books/abs/polynomial-functors/dynamical-systems-as-dependent-lenses/24663EBEC98AEC0E44A4BF7EA9644712)
  - [Arithmetic tensor geometry](https://arxiv.org/html/2612.21913)
  - [Computing with Geometry](https://spacechimplives.github.io/#/blog/computing-with-geometry)
- [ ] Formalize replicated group decisions. The group's current root defines the on-graph
  consensus processes that authorize its successors, including changes to membership and to
  the consensus processes themselves. Record which root authorized each transition.
  - Leslie Lamport, [Generalized Consensus and Paxos](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/tr-2005-33.pdf)
  - Howard & Mortier, [A Generalised Solution to Distributed Consensus](https://arxiv.org/abs/1902.06776) (2019) and [Relaxed Paxos](https://arxiv.org/abs/2203.03058) (2022)
- [ ] Formalize Robo1's `Run` workflow state machine (cancellation, reconciliation, lease
  expiry, local safety stops).
- [ ] End-to-end refinement proofs connecting the on-disk `GLDATA02` pack store and the
  durable frontier to the Lean kernel.
