# Consolidating fos, pudding and robo1 into graphlang

Status on 2026-12-19. Nothing in fos, pudding or robo1 has been changed. The formalization
is in [`formal/`](../formal/README.md); the obsolete Rust core stub (`rs/`) has been removed
in favor of compiling Lean directly to C and WebAssembly via Emscripten (`wasm/`).

## What the three projects share

All three pass messages about nodes between peers, where a peer acts only through a
capability it has been granted and a handler that is in scope.

| Concept | fos | pudding | robo1 | graphlang before |
|---|---|---|---|---|
| Term | node = set of ordered pairs `(L, R)` | `Value` (str, int, seq, ctor) | JSON body + `{type, id, indices}` | set of pairs |
| Address | sha3 of sorted rows | Merkle hash | path + sha256 `prev` | sparse cid |
| Type | row read as `(type, proof)` | `Schema` matched at query time | manifest schema, indexed contracts | none |
| Capability | request to a handler in scope | `Capability` in the module's type | path glob in a role | `Scopes` |
| Grant | grant/revoke rows from a root | `Limits.narrow`, chained `Grant` | role globs, rotated bearer tokens | `Session` mask |
| Ordering | inbox/outbox chains | commit log, three-way merge | `prev` hash chain | propose/echo |
| Stream | "zero, one or many submissions" | room event log read by cursor | subscribe with replay | channel |
| Linear use | `LinearPolicy`, escrow | none | `Mode.LINEAR` | affine `Lease` |
| Store | pluggable `Persistence` | verified triple store | fact table | none |

The term model is the same in fos and graphlang, so the fos kernel is graphlang's kernel.

## Where each requirement now lives

| Requirement | Module | State |
|---|---|---|
| Nodes, step relation, bisimulation, scoping, certificates | `Kernel/Core` | proved (from fos) |
| Computable evaluator, traces, budgets | `Kernel/Finite`, `Kernel/Semantics` | proved (from fos) |
| Receipts, escrow, quorums, delegation trees with quotas | `Kernel/Distributed` | proved (from fos) |
| Store lenses, codecs | `Kernel/Storage` | proved (from fos) |
| Values, schemas, matching | `Store/Value`, `Store/Correctness` | proved (from pudding) |
| Versions, commits, merge, load | `Store/State*`, `Store/Merge`, `Store/Load` | proved (from pudding) |
| Datalog meaning and solver | `Store/Fixpoint` | proved (from pudding) |
| Text CRDT | `Sync/Text` | proved (from pudding) |
| Streams, replay | `Mesh/Stream` | proved (new) |
| Attenuation, revocation, relaying | `Mesh/Grant` | proved (new) |
| Hash chains, resync | `Mesh/Chain` | proved (new) |
| Goals and proofs, linear and persistent | `Mesh/Goal` | proved (new) |
| Scopes, registration, dispatch | `Mesh/Handler` | proved (new) |
| Query across peers | `Mesh/Query` | proved (new) |
| Modalities, mode preorders, substructural discipline & `ModalStep` | `Mesh/Modality`, `Mesh/ModalSystem` | proved |
| Executable modal function types & `ModalStep` subject reduction | `Mesh/ModalPreservation` | proved (zero `sorry`) |
| Coinductive streams ↔ `Fos.ObservationModel` (`omega`) & productivity | `Mesh/Stream`, `Mesh/StreamObservation` | proved (zero `sorry`) |
| Mesh protocols (grants, chains, streams, groups, modes) as kernel rows | `Mesh/KernelEncoding` | proved (zero `sorry`) |
| Linear & modal dependent types | `Mesh/Linear`, `Mesh/ModalDependent` | proved |
| Typed effect handlers & checked continuations | `Mesh/TypedHandler` | proved; wired into `server/` via `DepCheck` |
| First-class groups, generalized quorums & client/server groups | `Mesh/Group`, `server/GraphlangServer/Cluster` | proved; 2-phase quorum replication + cross-instance `sub/` fanout running |
| Unified lenses & storage-as-`Source` (`Kernel/Storage` ↔ `Store/Lens` ↔ `Store/Model`) | `Mesh/UnifiedStorage` | proved |
| Identity-indexed contracts ↔ modal dependent types | `Mesh/Contract`, `Mesh/ContractBridge` | proved; unified into `DepCheck` (`MDep.check`) in `server/` |
| Handles: one kind, reach and drop | `Mesh/Handle` | proved (new) |
| Shared protocol: envelope, receiver, path conventions | `Mesh/Protocol` | proved (new); wire format in [`protocol.md`](./protocol.md) |

## The store

graphlang is the store. Pudding's store was the most developed of the three and has the
same shape as the kernel underneath (a node is a list of pairs of links), so its engine is
now [`engine/`](../engine/README.md) and its proofs are `formal/Graphlang/Store`. The store
is optional: it is the default thing serving `store/`, `commit/`, `sub/` and `node/`, and
an instance can attach something else there or nothing. Documents read through a parser and
printer are a second backend ([`formats/`](../formats/README.md)). PostgreSQL is planned as
a capability module and not started. The evaluator alone is also built as WebAssembly
([`wasm/`](../wasm/README.md)).

Three things to settle:

- **Rows are a sorted set (decided 2026-12-18).** Written order and repeats are not kept;
  `Mesh/Rows` states this and proves `canon_ext`. It agrees with the kernel's `Core.ext` and
  with fos's design ("Identical rows deduplicate"). Where a count matters, each
  occurrence is written with a key and a repeat carries to the next free key, as fos does;
  `Mesh/Rows` proves the keyed rows are distinct and that the set store then agrees with
  the count (`canon_keyed`). fos's carry module (`Foundations/Carry`) gives the key its
  shape: `n` copies have the bit-path addresses `WAddr n`, and one more copy is a binary
  carry. `Mesh/Occurrence` ties the two together.
  The on-disk engine (`engine/GraphlangEngine/Log.lean`, `Log.putNode`) now writes through
  `Mesh/Stored.setNodeOf`, collapsing exact duplicate `(Stored × Stored)` rows while
  proving collision safety (`setNodeOf_mem_links`) and matching `setHash` under
  collision-free hashing (`setNodeOf_hash_eq_setHash`).
- **Sidecar metadata collapsed into atomic store commits (2026-12-19).** `.graphlang/chains.json`,
  `.graphlang/delegations.json`, and `.graphlang/transactions.json` are no longer written.
  Main-store commits (`commit/`, `cap/transaction`, `cap/transaction/close`, durable variable/pool
  writes) atomically bundle the updated `graphlang.chains` head in the same `Repo.commit` via
  `History.publish` `extraMoves`, closing the crash-before-persist double-execution window.
  Non-head-advancing metadata (`graphlang.delegations`, `graphlang.transactions`, and chain heads
  for non-committing durable messages) is committed to an internal sorted-set Merkle store
  (`.pudding/meta`), with read-only fallback for legacy `.graphlang/*.json` files.
- **Live capabilities queryable alongside stored scopes (2026-12-19).** `store/<scope>` queries
  (`type`, `sql`, `datalog`) accept `"includeLive": true` to project visible live session
  capabilities into `Capability.mk` values via `View.extend` (so a single Datalog/SQL query can
  join stored routing rules with live connected sessions). `store/<scope>` also supports
  `language: "facts"` and `language: "pointers"` with `"includeLive": true`.
- **Multi-instance quorum replication & cross-instance subscriptions (2026-12-19).**
  `server/GraphlangServer/Cluster.lean` and `Node.lean` (`cap/replicate`) wire `Mesh/Group`'s
  threshold quorum policy (`GRAPHLANG_PEERS`, `GRAPHLANG_QUORUM`, `GRAPHLANG_CLUSTER_SECRET`)
  into a 2-phase `prepare` → atomic local commit → `apply` protocol with startup `catchup`.
  - Incoming replicated commits immediately fan out to live `sub/<scope>` and
    `sub/manifest/<prefix>` subscribers on every replica.
  - Replicated commits bundle `graphlang.chains` heads, so payment/deposit retries after a hard
    leader crash (`SIGKILL`) are absorbed as `Duplicate` on failover replicas.
  - Cross-replica pool/variable mutations verify canonical `expectFacts` under atomic `replTurn`
    locks held until `inst.facts` updates, verified under multi-customer concurrent booking races
    and minority partition `no_quorum` tests (`drivers/python/test_cluster_and_pools.py`).
- **Two store interfaces and two lens definitions (joined 2026-12-19).** `Mesh/UnifiedStorage`
  embeds `Kernel/Storage.LawfulLens` functorially into `Store/Lens.Lens` (`toPuddingLens_id`,
  `toPuddingLens_comp`), lifts any `Kernel/Storage.GraphStore` snapshot to `Mesh/Source`
  (`graphStoreSource`), proves both `GraphStore` writes and `PuddingDB.Log.Model` appends
  preserve all existing `Source.Inhabits` typings, and connects `Model.Good` node hashes to
  `Mesh/Stored.setHash`.
- **Consensus and groups (joined 2026-12-19).** `Mesh/Group` states groups as `Source` nodes
  and proves one generalized threshold quorum theorem (`group_quorum_agreement`), deriving
  singleton authority (`n = 1, k = 1`), pudding unanimity (`k = n`, `unanimity_agreement`),
  CFT majority (`2k > n`), and BFT supermajority (`n = 3f + 1, k = 2f + 1`) as corollaries.
  Client/server is modeled as an asymmetric 2-role group (`clientServerGroup`) whose server
  role can be upgraded to a replicated cluster without changing any client's permissions
  (`upgrade_server_to_cluster_preserves_clients`).

## The three ways an application integrates

1. **As a library and database.** The application asks; any peer that serves it may answer.
   `Mesh/Query` gives the cross-peer rule, `Store` gives what one store answers.
2. **With its own capabilities.** The application registers handlers; requests reach them
   only with a grant. `Mesh/Handler` and `Mesh/Grant`; `Mesh/Bridge` shows registering is a
   conservative extension of a kernel scope.
3. **As a modality.** The application evaluates marked subtrees of a shared tree.
   `Mesh/Modality` shows this is local: supplying or replacing one evaluator cannot change
   how any other part of the tree is evaluated.

How each application would use these is in [`integration.md`](./integration.md).

## What is not done

**The new layer is not yet stated over kernel nodes.** `Mesh` modules are proved over
abstract types and lists. Only `Bridge` touches the kernel. Stating streams, grants, chains
and modalities as kernel rows, and proving those encodings agree with the models here, is
the main remaining formal work.

**Nothing coinductive existed to reuse beyond the fos observation model.** pudding and
robo1 have no stream types; robo1 rejects loops at publication. `Mesh/Stream` is new. It is
not yet connected to `ObservationModel` (`omega`), and fos's productivity/guardedness
notions were not in its repository.

**Dependent types are identities, not a type theory.** `Mesh/Contract` covers robo1's
indexed nominal types. fos has not chosen its type formers, so there is no general
dependent calculus here either.

**Missing from the formalization:**

- robo1 workflow graphs: the `check` abstract interpreter, the `Run` state machine with
  cancellation and reconciliation, invalidation of values whose index was rebound,
  recursive readiness over `requires`.
- robo1 leases with expiry, and the rule that local safety stops hold without the executor.
- pudding permission proofs scoped to one reading (`Current σ`), capability-typed plugin
  modules, signatures, and the planned label model.
- pudding's mesh (leases, groups, replication) and fos's three delivery paths, which exist
  only as Python and TypeScript.
- Backpressure beyond pull-on-demand, and bounded buffers.
- The gaps fos lists for its own kernel: `Core.ext` removes duplicate rows while `FNode`
  keeps them, no linear layer in the kernel, session fidelity, the infinite/productive bridge.

## The basis

**One interface (decided 2026-12-18).** A node is anything that answers "what are the rows
here?". That is `Mesh/Source`, and it is a kernel `Coalgebra`. Nothing pins nodes to finite
trees; what is finite is the table that gets written to bytes (`Mesh/Graph`).

**Every representation is an instance** (`Mesh/Sources`): the graph table, fos's finite
node, fos's experimental `RawNode`, and pudding's store. fos's two nodes are shown to agree
by a rows-preserving map.

**Defined once over the interface:**

- Rows are a set; a repeat is kept apart by a carry address (`Mesh/Rows`, `Mesh/Occurrence`).
- Types: fos's `(type, proof)` reading, sums and products by key, base types, coinductive
  typing, a checker that is sound everywhere and exact on types of finite depth, query by
  type, and an interface read off a type (`Mesh/Types`).
- Typing is carried along any rows-preserving map, so the representations cannot disagree
  about what inhabits what.

**Joined (2026-12-18):**

1. *One handle.* Protocol paths are a reserved tag followed by the data's own keys
   (`Seg`, `Mesh/Protocol`). The keys a view has walked are the path of its protocol
   handle; a peer answers a fetch with exactly what a view derived from the granted root
   sees (`Mesh/Held`).
2. *Commits.* A commit is an extension of the source: earlier walks and earlier typings
   survive it. Shown of pudding's `makeCommit`. A commit is itself a node, with its version
   and its predecessor one keyed step away, so history is walked with the same handle
   (`Mesh/Commit`). pudding edges are read as rows `(child, name)` so the name is the key.
3. *Schemas are types.* pudding's `Schema` and values are read as nodes of one source and
   whatever `Schema.accepts` accepts is a term of the type (`Mesh/Schema`). Sequences need
   nothing new: a sequence type is a type that contains itself.
4. *One grant model.* pudding's `Limits` is a caveat on a mesh token and narrowing limits
   is attenuating twice (`accounts/GraphlangAccounts/Tokens`).
5. *One step relation.* The five rules stated once over any source that can build nodes;
   `FStep` and `HStep` are each exactly it, and every `FStep` is an `HStep` (`Mesh/Step`).
6. *The row rule in front of the copied code.* `setStore` in front of any fos backend,
   `setHash` for pudding nodes, equal to pudding's hash when no pair repeats
   (`Mesh/Stored`).

**Running (2026-12-18):** `graphlang-node` (`server/`) speaks the protocol over the engine
through the proved receiver, and `drivers/python` drives it through handles. Sessions
(log in, register, who am I, log out), queries, commits, fetches, subscriptions,
capabilities served by one connection and invoked from another (with linear and read-only
modes, `requires` and readiness), roles with grants, exports and obligations (held by an account or by one of pudding's
groups), variables as capabilities bound with the instance as handler (unbound names are reference errors), visibility limited to what an account may
use or has been shown, and narrowed tokens all run
and are tested end to end, as is a fact table with the shape of robo1's `persist_fact` /
`load_facts` hooks. Chains for state-changing messages are on disk. `docs/protocol.md`
section 12 lists what is implemented and what is not.

**Also running:** evaluation of terms by fos's evaluator among visible variables, with
handler-bound capabilities asked and the evaluation continued with their answers;
manifest contracts; pools and leases; signed delegation chains with revocation;
subscription replay from a cursor.

**Drivers and transports:** Python, TypeScript (Node and browsers, WebCrypto) and Rust
drivers, each tested against a real instance; the instance takes TCP and WebSocket on one
port.

**Transactions and modules:** one-shot and open transactions (nesting, squashed into one
commit on close); the file formats run as a separate capability module, built on a Lean
protocol client that other modules can use.

Open transactions are persisted lines of real commits, read like any version, closed as a
merge request with conflicts held until resolved. A directory of documents is kept in step
with a scope by a second module (`graphlang-files-module`).

The evaluator is built as WebAssembly by `wasm/build.sh` and checked against the native one
case by case (`wasm/test.sh`); it has been run in Node, not yet in a browser.

**Not built:** a PostgreSQL module (to be a capability module like the formats).

**Still open:**

- *Function types.* A product is a function tabulated by key. There is no type for a node
  that is run by the five rules, so nothing says a step preserves a type. Binders and
  equality types are also absent. These are design decisions, not joins.
- *One direction only* for schemas: typing accepts records with extra fields, `Matches`
  does not.
- *The engine* reads rows the way `Source.ofModel` does (`engine/GraphlangEngine/Rows`),
  but nothing proves the log on disk agrees with the model, and it still hashes with
  `nodeOf` (repeats kept). The instance fixes `opName`, the mapping from protocol tags to
  the account authority's operation names.
- *Merge* is pudding's own theorem about its `State`; it is about the same store but is
  not restated over `Source`.
- The reading of a type (sum, product, base) is chosen outside the node, as fos's design
  says. It is not rows in the graph.

**Housekeeping:** copied files keep the `Fos` and `PuddingDB` namespaces. `prove/` is the
older experimental Lean project (Lean 4.23, Mathlib) and is untouched.

## Suggested order from here

1. Restate `Mesh` over kernel nodes and prove agreement with the current models.
2. Formalize robo1's `Run` state machine and leases; they are the largest requirement with
   no counterpart yet.
3. Bring pudding's permission proofs across once their dependencies are separated.
4. Use the Lean → C → Emscripten WebAssembly build (`wasm/`) as the portable runtime first;
   only introduce a separate Rust implementation later if lower-level runtime control is needed.
5. Only then start moving the applications.
