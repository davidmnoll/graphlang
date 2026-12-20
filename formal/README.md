# graphlang formalization

Lean 4 (`leanprover/lean4:v4.36.0`, no Mathlib, no other dependencies).

```sh
cd formal && lake build
```

The build has no `sorry`, no added axioms and no `native_decide`. The requirements this
covers, and what is still missing, are in [`../docs/consolidation.md`](../docs/consolidation.md).

## Layout

| Directory | What it is | Origin |
|---|---|---|
| `Graphlang/Kernel` | Nodes as sets of ordered pairs, the five-rule step relation, bisimulation, scoping and binding, certificates, the computable finite core and evaluator, receipts, escrow, quorums | copied from fos |
| `Graphlang/Foundations` | fos's experimental foundations, 21 modules: information order, binary carry, tensor, residuation, multiplicity, totality, representation, the higher-order step relation, resources, quotation, binding depth, correlation, scope identity | copied from the fos session's scratch folder |
| `Graphlang/Store` | Values and schemas, the Merkle store model, loading, certified Datalog fixpoint, lenses and rewrite rules | copied from pudding |
| `Graphlang/Sync` | Text CRDT with its convergence proof | copied from pudding |
| `Graphlang/Mesh` | Streams, grants, hash chains, goals, handlers and scopes, cross-peer queries, modalities, contracts, the shared protocol, and the link to the kernel | written here |

## Mesh modules

| Module | Main results |
|---|---|
| `Stream` | `Producer.bisim_iff_take`: two streams are bisimilar exactly when every finite observation agrees. `Log.pending_append`, `Log.observed_prefix`: subscribe-with-replay loses and repeats nothing, and readers never disagree |
| `Grant` | `attenuate_le`, `relay_le`: delegation and relaying never add a right. `revoke_cascades`, `revocation_monotone`, `authorized_le_base` |
| `Chain` | `accepted_linked`: whatever arrives, what is accepted is one unbroken chain. `admit_idempotent`, `replay_absorbed`: resync is a no-op |
| `Goal` | `linear_once`: a linear goal is discharged at most once. `persistent_idempotent`, `linear_frame` |
| `Handler` | `invoke_ungranted`, `invoke_registered`, `invoke_unhandled`: permission is checked before lookup, a grant reaches exactly the registered handler, a grant alone is not a handler. `shadow_restores`, `invoke_register_other` |
| `Query` | `mem_meshQuery`, `meshQuery_unserved`, `meshQuery_mono`, `meshQuery_perm` |
| `Modality` | `evalIn_local`: evaluating a tree depends only on the modalities that occur in it. `evalIn_flatten`: a boundary between a modality and itself is unobservable |
| `Contract` | `validate_iff`: the checker accepts exactly the values that inhabit an identity-indexed telescope |
| `Protocol` | The envelope and receiver of [`docs/protocol.md`](../docs/protocol.md). `receive_unauthorized`, `delivered_authorized`, `delivered_extends`, `receive_frame`, `receive_idempotent`; `Op.decode_encode`: no two operations share a wire form; `goalsOnly_refuses_proofs` |
| `Handle` | One kind of handle with `step`, `narrow`, `read`, `write` and drop. `Derived.under`, `Derived.le`, `sent_within`: a handle never reaches or authorizes beyond the root it was opened at. `dropped`, `op_by_walking` |
| `Rows` | A node's stored form is its rows sorted with no repeats. `canon_ext`: lists with the same members are stored identically, so written order and repeats cannot be observed. Carry: a repeated row takes the next occurrence key; `keyed_nodup`, `canon_keyed`: the set store keeps every occurrence and agrees with the count |
| `Occurrence` | The occurrence keys of `Rows` are fos's carry addresses: a row occurring `n` times has the addresses `WAddr n`, writing it again is `carryInsertEquiv`, and the addresses determine the count (`addr_iff_count`) |
| `Graph` | The working representation: a finite table from addresses to rows, which may refer to itself. It is a kernel `Coalgebra`. `decode_encode`: writing and reading back loses nothing. `unfold_normalize`: sorting and removing repeats changes the bytes, not the meaning. `omega_row`: a three-entry table presenting a node that contains itself |
| `Types` | fos's `(type, proof)` reading of a row, stated over `Source`. A type is a node read as a sum (dependent pair) or a product (dependent function, tabulated). `Inhabits` is coinductive, so types and terms may contain themselves (`ones_inhabits_stream`). `check_sound`, `select_sound`; `check_iff`, `mem_select_iff`: exact on types of finite depth. Base types (`Reading.base`). `Inhabits.field`, `Inhabits.case`: what a term of a product or sum must contain. `Inhabits.map`: typing is carried along any rows-preserving map. `form` reads an interface off a type |
| `Source` | The single interface: anything that answers "what are the rows here?". Rows-preserving maps (`Hom`), and stepping and walking by key |
| `Sources` | Each representation as a source: the graph table, fos's finite node, fos's experimental `RawNode`, pudding's store. `fnodeToRaw`, `typed_fnode_is_typed_raw`: the two fos nodes agree. `ofModel_append`: appending to the store leaves existing rows alone |
| `View` | Handles on source data. `Derived.reach`: a view stands exactly where its path leads from its root. `typed_step`: stepping by a key the type lists lands on a term of the listed type |
| `Held` | Protocol handles and views are one handle. `handle_step`: stepping a view by a key steps its protocol handle. `fetch_path`: reading through a view is the protocol's fetch. `serve_iff_view`: a peer answers a fetch with exactly what a view derived from the granted root sees |
| `Schema` | pudding's schemas and values as nodes. `matches_inhabits`, `accepts_inhabits`: matching a schema is inhabiting the type |
| `Step` | The five rules once, over any source with a builder. `fstep_iff`, `hstep_iff`, `Step.map`, `fstep_hstep` |
| `Stored` | The row rule in front of the copied code. `setHash_ext`, `setHash_eq_nodeHash`, `setNodeOf_mem_links`, `setNodeOf_hash_eq_setHash` |
| `Ready` | Readiness over `requires`. `Ready` is inductive, so no capability is ready through a cycle (`not_ready_of_self`). `readyWithin` is the runnable version: sound, monotone in depth, complete for some depth |
| `Role` | Roles, attachments and patterns. `mayAsk_iff`, `mayState_iff`: a permission always comes from one of the account's own attachments. `mayAsk_none`, `mayAsk_own`, `mayAsk_mono`, `mayAsk_detached`. `mayAsk_spread`, `mayAsk_spread_none`: a role attached to a group is held by exactly its members. `maySee`: nothing is visible by default; `maySee_of_mayAsk`, `maySee_of_mayState`, `maySee_none`, `views_grant_nothing`. `roleReady_iff` |
| `Effect` | A computation uses capabilities by name and is continued with their answers (`Comp`). A variable is the capability whose handler continues with its value: `bindVar_denote` shows that is substitution. `run_ref`: a name nothing is bound to is a reference error. `bindVar_unused`, `run_closed`. `cell`: writing replaces the value |
| `Data` | JSON with references, written as nodes. `enc_inj`: no two terms are written as the same node. `ref_steps`, `ref_steps_left`, `ref_steps_right`: the kernel's rules take a reference to a bound variable to its value, wherever it sits. `unbound_no_row` |
| `Lease` | Pools and leases. `total_deposit`, `total_reserve`, `total_settle`: nothing is created or lost. `reserve_short`, `settle_once`, `settle_frame`, `release_restores` |
| `Transaction` | Expect-and-write. `run_failed`, `run_written`, `run_untouched`, `no_lost_update`, `run_comm`: independent transactions commute. `put_append`: writes in steps are writes at once. `Change.squash`, `after_squash`, `squash_valid`: commits made in turn, as one |
| `Canon` | A node's one form: its rows' nodes in their forms, sorted, each once. `canon_ext`, `canon_repeat`, `canon_swap`: order and repeats are not part of a node |
| `Cid` | A node's identity is the hash of its rows. `cid_ext`. Text and whole numbers in range can be written as literals, which read back as the same node (`ofLiteral_literal?`) |
| `Read` | The readers and writers of data as nodes, and what a manifest and a pool's value say. `get_obj`, `fields?_obj`, `items?_ofItems`, `enc_obj` |
| `Box` | A box is a node. `decode?_box`: it reads back as written. `whereTo_stay_iff`: whether it stays where it stands is the place theory's boundary policy |
| `Journal` | What a transaction's journal holds, as nodes. `dec_enc`, `dec_owed`: an entry, and what is owed for it, read back as the entry |
| `Compensation` | An abort sorts the journal into what was reversed and what is owed. `unwind_accounts`, `unwind_none`, `repay_once` |
| `Persist` | To persist is a capability: nodes at places. `held_keep_last`: a place holds what was last written to it. `held_keep_untouched` |
| `Unfold` | An experiment: the five rules over references that are only asked for their rows, so a node can be a tree, an entry in a table of shared nodes, a stored node, or a definition with no finite unfolding. `steps_sound`: whatever it finds is a step |
| `Bridge` | `register_conservative`, `reach_after_register`: registering a handler row preserves every existing step |

## Provenance of copied files

Namespaces are still `Fos.*` and `PuddingDB`, so the files can be diffed against their
sources.

- **fos**, `shared/kernel/Fos*.lean`, working tree on top of commit `178513d`.
  `FosDistributed.lean` had uncommitted edits when copied (2026-12-18). `FosKernel` → `Kernel/Core`; the others drop the `Fos` prefix.
- **fos experimental modules**, not in the fos repository: copied on 2026-12-18 from the
  scratch folder of the session working on fos
  (`~/.gemini/antigravity-cli/brain/75afd016-…/scratch/lean/Fos*.lean`). `FosX` → `Foundations/X`.
  That session's notes are copied to `docs/fos-notes/`.
- **pudding**, `pudding-db/PuddingDB/*.lean` and `core/PuddingCore/Text.lean`, commit
  `8a060d2` (these files had no local changes). MIT licence, see `Graphlang/Store/LICENSE.pudding`.

The parts of pudding's store that need C or a crypto library are in [`../engine`](../engine/README.md),
and its document formats are in [`../formats`](../formats/README.md). Accounts, permission proofs and
signing are in [`../accounts`](../accounts/README.md), and the socket service in
[`../server`](../server/README.md). Not copied: `Plugins`.
