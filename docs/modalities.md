# Modalities in graphlang

This says what the modalities are meant to be and to guarantee. It is the intent the code
is held to, not a description of the code; where the two differ, the last section says so.

A modality is a way of reading a node that restricts what may be done with it. Graphlang
has several, and they are meant to be independent: any combination is a mode, a program
may mix them freely, and no modality needs its own syntax or reserved tags. Each is one
axis of a product of mode theories (`formal/Graphlang/Mesh/ModalSystem.lean`), and a
boundary between modes is written as a box.

| Axis | Values | What it restricts |
|---|---|---|
| Resource | `linear`, `affine`, `relevant`, `unrestricted` | How many times a variable, capability or held amount is used |
| Evaluation | `opaque` ⊑ `structural` ⊑ `workspace` | How far into a node evaluation reaches |
| Place | `mobile`, at a place, a quorum | Where something is valid, and so where it runs |
| Type | contracts and dependent types | What a handler may be given and may answer |
| Lifetime | durable, bound to a connection | Whether a binding outlives whoever stated it |

## 1. Resource

A linear thing is used exactly once, an affine thing at most once, a relevant thing at
least once. The intent is that these are checked before anything irreversible happens: a
term that would use a linear capability twice, or not at all, is refused before its
handler is asked.

- A handler whose manifest says `mode: "linear"` answers each invocation exactly once.
- A term may name paths as `linear` or `affine` for one evaluation.
- What a pool holds under a lease is settled exactly once, by consuming or releasing it.
  Nothing is created or lost: balance, held and spent always add up to what was deposited.
- An unrestricted box cannot capture something linear from outside it; a closed linear
  box uses up everything linear it owns and gives back an ordinary value.

## 2. Evaluation

`opaque` matches a node whole and looks nothing up inside it. `structural` reduces inside
rows. `workspace` runs rules. A box may narrow the mode it sits in and never widen it, so
data marked opaque stays as written however it is embedded.

## 3. Place

Something is `mobile` if it is valid everywhere: plain data, and computation over plain
data. Something is at a place if only that place holds it: whatever a connection to that
instance answers for. A quorum value is what `k` replicas agree on.

- What is mobile may be used anywhere, including where there is no instance at all (the
  WebAssembly build), and is the only thing that crosses between places.
- What is at a place is used only there. To use it from elsewhere, the computation goes to
  it: a box at that place is sent there as a term and its value, which is mobile, comes
  back. Nothing is reached across places by accident.
- A route reaches a place through others, one hop at a time, so the asker need only
  reach the first. A route is a list of place names (`{"at": ["A", "B", "C"]}`); a name is
  never taken apart, so it may contain any characters.
- A quorum box is evaluated by every replica and has a value only if `k` agree. It can
  use nothing that a single place holds.
- Inside a mobile box, only mobile boxes.
- A place is a name, not an address. Where a place is and how it is reached is the
  cluster's business, and the same program runs when places are processes on one machine
  or machines on a network.
- The asker's authority travels with the computation and is not widened by travelling: a
  box at another place may do there only what the asker's token admits.

```python
node1.eval_modal({
    "portable": graphlang.box(graphlang.ref("ada", "shared_tag"), place="mobile"),
    "sensor":   graphlang.box(graphlang.ref("ada", "node2_sensor"), place={"at": "node2"}),
    "agreed":   graphlang.box(graphlang.ref("ada", "shared_tag"), place={"quorum": 2}),
}, mode="structural")
```

## 4. Type

A manifest's `inputs` and `outcomes` are telescopes: later fields may depend on earlier
ones. Arguments that do not inhabit the inputs never reach the handler; an answer that
does not inhabit the outcomes never reaches the asker or a continuation. `outcomeType` and
`expectedType` do the same with dependent modal types (`Mesh/ModalDependent`).

## 5. Lifetime

A variable is bound with the instance as its handler: it is durable, survives restarts and
is replicated. A capability a connection answers for lasts as long as the connection.
Durable state changes only with the agreement of a quorum of replicas, and a minority
changes nothing.

## 6. Transactions and effects

A transaction is meant to cover everything done in it, not only what it writes to the
store. Inside one:

- **Writes** to the store and to variables are seen only inside it until it closes, and
  then become one commit, or none.
- **Held amounts** are linear. A lease reserved in a transaction holds the amount for
  everyone at once, and is settled exactly once: the transaction says, once, whether it is
  to be consumed or released, a close does that, and an abort releases it. A transaction
  cannot close without saying.
- **Effects** on the outside world cannot be taken back by forgetting them, so they are
  reversed. A capability's manifest names the capability that reverses it (`undo`). An
  effect asked for in a transaction is journaled before its handler hears of it. If the
  transaction aborts, each effect is reversed, newest first, by asking its `undo` with the
  effect as journaled.
- **What cannot be reversed is owed.** If nothing answers at the `undo`, or it refuses or
  fails, or the effect names none, the reversal is declared as a capability with no
  handler, under the asker's name, holding the effect. It is durable and visible like any
  capability. It is discharged, once, when its `undo` succeeds: when asked to, or when the
  `undo` capability next appears. No journaled effect is ever simply dropped: after an
  abort each is either undone or owed (`Mesh/Compensation`, `unwind_accounts`).
- An effect and its reversal carry the same goal id. A handler must treat a goal it has
  seen as already done, since after a failure the instance asks again.
- An effect whose handler refused did not happen. One whose handler went away without
  answering may have happened, and is reversed.

A payment is the case this is built for. The buyer's funds are a pool; the provider is two
capabilities, `charge` with `undo: refund`.

```python
with node.begin() as tx:                      # aborts if the block raises
    lease = tx.reserve(wallet, 30)            # held now, linear
    tx.invoke(charge, {"order": "o1", "amount": 30})
    tx.consume(wallet, lease)                 # spent when it closes
```

If the block raises after the charge, the lease goes back to the wallet and `refund` is
asked with the charge. If the provider is down, `cap/<login>/owed/<goal>` holds the charge
until `refund` is back, and is then discharged without anyone asking.

## 7. One language, several places to run

The kernel, the modalities and their proofs are Lean (`formal/`). The store (`engine/`),
the instance and cluster (`server/`) and the standalone evaluator (`wasm/`) are Lean too
and use the proved definitions directly where they can. The drivers (`drivers/`) only
speak the protocol; no rule of the language lives in a driver. From Lean a program may
connect to an instance as a client or embed the engine against a local store.

## 8. Where the code is short of this

Kept current; remove an item when it is no longer true.

- **Place is only partly connected to the proofs.** A box is a node (`Mesh/Box`, read
  back as written by `decode?_box`), and whether it stays where it stands is decided by the
  place theory's own boundary policy (`whereTo_stay_iff`). A box that does not stay is
  sent to its place; the theory says nothing about the sending, the answer, or agreement
  among replicas, and nothing is proved of the instance's loop that asks handlers and
  evaluates again.
- **A quorum box is agreement on a value, not on the state it was read from.** Each
  replica evaluates against whatever it has; nothing ties the `k` answers to one version.
- **Places are ports on one machine.** Instances listen on, and connect to, the loopback
  address only, and are found by port.
- **What crosses the wire is still read as it came, in places.** Everything kept is
  nodes, and so is everything read from what is kept. The body of a message is JSON, and
  the instance reads it by key to find out what is asked: which operation, which
  transaction, which arguments. The arguments themselves are made nodes before they are
  checked against a contract or given to a pool.
- **That the graph does what `Mesh/Persist` says is tested, not proved.** A node is stored
  as its rows, each a pair of references, under the hash of those rows, which is its
  identity (`Mesh/Cid`). Strings and 64-bit integers are stored as packed literal records
  keeping their exact `Mesh/Cid` identity (`Cid.atomCid_literal?`, `cidStr_eq_fast`) and
  unfold lazily to canonical rows on demand (`Graph.asNodes`). How a commit merges is
  proved over the model (`merge_held`, `merge_frame`), and the store runs that same
  decision for each place; but that the store's reads and writes are the model's is not
  proved. The faster code it runs for its proved definitions is proved equal to them
  (`canon_eq_canonFast`, `dedupExactEdges_eq_fast`, `cidStr_eq_fast`, `cidInt_eq_fast`).
- **Scopes are trie-sharded; queries still scan scopes.** Large scopes (> 16 entries)
  automatically shard into a radix-16 hash trie of ordinary nodes (`Graph.trieSet`,
  `Graph.trieGet`, `Graph.trieDiff`), giving $O(\log_{16} N)$ point reads, 1-key commits,
  walks, and commit diffs. Packed literals cut a 70,000-character string from 3.4 MB to
  ~84 KB on disk while preserving exact `Mesh/Cid` identity.
- **The account authority's passwords are beside the graph.** Accounts, sessions, grants
  and groups are nodes in a graph of their own; password verifiers and signing keys are a
  JSON file, readable only by the owner. The graph keeps every version, and an old
  verifier or key must not be kept, so they need a place that forgets; there is none yet.
- **The query languages read records, not nodes.** Types, SQL, Datalog and translation
  rules (`Store/Value`, `Store/Rule`, `Store/Fixpoint`, `GraphlangEngine/View`) run on
  records read from the nodes a caller may see, made again for each query. The earlier
  store's versions, trees and stored values are gone.
- **Evaluation runs lazily over hash-consed references (`Mesh/Unfold.evalModal`), while
  facts still load as `FNode`s at startup.** `Eval.evaluateLazy` (used by `Judge`,
  `graphlang-node`, and `graphlang.wasm`) runs the proved `Mesh/Unfold.evalModal`
  (`modalSteps_sound`, `upperOk_prefix`) with demand-driven variable filtering
  (`reachableBound`) and $O(1)$ opaque scalar handles so untouched variables and large
  strings (e.g. 70 KB) are never unfolded during evaluation, while preserving full
  `opaque`/`structural`/`workspace`, coherence, and exact linear/affine enforcement.
  `Mesh/Unfold` also supports stepping directly over disk `Stored` handles (`Graph.asNodes`)
  and checking kernel equality certificates (`replay_sound`).
- **A transaction is one instance's.** Its writes, journal and leases' intentions are not
  replicated, a box that leaves the place inside one is refused, and so is an effect
  reached from inside any box. Effects reached by plain evaluation are journaled.
- **A lease reserved in a transaction can be settled from outside it.**
- **Reversal is tried once at abort** and again only when asked or when the `undo`
  capability is next stated on the instance that holds the obligation. There is no timer.
- **Only the Python driver** has the transaction calls for effects and leases.
