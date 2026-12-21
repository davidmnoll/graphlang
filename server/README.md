# graphlang server

The store's socket service and its executable, and the sync between a directory of
documents and the store. Copied from pudding (`pudding-db/PuddingDB/Service.lean`,
`pudding-db/DatabaseMain.lean`, `core/PuddingCore/Files.lean`). `Files.lean` was copied
with changes not yet committed in pudding. MIT, see `LICENSE.pudding`.

```sh
lake build                      # builds the `graphlang-db` executable
lake build pudding-lean filesTests && .lake/build/bin/filesTests   # run from this directory
```

`filesTests` passes when run from this directory. Its Lean-format check starts the
`pudding-lean` helper, which needs a Lean project in the working directory; pudding's own
binary behaves the same way.

Depends on `../accounts` and `../formats`.

## The instance

`graphlang-node` (`GraphlangServer/Node.lean`, `NodeMain.lean`) speaks
[`docs/protocol.md`](../docs/protocol.md). Each envelope goes through the receiver proved
in `formal/Graphlang/Mesh/Protocol.lean` (`receive`), compiled as it stands; only a
delivered message is acted on. Acting on it calls the service above, so account rules,
limits and commit permissions are the account authority's (`accounts/`).

```sh
GRAPHLANG_PASSWORD=… .lake/build/bin/graphlang-node add-admin ada   # in the instance's directory
GRAPHLANG_PASSWORD=… .lake/build/bin/graphlang-node token ada       # prints a session token
GRAPHLANG_PORT=55433 .lake/build/bin/graphlang-node                 # serve, loopback only
lake exe nodeTests                                                  # end to end, over TCP
```

| Path | What it does |
|---|---|
| `cap/login`, `cap/register` goal | log in for a token, or create an account; the only messages accepted without a token |
| `cap/session` goal | who the token is |
| `store/<scope>` goal | query (`language`: `type`, `sql`, `datalog`), narrowed to the scope; `language: "pointers"` lists what the scope's names refer to |
| `commit/<scope>` goal | commit a transaction, all of whose places must be in the scope |
| `sub/<scope>` goal | subscribe: one answer now, then one per commit through this instance that touches the scope, until the subscriber sends `end/sub/<scope>` naming the goal, or disconnects |
| `node/<keys…>` goal | the rows at the end of the keys, walked down from a version's own node: `state`, then a scope, then a name; or `previous`. Text and whole numbers are written out, any other node is named by its identity (administrators only) |
| `manifest/<name…>` proof | state a fact about `cap/<name…>`: `{"manifest"}` (the sender becomes its handler), `{"value"}` (replaces the last), or `{"tombstone": true}`. An account declares under its own login; administrators anywhere |
| `manifest/<name…>` goal | inspect: manifest, value, readiness, and what is missing; `{"list": true}` lists everything below |
| `sub/manifest/<prefix…>` goal | follow capability facts: what is there now, then each change |
| `cap/<name…>` goal | on a variable: read it, or with `{"set": v}` write it. On a name nothing is bound to: refused as `unbound`. Otherwise invoke: passed to the handler's connection with who is asking (never the asker's token); the handler's `answer`, `end` and `refuse` proofs are passed back. Refused if it is `readOnly` or not ready |

**Variables are capabilities** (`formal/Graphlang/Mesh/Effect.lean`). A computation uses a
capability by name and waits to be continued with the answer. A variable is the capability
whose handler continues with the variable's value every time, which is the same as
replacing each reference to it by that value (`bindVar_denote`). A manifest with
`variable: true` binds one, with the instance as its handler: a goal on `cap/<name…>`
answers its value, and a goal with `{"set": v}` replaces the value later uses get.

**A name nothing is bound to is a reference error.** A goal on it, or a value stated of it,
is refused as `unbound`. That includes a capability whose handler has gone.

**Evaluation** (`GraphlangServer/Eval.lean`, `formal/Graphlang/Mesh/Data.lean`). A goal on
`cap/eval` with `{"term": …}` evaluates the term as a node with fos's evaluator
(`evalTerminalValues`, proved sound and complete for the five step rules); the server code
is only the translation in and out. A term is JSON in which `{"ref": [path…]}` refers to a
capability, `{"rows": [[l, r], …]}` gives a node by its rows, and `{"quote": x}` is `x`
taken literally. JSON is written as nodes one way (`Data.enc`, proved injective): an object is a
row `(value, key)` for each field, a list a row `(item, position)` for each item, and anything
else a single row under its kind. Rows are a set: two terms with the same rows in another order
are the same node (`Mesh/Canon`). The environment
has one row per variable the asker can see, so the kernel's own rules take each reference
to its value. A reference to a capability a connection answers for is asked of that
connection and the evaluation continues with the answer. A reference to anything else is
refused as `unbound`. A number with a decimal point is kept as its digits and its scale. fos's evaluator explores every
order of steps, so an evaluation is limited to eight steps.

**Contracts.** A manifest's `inputs` and `outcomes` are lists of fields
`[name, type, …earlier fields it is about]`; values are `{type, id, indices}` under each
field's name. Arguments that do not inhabit the inputs are refused as `contract` before the
handler sees them; an answer that does not inhabit the outcomes, given those arguments, is
refused as `contract_broken` to both sides (`Mesh.validate`).

**Pools and leases** (`formal/Graphlang/Mesh/Lease.lean`). A variable whose manifest has
`pool: true` holds an amount. Goals on it: `{"deposit": n}`, `{"reserve": n, "seconds"?}`
(answers a lease, or `insufficient` with what is available), `{"consume": lease}`,
`{"release": lease}`, and a plain read for `{balance, held, spent}`. A lease is settled
once; one with `seconds` is released when they pass.

**Signed delegation.** `auth` may be a chain `{"root": account key, "steps": […]}` in place of
a session token. A goal on `cap/delegate` with `{"to": key, "caveats": […], "seconds"?}`
makes the first step, signed by the account's key. Whoever holds the key a chain was
delegated to extends it themselves. Each step adds an id, a caveat (entries
`{"path": pattern, "verbs"?}`; `*` is one segment, a final `**` the rest) and optionally
an expiry; each is signed by the key the step before named, over the step, the root and
the hash of the step before. The message is signed by the last key (`sig`). Keys and
signatures are OpenSSH's Ed25519 formats. A proof on `revoke` with `{"id": step}` ends a
step and everything after it, for the issuing account or anyone holding a chain it is in;
revocations are kept with what the instance keeps for itself, in the scope
`graphlang.delegations`. Caveats are applied to each thing a
wide request touches (a list, a feed, an evaluation), not only to the message's path.

**Nothing is visible by default.** A capability can be read, inspected, listed and followed
only by an account that may invoke it, may state it, is in the role instance it sits under,
or whose role lists it under `views`. To anyone else it does not exist: inspecting it says
`not_found`, lists and change feeds leave it out, and a readiness report counts the
requirements the asker cannot see (`hidden`) without naming them. A role with only `views`
is a read-only role. Sub-capabilities are judged one by one; seeing a capability shows
nothing below it unless a pattern covers that too.

**Who may do what with capabilities** (`formal/Graphlang/Mesh/Role.lean`). Administrators
may do anything. Otherwise a capability may be invoked by its owner, by anyone if its
manifest's `grants` contains `"*"`, and by an account whose role grants its path or is
named in its manifest's `grants` (in the same scope). A fact may be stated under one's own
login, where one's role exports, or below a capability one owns whose manifest `exports`
it. An administrator states a role at `manifest/role/<name>` with the value
`{grants, exports, obligations, views}` and attaches an account at
`manifest/attach/<scope>/<role>/<instance>/<login>`; a tombstone there detaches. Patterns
use `*` (inside a segment, or as the last segment for whatever remains), `{scope}` and
`{instance}`. The instance itself states `<scope>/role/<role>/<instance>/ready`: true when
the instance has a member and every obligation is stated by a member.

**Groups are pudding's.** Who belongs together is the account authority's group model: a
name and its members, nobody in charge, changed only when everyone in the group it would
make agrees; anyone may leave; nobody is removed (members fork without them). Goals on
`cap/group/create`, `propose`, `approve`, `decline`, `leave` and `list` are pudding's own
operations. A group's name is a namespace its members may state capabilities under, as it
is for pages. The last segment of an attachment may be a group's name in place of a login:
every member then holds the role for as long as they are members (`Role.mayAsk_spread`).

**What is kept.** A variable (roles and attachments are variables) is written to the store in the scope `graphlang.facts`, which only
administrators can read through `store/`, and is loaded when the instance starts. Facts a
connection answers for are withdrawn when it goes and come back when it declares again.

`graphlang-node open` lets accounts other than administrators connect at all.

A manifest may set `mode: "linear"` (each invocation is answered exactly once, by
`Mesh.discharge`), `readOnly`, and `requires` (capabilities that must be ready for this one
to be ready, by `Mesh.readyWithin`; relative to this one, or absolute with a leading `/`).
A value with `active`, `connected` or `ready` false switches a capability off. When a
connection goes, the facts it handled are withdrawn and whoever follows them is told.
| `grant` proof, `revoke` proof | make a narrower token; end the token it is sent with |

The chain head of a message that changes something is kept with what the message writes,
so a resend after a restart is absorbed. Chains remember the last 64 hashes.

**Persistence** (`formal/Graphlang/Mesh/Persist.lean`, `engine/GraphlangEngine/Graph.lean`).
Everything kept is nodes at places, a scope and a key, and the key is a node. To keep them
is one capability, and nothing is kept any other way: what the instance serves
(`.graphlang/store.graph`), what it keeps for itself (`.graphlang/own.graph`: chains, open
transactions and their journals, delegations, the replication log), and the accounts
(`.pudding/auth/accounts.graph`). A node is stored as its rows, each a pair of references,
under the hash of those rows; a version is a node of the state, the version before, and
who made it and why. A commit is merged place by place against the version it was written
for. A record of the query languages is data, and so a node: `commit/` writes records and
`store/` queries read them from the nodes the asker may see.

An administrator can ask the instance's own capability by name: a goal on `cap/persist`
with `{"held": [scope, key]}`, `{"under": scope}`, or `{"keep": [{scope, key, node?}, …]}`,
which writes all of its places or none and drops a place given without `node`. The
instance's own scopes (`graphlang.…`) cannot be written this way.

**Transactions** (`formal/Graphlang/Mesh/Transaction.lean`).

- One-shot: a goal on `cap/transaction` with `{"expect": [{path, value | unbound}],
  "set": [{path, value}], "store"?: {transaction}}`. If every expectation holds, every write
  happens, to variables and the store, in one commit; otherwise nothing does and it is
  refused as `conflict` with what is there now.
- Open: `cap/transaction/open` answers `{id, base}`. An open transaction is a line of real
  commits starting at the commit it was opened at; the current version does not move to it
  until it closes (a commit made with `on`, `Handler.commit` in the engine). A store commit, a variable write or a
  one-shot transaction that carries `"in": id` is a commit on that line, checked and merged
  against the end of the line when it is made, so a conflict is reported there and then.
- Reads that carry `"in"` are ordinary reads at the end of the line: every query language,
  pointers, graph walks from `node/`, variable reads and evaluation, across all scopes.
- Closing is a merge request. `cap/transaction/close` with `{id, message?}` first merges in
  whatever it closes into (the store, or the transaction it was opened in), if that has
  moved on. Each change that merges cleanly is carried over; each that conflicts is held.
  With anything held, the close is refused as `conflict` and lists them (for a pointer:
  its scope, name, and what is there now), and until each is settled with
  `cap/transaction/resolve` (`{id, scope, name?, take: "mine" | "theirs"}`) a close is
  refused as `unresolved`. Then everything that differs between the line's start and end
  becomes one commit.
- `abort` drops a transaction and anything opened inside it. Open transactions belong to
  the account that opened them and are kept with what the instance keeps for itself, so
  they survive a restart. The commits of an aborted transaction stay in the log, unreachable.
- Effects (`formal/Graphlang/Mesh/Compensation.lean`). An invocation that carries `"in": id`
  is journaled before its handler is asked. A manifest's `undo` is the path of the
  capability that reverses it. On `abort` each journaled effect is reversed, newest first,
  by a goal on its `undo` with `{"undo": {goal, path, args, answer, answered, by}}`; `goal`
  is the goal the handler was first given, so both sides can tell a repeat from a new
  request, and a handler must treat a repeated goal as already done. The abort answers
  `{aborted, undone, owed}`. What could not be reversed, because nothing answers at the
  `undo`, it refused or failed, or none was named, is declared at
  `cap/<login>/owed/<goal>`: a capability with no handler whose value is the effect. It
  goes when it is discharged: by a goal on it with `{"discharge": true}`, or by itself when
  a connection next states the `undo` capability. Only an administrator may withdraw it
  otherwise. An effect whose handler refused before answering did not happen and is not
  reversed; one whose handler went away without answering is reversed, since it may have
  happened.
- Leases. A pool reservation that carries `"in"` holds the amount at once, for everyone,
  and belongs to the transaction. `consume` or `release` with `"in"` only says which way
  it will be settled; saying twice is refused as `settled`. A close is refused as
  `unsettled` while any lease has not said, and as `lease_expired` if one to be consumed
  has run out; otherwise it settles each. An abort releases them all. So what a transaction
  holds is settled exactly once.
- A transaction is one instance's. A box that leaves the place (`{"at": …}`,
  `{"quorum": …}`) inside one is refused as `transaction_is_local`, and an effect reached
  from inside any box as `untracked_effect`.
- Squashing is what `Mesh.Change.squash` describes: proved to have exactly the effect of
  the commits it replaces. The instance computes it as the difference between two versions.
- Capability messages are acted on one at a time, so nothing changes between a one-shot
  transaction's check and its write.

**Modules** (`GraphlangServer/Client.lean`). A capability module is a separate program that
logs in as an account, has the account delegate to a key it has just made, and answers for
capabilities under the account's login. `graphlang-format-module` (`FormatsMain.lean`) is
the first: the file formats of [`../formats`](../formats/README.md). A module that stops
leaves its names unbound; when it or the instance comes back it states them again.

`graphlang-files-module` (`FilesMain.lean`) makes a directory an ejected store: each file is
a pointer in one scope, documents in a known format stored as the values they parse to with
their layout beside them. It keeps the two in step by three-way merge, entirely through the
[module imports](../docs/protocol.md#51-including-a-module). The worker imports
the scope for queries and commits. The listener imports its subscription.
The worker commits a change on disk and writes a change in the store back
with the file's spelling kept. If both sides change differently, it reports a
conflict and leaves both intact.
`cap/<login>/sync` asks for a sync; `cap/<login>/report` holds what the last one did.
`drivers/python/test_files.py` runs it against a real instance and directory. The listener can subscribe and answer
`sync`. Each invocation is linear and acknowledges scheduling once. The worker
can read and commit in the configured scope and publish the persistent report.
Consumers can read the report but cannot use `set` on it. Both capabilities
still grant access to all connected users. Disk access itself uses the process's
filesystem permissions. The module rereads
the directory twice a second, which is fine for small directories only. Lean files are
kept as text.

**Transports.** One port takes both framings of `docs/protocol.md` section 8: plain TCP
with a four-byte length before each envelope, and WebSocket with one envelope per text
message (`GraphlangServer/Wire.lean`). A connection's first bytes say which.

Not done: messages under a session token are not signed, and a session lasts ten minutes
(a chain lasts as long as its steps say); subscriptions do not see commits made outside the
instance; evaluation is limited to eight steps; the capability
registry is not the registry proved in `Mesh/Handler`. `Service.lean`
gained one optional request field, `within`, which narrows a read to one scope.

The `graphlang-db` executable answers the service's own operations over a socket, without the protocol.
