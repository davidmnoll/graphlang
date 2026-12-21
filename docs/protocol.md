# graphlang protocol, version 0 (draft)

One message type, the same on every transport. The rules a receiver applies are defined and
proved in [`formal/Graphlang/Mesh/Protocol.lean`](../formal/Graphlang/Mesh/Protocol.lean);
this document adds the byte-level choices. Each section says which of the two it rests on.

A first instance (`server/`, `graphlang-node`) and a Python driver (`drivers/python`)
implement part of this; section 12 says which part. See also
[`integration.md`](./integration.md).

## 1. Envelope

| Field | Type | Meaning |
|---|---|---|
| `v` | integer | protocol version, `0` |
| `path` | list of segments | what the message is about. The first segment is a reserved tag (section 5); the rest are keys of the data, so a path below a tag is a path of keys through the graph. A key is a node; a string is one kind of node |
| `verb` | `"goal"` or `"proof"` | something wanted, or evidence offered |
| `body` | value | a node, inline or by address (section 3) |
| `prev` | hash | the writer's previous message on this path, or the genesis hash |
| `auth` | token | the grant under which it is sent (section 4) |
| `sig` | signature | by the key that holds `auth` |

There is no status field, sequence number or message id. A message's identity is its hash.
Whether a proof satisfies a goal is decided by whoever receives it.

*Formal:* `Envelope`, without `v` and `sig`.

## 2. What a receiver does

In this order:

1. Verify `sig` and the token's signatures. On failure, drop.
2. Check that the token authorizes sending `verb` on `path` (section 4). Otherwise the
   result is **refused** and nothing changes.
3. Admit the message to the chain kept for `(path, writer)`:
   - its hash has been seen: **duplicate**, nothing changes;
   - `prev` equals the chain's head: **delivered**, the head becomes this message's hash;
   - otherwise: **diverged**, nothing changes, and the receiver may answer with its head so
     the writer can resync.
4. If delivered, act on it according to its path (section 5).

*Formal:* `receive`. Proved: an unauthorized message changes nothing
(`receive_unauthorized`); anything delivered was sent under a right its principal holds now
(`delivered_authorized`) and extends its writer's chain (`delivered_extends`); a message
never disturbs another path or writer (`receive_frame`); resending changes nothing
(`receive_idempotent`). Step 1 is not modelled.

## 3. Bodies, addresses and hashing

**Hash.** SHA-256, written `sha256:<64 hex digits>`. The genesis hash for a new chain is
the hash of the empty byte string.

**Message hash.** SHA-256 of the envelope without `sig`, serialized as canonical JSON
(RFC 8785: sorted keys, no insignificant whitespace, UTF-8). The instance and the Python
driver agree on this form for strings, whole numbers, booleans, null, arrays and objects,
with keys ordered by code point. Fractional numbers are not yet pinned down.

**Node.** A node is a set of ordered pairs of nodes. On the wire it is either a reference
`{"@": "sha256:…"}` or its rows `{"rows": [[left, right], …]}` with rows sorted by
`(left, right)` address and duplicates removed. A node's address is the SHA-256 of its
canonical rows form with every child written as a reference. The empty node is
`{"rows": []}`.

**JSON values.** A body may also be a plain JSON value, so applications that speak JSON
need not build nodes themselves. An object is the node with a row `(value, key)` for each
field, the key being the node of the field's name. A list is the same thing keyed by
position: a row `(item, position)` for each item. Text is the list of its characters. Any other value is a single row `(payload, kind)`; the
empty list is one of these, so it is not the empty object.

**Identity and literals.** A node's identity is the hash of its rows as pairs of
identities, sorted, each once. Every node has its identity this way. Written to bytes, text
or a whole number that fits in 64 bits with a sign may be put down as a literal instead of
its rows; that is a shorter way of writing the same node and does not change its identity.
A list's positions and a whole number's payload are numbers in binary (`Data.pos`).

*Formal:* the hash is a parameter of `receive`; nothing is assumed about it. The
JSON-to-node mapping is `Mesh/Data` (`enc`, `enc_inj`), a node's one form is `Mesh/Canon`
(`canon_ext`), and literals and identity are `Mesh/Cid` (`ofLiteral_literal?`, `cid_ext`).
A number with a decimal point is its digits and its scale, so `1.5` and `1.50` are
different nodes.

## 4. Grants

A token is

| Field | Meaning |
|---|---|
| `root` | public key of the principal whose rights back the token |
| `chain` | ids of every delegation step, oldest first |
| `caveats` | one restriction per step |
| `sigs` | one signature per step; each step names the key it delegates to |

Keys and signatures are Ed25519. A caveat in version 0 is a pair of a path pattern and a
set of verbs; a pattern is a path whose segments may be `*` (one segment) and whose last
segment may be `**` (any remainder).

A token authorizes a message when all three hold:

- the root principal has the right at the receiver, now;
- no id in `chain` has been revoked;
- every caveat admits the message's path and verb.

Delegating adds one id, one caveat and one signature. Nothing can be removed.

*Formal:* `Token`, `authorized`. Proved: delegation and relaying never add a right
(`attenuate_le`, `relay_le`), revoking a step ends everything delegated from it
(`revoke_cascades`), revoking more never authorizes more (`revocation_monotone`). Caveats
are arbitrary predicates in the model, so the pattern language is one instance. Signatures
are not modelled.

## 5. Path conventions

The first segment and the verb say what a message is.

| Operation | Verb | Path | Body |
|---|---|---|---|
| query | goal | `store/<scope…>` | the query |
| subscribe | goal | `sub/<prefix…>` | cursor to replay from |
| commit | goal | `commit/<scope…>` | the change |
| fetch | goal | `node/<path down from a granted root…>` | the root's address |
| invoke | goal | `cap/<capability…>` | arguments |
| declare | proof | `manifest/<capability…>` | manifest (section 6) |
| grant | proof | `grant/<capability…>` | token |
| revoke | proof | `revoke/<capability…>` | delegation id |
| answer | proof | `answer/<goal path…>` | `{"goal": <hash>, "value": …}` |
| finish | proof | `end/<goal path…>` | `{"goal": <hash>}` |
| refuse | proof | `refuse/<goal path…>` | `{"goal": <hash>, "reason": …}` |

A goal may receive no answer, one, or many. Answers to one goal form a stream ordered by
the answering writer's chain on that path, closed by `end` or `refuse`. A subscription is a
goal that is not closed until the subscriber cancels it.

For requests without module bindings or lookup plans, set `"stream": true` on a native `store/<scope>` type, SQL or Datalog query to receive
one answer per row without credit. Type and unordered SQL queries walk the trie as
they emit. Ordered SQL sorts first and Datalog solves first. Scopes with translation
rules use the usual batched response. On `cap/eval`, the leading handlers supply one
answer each. Each answer from the final handler resumes the continuation and emits
its results. A linear continuation resumes at most once.

Successful exhaustion sends `{"goal": "<hash>", "exhaustive": true, "marker": {}}`
on `end/<goal path…>`. The empty object encodes the empty node (zero). This also
closes an empty result. A refusal may follow earlier answers. To cancel, the asking
connection sends an `end` proof with the goal hash. Cancellation and disconnect
stop delivery without claiming exhaustion.

Anything else an application needs is a capability under `cap/` that it declares itself.

A node is fetched by a path of rows down from a root the asker was granted. An address on
its own obtains nothing.

*Formal:* `Op`, `Op.encode`, `Op.decode`. Proved: every operation can be read back from
its path, verb and body (`decode_encode`), so no two share a wire form
(`encode_injective`); requests are exactly the goals (`isRequest_iff_goal`). The `goal`
field inside reply bodies is not modelled.

### 5.1 Including a module

A root handle can import a store scope or a capability. The importer supplies a
name and an operation. The node resolves the exact native goal **before**
checking authority. The existing session limits, signed delegation steps,
scope visibility and capability grants all apply to that goal.

| Module goal | Required native goal | Body |
|---|---|---|
| `modules/query/store/<scope>` | `store/<scope>` | Query, optionally streamed |
| `modules/subscribe/store/<scope>` | `sub/<scope>` | Optional replay cursor |
| `modules/commit/store/<scope>` | `commit/<scope>` | Transaction restricted to that scope |
| `modules/query/cap/<owner>/<resource…>` | `cap/<owner>/<resource…>` | Provider query, or null to read a cell |
| `modules/invoke/cap/<owner>/<resource…>` | `cap/<owner>/<resource…>` | Linear invocation arguments |

All five forms use the goal verb. A store import names one nonempty scope.
The special manifest subscription and built-in system handlers are unavailable
through these forms. A capability must explicitly export its operation in its
manifest. The handler receives the original caller's identity on its native
capability path. It receives no caller token. A module has no ambient right to
call another module. Each outgoing call uses its own handle.

A signature and retry chain cover the original module path. Answers use that
path too. Retries must keep it. Switching between a direct and an imported
operation creates a distinct request. Drivers cancel with the goal hash on
`end/<native path…>`. Signed callers should include the corresponding proof
right when they need cancellation. Store subscriptions check delegated expiry
and revocation again before each new notification.

A grant solely for `modules/**` gives no access. For example, grant a browser
`store/public` goals to query persistent data. To have it answer live input
queries as well, grant only the proofs for its own manifest and its
`answer/cap/…`, `end/cap/…` and `refuse/cap/…` paths. This preserves
the existing native endpoints. Withdrawing an export doesn't revoke a
separate grant to a still-bound native endpoint.

[Mesh/Inclusion](../formal/Graphlang/Mesh/Inclusion.lean) proves that delivery
after relay requires the original native right, and that denial preserves
receiver state. The proofs cover the resolver and authorization model.
External handlers are responsible for the effects of their own code.

### One module query plan

The node compiles module queries in
[QueryFrontends.lean](../server/GraphlangServer/QueryFrontends.lean) and executes
[one shared plan](../server/GraphlangServer/ModuleQuery.lean). Each frontend
chooses operations such as join, union, projection, grouping or recursive
closure. The same planner schedules reads, checks type constraints and passes
the projected bindings to the requested operations. The node enforces module
rights independently of the language. Existing requests without `modules`
keep their local query semantics. `Lookup.mk` supplies its own module bindings.

Use `graphlang query file.json` or `graphlang query -` to submit a request.
The first store in the JSON object is the addressed store. Each alias names
a store or a live query capability. An unrestricted store read includes
named pointers and unnamed members. Only named pointers have a `.name`.
For type, Datalog and triple queries, use `reads` to restrict an alias to one
name or prefix. A live alias requires such a restriction. SQL and GraphQL
express it directly in their source predicates. An empty prefix requests
every named pointer.

**Type constraints.** The optional `types` object maps any source alias to
a structural schema in any frontend. For example, adding this property
filters `d` to documents with a string title before joins or rule evaluation.

```json
{"types":{"d":{"shapes":[{"sum":{"ctors":[["Document.mk",[["title",1]]]]}},"str"],"refined":false}}}
```

The structural predicate checks one candidate at a time using the existing
native type checker. A standalone type query applies a common constraint
to all sources and unions the results. Each row contains `module`, `name`
(null for an unnamed member) and `value`. The server rejects proof-refined
schemas. This is structural membership over stored values, without type
inference or proof search.

```json
{
  "language":"type",
  "modules":{"i":["cap","local","browser","inputs"],"d":["store","public"]},
  "reads":{"i":{"name":"selectedDocument"}},
  "spec":{"shapes":["str"],"refined":false}
}
```

**Datalog.** A source's `type` identifies the module alias. Its fields
project columns from that module into a relation. Use `.name`, `.value`,
`.value.field` or `.` for the entire value. Each source declaration can
project a different relation. The node feeds the projections into the
existing checked positive Horn clause solver for complete answers. The example derives every
node reachable from the browser selection, including the selection itself.
Cycles terminate under set semantics. For complete requests the coordinator limits
solver work to five million steps and returns an error on exhaustion.

```json
{
  "language":"datalog",
  "modules":{"i":["cap","local","browser","inputs"],"d":["store","public"]},
  "reads":{"i":{"name":"selectedDocument"}},
  "spec":{
    "sources":[
      {"relation":"seed","type":"i","fields":[".value"]},
      {"relation":"edge","type":"d","fields":[".value.subject",".value.predicate",".value.object"]}
    ],
    "rules":[
      {"head":{"relation":"reach","terms":["$x"]},
       "body":[{"relation":"seed","terms":["$x"]}]},
      {"head":{"relation":"reach","terms":["$y"]},
       "body":[{"relation":"reach","terms":["$x"]},{"relation":"edge","terms":["$x","links","$y"]}]}
    ],
    "output":"reach"
  }
}
```

**Semantic triples.** Store constructors with `subject`, `predicate` and
`object` fields. Each pattern is a module alias followed by those three
terms. Repeated variables specify joins. The frontend compiles the patterns
to one Datalog rule and returns tuples in selection order. A string starting
with `$` denotes a variable. Use `$$` for a literal leading dollar sign.
There is no implicit RDF entailment.

```json
{
  "language":"triples",
  "modules":{"d":["store","public"]},
  "spec":{"select":["$x","$z"],"where":[
    ["d","$x","links","$y"],["d","$y","links","$z"]
  ]}
}
```

**GraphQL selections.** This read-only subset accepts an anonymous selection
or `query` with a single `join` root. List each module once. The optional
string argument `name` or `prefix` restricts a module. `by` joins a store
pointer name to another column. Select nested fields under `value`, or
select `name`. Rows use nested objects in the standard Graphlang result
envelope. Fragments, directives, variables, mutations, introspection and
the GraphQL HTTP protocol are outside this subset.

```json
{
  "language":"graphql",
  "modules":{"i":["cap","local","browser","inputs"],"d":["store","public"]},
  "spec":"{ join { i(name: \"selectedDocument\") { value } d(by: \"i.value\") { value { title } } } }"
}
```

All module requests support `mode: "explain"` and `mode: "analyze"` for
source access plans. The browser helper `watchQuery` can watch these requests
in execute mode. Rules run on the coordinating node after the requested
provider data arrives. A provider query currently reads a pointer or prefix,
so a large remote value can cross the socket before field projection.

### Pulling module queries

Use `store.stream(request)` on an included store to ask for answers on demand.
In Python, use a context manager so leaving a loop also cancels unfinished work.

```python
store = node.include("store", "public")
with store.stream(request) as cursor:
    first = cursor.take(1)
    following = cursor.take(3)
    print(cursor.exhaustive)
```

In TypeScript, `for await (const row of store.stream(request))` asks for one
row at a time. Leaving the loop with `break` cancels the cursor. With the CLI,
use `graphlang query request.json --take 4` or add `--take` to `graphlang sql`.

Module streams use execute mode. Open with `"stream":true,"credit":0`. The
first answer is a control message `{"ready":true,"commit":"…"}`. Opening
pins a store snapshot and checks rights without reading provider data.
Send another goal on the same path and connection with
`{"goal":"<opening goal hash>","credit":4}`. This grant is acknowledged
separately. Row answers belong to the opening goal. Zero remaining credit
suspends the cursor before the next unit of search. An extra pull can be
needed to discover exhaustion after the last row. A timeout, cancellation
or refusal never certifies exhaustion. To cancel, send a proof naming the
opening goal on `end/store/<scope>`. Signed clients need this proof right.
Disconnecting also wakes and cancels the cursor.

Exact reads use the existing pointer operation. For prefix reads the node
requests `limit: 1` and resumes with `after` set to the previous page's
`next`. A paged provider returns ascending names and uses the last emitted
name as `next`, omitting it on the final page. All pages of an alias must
agree on revision or the query stops with `source_changed`. A legacy provider
may still return its entire listing in one response. Filtering may require
reading several inputs to yield one result. Live providers are observed
on demand, independently of the pinned native store commit.

Independent input cursors advance in turn. Joins retain prefixes needed to
match later rows. Final counts and global ordering need complete inputs
and can wait forever on unbounded sources. Streaming rules use a FIFO
agenda, shared term references and memoized facts. A repeated fact does
not restart its derivations. Each branch gets turns assuming individual
reads and steps make progress. Memory can grow with distinct facts and
join prefixes. Complete finite Datalog requests retain the checked solver.
The incremental solver reuses its unifier and has separate integration
tests. It does not inherit the batch solver's completeness proof. Use
projected source fields instead of dotted path atoms in streaming rules.

#### Constructor rules and finite observations

A streaming Datalog program may have no sources when bound to one native
store. A head term `{"$ctor":"Succ","fields":{"pred":"$x"}}` introduces a
constructor whose arguments are literals or variables bound in the body.
One rule may produce an unbounded sequence of distinct facts. A guarded
`{"$self":true}` argument instead points back to that constructor. For
example, this defines a single cyclic value and requests two layers.

```json
{
  "language":"datalog","modules":{"d":["store","public"]},"depth":2,
  "spec":{"sources":[],"output":"ones","rules":[
    {"head":{"relation":"ones","terms":[
      {"$ctor":"Cons","fields":{"head":1,"tail":{"$self":true}}}
    ]},"body":[]}
  ]}
}
```

`depth` bounds constructor layers per answer and is required for self
references. At the frontier `{"$ref":N}` identifies a shared node within
this cursor. It is not a durable store key. To observe more layers, run the
query with a larger depth. Row credit separately bounds how many answers
to request. Neither bound guarantees that the next answer exists.

### SQL over modules

A store query with `language: "sql"` can bind FROM aliases directly to module
paths using `modules`. Without this property SQL retains its existing typed
single-source semantics. For example, send the following request through
`node.include("store", "public").query(request)` in either driver.

```json
{
  "language": "sql",
  "modules": {
    "i": ["cap", "local", "browser", "inputs"],
    "d": ["store", "public"],
    "f": ["store", "files"]
  },
  "spec": "SELECT d.value.title, f.value FROM f, d, i WHERE i.name = $key AND d.value.author = i.value AND f.name = d.value.path",
  "params": {"key": "author"}
}
```

Given an input `author` set to `Ada`, a matching document with title `Hello`
and path `hello.txt`, and file contents `Hi`, the result contains
`{"rows":[{"d.value.title":"Hello","f.value":"Hi"}]}`, a store `commit`
and a `sourceIds` object keyed by live alias. All native reads use that one
commit. Each live alias has its own observation, even when two aliases use
the same handler. Neither observation locks the other participants.

- Each source is a relation of named pointers and unnamed members. Columns are `alias.name`,
  `alias.value` and nested fields such as `d.value.author`. A missing field
  excludes the row. Use explicit projections. A comma-separated FROM and
  AND predicates express inner joins. Comparisons support `=`, `!=`, `<`,
  `<=`, `>`, `>=`, case-sensitive `CONTAINS` and `STARTSWITH`. Put a column on
  the left and a column, JSON scalar or `$parameter` on the right. Use
  parameters for text with spaces, punctuation or user input.
- Use `COUNT(*)` alone or last after the grouping columns. In the latter
  case repeat those columns in GROUP BY. ORDER BY accepts one projected
  string or integer column, including `count`, with optional ASC or DESC.
- Bind each FROM alias once and include the addressed scope. The coordinator
  checks native goal rights for **all** modules before asking any provider,
  rechecks access between calls and before returning rows, and checks handler
  identity. A live provider must export a persistent query on this node.
  Restrict each live alias by `i.name = $key` or `i.name STARTSWITH $prefix`.
  An empty prefix explicitly requests all inputs. Only the literal name or
  prefix and paging parameters go to that provider. Values from other rows never choose a remote
  request. Providers return a pointer or pointer listing with a revision.
- `mode: "explain"` returns the read order, access strategy, remote requests
  and filter counts without calling handlers. `"analyze"` includes the plan
  with the rows. The server prefers exact key probes, then scans, applying
  each predicate as soon as its inputs are bound. Non-key joins can require
  nested loops. Queries accept up to 16 sources. Batch requests limit the
  candidate pairs to one million. Historical reads are unsupported.
- The local demo's `watchQuery` subscribes to each distinct store and listens
  for changes to matching inputs in this tab. It coalesces reruns and
  discards superseded responses. Independent remote handlers need a separate
  change signal to trigger a refresh. Watchers also need subscription and
  cancellation rights for each store.

[Mesh/Lookup](../formal/Graphlang/Mesh/Lookup.lean) models authorization
for the full source list and result membership for an indexed equality
probe. The proofs do not cover the complete SQL parser or executor.

### Named lookups across modules

Send a store query to `modules/query/store/public` with this body. The Python
and TypeScript drivers also accept the value of `spec` as `node.lookup(plan)`.

```json
{"language":"lookup","spec":{"Lookup.mk":{
  "source":["cap","local","browser","inputs"],
  "name":"selectedDocument","scope":"public","fields":["title","body"]
}}}
```

The plan is ordinary storable data. The target scope must match the endpoint.
The caller needs both native goal rights and access to both sources.
A persistent query handler on this node receives only
`{"language":"pointer","name":"selectedDocument"}` and the caller identity.
It must return exactly one answer like `{"id":"7","target":{"value":"memo"}}`
or use a null target. The server checks access again after the callback.
The selected string is a literal pointer name, never a module path.
Alternatively use `["store","choices"]` as the source to read a named
pointer from another visible scope at the same commit.

The result contains `rows`, `sourceId` and `commit`. A missing selection or
document yields zero rows. Otherwise there is one row with the requested
field paths as keys. Empty `fields` returns the entire value. An absent
projected field fails with `missing_field`. A live revision and a server
commit describe two observations without a cross-process transaction.
Lookups pin the current head at open. The local demo
reissues this query on local selection changes or store notifications.

[Mesh/Lookup](../formal/Graphlang/Mesh/Lookup.lean) proves locality and
equivalence to a relational join for partial maps and a total projection,
plus the two-right requirement and preservation under delegation. These
proofs concern the model. The transport and storage paths have integration tests.

## 6. Manifests

A manifest declares how a capability behaves:

| Field | Meaning |
|---|---|
| `mode` | `persistent` (a new proof replaces the old) or `linear` (discharged once) |
| `module` | Optional. `query` for a persistent handler or a read-only variable, `invoke` for a linear handler. Pools cannot be exported. |
| `inputs`, `outcomes` | contract: named fields with nominal types indexed by earlier fields |
| `requires` | capabilities that must be ready for this one to be ready |
| `evaluates` | present when the handler is a modality: the marker of the subtrees it evaluates |
| `stream` | present when raw data travels elsewhere: how to open that channel |

*Formal:* `Mode` and `discharge` (`linear_once`, `persistent_idempotent`); contracts
(`validate_iff`); modalities (`evalIn_local`); readiness over `requires` (`Ready`,
`readyWithin_sound`, `readyWithin_complete`, `not_ready_of_self`).

## 7. Flow control and raw streams

Answers are pulled. An invocation may carry `credit` in its body: the number of answers
asked for. The instance passes on at most that many and refuses any further answer with
`no_credit`. The asker asks for more with a further goal on the same path whose body is
`{"goal": <the invocation>, "credit": <how many more>}`; the instance adds it and tells the
handler with a goal on that path whose body has `goal`, `credit` and `"more": true`. A
handler computes an answer only once it has been asked for. An invocation without `credit`
is not counted. `credit` and, together with it, `goal` are reserved keys of an
invocation's body. Linear goals are not counted: they have one answer.

The asker ends an invocation it has had enough of with a proof on `end/<path>` naming the
goal. The handler is sent the same, and is sent it too when the asker's connection goes.

Answers to an invocation are routed from the handler to the asker and are not stored.

High-rate data (video, audio, control axes) does not travel in envelopes. A capability
whose manifest has `stream` is invoked to open, bind and close a channel on the transport's
own media plane.

*Formal:* pull-on-demand is `Producer.take`; credit is `Module.pull` (`pull_zero`,
`pull_add`). In the instance each answer asked for is a linear goal, discharged by the answer
passed on (`Linear.lean`: `Credit.pass_iff_left`, `Credit.pass_once`, `Credit.run_bounded`).

## 8. Transports

| Transport | Framing |
|---|---|
| WebSocket, WebRTC data channel (ordered, reliable) | one envelope per message |
| TCP, Unix socket | 4-byte big-endian length, then the envelope; at most 16 MiB |
| In-process | the envelope value |

Version 0 is JSON only. A binary encoding can be added without changing hashes only if
hashes stay defined over the canonical JSON form.

## 9. Handles

Drivers expose the protocol through handles and nothing else. There is one kind of handle:
a position together with the grant that reached it. Every handle has the same operations.

| Operation | Effect |
|---|---|
| `step(key)` | a handle one position below |
| `narrow(caveat)` | a handle at the same position with less authority |
| `read(body)` | send a goal here; the result is a handle on the answers |
| `write(body)` | send a proof here |
| `drop()` | revoke the step that made this handle |

What a handle is for depends only on where it stands:

| Position | `read` | `write` | `drop` |
|---|---|---|---|
| a peer's root | list what it offers | | close the connection |
| under `store/` | query | | |
| under `sub/` | subscribe | | cancel |
| under `commit/` | propose a change | | |
| under `node/` | fetch rows | | |
| under `cap/` | invoke | | cancel the call |
| under `manifest/` | inspect | declare a handler | withdraw it |
| under `grant/` | | delegate | revoke |
| on a request's answers | pull more | answer, finish or refuse | stop answering |

A handler is given one handle, standing on the request. Reading it yields the arguments and
writing to it answers. Giving another peer access is writing a narrowed handle under
`grant/`.

*Formal:* `Mesh/Handle`. Proved: a derived handle stands at or below its origin
(`Derived.under`) and never has more authority (`Derived.le`); whatever it sends that is
not refused lies under the root it was opened at (`sent_within`); once dropped, it and
everything derived from it is refused (`dropped`); every operation of section 5 is a walk
followed by one read or one write (`op_by_walking`). Not modelled: that `read` returns a
handle on the answers, and consuming a handle on a linear path.

## 10. Three kinds of peer

1. **Asks only.** Holds a token narrowed to goals. It can query, subscribe, commit, fetch
   and invoke. Proved: every proof it sends is refused (`goalsOnly_refuses_proofs`).
2. **Serves capabilities.** Sends `declare` for its own paths and answers goals on them.
3. **Evaluates.** As 2, with `evaluates` in its manifest; the goal body is the subtree.

## 11. Before version 0 is frozen

- Model signatures, or state precisely what is assumed of them.
- Model credit and the `goal` field of replies.
- Generate test vectors (envelope, hash, token, each operation) from the Lean definitions.

## 12. What the first instance implements

`server/GraphlangServer/Node.lean`, tested end to end by `server/tests/NodeTests.lean` and
`drivers/python/test_driver.py`.

- Sections 1, 2 (steps 2 to 4), 3 (message hash; bodies are plain JSON) and 8 (TCP framing).
- Section 4: `auth` is either a signed chain as described there, rooted in an account's
  key, with `sig` on the message, or a session or grant token of the instance's account
  authority (a string), whose limits act as one caveat and whose messages are unsigned.
  Keys and signatures use OpenSSH's Ed25519 formats (`ssh-ed25519 …`, `SSHSIG`), with the
  namespaces `graphlang-delegation` and `graphlang-message`. See `server/README.md`.
- Section 3: the JSON-to-node mapping is fixed and proved injective
  (`formal/Graphlang/Mesh/Data.lean`).
- Evaluation, contracts (section 6), pools, transactions (one-shot, and open ones that
  nest and squash) and capability modules: see `server/README.md`.
- Sessions, which the sections above do not cover: `cap/login` and `cap/register` are goals
  sent with `auth: null` and a body of `{"login", "password"}`; the writer of such a message
  is the login name. `cap/session` answers who a token is. `revoke` ends a session.
- Section 5: every operation. A scope is one key: `["store", "notes/x"]`. A fetch walks
  keys down from a commit (`{"commit": id}` in the body, the head if absent); a key is text.
- Replies: each message is answered on its connection by zero or more `answer` envelopes,
  then one `end` or `refuse`, each with the message's hash as `goal`. A duplicate is
  answered by `end` with `"duplicate": true`. A divergence is answered by `refuse` with
  reason `diverged` and the chain's `head`.
- Subscriptions: the body may carry `{"cursor": commit}`. The first answer is
  `{"commit", "scope", "behind"}`; later answers are `{"commit", "scope", "names"}`. The
  subscriber ends it with a proof on `end/sub/<scope>` whose body names the goal.
- Capabilities: an invocation reaches the handler as a goal on the same path with body
  `{"goal", "from": {"id", "login"}, "args"}`. The handler replies with proofs on
  `answer/cap/…`, `end/cap/…` or `refuse/cap/…` whose bodies name that goal.
- Manifests (section 6): `mode` (`linear` is answered exactly once), `readOnly` and
  `requires` with readiness. A proof on `manifest/…` carries `{"manifest"}`, `{"value"}` or
  `{"tombstone": true}`; a goal there inspects; `sub/manifest/<prefix…>` follows changes.
  A capability that is not ready refuses with reason `not_ready` and what is missing.
- A manifest with `variable: true` binds a variable, handled by the instance: a goal on it
  reads, a goal with `{"set": v}` writes. A goal on a name nothing is bound to is refused
  as `unbound`. Capabilities are visible only to accounts that may use, state or
  have been shown them; to others an inspection answers `not_found`.
- Roles and groups, which the sections above do not cover: see `server/README.md`. Groups
  are the account authority's and are reached through `cap/group/…`. They decide the
  root principal's rights in section 4; a token's caveats still only narrow them.
- Section 9: the Python driver's handle has `step`, `read`, `write`, `narrow`, `drop`,
  `subscribe`, `session`, and under `cap/`: `serve`, `publish`, `withdraw`, `inspect`,
  `list`, `watch`, `bind`, `get`, `set`, and for pools `deposit`, `reserve`,
  `consume`, `release`; `eval`, `delegate`, `revoke_step`; for administrators `define_role`, `attach` and `detach`; and `group`.
- Section 8: TCP and WebSocket, on one port. Drivers: Python (`drivers/python`),
  TypeScript for Node and browsers (`drivers/typescript`), Rust (`drivers/rust`).
- Credit and ending an invocation (section 7) are implemented by the instance and the Python
  driver. The TypeScript and Rust drivers do not count answers yet.
- Not implemented: `evaluates` and `stream` in manifests, raw streams (section 7), WebRTC
  data channels.
