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

Set `"stream": true` on a native `store/<scope>` type, SQL or Datalog query to receive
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
Only current-head, non-streaming lookups are supported. The local demo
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
