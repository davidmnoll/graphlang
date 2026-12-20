# How fos, pudding and robo1 would integrate

This describes the intended end state. The first pieces exist: an instance (`server/`, `graphlang-node`) and a Python driver with a fact table (`drivers/python`). The rest is not built.

## What graphlang would ship

- `formal/`: the Lean definitions and proofs. Lean projects depend on it directly.
- **A driver per language** (Rust, TypeScript and Python in `drivers/`, and Lean). A driver is small:
  the envelope, canonical JSON, SHA-256, Ed25519, tokens, chain admission, and a handler
  registry. All drivers are checked against one set of test vectors generated from Lean.
  Whether the TypeScript and Python drivers are written natively or built from the Rust one
  is open; the interface below is the same either way.
- **Modules.** A module is a peer that declares capabilities. The database, the document
  formats and an application's own handlers are all modules and attach the same way.

Each driver exposes one thing: handles. A handle is a position plus the grant that reached
it, and every handle has the same five operations ([`protocol.md`](./protocol.md), section 9).

```
me    = graphlang.open(key)                 # a handle on this peer's own root
db    = me.step("peers").step(name)         # a handle on a connection

# 1. ask
rows  = db.step("store").step(scope).read(q)        # rows is a handle on the answers
rows.read(credit=10)                                # pull

# 2. serve
me.step("manifest").step("cap").step(name).write(manifest)
for req in me.step("cap").step(name).read():        # each request is a handle
    req.write(answer)

# 3. evaluate: as 2, with `evaluates` in the manifest

# delegate, then take it back
guest = db.step("store").step(scope).narrow(read_only)
me.step("grant").step(other).write(guest)
guest.drop()
```

There are no separate connection, stream or request objects. Transports are plugged in by
the application, which already owns its sockets.

### The store is part of graphlang

A graphlang instance comes with a store, [`engine/`](../engine/README.md), serving
`store/`, `commit/`, `sub/` and `node/`. It is the default, not a requirement: an instance
can attach a different backend at those positions (a document through a format, an
existing database behind an adapter, later PostgreSQL) or none. Application code reads a
handle under `store/` either way, and grants are checked either way.

Backends do not promise the same things. The default gives commits, merge, history and
subscriptions, with proofs. A document gives read and checked write-through only. Each
backend's manifest says which it supports.

An instance is a Lean program. Applications in other languages run it as a local service
and reach it through a driver. Browsers hold handles on an instance elsewhere until there
is a WebAssembly build.

## robo1

The closest fit: its broker already speaks goal/proof with `prev` chains.

| Today | After |
|---|---|
| `CapMessage` JSON on WebSocket and the `cap` data channel | the envelope, on the same transports |
| `_Chain.admit`, 64-entry window | graphlang chain admission |
| `register_provider(glob, handler)`, goal sinks | write a manifest, read requests as handles |
| connection ids, subscription ids, drive grant and resume tokens | handles; releasing a seat is `drop` |
| `Manifest` | graphlang manifest (same fields, plus contract) |
| roles looked up on the server, `writer == "server"` bypass | roles become tokens the server mints; the bypass becomes the server's own root right |
| `subscribe(prefix, replay=True)` over `CapabilityFact` | `subscribe` over the graphlang store |
| `composition.py` contracts and `Run` | contracts from the manifest; `Run` stays in robo1 until it is formalized |
| hosts with `provider_input` | peers that evaluate |

Unchanged: video, audio and control channels, the 20 Hz aggregator, the motor watchdog and
E-stop. These never depended on the broker being reachable and still must not.

Main cost: messages gain signatures and tokens, so every client (browser, ros-bridge,
device-cli, desktop) needs a key and the binding.

## pudding

A Lean project, so it can import `formal/` as a Lake dependency.

| Today | After |
|---|---|
| `pudding-db` (store, log, queries) | removed from pudding; graphlang's `engine/` and `formal/` |
| Markdown, HTML, YAML, LaTeX and Lean formats | graphlang's `formats/` |
| socket ops `read`, `query`, `commit`, `grant`, `revoke` | pudding serves `store/`, `commit/`, `grant/`, `revoke/` |
| length-prefixed JSON framing | the same framing, carrying envelopes |
| `Limits`, chained `Grant` | graphlang tokens |
| `Plugins.Module grants` | a plugin is a peer that declares capabilities |
| editor event stream (protobuf) | `subscribe`; the protobuf encoding can stay as a raw stream at first |
| Cups mesh in Python (`mesh.find`, `object.get`, `proof.submit`) | the Python binding; these become `fetch`, `query` and `invoke` |

Pudding becomes an application on graphlang: the website, notebooks, accounts and
administration. Its permission
proofs (`Current σ`) stay in pudding until their dependencies are separated, then move.

Main cost: the Lean driver. Pudding's database is written in Lean, so it needs the envelope,
tokens and chain admission in Lean; the definitions in `formal/` are executable and are the
starting point.

## fos

The largest change, and fos is already mid-migration with about 70 files importing modules
that were deleted.

| Today | After |
|---|---|
| `shared/kernel/Fos*.lean`, `witness_eval.rs` | live in graphlang; fos depends on them |
| `Handle`, `cd`, `rows`, `add` | graphlang handles; the same shape |
| `Link { read, store }`, `Persistence` | a handle on an attached module |
| `register`, `install`, `Receiver.receive` | write a manifest, read requests as handles |
| three delivery paths (`invocation.ts`, `attachment-host.ts`, `peer.ts`) | one: the protocol |
| `signed-peer.ts`, `fos-peer/1` | the envelope and tokens |
| `Request`, `Answer`, `Refusal`, `Candidate` | goal, `answer`, `refuse`, a stream of answers |
| `MARKER` dispatch, modality rows | peers that evaluate |
| Markdown/YAML runner, evaluator, UI as sub-peers | each a peer under the device root |

Main costs: addresses change from sha3 to SHA-256, so stored data needs a version bump and
a migration; and the legacy backend and web code must move to the handle API first, which
fos needs regardless.

## Suggested order

1. robo1, because the shape already matches and it exercises streams and real transports.
2. pudding, because it makes graphlang's store real and removes the duplicated Lean files.
3. fos, once the other two have settled the interface.
