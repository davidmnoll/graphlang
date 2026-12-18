# graphlang engine

The default store: an append-only content-addressed log on disk, with versions, history,
queries (type patterns, SQL, Datalog) and a socket. Copied from pudding's `pudding-db`
(commit `8a060d2`, plus `Ejected.lean`, which was untracked there on 2026-12-18). Only
`import` lines were changed; the namespace is still `PuddingDB`. MIT, see `LICENSE.pudding`.

```sh
lake build
lake build fileTests storeTests && .lake/build/bin/fileTests && .lake/build/bin/storeTests
```

Lean `v4.36.0`. Depends on `../formal` (the proofs this code is checked against) and
`leancrypto`. One C file, `native/file.c`, for positional file I/O.

The store is optional. It is what a graphlang instance serves under `store/`, `commit/`,
`sub/` and `node/` unless something else is attached there.

| Backend | State |
|---|---|
| On-disk log (this package) | builds, tests pass |
| In-memory model (`formal/Graphlang/Store/Model.lean`) | used by the proofs |
| A document through a parser and printer (`Ejected.lean`, `../formats`) | builds |
| PostgreSQL | planned, nothing written |
| WebAssembly build for browsers | planned, nothing written |

The socket service and its executable are in [`../server`](../server/README.md), because
they need [`../accounts`](../accounts/README.md).
