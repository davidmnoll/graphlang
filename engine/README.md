# graphlang engine

The default store: an append-only content-addressed log of nodes on disk (`Log.lean`), the
graph over it that answers the capability to persist (`Graph.lean`: versions are nodes, and
a commit is merged place by place), queries (type patterns, SQL, Datalog) and a socket.
Started as a copy of pudding's `pudding-db` (commit `8a060d2`); the files from there keep
the namespace `PuddingDB`. MIT, see `LICENSE.pudding`.

```sh
lake build
lake build fileTests graphTests && .lake/build/bin/fileTests && .lake/build/bin/graphTests
```

Lean `v4.36.0`. Depends on `../formal` (the proofs this code is checked against) and
`leancrypto`. One C file, `native/file.c`, for positional file I/O.

The store is optional. It is what a graphlang instance serves under `store/`, `commit/`,
`sub/` and `node/` unless something else is attached there.

| Backend | State |
|---|---|
| On-disk log (this package) | builds, tests pass |
| In-memory model (`formal/Graphlang/Store/Model.lean`) | used by the proofs |
| PostgreSQL | planned, nothing written |
| WebAssembly build for browsers | planned, nothing written |

The socket service and its executable are in [`../server`](../server/README.md), because
they need [`../accounts`](../accounts/README.md).
