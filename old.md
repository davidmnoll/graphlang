# Rebuilding from the kernel

Use `git show 0b39916:server/GraphlangServer/RuleStream.lean` to inspect the last committed implementation before the reset. The original checkout also has a local snapshot at `artifacts/before-kernel-dpeeYI.tar.gz` with subsequent uncommitted work. Git ignores that archive.

| Former source | What to recover through the kernel |
| --- | --- |
| `server/GraphlangServer/Reduction.lean`, `RuleStream.lean`, `GraphEval.lean` | Lazy alternatives, joins, shared bindings, suspended goals and proof history. The retired implementation dispatched register instructions and managed a host worklist. |
| `engine/GraphlangEngine`, `formal/Graphlang/Store`, `Mesh/Unfold.lean` | Persistent content addressing, cursors, indexed lookup, replay and incremental observation. Check agreement with the kernel before using optimized operations. |
| `formal/Graphlang/Kernel`, `Mesh`, `Foundations` | Structural data, dependent typing, multiplicity, residuation, modalities and distributed proofs. The snapshot includes the recent keyed product correspondence in `Mesh/Dependent.lean`. |
| `server`, `accounts`, `formats`, `drivers`, `tools/local` | Peer queries, authority, replication, subscriptions, files, browser modules and client protocols. Keep I/O at capability boundaries. |
| `cpp`, `src`, `js`, `py`, `prove` | Earlier storage, rewriting, visualization and mathematical experiments. |

The previous WASM entry point also maintained a private pointer store and selected evaluation policies from request fields. Rebuild features as ordinary workspaces and require a kernel witness for executable behavior.
