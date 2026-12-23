# Graphlang

Build with `make` using the pinned Lean toolchain, Emscripten, Python 3, git and curl. Run `make test` with Node.js. Set `WASMTIME_PYTHON=python3` with the `wasmtime` Python package installed to check the same binary in Wasmtime. For the native CLI alone, use `make build`. The native bindings use CommonCrypto on macOS and OpenSSL on Linux.

```sh
kernel=formal/.lake/build/bin/graphlang
lib=$(echo stdlib | "$kernel" | head -1)
printf 'resolve %s commit\n' "$lib" | "$kernel"
```

The CLI uses `.graphlang/` in the working directory. Each response ends with a line containing `.`. `make L R ...` interns a set of address pairs. `rows H` streams the pairs. `lookup H K` seeks an exact key and `prefix H abc` seeks keys beginning with those hexadecimal digits in their zero-padded 256-bit representation. Public addresses use the tag from `formal/data.version`, a hyphen and a 78-digit decimal digest. Bump the tag independently of the app release when the stored representation changes. `head K` and `publish K EXPECTED H` read and conditionally update roots. Use `-` for an absent head.

`apply SCOPE NAME INPUT` constructs an application by resolving a unique alias. `first H` and `run H` take an application address and emit event addresses. Use `get H` and `put PACK` for explicit postorder graph export and import. [Examples](wasm/tests/cases.rows) use one pack per application. `version H` reads the tag without opening the node. For untagged stores, export with the original binary before importing into a separate store.

In WASM, `graph.versionOf(h)` identifies a node. Mount a reader with `load({versions: new Map([[older.dataVersion, older]])})`, where `older` is an instance for the source format. `await graph.migrate(h)` rebuilds the reachable rows under the current version and returns an unpublished root. Pass a live query result as the second argument for a remote source. If the row semantics changed, apply a conversion program before publishing.

```js
import {load} from './wasm/dist/graphlang-wasm.mjs'
const graph = await load()
const commit = await graph.lookup(graph.stdlib, 'commit')
const scope = await graph.bind(graph.empty, 'save', commit)
const state = await graph.named({library: graph.stdlib})
const version = await graph.call('save', {state}, {scope})
console.log(await graph.call('state', version) === state)
```

Aliases are rows keyed by structural UTF-8 names. Binding returns a new scope. Repeating the same binding is idempotent and a different value for that name is a conflict. `graph.call` returns the first answer and defaults to the embedded stdlib. Use `for await (const answer of graph.evaluate(program, input))` for all answers.

An export carries a plan, an optional argument projection and a handler key. The stdlib includes `eval`, `lookup`, `bind`, `commit`, `parents`, `state`, `ancestor`, `merge` and `changes`. A missing custom handler fails at invocation. Pass a per-call `handlers` map keyed by capability nodes to supply host authority.

Serve both files in `wasm/dist` together. `load({bytes, store})` accepts a trusted provider with `make(pairs)` and `rows(handle)` in key order. Keyed queries require `seek(handle,key)` yielding triples of original row position, value and key. Handles are whitespace-free strings.

The build embeds the stdlib head shared by the stores in [stdlib.conf](formal/stdlib.conf), using the last agreed snapshot or the bootstrap when offline. The sole configured peer is the local directory. Agreement trusts those stores.

See [old.md](old.md) for retired work.
