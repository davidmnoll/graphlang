# The evaluator as WebAssembly

`./build.sh` compiles the evaluator the instance runs for `cap/eval` to WebAssembly, and
`graphlang-wasm.mjs` loads it in Node or in a page:

    import { load } from './graphlang-wasm.mjs'
    const graphlang = await load()
    graphlang.eval({ term: { a: { ref: ['x'] } }, bound: [{ path: ['x'], value: 3 }] })
    // → { values: [{ a: 3 }], unbound: [] }

The evaluator uses the same node encoding as the server. See
[GraphlangWasm.lean](../server/GraphlangWasm.lean) for the Lean entry points.

## Local pointers

Each `load()` creates an independent, in-memory Lean index of canonical nodes.
A balanced tree indexes names. Prefix reads seek to the first matching key.
Use `limit: 1` to read one pointer and `after: page.next` to resume when the
response has a `next` field. Only the requested page is rendered.
The JavaScript wrapper delivers local notifications after successful mutations.

```js
const stop = graphlang.subscribe(({name, id}) => console.log(name, id))
graphlang.store({op:"put", name:"selectedDocument", value:"memo"})
graphlang.store({op:"pointer", name:"selectedDocument"})
// {id:"1", target:{value:"memo", layout:null}}
graphlang.store({op:"pointers", prefix:"sel"})
graphlang.store({op:"delete", name:"selectedDocument"})
stop()
```

Local revision strings are meaningful only within that instance. The
[web demo](../tools/local/README.md) uses the TypeScript driver for network
requests and exposes only the two read operations.

## Building

Needs Emscripten (`emcc`), `git`, `curl`, and the Lean toolchain. The first build takes a few
minutes; later ones only redo what changed.

    ./build.sh      # writes dist/graphlang.mjs and dist/graphlang.wasm
    ./test.sh       # runs tests/cases.jsonl through the native and the WebAssembly evaluator
                    # and compares the answers

Lean publishes no WebAssembly build of its runtime or core library for this version, so the
script makes one:

1. downloads Lean's source for the toolchain's version, and libuv 1.48.0;
2. finds every module the evaluator imports (`closure.py`; about 730, nearly all of them Lean's
   core library) and has the installed `lean` write C for each from that source;
3. compiles libuv, Lean's runtime and that C with Emscripten;
4. links them with `shim.c`, which starts Lean and passes strings in and out.

It is built single-threaded, so a page needs no cross-origin isolation headers.

## Things to know

- Lean's single-threaded Emscripten path is no longer built upstream. The script works around
  three places where it has fallen behind: one function signature in `runtime/uv/system.cpp`, a
  missing `<mutex>` include, and `lean_initialize`, which `shim.c` defines because the compiler's
  C++ half is not linked. The link also warns about two temporary-file functions whose stubs
  have the wrong signature; nothing here calls them.
- The build follows the Lean version in `server/lean-toolchain`. A new version may need the
  workarounds revisited.
- It has been run in Node only, not yet in a browser.
- Everything downloaded and built is in `build/`, and the result in `dist/`; neither is kept in
  git.
