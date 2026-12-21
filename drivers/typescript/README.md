# graphlang driver for TypeScript

`graphlang.ts`: one kind of handle, as in [`docs/protocol.md`](../../docs/protocol.md)
section 9. No dependencies. Hashing and Ed25519 use WebCrypto, so the same file runs in Node
and in browsers. A number is a TCP port (Node only); a `ws://` or `wss://` address is a
WebSocket, which is what a browser uses.

    cd ../../server && lake build
    cd ../drivers/typescript && node test_driver.ts "$PWD/../../server/.lake/build/bin/graphlang-node"

The test drives a real instance over TCP and over a WebSocket: sessions, the store,
variables, evaluation, a capability served on one connection and invoked from another,
following changes, a pool, and signed delegation with keys made in the driver.

Not done: the browser path is exercised from Node's WebSocket client, not in a browser.
Node runs the file directly by stripping its types; there is no build step or package.

## Module imports

```ts
const records = node.include("store", "public");
const [saved] = await records.query({language: "pointers", prefix: ""});
const inputs = node.include("cap", "local", "browser", "inputs");
await inputs.serve("query", request => tabStore.read(request));
```

Here `tabStore` is local to the provider. A separate authorized caller can
query the same capability name with `inputs.query(request)`. Store modules also
support `commit(transaction)` and `subscribe(callback, cursor?)`. A provider can
publish a linear operation with `serve("invoke", handler)` and a caller can
use `invoke(args)`. See the [protocol](../../docs/protocol.md#51-including-a-module)
and the [browser implementation](../../tools/local/inputs.js).

## Demand-driven module queries

The included store exposes an async generator for
[module queries](../../docs/protocol.md#pulling-module-queries). Each iteration
grants credit for one more row. Breaking out of the loop cancels the search.

```ts
const rows = [];
for await (const row of node.include("store", "public").stream(request)) {
  rows.push(row);
  if (rows.length === 4) break;
}
```
