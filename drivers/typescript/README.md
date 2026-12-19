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
