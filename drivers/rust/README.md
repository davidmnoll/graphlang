# graphlang driver for Rust

`src/lib.rs`: one kind of handle, as in [`docs/protocol.md`](../../docs/protocol.md)
section 9. Blocking, one reader thread per connection. Depends on `serde_json` and `sha2`;
signed delegation uses `ssh-keygen` for keys and signatures.

    cd ../../server && lake build
    cd ../drivers/rust && GRAPHLANG_NODE="$PWD/../../server/.lake/build/bin/graphlang-node" cargo test

Without `GRAPHLANG_NODE` the test is skipped. Covered: sessions, the store, variables,
evaluation, serving and invoking a capability, following changes, signed delegation.

Not done: reconnecting, pools, roles and groups have no helpers here yet (they are plain
`read` and `write` calls); TCP only.
