# graphlang driver for Python

`graphlang.py` is the driver: one kind of handle (`step`, `read`, `write`, `narrow`,
`drop`, `subscribe`, `serve`, `eval`, `delegate` and the rest), as in [`docs/protocol.md`](../../docs/protocol.md) section 9. Standard library
only.

`facts.py` is a durable fact table on an instance, with the shape of robo1's
`persist_fact` / `load_facts` hooks. Each fact is a named pointer in one scope.

`test_driver.py` runs both against a real instance, including a restart:

    cd ../../server && lake build
    cd ../drivers/python && python3 test_driver.py ../../server/.lake/build/bin/graphlang-node

`graphlang.login(port, name, password)` logs in through the protocol. A connection that
serves a capability or holds a subscription reconnects by itself and declares them again.

Signed delegation uses `ssh-keygen` for Ed25519 keys and signatures (`graphlang.Key`,
`graphlang.Signed`, `graphlang.signed`), so nothing beyond the standard library and OpenSSH
is needed.

Version 0 limits: loopback TCP only, threads and blocking I/O (the fact table wraps it for
asyncio), one `ssh-keygen` process per signed message.
