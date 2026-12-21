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

## Development station routing

`station.StationRouter(handle, station, on_change)` watches the durable rules
variable and live stream and role manifests. Start and stop it off the asyncio
thread. Pass `routes.submit` as the callback for a `station.WebRTCRoutes` instance
created on the media loop. Supply the shared StationFeed for a camera path,
the viewer's WebSocket and peer connection, the negotiated cue peer and an async
renegotiation callback. After stopping the router, await `routes.close()`.
The adapter handles video senders and data-channel lifetime. Signaling, cue
validation, reconnect policy and safety controls remain with the application.
This is a development integration. It is not installed in a running Robo1 server.

`test_station_routing.py` exercises the Graphlang node, including restart and
withdrawal. To exercise the same route callbacks with synthetic video and a data
channel using a neighboring Robo1 checkout, run from the Graphlang root

    PYTHONPATH=../robo1/api ../robo1/api/.venv/bin/python drivers/python/test_station_media.py

## Importing stores and handlers

Use a root handle with the native rights for the operations you need.
The same query can run against different providers.

```python
query = {"language": "pointers", "prefix": "draft"}
records = node.include("store", "public")
inputs = node.include("cap", "local", "browser", "inputs")
stored = records.query(query)[0]["pointers"]
live = inputs.query(query)[0]["pointers"]
```

With the files module running under its default login, use
`node.include("store", "files").query(query)` for the synchronized pointers,
`node.include("cap", "files", "sync").invoke({})` to schedule a sync, and
`node.include("cap", "files", "report").query()` for its latest report.
A sync acknowledgement means the request was scheduled. Read the report
for conflicts. A separate invocation is a new request.

Store imports also support `commit(transaction)`, `subscribe(callback, cursor=None)`
and `stream(request)`. Publish a live handler with
`node.include("cap", login, "example").serve("query", handler)` or use
`"invoke"` for a linear answer. A handler runs on the provider's connection.
Choose grants in the optional manifest. See the
[wire protocol](../../docs/protocol.md#51-including-a-module) and
`test_modules.py` for delegation and revocation examples.

## Demand-driven module queries

For a [module query](../../docs/protocol.md#pulling-module-queries), opening the
cursor pins a store commit. Each call requests only the remaining answer count.
Use a context manager so leaving the block cancels a suspended search.

```python
with node.include("store", "public").stream(request) as cursor:
    first = cursor.take(1)
    more = cursor.take(3)
    print(cursor.commit, cursor.exhaustive)
```

A short prefix does not require solving the rest of a recursive query.
Only an exhaustive end marker sets `cursor.exhaustive` to true.
