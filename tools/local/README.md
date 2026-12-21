# Local Graphlang

Build from the checkout with `(cd server && lake build graphlang-node)`. Put
`tools/local/graphlang` and `server/.lake/build/bin/graphlang-node` on PATH with
symlinks to their absolute paths. The launcher uses Python 3 and the checkout's
driver. For web mode, run `wasm/build.sh` once after checkout (see
[WASM prerequisites](../../wasm/README.md)). Web mode also uses Node 26 to
strip TypeScript types from the driver.

Run `graphlang start --web` in one terminal. Leave it running and use a second
terminal for the commands below. Omit `--web` for a database alone.

```sh
graphlang put greeting 'hello from disk'
graphlang put count 42 --json
graphlang get greeting
graphlang ls
graphlang delete count
```

Keys are named pointers in the public scope. Values default to text. With
`--json`, use a Graphlang wire value such as an integer, list or constructor.
The printed write result is a commit ID. Ctrl+C stops the child processes.
Restarting the same profile reopens the data.

## Two directions

Open the private URL printed at startup in one tab. The URL allows a browser to
obtain a one-hour delegation for its own key. Keep it private. The browser can
query and subscribe to `store/public`, and declare, query and answer
`cap/local/browser/inputs`. It has no public write grant.

Try this in the second terminal.

```sh
graphlang put greeting '{"Document.mk":{"title":"Hi","body":"From disk","other":42}}' --json
```

Choose **Write locally** with the default `selectedDocument` and `greeting`.
The server asks the tab for that key and looks up the document. The page
shows the whole selected value. Try a projection from the terminal.

```sh
graphlang selected --field title --field body
graphlang put greeting 'updated'
graphlang inputs
graphlang inputs sel
```

The page follows selection changes and public commits. The tab stores inputs in
its own Lean WASM instance. Reloading clears the inputs. Closing the tab withdraws
the capability. A lookup sends only the requested selection and its revision.
Anyone allowed to query the input module can also request a prefix or list all
inputs with `graphlang inputs`. Avoid entering secrets. **List all server values**
does a separate public listing.

`graphlang selected KEY --scope files` reads a different input and uses its
value as a filename in an already synced files scope. The CLI uses the local
administrator grant. The page itself only has public store access.

## Query several modules

With the tab connected, write a local input named `search` with value `lake`.
Run these commands in the second terminal.

```sh
graphlang put note1 '{"Document.mk":{"title":"At the lake","author":"Ada"}}' --json
graphlang put note2 '{"Document.mk":{"title":"The hill","author":"Bob"}}' --json
graphlang sql 'SELECT d.value.title FROM d,i WHERE i.name = $key AND d.value.title CONTAINS i.value' \
  --module d=store/public --module i=cap/local/browser/inputs --params '{"key":"search"}'
```

Only `At the lake` matches. Replace the SQL with the following to count
matching documents by author.

```sql
SELECT d.value.author, COUNT(*) FROM d,i
WHERE i.name = $key AND d.value.title CONTAINS i.value
GROUP BY d.value.author ORDER BY count DESC
```

Add `--mode explain` to inspect the plan without reading the inputs.
The live selection on the page uses the same SQL interface with
`d.name = i.value`, which the planner turns into an indexed read.
See [the protocol](../../docs/protocol.md#sql-over-modules) for the
three-module file example and current limits. In cluster mode, use
`--cluster` on the default node where the tab is connected.

The same backend accepts type queries, positive recursive Datalog rules,
semantic triple patterns and a read-only GraphQL selection subset. Use
`graphlang query request.json` or pass JSON on stdin. For example, try
a two-hop query in the single-node profile.

```sh
graphlang put edge1 '{"Triple.mk":{"subject":"A","predicate":"links","object":"B"}}' --json
graphlang put edge2 '{"Triple.mk":{"subject":"B","predicate":"links","object":"C"}}' --json
graphlang query - <<'JSON'
{"language":"triples","modules":{"d":["store","public"]},
 "spec":{"select":["$x","$z"],"where":[["d","$x","links","$y"],["d","$y","links","$z"]]}}
JSON
```

The rows include `["A","C"]`. See [the shared plan and examples](../../docs/protocol.md#one-module-query-plan)
for type constraints, recursion and nested selections.

## Pull a finite prefix

With `graphlang start` running, ask for four answers from an unbounded rule.
The store supplies the scope for the query. There is no need to insert
any records first.

```sh
graphlang query - --take 4 <<'JSON'
{
  "language":"datalog","modules":{"d":["store","public"]},
  "spec":{"sources":[],"output":"nat","rules":[
    {"head":{"relation":"nat","terms":[0]},"body":[]},
    {"head":{"relation":"nat","terms":[{"$ctor":"Succ","fields":{"pred":"$x"}}]},
     "body":[{"relation":"nat","terms":["$x"]}]}
  ]}
}
JSON
```

The result starts at zero, adds one successor per row and reports
`exhaustive: false`. The CLI cancels the remaining search. Use the
[streaming API](../../docs/protocol.md#pulling-module-queries) to take
another prefix from the same cursor or observe a cyclic object.

## Three replicas

```sh
# Terminal one
graphlang start --cluster --web
# Terminal two
graphlang put greeting 'from one' --cluster
graphlang get greeting --cluster --node 2
graphlang put greeting 'from three' --cluster --node 3
graphlang get greeting --cluster
graphlang inputs --cluster
graphlang selected --cluster  # use node 1, where the tab is connected
```

The default node is 1. The web module connects there. Three separate processes
listen on loopback ports 55451–55453, with a write quorum of two. The single
node listens on 55433. The two profiles have separate stores, local admin
credentials and secrets under `~/.local/share/graphlang/{single,cluster}`.
Set `GRAPHLANG_HOME` in both terminals to use another directory. Use these
profiles for local development. The local CLI logs in as the profile administrator.

Run `python3 tools/local/test_local.py` with the ports free to test restart,
cross-replica writes and both directions of the web module over WebSocket in Node.
