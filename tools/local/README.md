# Local Graphlang

Build from the checkout with `(cd server && lake build graphlang-node)`. Put
`tools/local/graphlang` and `server/.lake/build/bin/graphlang-node` on PATH with
symlinks to their absolute paths. The launcher uses Python 3 and the checkout's
driver. Web mode also uses Node 26 to strip TypeScript types from the driver.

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
query `store/public` and declare and answer `cap/local/browser/inputs`.
Choose **Query server** to see persistent values. Enter a name and value, then
choose **Write locally**. Run the following in the second terminal.

```sh
graphlang inputs
graphlang inputs mess
```

Both stores accept `{"language":"pointers","prefix":"mess"}`. The optional prefix
selects names. The CLI queries the browser through the node and the tab answers
from memory. Reloading clears the tab. Closing it withdraws the capability.
A query transmits the matched values to the requester. It creates no public
pointers. The tab is a small capability module with a pointer store, without a
full Lean instance or SQL engine.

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
```

The default node is 1. The web module connects there. Three separate processes
listen on loopback ports 55451–55453, with a write quorum of two. The single
node listens on 55433. The two profiles have separate stores, local admin
credentials and secrets under `~/.local/share/graphlang/{single,cluster}`.
Set `GRAPHLANG_HOME` in both terminals to use another directory. Use these
profiles for local development. The local CLI logs in as the profile administrator.

Run `python3 tools/local/test_local.py` with the ports free to test restart,
cross-replica writes and both directions of the web module over WebSocket in Node.
