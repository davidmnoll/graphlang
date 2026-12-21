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
