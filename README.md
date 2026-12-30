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

For a native build, use `let (stage, lib) ← disk.withLibrary` once. Resolve programs against `lib` and run all construction queries on `stage`. Use `discard (disk.copyFrom stage handler)` before registering the handler. This checks transfer permissions and saves the reachable graph, skipping subtrees already present. Copy any independently published roots before discarding the stage. The stage cannot update heads.

Native builds and the default WASM store embed a CID index and read library nodes on demand. If a native application needs the entire library in its durable store, use `let lib ← disk.ensureLibrary`. It checks the installed root before doing any installation. Reserve `installStdlib` for stores that need to replay every row. Pure `Store.query?` calls on disk stage intermediate nodes and retain the answer. Callback handlers still see intermediate writes directly.

An ordinary record collection can evaluate sibling rows concurrently. Each row still evaluates its key before its value. The kernel joins by plan order and preserves the original keys, including distinct positions with equal values. Nested jobs share the outer scheduling bound. Ordered folds and streams stay sequential. Collections with capability grants also stay sequential unless field 12 of the collection config is the empty node. This drops grants for the row evaluations and retains them for the continuation.

Build a record program in one call with `template.record({fields})`. Each row of `fields` is a value program on the left and its literal key on the right. Use positional keys for list items. For pure siblings inside a handler, pass `grants` set to the empty graph node. For example, in Lean with a store `s`, template scope `templates` and two program handles,

```lean
let fields ← s.named [("header", header), ("content", content)]
let args ← s.named [("fields", fields), ("grants", ← s.putRows [])]
let some program ← s.query? templates "record" args | throw (IO.userError "missing record")
```

Only include fields the consumer needs. Evaluation is eager. Put independent work in the same record and pass its result to the next program. Read heads before entering a grant-free record. Child jobs do not start nested batches.

The standard library includes `formats.markdown`, `formats.yaml` and `formats.html`. Each is a `lens.format` scope. Call `get({source})` with a typed string, `put({source,value})` to edit the tree while retaining the source layout, or `create({value})` to print with fresh layout. The lower-level `parse` takes the string directly and returns a positional pair of tree and layout. Pass that pair to `print`. All three work without host registrations.

For a page, put a `template.call` of each file's `get` in a separate field of one `template.record`. Pass the resulting record to the page composer. A composed lens still runs its outer read before the inner read. For two edits to one document, edit the shared tree and print once.

Markdown yields a list of blocks, HTML a document with children, and YAML a scalar, list or map. These grammars cover a subset of each format. Unrepresentable source is preserved as raw text. A print that would change the requested tree gives no answer. Parsing leaves template expressions unexpanded and does no highlighting, math rendering or HTML sanitization.

Native queries use batches of up to four rows. WASM defaults to at most two per collection, overlapping local scratch reads on one reactor to reduce messaging costs. `load({parallelism: 1})` serializes collections. An explicit higher count allows worker execution. Overlap helps when independent reads have latency. Small in-memory expressions can be faster serially.

Separately, `graph.query('rows', record, emit, {continuation, concurrency: 4})` can run up to four graph continuations at once. Build the continuation with `await graph.continuation(program)`. The program receives the row, including its original key. Keep that key in the result when rebuilding an indexed record, since answers can arrive in any order. The default concurrency is one. Use it for ordered effects. The WASM worker pool bounds CPU parallelism. Live replay and custom streams retain their own scheduling.

Aliases are rows keyed by structural UTF-8 names. Binding returns a new scope. Repeating the same binding is idempotent and a different value for that name is a conflict. `graph.call` returns the first answer and defaults to the embedded stdlib. Use `for await (const answer of graph.evaluate(program, input))` for all answers.

An export carries a plan, an optional argument projection and a handler key. The stdlib includes `eval`, `lookup`, `bind`, `commit`, `parents`, `state`, `ancestor`, `merge` and `changes`. A missing custom handler fails at invocation. Pass a per-call `handlers` map keyed by capability nodes to supply host authority.

Serve both files in `wasm/dist` together. `load({bytes, store})` accepts a trusted provider with `make(pairs)` and `rows(handle)` in key order. Keyed queries require `seek(handle,key)` yielding triples of original row position, value and key. Handles are whitespace-free strings.

The build embeds the stdlib head shared by the stores in [stdlib.conf](formal/stdlib.conf), using the last agreed snapshot or the bootstrap when offline. The sole configured peer is the local directory. Agreement trusts those stores.

### HTTP and WebSockets

Run `make` to build the native server and matching browser runtime. Register a host in the working directory's store, then run HTTP and UDP together. TCP and UDP can share a port number. Omit the UDP arguments to serve HTTP alone.

```sh
kernel=formal/.lake/build/bin/graphlang
"$kernel" --create-superuser
printf 'domain set localhost index\ncron install webTicks\n' | "$kernel" --batch .graphlang
"$kernel" --http 127.0.0.1 8080 --udp 127.0.0.1 8080 stun
```

Visit `http://localhost:8080/_admin` to sign in. The server graph selects the visible data and the client graph builds the dashboard and forms. The `index` graph also serves a placeholder at `/` and an echo WebSocket at `/ws`.

### Graph workspace

An instance administrator can follow **Graph workspace** to `/_admin/graph`. The `workspace` graph renders HTML forms and edits the instance's `graph.workspace` head. Search matches substrings of the current directory's right keys, ignoring case. **Edit** changes the left value. Use **+ Type** to name a type based on Text, Integer, Boolean, Markdown, YAML or HTML. Type fields suggest registered names. Set a directory's accepted type to narrow processing. Other data stays editable below the matches. **Run** applies a text function to eligible files.

**+ Variable** creates a directory with a right-key type and an optional substring constraint. Search **Handler** or expand **Capabilities and functions** for input and output types. The workspace offers the parsed key (None), creation time in milliseconds, 32 random bytes as hex, SHA-256 of UTF-8 text as hex, WebSocket replies and functions in the parent directory. Only workspace grants are selectable.

For example, create an Uppercase function called `Shout`, choose `Function / Shout` on a variable directory, then press **Play** in its parent. Each matching text value produces an uppercase row under the same key. Text handlers also accept named types based on Text. The key constraint and value type are checked separately. Play resolves the current function and fills missing rows only. Existing results keep their edits. If the function is missing, choose another handler before playing.

Local callbacks such as the clock need no credentials. For a remote listener, choose **WebSocket**, save, then click **Attach**. Use the displayed single-use code within five minutes to open a WebSocket on the same host and port at `/_admin/graph` with `Authorization: Bearer <code>`. Use WSS for remote connections. Only the first authenticated connection creates an Ed25519 keypair. Its first JSON frame supplies `publicKey` and a one-hour reconnect JWT in `token`. Reconnect with that JWT in place of the code. Only one listener can connect at a time. Reattaching or restarting the server revokes the grant. Keep both bearer secrets out of URLs and workspace rows.

On Play, the listener receives a signed compact JWT per new match. Check the Ed25519 signature with the supplied raw base64url public key and check `typ=graph-message+jwt`, expiry, issuer, audience and subject against the attachment. Read `id`, `right`, `type` and `value`. Reply in a text frame such as `{"id":"<same id>","value":"completed"}` within eight seconds. Responses are text up to 3,000 UTF-8 bytes. A missing reply or a conflicting edit prevents publication. A retry can call the service again, so handle external effects idempotently.

Run `--create-superuser` once in the instance directory, even before registering any domains. It assigns the directory’s administrator role and writes `GRAPHLANG_ADMIN_USER` and `GRAPHLANG_ADMIN_PASSWORD` to a new mode-0600 `.env`. It refuses to overwrite an existing file. Treat the file as a plaintext secret. To designate an existing account instead, use the trusted CLI command `auth bootstrapAdmin NAME` while the administrator role is still vacant.

Send these commands to the trusted CLI on stdin from the same directory.

- `domain set HOST PROGRAM [SCOPE_CID]` publishes a handler and an optional data scope under the `http.domains` head. PROGRAM is a callable CID or stdlib name. For example, `domain set localhost webEcho` switches to a plain page with POST echo. Registrations pin the resolved CID.
- `domain list` shows the host, handler and scope. `domain remove HOST` unregisters it. Requests and WebSocket messages read the current registration. Unknown hosts receive HTTP 421. Configure DNS separately.
- `auth register NAME PASSWORD` returns a user ID. Use a password of at least 15 characters. Use `auth grantApp OWNER_ID localhost USER_ID` for additional members.
- `cron install webTicks` merges the schedule into the store's `cron` head. The HTTP process runs the existing scheduler. The graph selects UTC seconds 0, 10, 20, 30, 40 and 50. Jobs without a source receive the selected slot. Accepted answers from jobs with an `output` channel advance that channel's `cron.output` head. Cron history remains in the store.

The `commands` graph describes the arguments, output columns and head grant for each registry command. `domainRegistry.set` takes `{domain, handler, scope}`, `remove` takes `{domain}`, and `list` streams triples. Programs receive a grant for one head. `head.read` observes it and `head.compareExchange` publishes only against that observation. The CLI parses HTTP authorities, resolves node references and prints results. Direct graph callers supply canonical host names.

The `runtime` scope exposes `clock`, `random` (32 bytes), `sha256` and schedule installation via `install` with a writable grant for the cron head. Its `receive`, `observe` and `send` programs read the current request body, project request metadata and build a body reply. Socket I/O stays with the listener. WASM callers can supply `await g.runtimeGrants()` or a fresh `await g.headGrant(branch, {write:true})` as handlers. Trusted commands can update heads. The HTTP handler can read its domain’s public head.

The `http` graph looks up the domain and invokes its handler. The `index` handler serves a loader and the two build assets from `wasm/dist` (override with `GRAPHLANG_WEB_DIST`). Each page starts a fresh in-memory WASM instance. The client runs `webRequest` for initial and live form input, exchanges binary graph deltas over WebSocket and runs `webView` locally. Its result is a typed DOM list. The login and dashboard programs use `forms.controls` with the queries in `webQueries`. The binding renders the tree and updates matching `data-region` elements. The client has no reader for the server store and saves no page data to IndexedDB.

The instance administrator can sign in on any domain serving the index dashboard, independent of app membership. Cookies and sessions remain host-specific. The dashboard shows active web sessions across domains, the last 24 request summaries, open WebSockets, domain registrations, scheduled jobs, web capabilities, graph programs and directory users. The administrator can create users, reset other users’ passwords and grant or revoke access to the current domain. The first grant on a domain without an app creates one owned by the administrator.

Ordinary members see their own sessions on this host. Both views query named terms in the registered scope (empty by default). Listing and exact lookup use `route` with user, client and session context. The server uses `session.attach` and `session.retire` for sign-in and sign-out. The private session graph holds identifiers derived from random HttpOnly cookies. `httpLive` filters the graph by age and directory revision. Sessions end after one hour, on restart or on a directory change.

Handlers receive `method`, `domain`, `path`, `query`, `body`, `term`, `event` and `authenticated`. Authenticated requests also supply `user`, `current`, `sessions`, `scope` and `context`. The first reply supplies optional `status`, `type`, `location` and `body` fields. No answer gives 404. Return status 101 for `UPGRADE` to accept a WebSocket. Each `TEXT` or `BINARY` message invokes the handler again.

With `format` set to `graph` on upgrade, `body` is the submitted graph. A `model` reply projects flat text fields for queries. A `packet` reply exports every node reachable from the selected root, so construct a fresh public result and keep private references out of it. A `watch` channel on upgrade causes the server to dispatch `CHANGE` with the last request and latest channel value when the head changes.

`graphSocket(graph, url, receive)` opens a primary stream. Use `socket.open(receive)` for another stream to the same endpoint. Each stream supports `await stream.send(root)` and `stream.cancel()`. Delivery is acknowledged when the receive callback finishes. Return from that callback before awaiting another request on the same stream. A slow stream skips intermediate watch values and receives the latest head when ready. `socket.close()` ends all streams.

A binary WebSocket message carries a positive stream number, flags, payload size and up to 16 KiB of payload. Integers use unsigned little-endian base-128 groups. Kinds 1–6 are request, response, change, acknowledgment, cancellation and rejection. Bit 8 means more chunks follow and bit 16 resets the dictionary before the first chunk. A graph payload contains a definition count, each node’s row count and pairs of earlier value/key indices, then a root index. Indices start at zero and are private to each stream and direction. A reconnect starts fresh. Limits are eight streams per connection, 1 MiB per graph message and 65,536 nodes or 131,072 rows per dictionary.

This experimental IPv4 listener accepts one HTTP request per connection, with a 65,535-byte body or individual WebSocket message limit and a 4096-byte limit for URL-encoded forms. Reads time out after 30 seconds outside the graph socket event loop. Sign-in requires a loopback listener and matching Origin. For remote access terminate TLS at a trusted local reverse proxy that preserves Host and Origin and supports WebSocket upgrades.

### HTML and static sites

A registered handler can return a typed DOM list as `body` on GET. Graphlang streams HTML in document order without requiring a loader or JavaScript. The default type for a list is `text/html; charset=utf-8`. Nodes are named constructors `element(name, attributes, children)`, `text(value)`, `comment(value)` and `doctype(value)`. Attributes carry a name and an optional value (`none` for a boolean attribute, `some(val)` for a quoted value). Text and attribute values are escaped. Treat the tree structure, URLs, script and style contents as trusted site code. For composed plain text, set `type` to `text/plain` and return a typed list of strings or integers. Flat byte records and typed binary values are also accepted.

For interactive clients, `await graph.decodeValue(root)` reads a typed tree received over the graph socket. Strings, integers and lists become strings, bigints and arrays. Named constructors become `{name, fields}` with shared subtrees preserved.

To grant file access, set `GRAPHLANG_PUBLIC` to a directory containing a public directory per registered host. For example, a reply with `asset` set to `/style.css` and `type` to `text/css` reads `$GRAPHLANG_PUBLIC/example.org/style.css` for example.org. The graph must route each request. Paths use literal alphanumeric, hyphen, underscore and dot characters, with no hidden components or symlinks. File replies including the runtime use ETags for revalidation. The default policy allows same-origin scripts, stylesheets, images and fonts. Set the reply's `policy` symbol to supply a site-specific Content-Security-Policy.

```sh
export GRAPHLANG_PUBLIC="$PWD/public"
graphlang --export-site example.org built / /news/ /style.css /logo.png
```

Export invokes the same handler without a session for each listed path. It writes into a new directory, mapping trailing slashes and extensionless HTML routes to `index.html`. Include the assets you want to deploy. Redirects and other non-200 replies stop the build. Configure headers and redirects on the separate static host. To serve directly, run `graphlang --http 127.0.0.1 8080` with the same file grant.

#### Element styles and DOM imports

An element can have a typed `style` list. Entries are `declaration(property, value)`, `rule(selector, children)`, `media(query, children)`, `supports(query, children)`, `keyframes(name, children)`, or trusted CSS source text. Each children field is another ordered list. Use `&:hover` or `&[data-tone="Forest"]` to target the generated class. Use CSS custom properties for inherited values. Identical style roots share a class. Stylesheets follow first use in document order and preserve declaration order. HTTP includes the stylesheet in the document and its hash in the default policy. A custom policy must authorize the style. Export writes a content-addressed CSS file at the site root.

Give each accessible element a unique typed string `ref`. A typed `events` list holds `on(name, handler)` or `prevent(name, handler)` entries with string fields. The latter cancels the browser default action synchronously. The reply's `client` record maps handler names to graph programs. Only referenced program closures travel with the HTML. Keep those closures public. Pages with no subscriptions require no runtime. Live interactive sites should route both runtime files as assets. Static export includes them automatically.

The browser attaches to existing nodes and delivers events through `emit` and `depend`. Each program receives a named graph containing `event`, `target`, `state`, `dom`, `catalog`, `imports`, and available event fields such as `key` and `value`. To read a current node, select its ref under `dom`, then call `imports.resolve` with that node, the supplied imports and the catalog as scope. The read grant exposes the tag name, attributes, directly referenced children, leaf text and applicable form properties. No arbitrary document selectors are exposed.

A result can include `state` and a `patch` record keyed by ref. A different state root triggers subscribers to `state`. Patches can update leaf `text`, `value`, `checked` or allowed presentation and accessibility attributes through `attributes` and `remove`. For example, a button can return its target as state and an observer can use that state as the text of an output and the value of a panel's data attribute. Other signals include `mount`, `mutation`, `frame` (requested by returning a frame field), and `response` (for a returned `request` graph sent to the page socket). See the two interchangeable client scopes in `wasm/tests/test_wasm.mjs` under `--http`.

#### Forms from typed queries

Give the graph the input types and the subset required to finish. For example, using the WASM binding,

```js
const forms = await g.lookup(g.stdlib, 'forms')
const text = await g.lookup(await g.lookup(g.stdlib, 'string'), 'type')
const query = await g.named({
  name: await g.symbol('register'),
  fields: await g.named({email: text, topic: await g.lookup(forms, 'strings')}),
  requires: await g.named({email: text}),
  views: await g.named({email: await g.lookup(await g.lookup(forms, 'views'), 'email')})
})
const nodes = await g.call('form', {query, values: g.empty}, {scope: forms})
```

`forms.form` returns a DOM list containing a POST form with a hidden `_form` selector. Use `forms.controls` for just the unanswered inputs inside a custom wrapper. An email view changes the browser input type. Its server type is still text.

The graph walks the types recursively. Keep dots out of field names and item keys since they separate path components. Labels and view overrides use the full path.

| Field type at `x` | Controls |
| --- | --- |
| Text, boolean or text choice | `x` |
| List of text or text choices | Repeated `x` |
| Product | `x.first` and `x.second` |
| Sum | `x.side` selects `left` or `right`, and `x.value` has the selected type |
| Dependent pair | `x.first` selects the type of `x.second` from the cases relation |
| Other lists | `x.0` by default. Set `query.items[x]` to an indexed record of text keys for the desired slots. |

For example, a list of products can use `contacts.0.first` and `contacts.0.second`. When a selector changes, pass the decoded inputs as `query.answers` to redraw the controls or call `forms.resume`. Send all children of a composite field together to complete it. The server reconstructs and checks the typed value against the registered query.

`forms.supply({query, fields, prior})` takes decoded controls and trusted prior answers (initially empty). It returns typed `values`, `missing` requirements and `invalid` fields. For dependent inputs, `forms.resume({query, fields, prior, program})` calls the query program with the new values and returns the report, next query, controls and missing requirements. Keep prior answers on the trusted side. `forms.run({query, fields, prior, complete, incomplete})` calls one of the two graph programs with `{query, values, report}`. Only use the insert continuation for answers meant to be retained.

#### Submitting a form

Bind the form itself to `prevent(submit, send)` and `on(response, result)`. Give the feedback element the ref `note`. Set `method="post"` and use the current page as the action so the same handler works without scripting. In Pudding's client YAML the two programs can be as small as

```yaml
send:
  request: {input: encoded}
result:
  patch:
    note:
      text: {input: response}
```

On submit, `encoded` is a URL-encoded byte record and `form` is a record of successful controls captured before patches run. Each name maps to an indexed record of text values, even for one value. Unchecked boxes are absent. For `topic=art&topic=music&topic=art&blank=`, selecting `topic` then index 1 gives `music`. Index 0 under `blank` gives the empty root. Files contribute only their names. Use `lens.select({scope: form, term: symbol("topic")})` then `lens.select({scope: topics, term: index(1)})`. The binding equivalent is `await g.readText(await g.at(await g.lookup(form, 'topic'), 1))`.

The socket uses the page URL and requires a response subscriber. Route the intended path and select a continuation by method as in [the signupHandler fixture](wasm/tests/test_wasm.mjs). Forward `body` to the selected program.

| Method | Handler contract |
| --- | --- |
| UPGRADE | Return `{status: "101", format: "graph"}`. |
| BINARY | `body` is the client's request root. Return `{packet: forms.dispatch({queries, body})}`. The packet root becomes the client's `response`. |
| POST | `body` is the HTTP payload. Select by the result of `forms.dispatch({queries, body})`. For `"200"` return `runtime.redirect({location: "/thanks"})` (303). For `"413"`, `"422"` or `"429"` return the matching status. |

These expressions describe graph calls. Build them with `template.input`, `literal`, `field`, `call` and `apply`. Graphlang has no general text parser for this notation. The YAML above only needs inputs and records. To branch, call `runtime.choose({scope, term, fallback})` with a record keyed by possible state roots and the current state as term. For an empty test, use one row `[yes, empty]` and fallback `no`. Select programs and use `template.apply` to run only the chosen branch. Page state starts empty. An `on(mount, init)` program can return `{state: "ready"}`. In a patch, `disabled` takes text `"true"` or `"false"`. Include `reset`, `showModal`, `close` or `focus` on the corresponding ref to invoke that method. Omit the field to skip it.

Build `queries` on the server with a row per query keyed by the indexed singleton containing its name. Dispatch removes `_form` before checking the selected query. For a single route without a selector, use `runtime.submit({query, body})`. Unknown names, extra fields, duplicate scalar values and unmet requirements return 422. HTTP requires URL-encoded data (415), valid escapes and UTF-8 (400), and at most 4096 encoded bytes (413).

The registered handler gets one `head.update` per POST or graph packet, limited to ten attempts per peer per fixed minute and 5000 nodes / 12000 rows per entry. The graph inserts a private record with `id`, `received`, `type` and typed `fields` under its form name. The branch key is `{"web.data": host, path: path}`. Trusted local readers can run `head KEY`, then `query LIB state VERSION` and `lookup STATE NAME` to get all matching records from the current state. The visitor gets a status and no read grant.

#### Updating page parts

Publish a named record of public parts under the key `{"web.public": host}` using `publish KEY - ROOT` initially and `publish KEY OLD NEW` for updates. The registered program calls `runtime["head.read"]({})` and selects `current` (empty if unpublished), then the parts it needs. The server fixes the key for the domain and pins the first read for that request. Replacing a part changes the record root without changing the handler.

Only return `cache: "public"` for a representation shared by all anonymous visitors and determined by the route and public head. Eligible GETs without credentials, body or query use ETag revalidation and a server cache of up to 16 pages, 1 MiB each, for 30 seconds. A registry or public head change invalidates reuse. Leave the field out for personalized or time-dependent pages.

### UDP

Run `formal/.lake/build/bin/graphlang --udp 127.0.0.1 3478 stun` after `make build`. The last argument selects a trusted stdlib program or a program CID in the local store. Each invocation receives three byte records in order — datagram, source IPv4 address, and source port in network byte order. Each successful byte-record answer goes back to that sender.

In the web binding, `await graph.udp(await graph.lookup(graph.stdlib, 'stun'), streams)` accepts a readable and writable pair carrying bound UDP messages with `data`, `remoteAddress` and `remotePort`. The caller supplies the streams. Raw UDP requires a socket-capable environment such as an [Isolated Web App](https://developer.chrome.com/docs/iwa/direct-sockets).

The `stun` graph handles 20-byte Binding requests without attributes. It checks the header, copies the transaction ID and computes the IPv4 XOR-MAPPED-ADDRESS.

The experimental `turn` graph also handles authenticated Allocate, ChannelBind, ChannelData in both directions and Refresh (including deletion). For a loopback trial with a UDP peer on port 9000, run the following in a private shell. The client uses username `user` and the generated password. The graph sets the realm to `turn`.

```sh
password=$(openssl rand -hex 32)
printf 'Trial password %s\n' "$password"
GRAPHLANG_HMAC_KEY=$(printf 'user:turn:%s' "$password" | openssl dgst -md5 -binary | xxd -p) \
  formal/.lake/build/bin/graphlang --udp 127.0.0.1 3478 turn --link 127.0.0.1 9000
unset password
```

`--link` grants one additional socket connected to the specified peer, expiring return paths to observed senders and keyed MAC operations. The key stays in the binding. On the web, supply a third argument to `graph.udp` with a second pair of bound streams, their `localAddress` and `localPort`, the allowed `remoteAddress` and `remotePort`, and a Web Crypto HMAC-SHA-1 `key` with sign and verify usage. See `relayDatagrams` in [the tests](wasm/tests/test_wasm.mjs).

For graph authors, the link appends ten input fields in order — socket index, link IP and port, peer IP and port, opaque endpoint token, sender IP concatenated with port, return addresses by slot, values by slot and packet size. `lease(slot, seconds, value)` stores the sender and bytes until expiry, with zero seconds releasing the slot. `send(slot, prefix, body, offset, length)` sends the prefix and exact remaining body. Slot zero selects the configured peer. Other slots select leased senders. Sizes, offsets and durations are two-byte big-endian records. `hmac-sha1(bytes)` signs and `verify-sha1(bytes, tag)` succeeds only for a matching tag.

Use only for private IPv4 testing. This graph has one allocation, one channel and one configured peer. Its wire format accepts a limited attribute order (method attributes, USERNAME, NONCE, REALM, MESSAGE-INTEGRITY). It ignores a trailing FINGERPRINT checksum. The channel grant lasts 300 seconds and the allocation lasts 600 seconds. There is no standalone CreatePermission, Send/Data indication support, general error handling or public-service abuse protection.

### Inherited modalities

For a row `(left, key)`, the left node carries an ordinary row `(mode, symbol("modality"))`. The stdlib `modality` scope supplies three confinement modes. `public` has no constraints, `private` has `transfer` usage zero and `session` has both `transfer` and `persist` usage zero. The kernel checks one use for the requested operation. An omitted slot is unrestricted. Every applicable modality must allow the use.

`modality.annotate({value, mode})` adds the row and returns the new immutable left node. An inline declaration travels with its enclosing graph and is checked before transfer. To retain the parent context when a field is later read by itself, register the parent with `modality mark CID` in the batch CLI or `await g.confine(parent)` in WASM. The graph program `modality.mark` publishes pairs of annotated and original nodes to the local `graphlang.private` head. Concurrent changes require retrying the operation.

Restrictions pass down left edges, including through multiple levels and other aliases. A public child cannot weaken an inherited restriction. Right-hand field names and the shared byte alphabet and bit constants do not inherit it. When checking an outgoing graph the kernel inspects both sides, so using a restricted value as a key cannot export it.

Use `await g.confine(parent, {session: true})` on a fresh local value to keep its descendants in the open graph and block managed saves and publication. Native callers can use `let session ← scratch.confine lib parent` and work in the returned read-only scratch view. Earlier views retain their original context.

Identical content has the same identity. A restricted descendant used elsewhere in the same scope is still restricted. A bare CID cannot identify its parents outside that scope. The checks cannot recall prior disclosures, control trusted raw store access or track arbitrary computations that produce new content. Use contextual permissions to control who may request computations and which results can be released. A private node in an HTTP reply causes a 403. Return a separately computed public fragment instead.

### Delegating a right

`stdlib.delegation` manages one protected value and its active rights under one dedicated head. Only the source holds the writable head grant. It selects the branch and the trusted program, with a fresh head grant, randomness and signature verification for each request. Keep `issue` and `revoke` local to the source. Share only the required public descriptors and revision with clients.

1. A calls `issue({resource, holder, modality, value})` on an empty head. The holder is B's device public key. The result contains `root`, `active`, `revision` and `value`.
2. B signs `delegate({grant: root, holder: C, revision})` using its local signing capability. The resulting certificate contains a child grant and signature. The child inherits the parent's mode. A shared parent can also specify `modality.linear` for its child.
3. C signs `authorize({grant: child, revision, value})` for the proposed replacement. Send the resulting message and signature together with `proof: certificate` to A's `redeem`, directly or via a relay. A checks both signatures and commits the value and rights in one compare-and-exchange.

Alternatively A can call `register(certificate)` to transfer first. C then signs against the new revision and omits the proof. Repeat registration for longer chains. Each change invalidates outstanding requests for the old revision. A can clear all rights with `revoke({revision})`.

The grant programs consume a `modality.linear` right on successful transfer or redemption. The holder may leave it unused. A `modality.shared` right survives both operations. Copies of a certificate carry evidence only. Until A commits a transfer, B can still exercise its right. See the separate-store example in `wasm/tests/test_wasm.mjs` and the native example in `wasm/test.sh`.

### Group roles

`group.roles` binds a role to a member through the group's approved state. The key is `key({name, author})`, where `author` is the member's roster public key. The value is `template({resource, modality, thread?})`. Use the group's ordinary `add` or `propose` and approval process. A template can be reused for several members. To remove an assignment, propose the state without its row.

Compute `slot = term({group, name, author})`. The graph program `resolve({slot, snapshot})` looks up the assignment and current roster, returning a binding with a `member` field or the empty node. The host offers an approved assignment with `host.mount(slot, await host.lookup(roles,'lease'), {})`. The authenticated device submits an empty node to the slot's `assume` subpeer. Supply no initial value when reopening an existing mount.

One session can assume several roles across groups. For each demand, the graph resolves the bindings against the current group snapshots. A clause matches `member`, `role({group,name})` and `grant({group,name,resource})` together within one binding. The optional thread is the exact request term or mounted port. Withdrawing one role leaves other assignments in effect.

A linear assignment leases one session at a time per slot. Shared assignments permit concurrent sessions. Detaching preserves the session's claims. Closing releases them together. A role grants contextual access to matching clauses. Issuing a separately redeemable delegation still requires its source. See the loopback test in `wasm/tests/test_wasm.mjs --replica`.

### Contextual permissions and offline messages

In a scope, a row keyed by `{permissions: L}` associates a policy with left value `L` across aliases. Its `query` and `send` entries are ordinary contextual clauses. Each declared condition must match, including every policy linked through `parent`. The standard `instantiate`, `eval` and `route` programs apply these checks at the answering store.

A vault is just a store. For a value that must stay there, bind a `compute` clause selecting an owner-approved program and a `release` relation mapping its answers to public results. The program receives the local value as `scope`, the requested term as `input` and `term`, and the authenticated `context`. Parent policies run first. A missing release mapping yields no answer. The requester receives no private proof.

Keep the scope and programs under the owner's control. Expose contextual queries with a transport-supplied context. Local `lookup` and `rows` are privileged reads. Contextual policies alone do not restrict raw exports. Mark private nodes at the source as well.

The existing launcher uses OpenSSL CMS at the endpoints. Use independently verified RSA certificates. Keep private keys on their respective endpoints.

```sh
tools/local/graphlang --seal-to bob.pem --cert alice.pem --key alice.key <message >packet.rows
tools/local/graphlang --open-from alice.pem --cert bob.pem --key bob.key <packet.rows >received
```

Mount `services.mailbox` at a term with an authenticated grant. Import the sealed pack with `put`. Post `{recipient, message}` through the `post` port. The message is the encrypted node. Subscribe to `subpeer({parent: term, role: recipient})` to receive pending nodes, export each with `get`, and acknowledge `{message}` through `ack` after successful delivery. See `check_offline` in [the tests](wasm/test.sh). The relay sees routing metadata, packet sizes and timing. Acknowledgment removes the pending binding. It cannot erase retained copies or prevent replay by a malicious relay.

### Native role submissions

On the server's durable directory store, use `let lib ← s.ensureLibrary` and
`let mount ← s.mountPort lib domain path role branch handler`, where `role` is
`group.roles.role({group, name})` (serving all members holding that role in the
group; a single-device `group.roles.term({group, name, author})` is also
accepted). The site's directory app is named by the host without its port.
Assign roles in the group state to `{user, client}` with `resource = branch` and
optional `thread = path`. Adding or removing members in the group immediately
grants or revokes access with no extra `mountPort` calls. Pass `(some mount)`
to replace the handler.

A copy needs the role term and a directory credential for that host.

```lean
let reply ← copy.submit url credential.token role (some expectedHead) input
```

Use `none` for an absent head or read request. Small inputs use a single 1-RTT
closed packet; large (>1 MiB) graphs or delta pushes (`known := some base`)
automatically stream in 512 KiB content-addressed batches, and large replies
automatically pull via verified Merkle frontier batches skipping subtrees
already present in `copy`. The client uses `curl` over HTTPS or IPv4 loopback
HTTP. Run `graphlang --http` on loopback, behind a TLS proxy for remote use.

The mounted graph program receives `{current, version, expected, input, member,
author, role, grant}` and decides on-graph whether to serve a read, run a
3-way merge (`mergeReport`), or enforce `expected == version` (e.g. via
`stdlib.bind`). Return `{reply}` (optional `status`) for a read/report or
`{reply, next}` to publish. The host enforces directory auth, live role
membership, in-flight exclusivity for `modality.linear` roles, `persistable` on
`next` (allowing server-owned `modality.private` scopes while blocking
`modality.session`), `transferable` on `reply` and client `input`, and atomic
CAS over the branch head, directory, mount and group journal. See `checkPort`
in [the native tests](wasm/test.sh).

### Directory programs

See `check_directory` in [the native CLI tests](wasm/test.sh) for the graph inputs. Invoke programs with `{scope, input}` and supply an authenticated `actor.user` for privileged edits. Keep the directory private. Only trusted setup code may call `bootstrapAdmin` or create the first site account. Apply each returned edit with `change` and compare-exchange the head, retrying the whole operation on conflict.

- `directory.accounts`, `byName` and `site.members` return only username and user ID. `site.add` registers and joins in one edit. `site.signIn` checks the password verifier and issues an app credential. Pass the server's app ID to `site.check`. Use `ports.revokeCredential` for sign-out.
- Publish `directory.attempt` before checking a password, including failed attempts. Supply the observed address and a server-generated minute identifier. Each address gets ten attempts per fixed minute. Scoped credentials bind one right to one server-supplied time window. Use fresh generations for grants and fresh epochs for memberships.
- Keep private signing keys outside the graph. `ports.setSigningKey` records the public key. For `ports.importAccount`, supply a new native salt and corresponding user ID alongside the legacy salt and verifier. For `upgradePassword`, derive both proofs from the submitted password on the trusted server. Never accept verifier, actor or clock fields directly from clients.

See [old.md](old.md) for retired work.
