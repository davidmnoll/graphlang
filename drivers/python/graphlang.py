"""graphlang driver for Python.

One kind of handle, as in docs/protocol.md section 9: a position and the grant that reached
it. Every handle has the same operations, and requests are issued only through handles.

    node = graphlang.login(port, "ada", password)
    rows = node.step("store").step("notes").read({"language": "type", "spec": {...}})
    node.step("sub").step("notes").subscribe(lambda event: ...)
    node.step("cap").step("ada").step("echo").serve(lambda args, caller: args)
    node.step("cap").step("ada").step("echo").read({"say": "hi"})

Standard library only. Version 0: TCP on the loopback address, session or grant tokens of
the instance's account authority, no signatures.
"""
import hashlib
import json
import os
import queue
import subprocess
import socket
import struct
import threading
import time
import types

GENESIS = "sha256:" + hashlib.sha256(b"").hexdigest()
MAX_FRAME = 16 * 1024 * 1024
# Messages on these paths change nothing, so one that was absorbed as a duplicate after a
# reconnect can simply be asked again.
READS = ("store", "node", "sub")
REPEATABLE = (["cap", "login"], ["cap", "session"], ["cap", "ping"], ["cap", "eval"])


def canonical(value):
    """The form that is hashed. Matches the instance's `canonical`."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def message_hash(path, verb, body, prev, auth):
    env = {"v": 0, "path": path, "verb": verb, "body": body, "prev": prev, "auth": auth}
    return "sha256:" + hashlib.sha256(canonical(env).encode("utf-8")).hexdigest()


class Key:
    """An Ed25519 key in OpenSSH's format, used through `ssh-keygen`."""

    def __init__(self, path):
        self.path = path
        with open(path + ".pub") as f:
            kind, blob = f.read().split()[:2]
        self.public = f"{kind} {blob}"

    @classmethod
    def generate(cls, path):
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "", "-f", path], check=True)
        return cls(path)

    def sign(self, namespace, data):
        out = subprocess.run(["ssh-keygen", "-q", "-Y", "sign", "-f", self.path, "-n", namespace],
                             input=data, capture_output=True, check=True)
        return out.stdout.decode("ascii")


def _step_bytes(root, prev, step):
    return canonical({"root": root, "prev": prev, "id": step["id"], "to": step["to"],
                      "caveats": step.get("caveats", []), "expires": step.get("expires")}).encode("utf-8")


class Signed:
    """A delegation chain and the key it was delegated to. Messages sent with it are signed.

    A chain is `{"root": account key, "steps": [...]}`. Each step names the key it delegates
    to and a caveat: a list of `{"path": pattern, "verbs": [...]}` entries, of which a
    message must fit one. In a pattern `*` is one segment and a final `**` is the rest."""

    def __init__(self, token, key):
        self.token = token
        self.key = key
        self._id = canonical(token)

    def __hash__(self):
        return hash(self._id)

    def __eq__(self, other):
        return isinstance(other, Signed) and other._id == self._id

    def extend(self, to_public, caveats, expires=None):
        """Delegate onward, without asking anyone: a longer chain for the holder of another
        key, which can do no more than this one and only what `caveats` leaves."""
        prev = ""
        for step in self.token["steps"]:
            prev = "sha256:" + hashlib.sha256(_step_bytes(self.token["root"], prev, step)).hexdigest()
        step = {"id": os.urandom(16).hex(), "to": to_public, "caveats": caveats}
        if expires is not None:
            step["expires"] = expires
        step["sig"] = self.key.sign("graphlang-delegation", _step_bytes(self.token["root"], prev, step))
        return {"root": self.token["root"], "steps": self.token["steps"] + [step]}


class Refused(Exception):
    """The instance, or a capability's handler, refused a request."""

    def __init__(self, reason, detail=None):
        super().__init__(reason if detail is None else f"{reason}: {detail}")
        self.reason = reason
        self.detail = detail


class Duplicate(Exception):
    """A message that changes something was already delivered on an earlier connection.
    It was acted on once; its answer went to that connection."""


class _Lost:
    pass


class _Flow:
    """On the answering side: how many more answers one invocation may be sent."""

    def __init__(self, credit):
        self._change = threading.Condition()
        self.credit = credit      # None: the asker does not count
        self.cancelled = False

    def grant(self, n):
        with self._change:
            if self.credit is not None:
                self.credit += n
            self._change.notify_all()

    def cancel(self):
        with self._change:
            self.cancelled = True
            self._change.notify_all()

    def spend(self):
        """Wait until one more answer has been asked for. False if the asker has had enough."""
        with self._change:
            while not self.cancelled and self.credit == 0:
                self._change.wait()
            if self.cancelled:
                return False
            if self.credit is not None:
                self.credit -= 1
            return True


def _end_path(path):
    # Cancellation uses the same native grant as the operation it closes.
    path = list(path)
    if path[:3] == ["modules", "subscribe", "store"]:
        return ["end", "sub", *path[3:]]
    if path[:2] == ["modules", "query"]:
        return ["end", *path[2:]]
    return ["end", *path]


class Stream:
    """The answers to one invocation, query, or evaluation continuation, received over time
    as the node writes proofs to the querier, closing with an exhaustive `end` (`0`) marker."""

    def __init__(self, connection, path, token, body, credit=1, push_stream=False):
        self._connection = connection
        self.path = list(path)
        self._token = token
        body = dict(body or {})
        module_pull = push_stream and (self.path[0] == "store" or self.path[:3] == ["modules", "query", "store"]) and (
            "modules" in body or body.get("language") == "lookup")
        self._use_credit = module_pull or not push_stream
        if module_pull:
            body["credit"] = 0
        if push_stream:
            body["stream"] = True
            self._granted = 0
        else:
            if credit < 1:
                raise ValueError("ask for at least one answer to start with")
            body["credit"] = credit
            self._granted = credit    # asked for and not yet received
        self.goal, replies = connection._deliver(self.path, "goal", body, token, first_only=True)
        with connection._state:
            self._q = connection._waiting.get(self.goal)
        self._first = [] if module_pull else [replies[0]]
        self.commit = replies[0]["body"]["value"]["commit"] if module_pull else None
        self.ended = False
        self.exhaustive = False
        self.end_marker = None

    def _next(self, timeout):
        if self._first:
            return self._first.pop()
        if self._q is None:
            self.ended = True
            return {"path": ["end"] + self.path, "body": {"goal": self.goal}}
        try:
            env = self._q.get(timeout=timeout)
        except queue.Empty:
            raise TimeoutError(f"no answer on {'/'.join(self.path)}")
        if env is _Lost:
            self.ended = True
            raise ConnectionError("the connection was lost while the stream was open")
        return env

    def _close(self):
        self.ended = True
        with self._connection._state:
            self._connection._waiting.pop(self.goal, None)

    def take(self, n=1, timeout=60):
        """Up to `n` more answers: fewer only if the stream has ended."""
        out = []
        while len(out) < n and not self.ended:
            if self._use_credit:
                short = (n - len(out)) - self._granted
                if short > 0 and not self._first:
                    try:
                        self._connection.send(self.path, "goal", {"goal": self.goal, "credit": short}, self._token)
                    except Refused:
                        self.cancel()
                        raise
                    self._granted += short
            env = self._next(timeout)
            kind = env["path"][0]
            if kind == "answer":
                if self._use_credit:
                    self._granted -= 1
                out.append(env["body"]["value"])
            else:
                self._close()
                if kind == "end":
                    self.exhaustive = bool(env["body"].get("exhaustive", False))
                    self.end_marker = env["body"].get("marker")
                elif kind == "refuse":
                    raise Refused(env["body"].get("reason"), env["body"].get("detail"))
        return out

    def cancel(self):
        """Stop: the capability is told, and computes no more."""
        if self.ended:
            return
        self._close()
        try:
            self._connection.send(_end_path(self.path), "proof", {"goal": self.goal}, self._token)
        except Refused:
            pass

    def __iter__(self):
        while True:
            got = self.take(1)
            if not got:
                return
            yield got[0]

    def __enter__(self):
        return self

    def __exit__(self, kind, error, trace):
        self.cancel()
        return False


class Subscription:
    def __init__(self, connection, path, token, callback, cursor):
        self._connection = connection
        self.path = path
        self._token = token
        self.callback = callback
        self.cursor = cursor
        self.goal = None

    def cancel(self):
        self._connection._cancel(self)


class Connection:
    def __init__(self, port, host="127.0.0.1"):
        self.address = (host, port)
        self.sock = None
        self.heads = {}        # (path, auth) -> hash of this writer's last delivered message
        self._locks = {}       # (path, auth) -> lock: one message at a time per chain
        self._state = threading.RLock()
        self._write = threading.Lock()
        self._waiting = {}     # goal -> queue of replies
        self._subs = {}        # goal -> Subscription
        self._served = {}      # capability path -> (function, manifest, token)
        self._flows = {}       # goal -> _Flow, for invocations being answered here
        self._closing = False
        self._hb_stop = threading.Event()
        self._hb_thread = None

    def start_heartbeat(self, token, interval=1.0):
        """Send periodic `cap/ping` goals so idle-timeout servers know this connection is alive."""
        self.stop_heartbeat()
        stop = threading.Event()
        self._hb_stop = stop
        def _loop():
            while not stop.wait(interval) and not self._closing:
                try:
                    self.send(["cap", "ping"], "goal", None, token, timeout=max(2.0, interval * 2))
                except Exception:
                    pass
        t = threading.Thread(target=_loop, daemon=True)
        self._hb_thread = t
        t.start()

    def stop_heartbeat(self):
        self._hb_stop.set()

    # -- the socket --------------------------------------------------------------------

    def _open(self):
        with self._state:
            if self.sock is None:
                sock = socket.create_connection(self.address)
                self.sock = sock
                threading.Thread(target=self._reader, args=(sock,), daemon=True).start()

    def close(self):
        self._closing = True
        self._hb_stop.set()
        with self._state:
            if self.sock is not None:
                try:
                    self.sock.shutdown(socket.SHUT_RDWR)
                except OSError:
                    pass
                self.sock.close()
                self.sock = None

    @staticmethod
    def _recv_exactly(sock, n):
        data = b""
        while len(data) < n:
            chunk = sock.recv(n - len(data))
            if not chunk:
                raise ConnectionError("connection closed")
            data += chunk
        return data

    def _send_frame(self, envelope):
        data = json.dumps(envelope, ensure_ascii=False).encode("utf-8")
        if len(data) > MAX_FRAME:
            raise ValueError("frame exceeds size limit")
        self._open()
        with self._write:
            sock = self.sock
            if sock is None:
                raise ConnectionError("connection closed")
            sock.sendall(struct.pack(">I", len(data)) + data)

    def _reader(self, sock):
        try:
            while True:
                (n,) = struct.unpack(">I", self._recv_exactly(sock, 4))
                self._dispatch(json.loads(self._recv_exactly(sock, n).decode("utf-8")))
        except (ConnectionError, OSError, struct.error):
            pass
        with self._state:
            if self.sock is sock:
                self.sock = None
            waiting = list(self._waiting.values())
            keep = bool(self._served or self._subs) and not self._closing
        for q in waiting:
            q.put(_Lost)
        if keep:
            threading.Thread(target=self._recover, daemon=True).start()

    def _recover(self):
        """What this connection serves and subscribes to goes with the connection on the
        instance's side, so it is declared again once the instance is reachable."""
        while not self._closing:
            try:
                self._open()
                for path, (fn, stated, token) in list(self._served.items()):
                    self.send(["manifest"] + list(path[1:]), "proof", stated, token)
                for sub in list(self._subs.values()):
                    with self._state:
                        self._subs.pop(sub.goal, None)
                    self._subscribe(sub)
                return
            except Refused as e:
                if e.reason == "taken":
                    time.sleep(0.2)
                    continue
                return
            except (ConnectionError, OSError, TimeoutError):
                time.sleep(0.3)

    def _dispatch(self, env):
        kind = env["path"][0]
        body = env.get("body") or {}
        if kind == "cap" and env["verb"] == "goal":
            if body.get("more"):
                with self._state:
                    flow = self._flows.get(body.get("goal"))
                if flow is not None:
                    flow.grant(body.get("credit", 0))
                return
            flow = _Flow(body.get("credit"))
            with self._state:
                self._flows[body.get("goal")] = flow
            threading.Thread(target=self._invoked, args=(env["path"], body, flow), daemon=True).start()
            return
        goal = body.get("goal")
        with self._state:
            q = self._waiting.get(goal)
            sub = self._subs.get(goal)
            flow = self._flows.get(goal)
        if q is None and sub is None and flow is not None and kind in ("end", "refuse"):
            flow.cancel()   # the asker has had enough, or has gone
            return
        if q is not None:
            q.put(env)
        elif sub is not None:
            if kind == "answer":
                sub.cursor = body["value"].get("commit", sub.cursor)
                sub.callback(body["value"])
            else:
                with self._state:
                    self._subs.pop(goal, None)

    # -- sending -----------------------------------------------------------------------

    def _chain(self, key):
        with self._state:
            return self._locks.setdefault(key, threading.Lock())

    def _deliver(self, path, verb, body, auth, first_only=False, timeout=60, repeatable=False):
        """Send one message on its chain. Returns (goal, replies)."""
        key = (tuple(path), auth)
        with self._chain(key):
            for _ in range(6):
                prev = self.heads.get(key, GENESIS)
                signed = isinstance(auth, Signed)
                wire_auth = auth.token if signed else auth
                goal = message_hash(path, verb, body, prev, wire_auth)
                q = queue.Queue()
                keep = False
                with self._state:
                    self._waiting[goal] = q
                try:
                    try:
                        envelope = {"v": 0, "path": path, "verb": verb, "body": body,
                                    "prev": prev, "auth": wire_auth}
                        if signed:
                            envelope["sig"] = auth.key.sign("graphlang-message", goal.encode("utf-8"))
                        self._send_frame(envelope)
                    except (ConnectionError, OSError):
                        with self._state:
                            self.sock = None
                        time.sleep(0.2)
                        continue
                    replies = []
                    lost = False
                    while True:
                        try:
                            reply = q.get(timeout=timeout)
                        except queue.Empty:
                            raise TimeoutError(f"no answer on {'/'.join(path)}")
                        if reply is _Lost:
                            lost = True
                            break
                        replies.append(reply)
                        if first_only or reply["path"][0] in ("end", "refuse"):
                            break
                    if lost:
                        time.sleep(0.2)
                        continue
                    # A subscription's queue stays registered until `_subscribe` takes it over.
                    keep = first_only and bool(replies) and replies[-1]["path"][0] == "answer"
                finally:
                    if not keep:
                        with self._state:
                            self._waiting.pop(goal, None)
                last = replies[-1]
                if last["path"][0] == "refuse":
                    reason = last["body"].get("reason")
                    detail = last["body"].get("detail")
                    if reason == "diverged" and detail and detail.get("head") != prev:
                        self.heads[key] = detail["head"]
                        continue
                    if reason not in ("unauthorized", "forbidden", "invalid_envelope", "diverged",
                                      "bad_signature", "unsigned", "expired"):
                        self.heads[key] = goal  # delivered, then refused by what acted on it
                    raise Refused(reason, detail)
                self.heads[key] = goal
                if last["path"][0] == "end" and last["body"].get("duplicate"):
                    self.heads[key] = last["body"].get("head", goal)
                    if (repeatable
                            or path[0] in READS
                            or list(path[:3]) in (["modules", "query", "store"], ["modules", "subscribe", "store"])
                            or (path[0] == "manifest" and verb == "goal")
                            or list(path) in REPEATABLE):
                        continue
                    raise Duplicate("/".join(path))
                return goal, replies
        raise ConnectionError("could not deliver the message")

    def send(self, path, verb, body, auth, timeout=60, repeatable=False):
        """Send one message and return its answers."""
        _, replies = self._deliver(path, verb, body, auth, timeout=timeout, repeatable=repeatable)
        return [r["body"]["value"] for r in replies if r["path"][0] == "answer"]

    # -- subscriptions -----------------------------------------------------------------

    def _subscribe(self, sub):
        body = {} if sub.cursor is None else {"cursor": sub.cursor}
        goal, replies = self._deliver(list(sub.path), "goal", body, sub._token, first_only=True)
        sub.goal = goal
        with self._state:
            q = self._waiting.pop(goal, None)
            self._subs[goal] = sub
        pending = [replies[0]]
        while q is not None and not q.empty():
            pending.append(q.get())
        for env in pending:
            if env is not _Lost and env["path"][0] == "answer":
                sub.cursor = env["body"]["value"].get("commit", sub.cursor)
                sub.callback(env["body"]["value"])
        return sub

    def _cancel(self, sub):
        with self._state:
            known = self._subs.pop(sub.goal, None)
        if known is not None:
            try:
                self.send(_end_path(sub.path), "proof", {"goal": sub.goal}, sub._token)
            except Refused:
                pass

    # -- capabilities ------------------------------------------------------------------

    def _invoked(self, path, body, flow):
        entry = self._served.get(tuple(path))
        goal = body.get("goal")
        if entry is None:
            with self._state:
                self._flows.pop(goal, None)
            return
        fn, _, token = entry
        reply_path = list(path)
        try:
            result = fn(body.get("args"), body.get("from"))
            values = result if isinstance(result, types.GeneratorType) else iter([result])
            while True:
                # Nothing is computed until it has been asked for.
                if not flow.spend():
                    if isinstance(result, types.GeneratorType):
                        result.close()
                    return
                try:
                    value = next(values)
                except StopIteration:
                    break
                self.send(["answer"] + reply_path, "proof", {"goal": goal, "value": value}, token)
            try:
                self.send(["end"] + reply_path, "proof", {"goal": goal}, token)
            except (Refused, Duplicate, ConnectionError, OSError):
                pass
        except Refused as e:
            # Either the handler refused, or the instance refused one of its answers (a
            # broken contract, a linear goal already answered). The asker has been told in
            # the second case, so a refusal of this refusal is not news.
            try:
                self.send(["refuse"] + reply_path, "proof",
                          {"goal": goal, "reason": e.reason, "detail": e.detail}, token)
            except (Refused, Duplicate, ConnectionError, OSError):
                pass
        except (ConnectionError, OSError):
            pass
        except Exception as e:  # the handler failed: the asker is told, not left waiting
            try:
                self.send(["refuse"] + reply_path, "proof",
                          {"goal": goal, "reason": "handler_error", "detail": type(e).__name__}, token)
            except (ConnectionError, OSError, Refused, Duplicate):
                pass
        finally:
            with self._state:
                self._flows.pop(goal, None)


class Transaction:
    """A transaction that is open: a line of commits that the store does not move to until
    it closes. Commits and writes made through it are checked when they are made and seen
    only through it; reads through it are ordinary reads at the end of its line.

    `close` is a merge request. Whatever the transaction closes into is merged in first. If
    something conflicts, `close` is refused as `conflict` with what is held, and each must
    be settled with `resolve` before it can close. Then everything made inside becomes one
    commit. `abort` drops it. Used with `with`, it closes at the end and aborts if the block
    raises. Open transactions survive a restart of the instance; see `resume`."""

    def __init__(self, root, opened):
        self._root = root
        self.id = opened["id"]
        self.tip = opened.get("base")

    @classmethod
    def resume(cls, handle, transaction_id):
        """A transaction opened earlier, by its id."""
        return cls(Handle(handle._connection, handle._token), {"id": transaction_id})

    def begin(self):
        """A transaction inside this one. It closes into this one."""
        return Transaction(self._root, self._root.step("cap").step("transaction").step("open").read({"in": self.id})[0])

    def commit(self, scope, changes=(), moves=(), message="", base=None):
        """Make a store commit inside the transaction. It is checked now, against the
        transaction as it stands; `base` defaults to where the transaction stands."""
        if base is None:
            base = self.tip if self.tip is not None else self.head()
        made = self._root.step("commit").step(scope).read({"in": self.id, "transaction": {
            "base": base, "message": message, "changes": list(changes), "moves": list(moves)}})[0]
        self.tip = made["id"]
        return made

    def head(self):
        """The commit the transaction stands at."""
        return self.fetch()["commit"]

    def query(self, scope, body):
        """Any store query, as the transaction sees the store."""
        return self._root.step("store").step(scope).read(dict(body, **{"in": self.id}))[0]

    def pointers(self, scope, prefix=""):
        return self.query(scope, {"language": "pointers", "prefix": prefix})["pointers"]

    def fetch(self, *keys):
        """Walk the graph by keys from the commit the transaction stands at."""
        handle = self._root.step("node")
        for key in keys:
            handle = handle.step(key)
        return handle.read({"in": self.id})[0]

    def eval(self, term):
        return self._root.step("cap").step("eval").read({"term": term, "in": self.id})[0]["values"]

    def get(self, handle):
        return handle.read({"in": self.id})[0]

    def set(self, handle, value):
        out = handle.read({"in": self.id, "set": value})[0]
        self.tip = None
        return out

    def transaction(self, expect=(), set=(), store=None):
        """A one-shot transaction (see `Handle.transaction`) made inside this one."""
        def item(handle, value):
            if value is UNBOUND:
                return {"path": list(handle.path[1:]), "unbound": True}
            return {"path": list(handle.path[1:]), "value": value}
        body = {"in": self.id, "expect": [item(h, v) for h, v in expect], "set": [item(h, v) for h, v in set]}
        if store is not None:
            body["store"] = store
        out = self._root.step("cap").step("transaction").read(body)[0]
        self.tip = out.get("commit")
        return out

    def resolve(self, scope, name=None, take="mine"):
        """Settle one conflict held from a refused close: keep what is there now
        (`theirs`), or put this transaction's change on top of it (`mine`)."""
        body = {"id": self.id, "scope": scope, "take": take}
        if name is not None:
            body["name"] = name
        self.tip = None
        return self._root.step("cap").step("transaction").step("resolve").read(body)[0]["left"]

    def close(self, message=None):
        body = {"id": self.id}
        if message is not None:
            body["message"] = message
        self.tip = None
        return self._root.step("cap").step("transaction").step("close").read(body)[0]

    def abort(self):
        """Drop the transaction. Leases reserved in it go back to their pools, and each
        effect invoked in it is reversed by the capability its manifest names as `undo`.
        Answers `{"aborted", "undone", "owed"}`: what could not be reversed is declared at
        `cap/<login>/owed/<goal>` and stays there until it is discharged."""
        return self._root.step("cap").step("transaction").step("abort").read({"id": self.id})[0]

    def invoke(self, handle, args=None):
        """Invoke a capability inside the transaction. It is journaled before its handler
        is asked, so an abort reverses it."""
        return handle.read(dict(args or {}, **{"in": self.id}))

    def reserve(self, pool, amount, seconds=None):
        """Reserve from a pool inside the transaction. The lease is settled exactly once:
        say which way with `consume` or `release` before closing; an abort releases it."""
        body = {"reserve": amount, "in": self.id}
        if seconds is not None:
            body["seconds"] = seconds
        return pool.read(body)[0]

    def consume(self, pool, lease):
        """Spend the lease when the transaction closes."""
        return pool.read({"consume": lease["lease"], "in": self.id})[0]

    def release(self, pool, lease):
        """Put the lease back when the transaction closes."""
        return pool.read({"release": lease["lease"], "in": self.id})[0]

    def __enter__(self):
        return self

    def __exit__(self, kind, error, trace):
        if kind is None:
            self.close()
        else:
            self.abort()


class Module:
    """A native scope or opted-in provider reached with the importing handle's grant."""

    def __init__(self, root, path):
        if root.path or not all(isinstance(k, str) and k for k in path):
            raise ValueError("include requires a root handle and nonempty path segments")
        if not ((len(path) == 2 and path[0] == "store") or (len(path) >= 3 and path[0] == "cap")):
            raise ValueError("expected store/<scope> or cap/<owner>/<resource...>")
        self._root = root
        self.path = tuple(path)

    def _operation(self, op):
        if op != "query" and (op == "invoke") != (self.path[0] == "cap"):
            raise ValueError("unsupported module operation")
        return Handle(self._root._connection, self._root._token, ("modules", op, *self.path))

    def query(self, request=None, timeout=60):
        return self._operation("query").read(request, timeout)

    def stream(self, request):
        if self.path[0] != "store":
            raise ValueError("stream requires a store")
        h = self._operation("query")
        return Stream(h._connection, h.path, h._token, request, push_stream=True)

    def commit(self, transaction):
        return self._operation("commit").read({"transaction": transaction})

    def subscribe(self, callback, cursor=None):
        return self._operation("subscribe").subscribe(callback, cursor)

    def invoke(self, request=None, timeout=60):
        return self._operation("invoke").read(request, timeout)

    def serve(self, operation, function, manifest=None):
        """Opt in to repeatable queries or linear invocations at this capability."""
        if self.path[0] != "cap" or operation not in ("query", "invoke"):
            raise ValueError("expected a capability and query or invoke")
        mode = "linear" if operation == "invoke" else "persistent"
        cap = Handle(self._root._connection, self._root._token, self.path)
        return cap.serve(function, dict(manifest or {}, module=operation, mode=mode))


class Handle:
    """A position and the grant that reached it."""

    def __init__(self, connection, token, path=()):
        self._connection = connection
        self._token = token
        self.path = tuple(path)

    def include(self, *path):
        """Import one store or capability using this root's existing authority."""
        return Module(self, path)

    def lookup(self, plan, timeout=60):
        """Join one selection to its named target at the current head."""
        store = self.include("store", plan["Lookup.mk"]["scope"])
        return store.query({"language": "lookup", "spec": plan}, timeout=timeout)[0]

    def step(self, key):
        return Handle(self._connection, self._token, self.path + (str(key),))

    def read(self, body=None, timeout=60):
        """Send a goal here. Returns the answers."""
        return self._connection.send(list(self.path), "goal", body, self._token, timeout)

    def write(self, body=None, timeout=60):
        """Send a proof here. Returns the answers."""
        return self._connection.send(list(self.path), "proof", body, self._token, timeout)

    def stream(self, body=None, credit=1):
        """Stream answers as they arrive over time:
        - Under `store/<scope>`: streams matching rows incrementally and closes with an
          exhaustive `0` (`{}`) `end` marker.
        - Under `cap/eval`: streams continuation outputs as handlers produce answers.
        - Under `cap/<name…>`: pull-based capability stream with `credit` backpressure."""
        push = (bool(self.path) and self.path[0] == "store") or list(self.path) == ["cap", "eval"]
        return Stream(self._connection, self.path, self._token, body, credit=credit, push_stream=push)

    def narrow(self, read=None, write=None, ops=None, seconds=3600):
        """A handle at the same position with less authority. `None` leaves a limit as it is."""
        limits = {"seconds": seconds}
        for name, value in (("read", read), ("write", write), ("ops", ops)):
            if value is not None:
                limits[name] = list(value)
        token = Handle(self._connection, self._token, ("grant",)).write(limits)[0]["token"]
        return Handle(self._connection, token, self.path)

    def drop(self):
        """End the grant behind this handle. Everything narrowed from it ends too."""
        Handle(self._connection, self._token, ("revoke",)).write(None)

    def subscribe(self, callback, cursor=None):
        """Under `sub/<scope>`: call `callback` now with where the scope stands, and again
        for every commit that touches it. Returns a subscription with `cancel()`."""
        return self._connection._subscribe(
            Subscription(self._connection, self.path, self._token, callback, cursor))

    def _about(self):
        if not self.path or self.path[0] != "cap":
            raise ValueError("capabilities live under cap/")
        return Handle(self._connection, self._token, ("manifest",) + self.path[1:])

    def serve(self, function, manifest=None, value=None):
        """Under `cap/<name…>`: answer invocations here with `function(args, caller)`. A
        generator yields several answers. Raise `Refused` to refuse. The manifest may set
        `mode` ("linear": answered exactly once), `readOnly` and `requires`."""
        stated = {"manifest": manifest or {}}
        if value is not None:
            stated["value"] = value
        self._connection._served[self.path] = (function, stated, self._token)
        self._about().write(stated)

    def bind(self, value=None, manifest=None):
        """Under `cap/<name…>`: bind a variable here, with the instance as its handler.
        Reading it answers its value; writing it replaces the value. It is kept across
        restarts."""
        self._about().write({"manifest": dict(manifest or {}, variable=True), "value": value})

    def publish(self, value):
        """Under `cap/<name…>`: state the current value of a capability that is bound. The
        latest replaces the one before. `{"active": False}` switches it off."""
        entry = self._connection._served.get(self.path)
        if entry is not None:
            entry[1]["value"] = value
        self._about().write({"value": value})

    def withdraw(self):
        """Under `cap/<name…>`: take the capability away."""
        self._connection._served.pop(self.path, None)
        self._about().write({"tombstone": True})

    def inspect(self):
        """Under `cap/<name…>`: the capability's manifest, value and readiness."""
        return self._about().read()[0]

    def list(self):
        """Under `cap/<prefix…>`: every capability below here."""
        return self._about().read({"list": True})[0]["facts"]

    def watch(self, callback):
        """Under `cap/<prefix…>`: call `callback` with what is declared below here now
        (`{"facts": [...]}`), then with each change (`{"path", "fact"}`; `fact` is None
        when withdrawn). Returns a subscription with `cancel()`."""
        if not self.path or self.path[0] != "cap":
            raise ValueError("capabilities live under cap/")
        return Handle(self._connection, self._token, ("sub", "manifest") + self.path[1:]).subscribe(callback)

    def get(self):
        """Under `cap/<name…>`: a variable's value. Refused as `unbound` if nothing is bound."""
        return self._connection.send(list(self.path), "goal", None, self._token, repeatable=True)[0]

    def set(self, value):
        """Under `cap/<name…>`: replace a variable's value. Needs the right to invoke it."""
        return self.read({"set": value})[0]

    def deposit(self, amount):
        """Under `cap/<name…>`, on a pool (a variable bound with `manifest={"pool": True}`):
        add to what it holds."""
        return self.read({"deposit": amount})[0]

    def reserve(self, amount, seconds=None):
        """On a pool: take an amount out under a lease, optionally released by itself after
        `seconds`. Refused as `insufficient`, with what is available, if there is not enough."""
        body = {"reserve": amount}
        if seconds is not None:
            body["seconds"] = seconds
        return self.read(body)[0]

    def consume(self, lease):
        """On a pool: spend what a lease holds. A lease is settled once."""
        return self.read({"consume": lease["lease"]})[0]

    def release(self, lease):
        """On a pool: put back what a lease holds."""
        return self.read({"release": lease["lease"]})[0]

    def discharge(self):
        """Under `cap/<login>/owed/<goal>`: try again to reverse an effect an aborted
        transaction could not reverse. If its `undo` answers, the obligation is withdrawn."""
        return self.read({"discharge": True})[0]

    def define_role(self, name, grants=(), exports=(), obligations=(), views=()):
        """Administrators: state a role. `grants` are patterns of paths its holders may
        invoke, `exports` patterns they may state (below the role instance, or from the top
        with a leading `/`), `obligations` what a group holding it must state to be ready,
        `views` patterns they may read and inspect without being able to invoke or state.
        Patterns may use `*`, `{scope}` and `{instance}`."""
        Handle(self._connection, self._token, ("manifest", "role", name)).write(
            {"manifest": {"variable": True},
             "value": {"grants": list(grants), "exports": list(exports), "obligations": list(obligations),
                       "views": list(views)}})

    def attach(self, scope, role, instance, login):
        """Administrators: put an account, or every member of a group, in a role, in one
        scope, under one instance name. `login` is the account's login or the group's name."""
        Handle(self._connection, self._token, ("manifest", "attach", scope, role, instance, login)).write(
            {"manifest": {"variable": True}, "value": {}})

    def detach(self, scope, role, instance, login):
        Handle(self._connection, self._token, ("manifest", "attach", scope, role, instance, login)).write(
            {"tombstone": True})

    def eval(self, term, fuel=None, mode=None, linear=None, affine=None, expected_type=None):
        """Evaluate a term on the instance, by fos's rules, among the variables this handle's
        account can see. Optional `mode` ("opaque", "structural", "workspace"), `linear`,
        `affine`, and `expected_type` enforce modal and dependent type constraints."""
        return self.eval_modal(
            term, fuel=fuel, mode=mode, linear=linear, affine=affine, expected_type=expected_type
        )["values"]

    def eval_modal(self, term, fuel=None, mode=None, linear=None, affine=None, expected_type=None):
        """Evaluate a term and return the full modal evaluation response (`values`, plus
        `status` and `unbound` when modal/linear constraints are active)."""
        body = {"term": term}
        if fuel is not None:
            body["fuel"] = fuel
        if mode is not None:
            body["mode"] = mode
        if linear is not None:
            body["linear"] = [list(p) for p in linear]
        if affine is not None:
            body["affine"] = [list(p) for p in affine]
        if expected_type is not None:
            body["expectedType"] = expected_type
        return Handle(self._connection, self._token, ("cap", "eval")).read(body)[0]

    def eval_stream(self, term, fuel=None, mode=None, linear=None, affine=None, expected_type=None):
        """Evaluate a term with streaming continuations: each handler answer resumes the
        continuation and writes its result directly to the querier over time, closing with
        the exhaustive `0` (`{}`) `end` marker."""
        body = {"term": term}
        if fuel is not None:
            body["fuel"] = fuel
        if mode is not None:
            body["mode"] = mode
        if linear is not None:
            body["linear"] = [list(p) for p in linear]
        if affine is not None:
            body["affine"] = [list(p) for p in affine]
        if expected_type is not None:
            body["expectedType"] = expected_type
        return Handle(self._connection, self._token, ("cap", "eval")).stream(body)

    def ping(self):
        """Lightweight liveness check (`cap/ping`) that refreshes server idle timers."""
        return Handle(self._connection, self._token, ("cap", "ping")).read()[0]

    def start_heartbeat(self, interval=1.0):
        """Periodically send `cap/ping` on this handle's connection."""
        self._connection.start_heartbeat(self._token, interval=interval)

    def stop_heartbeat(self):
        self._connection.stop_heartbeat()

    def begin(self):
        """Open a transaction. See `Transaction`."""
        root = Handle(self._connection, self._token)
        return Transaction(root, root.step("cap").step("transaction").step("open").read({})[0])

    def transaction(self, expect=(), set=(), store=None):
        """All or nothing. `expect` and `set` are lists of `(handle under cap/, value)`; use
        `graphlang.UNBOUND` to expect that nothing is bound. If every expectation holds,
        every write happens, together with `store` (a body as for `commit/`), in one commit.
        Otherwise nothing happens and it is refused as `conflict`, with what is there now."""
        def item(handle, value):
            if value is UNBOUND:
                return {"path": list(handle.path[1:]), "unbound": True}
            return {"path": list(handle.path[1:]), "value": value}
        body = {"expect": [item(h, v) for h, v in expect], "set": [item(h, v) for h, v in set]}
        if store is not None:
            body["store"] = store
        return Handle(self._connection, self._token, ("cap", "transaction")).read(body)[0]

    def delegate(self, to_public, caveats, seconds=None):
        """Start a delegation chain: this account's key delegates to the key written as
        `to_public`, leaving only what `caveats` admits. Returns the chain; use it with
        `graphlang.signed`. The holder extends it with `Signed.extend`."""
        body = {"to": to_public, "caveats": caveats}
        if seconds is not None:
            body["seconds"] = seconds
        return Handle(self._connection, self._token, ("cap", "delegate")).read(body)[0]

    def revoke_step(self, step_id):
        """End a delegation step and everything delegated from it. For the account that
        issued it, or anyone holding a chain it is in."""
        Handle(self._connection, self._token, ("revoke",)).write({"id": step_id})

    def group(self, operation, **args):
        """The account authority's groups: `create(name=)`, `propose(group=, add=[], remove=[],
        fork=)`, `approve(id=)`, `decline(id=)`, `leave(group=)`, `list()`. A group changes
        only when everyone in the group it would make has agreed."""
        return Handle(self._connection, self._token, ("cap", "group", operation)).read(args)[0]

    def session(self):
        """Who this handle's token is."""
        return Handle(self._connection, self._token, ("cap", "session")).read()[0]

    def close(self):
        self._connection.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self._connection.close()


UNBOUND = object()


def ref(*path):
    """A reference to the capability at a path, for use inside a term given to `eval`."""
    return {"ref": [str(p) for p in path]}


def box(term, mode=None, linear=None, affine=None, place=None):
    """A nested modal boundary (`ModalSystem.Term.box`) inside a term given to `eval`.
    `mode` may narrow (`workspace` -> `structural` -> `opaque`) and never escalate;
    `linear`/`affine` scope substructural resources discharged inside the box;
    `place` sets the spatial modality: `"mobile"`, `{"at": "<place>"}`, or `{"quorum": k}`."""
    spec = {"term": term}
    if mode is not None:
        spec["mode"] = mode
    if linear:
        spec["linear"] = [list(p) for p in linear]
    if affine:
        spec["affine"] = [list(p) for p in affine]
    if place is not None:
        spec["place"] = place
    return {"box": spec}


def connect(port, token, host="127.0.0.1"):
    """A handle on the instance's root, for a token already in hand."""
    return Handle(Connection(port, host), token)


def signed(port, token, key, host="127.0.0.1"):
    """A handle on the instance's root under a delegation chain, signing with `key`."""
    return Handle(Connection(port, host), Signed(token, key))


def login(port, name, password, host="127.0.0.1"):
    """Log in through the protocol. Returns a handle on the root."""
    connection = Connection(port, host)
    token = connection.send(["cap", "login"], "goal", {"login": name, "password": password}, None)[0]["token"]
    return Handle(connection, token)


def register(port, name, password, host="127.0.0.1"):
    """Create an account. Log in afterwards."""
    connection = Connection(port, host)
    try:
        return connection.send(["cap", "register"], "goal", {"login": name, "password": password}, None)[0]
    finally:
        connection.close()
