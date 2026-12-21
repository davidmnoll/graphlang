"""Module imports with live handlers, native stores and delegated callers."""
import os
import secrets
import subprocess
import sys
import tempfile
import time

import graphlang

PORT = 55446
ANY = {"language": "type", "spec": {"shapes": ["any"], "refined": False}}


def refused(reason, action):
    try:
        action()
    except graphlang.Refused as err:
        assert err.reason == reason, err
    else:
        raise AssertionError(f"expected {reason}")


def wait_for(check):
    deadline = time.monotonic() + 5
    while not check():
        if time.monotonic() >= deadline:
            raise AssertionError("timed out waiting for subscription")
        time.sleep(.02)


def exercise(admin, provider, folder):
    public = admin.include("store", "public")
    events = []
    watch = public.subscribe(events.append)
    assert len(events) == 1

    def add(text, scope="public"):
        base = public.query({"language": "pointers"})[0]["id"]
        return public.commit({"base": base, "message": text, "changes": [
            {"scope": scope, "add": [text], "remove": []}]})[0]["id"]

    first = add("first")
    wait_for(lambda: events[-1]["commit"] == first)
    watch.cancel()
    refused("outside_scope", lambda: add("bad", "other"))
    refused("forbidden", lambda: admin.narrow(read=[]).include("store", "public").query(ANY))
    refused("invalid_envelope", lambda: admin.step("modules").step("query").step("store").read(ANY))
    refused("forbidden", lambda: admin.include("cap", "transaction", "open").invoke({}))
    assert public.query(ANY)[0]["rows"] == ["first"]
    stream = public.stream(ANY)
    assert list(stream) == ["first"] and stream.exhaustive

    def put(scope, name, value):
        base = public.query({"language": "pointers"})[0]["id"]
        admin.include("store", scope).commit({"base": base, "message": name, "changes": [],
            "moves": [{"scope": scope, "name": name, "target": {"value": value}}]})

    spec = {"source": ["store", "choices"], "name": "selected", "scope": "public", "fields": ["title"]}
    plan = {"Lookup.mk": spec}
    put("choices", "selected", "memo")
    assert admin.lookup(plan)["rows"] == []
    put("public", "memo", {"Document.mk": {"title": "hello", "body": "private to projection"}})
    put("public", "plan", plan)
    saved = public.query({"language": "pointers", "prefix": "plan"})[0]["pointers"][0]["target"]["value"]
    assert saved == plan
    result = admin.lookup(saved)
    assert result["sourceId"] == result["commit"] and result["rows"] == [{"title": "hello"}]
    for allowed in ["public", "choices"]:
        limited = admin.narrow(read=[allowed])
        refused("forbidden", lambda: limited.lookup(plan))
    refused("invalid_query", lambda: public.query({"language": "lookup", "spec": {
        "Lookup.mk": dict(spec, scope="choices")}}))
    refused("missing_field", lambda: admin.lookup({"Lookup.mk": dict(spec, fields=["unknown"])}))
    refused("invalid_query", lambda: admin.lookup({"Lookup.mk": dict(spec, fields=["title", "title"])}))

    # Opt-in is required, and the handler sees the original caller.
    path = ("cap", "alice", "inputs")
    source = provider.include(*path)
    inputs = admin.include(*path)
    native = provider.step("cap").step("alice").step("inputs")
    native.serve(lambda *_: "private", {"grants": ["*"]})
    refused("not_exported", lambda: inputs.query({}))
    refused("invalid_manifest", lambda: native.serve(lambda *_: None, {"module": "query", "mode": "linear"}))
    source.serve("query", lambda req, caller: [caller["login"], req["key"]], {"grants": ["*"]})
    assert inputs.query({"key": "x"}) == [["ada", "x"]]
    refused("not_exported", lambda: inputs.invoke({}))
    native.withdraw()
    refused("unbound", lambda: inputs.query({}))

    def results(*_):
        yield "accepted"
        yield "extra"

    source.serve("invoke", results, {"grants": ["*"]})
    refused("not_exported", lambda: inputs.query({}))
    assert inputs.invoke({}) == ["accepted"]

    live = {"Lookup.mk": dict(spec, source=list(path))}
    refused("unbound", lambda: admin.lookup(live))
    def duplicates(*_):
        yield {"id": "1", "target": None}
        yield {"id": "2", "target": None}
    source.serve("query", duplicates, {"grants": ["*"]})
    refused("invalid_answer", lambda: admin.lookup(live))
    source.serve("query", lambda *_: {"id": "3", "target": {"value": 42}}, {"grants": ["*"]})
    refused("invalid_selection", lambda: admin.lookup(live))
    calls = []
    def select(request, caller):
        calls.append((request, caller["login"]))
        return {"id": "tab-1", "target": {"value": "memo"}}
    source.serve("query", select, {"grants": ["*"]})
    assert admin.lookup(live)["rows"] == [{"title": "hello"}]
    assert calls == [({"language": "pointer", "name": "selected"}, "ada")]

    # Only the target right counts, never a wildcard on the alias namespace.
    key = graphlang.Key.generate(os.path.join(folder, "client"))
    alias = admin.delegate(key.public, [{"path": ["modules", "**"]}], 60)
    with graphlang.signed(PORT, alias, key) as guest:
        refused("forbidden", lambda: guest.include("store", "public").query(ANY))

    # Revoke while the provider is answering. The original request was admitted.
    chain = admin.delegate(key.public, [{"path": ["store", "public"], "verbs": ["goal"]},
                                        {"path": list(path), "verbs": ["goal"]}], 60)
    def revoke_during_read(*_):
        admin.revoke_step(chain["steps"][0]["id"])
        return {"id": "tab-2", "target": {"value": "memo"}}
    source.serve("query", revoke_during_read, {"grants": ["*"]})
    with graphlang.signed(PORT, chain, key) as guest:
        refused("forbidden", lambda: guest.lookup(live))
    source.serve("query", select, {"grants": ["*"]})

    for expire in (False, True):
        chain = admin.delegate(key.public, [{"path": ["store", "public"], "verbs": ["goal"]},
                                            {"path": ["sub", "public"], "verbs": ["goal"]}], 3 if expire else 60)
        with graphlang.signed(PORT, chain, key) as guest:
            imported = guest.include("store", "public")
            refused("forbidden", lambda: guest.lookup(live))
            assert len(calls) == 1
            assert "first" in imported.query(ANY)[0]["rows"]
            refused("forbidden", lambda: imported.commit({}))
            refused("forbidden", lambda: guest.include("store", "other").query(ANY))
            seen = []
            sub = imported.subscribe(seen.append)
            assert len(seen) == 1
            if expire:
                time.sleep(3.1)
            else:
                admin.revoke_step(chain["steps"][0]["id"])
            add("expired" if expire else "revoked")
            wait_for(lambda: sub.goal not in guest._connection._subs)
            assert len(seen) == 1
            refused("expired" if expire else "forbidden", lambda: imported.query(ANY))


def main(binary):
    with tempfile.TemporaryDirectory() as root:
        pw = secrets.token_hex(20)
        env = dict(os.environ, GRAPHLANG_PORT=str(PORT), GRAPHLANG_PASSWORD=pw)
        for name in ("ada", "alice"):
            subprocess.run([binary, "add-admin", name], cwd=root, env=env, check=True)
        node = subprocess.Popen([binary], cwd=root, env=env)
        try:
            time.sleep(1)
            with graphlang.login(PORT, "ada", pw) as admin, graphlang.login(PORT, "alice", pw) as provider:
                exercise(admin, provider, root)
            print("module inclusion tests passed")
        finally:
            node.terminate()
            node.wait(timeout=5)


if __name__ == "__main__":
    main(os.path.abspath(sys.argv[1]))
