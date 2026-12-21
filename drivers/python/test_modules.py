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

    sql = {"language": "sql", "modules": {"d": ["store", "public"], "i": list(path)},
           "params": {"key": "selected"},
           "spec": "SELECT d.value.title FROM d, i WHERE i.name = $key AND i.value = d.name"}
    steps = public.query(dict(sql, mode="explain"))[0]["plan"]
    assert [(x["alias"], x["access"]) for x in steps] == [("i", "pointer"), ("d", "pointer")]
    refused("invalid_query", lambda: public.query(dict(sql, spec="SELECT d.name FROM i, d WHERE i.name = d.name")))
    denied = admin.narrow(read=["public"]).include("store", "public")
    refused("forbidden", lambda: denied.query(dict(sql, modules={**sql["modules"], "f": ["store", "files"]},
        spec="SELECT f.value FROM d,i,f WHERE i.name = $key AND d.name = i.value AND f.name = d.value.path")))
    refused("invalid_query", lambda: public.query(dict(sql, params={"key": 1})))
    assert len(calls) == 1
    result = public.query(sql)[0]
    assert result["rows"] == [{"d.value.title": "hello"}] and result["sourceIds"] == {"i": "tab-1"}
    assert calls.pop() == ({"language": "pointer", "name": "selected"}, "ada")
    for key, author, score in [("one", "Ada", 3), ("two", "Ada", 5), ("three", "Bob", 4)]:
        put("public", key, {"Document.mk": {"author": author, "score": score, "title": "memo " + key}})
    search = dict(sql, spec="SELECT d.value.author, COUNT(*) FROM i, d WHERE i.name = $key "
                  "AND d.value.title CONTAINS i.value AND d.value.score >= 3 "
                  "GROUP BY d.value.author ORDER BY count DESC")
    assert public.query(search)[0]["rows"] == [{"d.value.author": "Ada", "count": 2},
                                               {"d.value.author": "Bob", "count": 1}]
    calls.pop()
    local = dict(sql, modules={"d": ["store", "public"], "i": ["store", "choices"]})
    assert public.query(local)[0]["rows"] == result["rows"]
    assert public.query(dict(local, params={"key": "absent"}, spec="SELECT count(*) FROM d,i "
        "WHERE i.name = $key AND d.name = i.value"))[0]["rows"] == [{"count": 0}]

    # One provider and one database, read through each frontend.
    common = {"modules": sql["modules"], "reads": {"i": {"name": "selected"}}}
    graph = {"language": "graphql", "modules": sql["modules"],
             "spec": '{ join { d(by: "i.value") { value { title } } i(name: "selected") { value } } }'}
    assert public.query(graph)[0]["rows"] == [{"d": {"value": {"title": "hello"}}, "i": {"value": "memo"}}]
    typed = dict(common, language="type", spec={"shapes": ["str"], "refined": False})
    assert sorted((r["module"], r["name"], r["value"]) for r in public.query(typed)[0]["rows"]) == [
        ("d", None, "first"), ("i", "selected", "memo")]
    for n, left, right in [("a", "memo", "next"), ("b", "next", "end"), ("c", "end", "next")]:
        put("public", n, {"Triple.mk": {"subject": left, "predicate": "links", "object": right}})
    def atom(relation, *terms):
        return {"relation": relation, "terms": terms}
    rules = {"sources": [{"relation": "seed", "type": "i", "fields": [".value"]},
                         {"relation": "edge", "type": "d", "fields": [".value.subject", ".value.object"]}],
             "rules": [{"head": atom("reach", "$x"), "body": [atom("seed", "$x")]},
                       {"head": atom("reach", "$y"), "body": [atom("reach", "$x"), atom("edge", "$x", "$y")]}],
             "output": "reach"}
    horn = dict(common, language="datalog", spec=rules)
    assert sorted(public.query(horn)[0]["rows"]) == [["end"], ["memo"], ["next"]]
    # Triple patterns across two different modules with a repeated join variable.
    put("choices", "origin", {"Triple.mk": {"subject": "user", "predicate": "picked", "object": "memo"}})
    patterns = {"language": "triples", "modules": local["modules"], "spec": {
        "select": ["$doc", "$dest"], "where": [
            ["i", "user", "picked", "$doc"], ["d", "$doc", "links", "$dest"]]}}
    assert public.query(patterns)[0]["rows"] == [["memo", "next"]]
    assert len(calls) == 4
    for req in [graph, typed, horn]:
        refused("forbidden", lambda: admin.narrow(read=[]).include("store", "public").query(req))
    bad = dict(rules, rules=[{"head": atom("reach", "$unknown"), "body": [atom("seed", "$x")]}])
    refused("invalid_query", lambda: public.query(dict(horn, spec=bad)))
    refused("invalid_query", lambda: public.query(dict(typed, reads={})))
    refused("invalid_query", lambda: public.query(dict(graph, spec="mutation { delete }")))
    assert len(calls) == 4
    document = {"shapes": [{"sum": {"ctors": [["Document.mk", [["title", 1]]]]}}, "str"], "refined": False}
    for req in (sql, graph):
        assert public.query(dict(req, types={"d": document}))[0]["rows"]
        assert public.query(dict(req, types={"d": typed["spec"]}))[0]["rows"] == []
    # The same predicate removes every edge before the recursive step.
    assert public.query(dict(horn, types={"d": document}))[0]["rows"] == [["memo"]]
    assert public.query(dict(patterns, types={"d": document}))[0]["rows"] == []
    refused("invalid_query", lambda: public.query(dict(horn, types={"unknown": document})))
    refused("invalid_query", lambda: public.query(dict(sql, types={"d": dict(document, refined=True)})))
    # Opening a module stream does not call any provider. Results may be
    # suspended, cancelled, or exhausted. Only the last case proves completion.
    for req in [sql, graph, typed, horn, patterns, local, search]:
        expected = public.query(req)[0]["rows"]
        before = len(calls)
        with public.stream(req) as cursor:
            assert cursor.take(0) == [] and len(calls) == before
            assert sorted(cursor, key=repr) == sorted(expected, key=repr), req
            assert cursor.exhaustive and cursor.end_marker == {}
    with public.stream({"language": "lookup", "spec": live}) as cursor:
        assert cursor.take() == [{"title": "hello"}]
        assert not cursor.exhaustive
    assert not cursor.exhaustive

    # A source-free productive rule. Repeated pulls resume the same proof search.
    successor = {"$ctor": "Nat.succ", "fields": {"pred": "$x"}}
    generator = {"language": "datalog", "modules": {"d": ["store", "public"]}, "spec": {
        "sources": [], "rules": [{"head": atom("nat", 0), "body": []},
        {"head": atom("nat", successor), "body": [atom("nat", "$x")]}], "output": "nat"}}
    refused("invalid_query", lambda: public.query(generator))
    with public.stream(generator) as cursor:
        value = 0
        for row in cursor.take(1, 4) + cursor.take(3, 4):
            assert row == [value], row
            value = {"Nat.succ": {"pred": value}}
        assert cursor.take(1, 4) == [[value]] and not cursor.exhaustive
    # An unbounded branch must leave time for the other branch.
    branching = dict(generator, spec=dict(generator["spec"], rules=generator["spec"]["rules"] + [
        {"head": atom("nat", "also"), "body": [atom("nat", 0)]}]))
    with public.stream(branching) as cursor:
        assert ["also"] in cursor.take(5, 4)
    # A guarded self-reference is observable to finite depth.
    ones = {"$ctor": "Cons", "fields": {"head": 1, "tail": {"$self": True}}}
    cyclic = dict(generator, spec={"sources": [], "rules": [{"head": atom("ones", ones), "body": []}],
                                   "output": "ones"})
    refused("invalid_query", lambda: public.stream(cyclic))
    with public.stream(dict(cyclic, depth=2)) as cursor:
        term = cursor.take()[0][0]
        assert term["Cons"]["head"] == term["Cons"]["tail"]["Cons"]["head"] == 1
        assert "$ref" in term["Cons"]["tail"]["Cons"]["tail"]
        assert cursor.take() == [] and cursor.exhaustive

    # An infinite remote relation, one page per demand. No speculative next page.
    pages = []
    def page(request, caller):
        pages.append(request)
        n = int(request.get("after", "0")) + 1
        key = str(n).zfill(6)
        return {"id": "p", "pointers": [{"name": key, "target": {"value": n}}], "next": key}
    source.serve("query", page, {"grants": ["*"]})
    stream_request = dict(sql, spec="SELECT i.value FROM i,d WHERE i.name STARTSWITH $pre AND d.name = $doc",
                          params={"pre": "", "doc": "memo"})
    with public.stream(stream_request) as cursor:
        assert not pages
        assert cursor.take(3, 5) == [{"i.value": i} for i in range(1,4)]
        time.sleep(.1)
        assert len(pages) == 3, pages
    def changed(request, caller):
        result = page(request, caller)
        result["id"] = result["next"]
        return result
    source.serve("query", changed, {"grants": ["*"]})
    with public.stream(stream_request) as cursor:
        assert cursor.take(1) == [{"i.value": 1}]
        refused("source_changed", lambda: cursor.take(1))
        assert not cursor.exhaustive
    source.serve("query", select, {"grants": ["*"]})
    calls.clear()
    with public.stream(local) as cursor:
        put("public", "memo", {"Document.mk": {"title": "changed"}})
        assert cursor.take() == [{"d.value.title": "hello"}]
    assert public.query(local)[0]["rows"] == [{"d.value.title": "changed"}]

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
            refused("forbidden", lambda: imported.query(sql))
            refused("forbidden", lambda: guest.lookup(live))
            assert not calls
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
