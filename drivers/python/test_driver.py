"""Runs the driver against a real instance. Usage: python3 test_driver.py PATH_TO_graphlang-node"""
import os
import subprocess
import sys
import tempfile
import time

import asyncio
import json

import graphlang
import facts

EMPTY = "0" * 64
ANY = {"language": "type", "spec": {"shapes": ["any"], "refined": False}}


def main(binary):
    root = tempfile.mkdtemp()
    env = dict(os.environ, GRAPHLANG_PASSWORD="correct horse battery staple", GRAPHLANG_PORT="55441")
    subprocess.run([binary, "add-admin", "ada"], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    token = subprocess.run([binary, "token", "ada"], cwd=root, env=env, check=True,
                           capture_output=True, text=True).stdout.strip()
    subprocess.run([binary, "open"], cwd=root, env=env, check=True)
    server = subprocess.Popen([binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
    try:
        time.sleep(1)
        with graphlang.connect(55441, token) as node:
            commits = node.step("commit").step("public")
            first = commits.read({"transaction": {
                "base": EMPTY, "message": "first",
                "changes": [{"scope": "public", "add": ["héllo\tworld"], "remove": []}]}})[0]["id"]
            # The second message on the same path chains from the first without help.
            commits.read({"transaction": {
                "base": first, "message": "second",
                "changes": [{"scope": "public", "add": [{"Todo.mk": {"done": {"Bool.false": {}}, "title": "write"}}], "remove": []}]}})
            rows = node.step("store").step("public").read(ANY)[0]["rows"]
            assert "héllo\tworld" in rows and {"Todo.mk": {"done": False, "title": "write"}} in rows, rows

            store = node.step("store").step("public")
            todo = {"shapes": [{"sum": {"ctors": [["Todo.mk", [["done", 1], ["title", 2]]]]}},
                               {"sum": {"ctors": [["Bool.true", []], ["Bool.false", []]]}}, "str"],
                    "refined": False}
            sql = {"language": "sql", "spec": "SELECT .title FROM Todo", "aliases": [["Todo", todo]]}
            for query in (ANY, sql, dict(sql, spec="SELECT .title FROM Todo WHERE .title = $title", params={"title": "missing"})):
                expected = store.read(query)[0]["rows"]
                stream = store.stream(query)
                assert sorted(list(stream), key=repr) == sorted(expected, key=repr)
                assert stream.exhaustive and stream.end_marker == {}, stream.end_marker
            stream = store.stream(ANY)
            assert len(stream.take()) == 1
            stream.cancel()
            assert stream.ended and not stream.exhaustive and stream.take() == []

            # History is data: the previous commit is one key away.
            keys = [row[1].get("text") for row in node.step("node").read()[0]["rows"]]
            assert {"state", "previous", "message", "author"} <= set(keys), keys
            assert node.step("node").step("previous").step("message").read()[0]["rows"] == []

            # A narrowed handle is refused beyond its limits, and dead once dropped.
            blind = node.step("store").step("public").narrow(read=[])
            try:
                blind.read(ANY)
                raise AssertionError("narrowed handle could read")
            except graphlang.Refused as e:
                assert e.reason == "forbidden", e.reason
            blind.drop()
            try:
                blind.read(ANY)
                raise AssertionError("dropped handle still works")
            except graphlang.Refused as e:
                assert e.reason == "unauthorized", e.reason

            # A fresh connection has no memory of the chain. The instance reports the head,
            # the driver resyncs, and the message is then delivered and judged on its merits.
            again = graphlang.connect(55441, token).step("commit").step("public")
            again.read({"transaction": {"base": first, "message": "third", "changes": [
                {"scope": "public", "add": ["late"], "remove": []}]}})
            assert "late" in node.step("store").step("public").read(ANY)[0]["rows"]
            # A fact table with the shape of robo1's persist_fact / load_facts hooks.
            store = facts.FactStore(node, scope="facts")

            async def use():
                await store.persist("station:1/camera", {"value": {"fps": 30}, "manifest": {"mode": "PERSISTENT"}}, "h1")
                await store.persist("station:1/arm", {"value": None}, "")
                await store.persist("station:1/camera", {"value": {"fps": 60}, "manifest": {"mode": "PERSISTENT"}}, "h2")
                await store.persist("station:1/arm", None, "")
                await store.persist("station:1/arm", None, "")
                return await store.load()

            assert asyncio.run(use()) == [
                ("station:1/camera", {"value": {"fps": 60}, "manifest": {"mode": "PERSISTENT"}}, "h2")]
            # It survives a new connection, as it would a restart of the application.
            assert len(facts.FactStore(graphlang.connect(55441, token), scope="facts").load_sync()) == 1
        with graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"]) as ada:
            # Sessions through the protocol.
            assert ada.session()["login"] == "ada" and ada.session()["role"] == "admin"
            try:
                graphlang.login(55441, "ada", "wrong")
                raise AssertionError("wrong password accepted")
            except graphlang.Refused as e:
                assert e.reason == "unauthorized", e.reason
            assert graphlang.register(55441, "grace", "another long password 1")["login"] == "grace"

            # Persistence is a capability: what the instance keeps its own state with can
            # be asked by name, and what it holds is nodes.
            persist = ada.step("cap").step("persist")
            assert persist.read({"keep": [
                {"scope": "notes", "key": "a", "node": {"b": 1, "a": [1, "two"]}},
                {"scope": "notes", "key": "b", "node": 7}]})[0] == {"kept": 2}
            assert persist.read({"held": ["notes", "a"]})[0] == {"node": {"a": [1, "two"], "b": 1}}
            assert persist.read({"under": "notes"})[0] == {"keys": ["a", "b"]}
            assert persist.read({"keep": [{"scope": "notes", "key": "b"}]})[0] == {"kept": 1}
            assert persist.read({"held": ["notes", "b"]})[0] == {"node": None}
            try:
                persist.read({"keep": [{"scope": "graphlang.chains", "key": "x", "node": 1}]})
                raise AssertionError("the instance's own state was written from outside")
            except graphlang.Refused as e:
                assert e.reason == "forbidden", e.reason
            grace = graphlang.login(55441, "grace", "another long password 1")
            try:
                grace.step("cap").step("persist").read({"under": "notes"})
                raise AssertionError("persist asked by someone who is not an administrator")
            except graphlang.Refused as e:
                assert e.reason == "forbidden", e.reason
            grace.close()

            # A subscription: where the scope stands now, then every commit that touches it.
            events = []
            sub = ada.step("sub").step("facts").subscribe(events.append)
            assert len(events) == 1 and events[0]["scope"] == "facts", events
            other = facts.FactStore(graphlang.connect(55441, token), scope="facts")
            other.persist_sync("station:2/camera", {"value": 1}, "")
            ada.step("commit").step("public").read({"transaction": {
                "base": events[-1]["commit"], "message": "elsewhere",
                "changes": [{"scope": "public", "add": ["unrelated"], "remove": []}]}})
            time.sleep(0.5)
            assert len(events) == 2 and events[1]["names"] == ["station:2/camera"], events
            sub.cancel()
            other.persist_sync("station:2/camera", None, "")
            time.sleep(0.5)
            assert len(events) == 2, events
            # From a cursor: one answer for each commit since then that changed the scope.
            replayed = []
            again = ada.step("sub").step("facts").subscribe(replayed.append, cursor=events[0]["commit"])
            time.sleep(0.5)
            assert [e.get("replay") for e in replayed] == [True, True, None] and replayed[-1]["behind"] is False, replayed
            again.cancel()

            # A capability: one connection serves it, another invokes it.
            def echo(args, caller):
                if args.get("fail"):
                    raise graphlang.Refused("not_today")
                for i in range(args.get("times", 1)):
                    yield {"said": args["say"], "to": caller["login"], "n": i}

            ada.step("cap").step("ada").step("echo").serve(echo, {"mode": "persistent"})
            with graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"]) as caller:
                cap = caller.step("cap").step("ada").step("echo")
                assert cap.read({"say": "hi", "times": 2}) == [
                    {"said": "hi", "to": "ada", "n": 0}, {"said": "hi", "to": "ada", "n": 1}]
                try:
                    cap.read({"fail": True})
                    raise AssertionError("refusal not passed on")
                except graphlang.Refused as e:
                    assert e.reason == "not_today", e.reason
                try:
                    caller.step("cap").step("ada").step("missing").read({})
                    raise AssertionError("invoked a capability nobody serves")
                except graphlang.Refused as e:
                    assert e.reason == "unbound", e.reason

            # A stream that never ends, taken as it is wanted. The capability computes an
            # answer only once it has been asked for, and stops when the asker has had enough.
            made = []

            def ticks(args, caller):
                n = args.get("from", 0)
                try:
                    while True:
                        made.append(n)
                        yield n
                        n += 1
                finally:
                    made.append("stopped")

            ada.step("cap").step("ada").step("ticks").serve(ticks, {"mode": "persistent"})
            with graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"]) as caller:
                stream = caller.step("cap").step("ada").step("ticks").stream({"from": 10}, credit=2)
                assert stream.take(2) == [10, 11], "the first two"
                time.sleep(0.3)
                assert made == [10, 11], made          # nothing computed ahead of demand
                assert stream.take(3) == [12, 13, 14]
                time.sleep(0.3)
                assert made == [10, 11, 12, 13, 14], made
                stream.cancel()
                time.sleep(0.3)
                assert made[-1] == "stopped" and len(made) == 6, made
                # A stream that ends: asking for more than there is gives what there is.
                short = caller.step("cap").step("ada").step("echo").stream({"say": "hi", "times": 3}, credit=1)
                assert [a["n"] for a in short.take(5)] == [0, 1, 2] and short.ended
                # An asker that goes away is one that has had enough.
                made.clear()
                leaving = graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"])
                gone = leaving.step("cap").step("ada").step("ticks").stream({}, credit=1)
                assert gone.take(1) == [0]
                leaving._connection.close()
                time.sleep(0.5)
                assert made == [0, "stopped"], made
                # Without a credit nothing is counted: every answer comes, as before.
                assert len(cap.read({"say": "hi", "times": 4})) == 4

            # Manifests. A station is ready only when its camera and arm are.
            station = ada.step("cap").step("ada").step("station")
            seen = []
            watch = station.watch(seen.append)
            assert seen == [{"facts": []}], seen
            station.serve(lambda args, caller: "moved", {"requires": ["camera", "arm"]})
            info = station.inspect()
            assert info["ready"] is False and info["missing"] == [
                ["ada", "station", "camera"], ["ada", "station", "arm"]], info
            with graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"]) as caller:
                move = caller.step("cap").step("ada").step("station")
                try:
                    move.read({})
                    raise AssertionError("invoked a capability that is not ready")
                except graphlang.Refused as e:
                    assert e.reason == "not_ready" and len(e.detail["missing"]) == 2, (e.reason, e.detail)
                station.step("camera").serve(lambda args, caller: "frame", {"readOnly": True})
                station.step("arm").serve(lambda args, caller: (x for x in ("first", "second")), {"mode": "linear"})
                assert station.inspect()["ready"] is True
                assert move.read({}) == ["moved"]
                # Switching a part off makes the whole not ready; switching it on again restores it.
                station.step("camera").publish({"active": False})
                assert station.inspect()["ready"] is False and station.inspect()["missing"] == [["ada", "station", "camera"]]
                station.step("camera").publish({"active": True})
                assert station.inspect()["ready"] is True
                # Read-only refuses goals; linear is answered exactly once, whatever the handler sends.
                try:
                    move.step("camera").read({})
                    raise AssertionError("invoked a read-only capability")
                except graphlang.Refused as e:
                    assert e.reason == "read_only", e.reason
                assert move.step("arm").read({}) == ["first"]
                assert {tuple(f["path"]) for f in caller.step("cap").step("ada").step("station").list()} == {
                    ("ada", "station"), ("ada", "station", "camera"), ("ada", "station", "arm")}
                # A capability that requires itself is never ready.
                loop = ada.step("cap").step("ada").step("loop")
                loop.serve(lambda args, caller: None, {"requires": ["/ada/loop"]})
                assert loop.inspect()["ready"] is False
                loop.withdraw()
                # Withdrawing a part is seen by whoever follows the whole.
                station.step("arm").withdraw()
                time.sleep(0.5)
                assert station.inspect()["ready"] is False
                last = [e for e in seen if "path" in e]
                assert {"path": ["ada", "station", "arm"], "fact": None} in last, last
                assert any(e["path"] == ["ada", "station"] and e["fact"] and e["fact"]["ready"] is False for e in last[-3:]), last[-3:]
                watch.cancel()

            # Roles. Grace is not an administrator; what she may do comes from her attachments.
            def refused(action, reason="forbidden"):
                try:
                    action()
                except graphlang.Refused as e:
                    assert e.reason == reason, (e.reason, e.detail)
                    return
                raise AssertionError(f"expected {reason}")

            caps = ada.step("cap")
            ada.define_role("pilot", grants=["{scope}/arm/*", "bot:*/game/*"],
                            exports=["audio/produce"], obligations=["audio/produce"])
            for path, manifest in ((("lobby:3", "arm", "move"), {}), (("lobby:4", "arm", "move"), {}),
                                   (("bot:r1", "game", "start"), {}), (("lobby:3", "door"), {"grants": ["pilot"]}),
                                   (("lobby:3", "bell"), {"grants": ["*"]})):
                h = caps
                for key in path:
                    h = h.step(key)
                h.serve(lambda args, caller: caller["login"], manifest)
            with graphlang.login(55441, "grace", "another long password 1") as grace:
                gcaps = grace.step("cap")
                arm = gcaps.step("lobby:3").step("arm").step("move")
                refused(lambda: arm.read({}))
                assert gcaps.step("lobby:3").step("bell").read({}) == ["grace"]   # open to anyone
                refused(lambda: gcaps.step("lobby:3").step("door").read({}))
                refused(lambda: grace.attach("lobby:3", "pilot", "p1", "grace"))  # not hers to give
                refused(lambda: grace.define_role("pilot", grants=["*"]))

                ada.attach("lobby:3", "pilot", "p1", "grace")
                assert arm.read({}) == ["grace"]                                   # the role grants it
                assert gcaps.step("bot:r1").step("game").step("start").read({}) == ["grace"]
                assert gcaps.step("lobby:3").step("door").read({}) == ["grace"]   # the manifest names the role
                refused(lambda: gcaps.step("lobby:4").step("arm").step("move").read({}))  # another scope

                # What she may state: her own names, and what the role exports below its instance.
                gcaps.step("grace").step("notes").serve(lambda args, caller: "mine")
                mine = gcaps.step("lobby:3").step("role").step("pilot").step("p1")
                refused(lambda: mine.step("video").serve(lambda args, caller: None))
                refused(lambda: gcaps.step("lobby:3").step("arm").step("move").serve(lambda args, caller: None))

                # The role instance is ready once its obligation is met by a member.
                ready = caps.step("lobby:3").step("role").step("pilot").step("p1").step("ready")
                assert ready.inspect()["value"] == {"ready": False, "members": ["grace"], "missing": ["audio/produce"]}
                flight = caps.step("ada").step("flight")
                flight.serve(lambda args, caller: "go", {"requires": ["/lobby:3/role/pilot/p1/ready"]})
                assert flight.inspect()["ready"] is False
                mine.step("audio").step("produce").serve(lambda args, caller: "sound")
                assert ready.inspect()["value"]["ready"] is True and flight.inspect()["ready"] is True

                # Detaching ends what the role gave.
                ada.detach("lobby:3", "pilot", "p1", "grace")
                refused(lambda: arm.read({}))
                refused(lambda: ready.inspect(), "not_found")
                assert flight.inspect()["ready"] is False

                # Groups are the account authority's: joining takes everyone's agreement.
                assert ada.group("create", name="crew") == {"name": "crew"}
                refused(lambda: gcaps.step("crew").step("radio").serve(lambda args, caller: "static"))
                assert ada.group("propose", group="crew", add=["grace"]) == {"done": False}
                (proposal,) = grace.group("list")["proposals"]
                assert proposal["group"] == "crew" and proposal["waiting"] == ["grace"], proposal
                assert grace.group("approve", id=proposal["id"]) == {"done": True}
                assert {"name": "crew", "members": ["ada", "grace"]} in ada.group("list")["groups"]
                # The group's name is a namespace its members may state under.
                gcaps.step("crew").step("radio").serve(lambda args, caller: "static")
                # A role attached to the group is held by each member.
                caps.step("lobby:5").step("arm").step("move").serve(lambda args, caller: caller["login"])
                held = gcaps.step("lobby:5").step("arm").step("move")
                refused(lambda: held.read({}))
                ada.attach("lobby:5", "pilot", "c1", "crew")
                assert held.read({}) == ["grace"]
                crew_ready = caps.step("lobby:5").step("role").step("pilot").step("c1").step("ready")
                assert crew_ready.inspect()["value"]["members"] == ["ada", "grace"]
                # Leaving the group ends it, with nobody else asked.
                grace.group("leave", group="crew")
                refused(lambda: held.read({}))
                refused(lambda: gcaps.step("crew").step("radio").publish("x"))
                assert crew_ready.inspect()["value"]["members"] == ["ada"]

                # A variable is a capability the instance handles. Nothing is visible by default.
                board = caps.step("ada").step("board")
                board.step("status").bind("idle")
                board.step("secret").bind("launch codes")
                # A name nothing is bound to is a reference error, and has no value to state.
                refused(lambda: board.step("nothing").get(), "unbound")
                refused(lambda: board.step("nothing").publish("x"), "unbound")
                refused(lambda: board.step("nothing").set("x"), "unbound")
                # So is a name whose handler has gone.
                brief = graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"])
                brief.step("cap").step("ada").step("brief").serve(lambda args, caller: "here")
                assert board._connection is not brief._connection and caps.step("ada").step("brief").read({}) == ["here"]
                brief.close()
                time.sleep(0.5)
                refused(lambda: caps.step("ada").step("brief").read({}), "unbound")
                gboard = gcaps.step("ada").step("board")
                refused(lambda: gboard.step("status").get())
                refused(lambda: gboard.step("status").inspect(), "not_found")
                assert gcaps.step("ada").step("board").list() == []
                # A read-only role: sight of one variable, nothing else.
                ada.define_role("observer", views=["ada/board/status"])
                ada.attach("site", "observer", "o1", "grace")
                assert gboard.step("status").get() == "idle"
                assert gboard.step("status").inspect()["value"] == "idle"
                assert [f["path"] for f in gboard.list()] == [["ada", "board", "status"]]
                refused(lambda: gboard.step("status").set("busy"))             # sees, may not write
                refused(lambda: gboard.step("secret").get())                   # the rest stays hidden
                refused(lambda: gboard.step("secret").inspect(), "not_found")
                refused(lambda: gcaps.step("role").step("observer").inspect(), "not_found")
                # Following a prefix shows only what the follower may see.
                shown = []
                following = gboard.watch(shown.append)
                assert [f["path"] for f in shown[0]["facts"]] == [["ada", "board", "status"]]
                board.step("secret").set("new codes")
                board.step("status").set("busy")
                time.sleep(0.5)
                assert [e["path"] for e in shown[1:]] == [["ada", "board", "status"]], shown[1:]
                assert shown[-1]["fact"]["value"] == "busy"
                following.cancel()
                # A role that grants the path may write it.
                ada.define_role("operator", grants=["ada/board/status"])
                ada.attach("site", "operator", "x1", "grace")
                assert gboard.step("status").set("ready") == "ready" and board.step("status").get() == "ready"
                # A readiness report names only the requirements the asker can see.
                panel = board.step("panel")
                panel.serve(lambda args, caller: None, {"requires": ["/ada/board/status", "/ada/board/missing"], "grants": ["*"]})
                report = gboard.step("panel").inspect()
                assert report["ready"] is False and report["missing"] == [] and report["hidden"] == 1, report
                assert report["satisfied"] == [["ada", "board", "status"]]
                # Evaluation, by fos's rules: each reference to a variable becomes its value.
                R = graphlang.ref
                board.step("count").bind(3)
                assert ada.eval(R("ada", "board", "status")) == ["ready"]
                assert ada.eval({"status": R("ada", "board", "status"), "n": [R("ada", "board", "count"), 4]}) == [
                    {"status": "ready", "n": [3, 4]}]
                assert ada.eval({"quote": R("ada", "board", "status")}) == [{"quote": R("ada", "board", "status")}]
                assert ada.eval([1, "two", None, True, {"k": -5, "é": "ü😀"}]) == [[1, "two", None, True, {"k": -5, "é": "ü😀"}]]
                # A node given by its rows: the reference sits on the left of a row.
                assert ada.eval({"rows": [[R("ada", "board", "count"), 7]]}) == [{"rows": [[3, 7]]}]
                # A reference to a name nothing is bound to is a reference error.
                refused(lambda: ada.eval([R("ada", "board", "status"), R("ada", "nowhere")]), "unbound")
                # Evaluation sees what its asker sees: Grace has status, not the secret or the count.
                assert grace.eval(R("ada", "board", "status")) == ["ready"]
                refused(lambda: grace.eval(R("ada", "board", "secret")), "unbound")
                refused(lambda: grace.eval(R("ada", "board", "count")), "unbound")
                # A number with a decimal point is a node like any other.
                assert ada.eval(1.5) == [1.5]
                # A reference to a capability a connection answers for: that connection is
                # asked, and the evaluation continues with its answer in the reference's place.
                board.step("clock").serve(lambda args, caller: {"asked_by": caller["login"], "tick": 41})
                assert ada.eval({"now": R("ada", "board", "clock"), "status": R("ada", "board", "status")}) == [
                    {"now": {"asked_by": "ada", "tick": 41}, "status": "ready"}]
                refused(lambda: grace.eval(R("ada", "board", "clock")), "unbound")   # she cannot see it
                board.step("broken").serve(lambda args, caller: 1 / 0)
                refused(lambda: ada.eval(R("ada", "board", "broken")), "handler_error")
                def numbers(args, caller):
                    yield from range(3)

                def interrupted(args, caller):
                    yield 7
                    raise ValueError("interrupted")

                board.step("numbers").serve(numbers)
                board.step("interrupted").serve(interrupted)
                path = ["ada", "board", "numbers"]
                for linear, expected in (([], [0, 1, 2]), ([path], [0])):
                    stream = ada.eval_stream({"n": R(*path)}, linear=linear)
                    assert list(stream) == [{"n": n} for n in expected]
                    assert stream.exhaustive and stream.end_marker == {}
                stream = ada.eval_stream(R("ada", "board", "interrupted"))
                assert stream.take() == [7]
                refused(lambda: stream.take(), "handler_error")
                assert not stream.exhaustive
                # Signed delegation: a key is given part of what the account may do.
                keys = tempfile.mkdtemp()
                k1, k2 = graphlang.Key.generate(keys + "/k1"), graphlang.Key.generate(keys + "/k2")
                chain = ada.delegate(k1.public, [{"path": ["store", "public"]}, {"path": ["cap", "ada", "board", "**"]},
                                                 {"path": ["cap", "eval"]}, {"path": ["manifest", "ada", "board", "**"]},
                                                 {"path": ["manifest"]}], seconds=3600)
                bot = graphlang.signed(55441, chain, k1)
                assert "héllo\tworld" in bot.step("store").step("public").read(ANY)[0]["rows"]
                assert bot.step("cap").step("ada").step("board").step("status").get() == "ready"
                refused(lambda: bot.step("store").step("facts").read(ANY))
                refused(lambda: bot.step("commit").step("public").read({"transaction": {"base": EMPTY, "message": "m", "changes": []}}))
                # The caveats hold for each thing a wide request touches, not only for its path.
                assert bot.eval(R("ada", "board", "status")) == ["ready"]
                assert all(f["path"][:2] == ["ada", "board"] for f in bot.step("cap").list()) and bot.step("cap").list()
                # Only the key it was delegated to can use it.
                refused(lambda: graphlang.signed(55441, chain, k2).step("cap").step("ada").step("board").step("status").get(), "bad_signature")
                # The holder delegates onward by itself, and can only narrow.
                onward = graphlang.Signed(chain, k1).extend(k2.public, [{"path": ["cap", "ada", "board", "status"]}])
                sub = graphlang.signed(55441, onward, k2)
                assert sub.step("cap").step("ada").step("board").step("status").get() == "ready"
                refused(lambda: sub.step("cap").step("ada").step("board").step("secret").get())
                refused(lambda: sub.step("store").step("public").read(ANY))
                widened = json.loads(json.dumps(onward))
                widened["steps"][1]["caveats"] = [{"path": ["**"]}]
                refused(lambda: graphlang.signed(55441, widened, k2).step("store").step("public").read(ANY), "bad_signature")
                # A step that has run out is refused.
                brief_chain = ada.delegate(k1.public, [{"path": ["**"]}], seconds=1)
                time.sleep(2.1)
                refused(lambda: graphlang.signed(55441, brief_chain, k1).session(), "expired")
                # Revoking a step ends it and everything delegated from it.
                ada.revoke_step(chain["steps"][0]["id"])
                refused(lambda: bot.step("cap").step("ada").step("board").step("status").get())
                refused(lambda: sub.step("cap").step("ada").step("board").step("status").get())
                revoked_chain, revoked_key = chain, k1

                # Transactions: what is expected is checked, then everything is written, or nothing.
                a, b = board.step("a"), board.step("b")
                a.bind(1)
                b.bind(10)
                ada.transaction(expect=[(a, 1)], set=[(a, 2), (b, 20)])
                assert (a.get(), b.get()) == (2, 20)
                try:
                    ada.transaction(expect=[(a, 1), (b, 20)], set=[(a, 3), (b, 30)])   # a was read before it changed
                    raise AssertionError("a stale transaction was applied")
                except graphlang.Refused as e:
                    assert e.reason == "conflict" and e.detail == [{"path": ["ada", "board", "a"], "value": 2}], (e.reason, e.detail)
                assert (a.get(), b.get()) == (2, 20)
                ada.transaction(expect=[(board.step("zzz"), graphlang.UNBOUND)], set=[(a, 3)])
                # Variables and the store in one commit.
                head = ada.step("node").read()[0]["commit"]
                both = {"transaction": {"base": head, "message": "both", "changes": [
                    {"scope": "public", "add": ["with a"], "remove": []}]}}
                done = ada.transaction(expect=[(a, 3)], set=[(a, 4)], store=both)
                assert a.get() == 4 and "with a" in ada.step("store").step("public").read(ANY)[0]["rows"]
                assert ada.step("node").read()[0]["commit"] == done["commit"] != head
                # If the store part cannot be applied, the variable is not written either.
                bad = {"transaction": {"base": "f" * 64, "message": "bad", "changes": [
                    {"scope": "public", "add": ["never"], "remove": []}]}}
                refused(lambda: ada.transaction(set=[(a, 5)], store=bad), "unknown_base")
                assert a.get() == 4 and "never" not in ada.step("store").step("public").read(ANY)[0]["rows"]
                # Rights are per item: Grace may write status, and nothing else here.
                refused(lambda: grace.transaction(set=[(gboard.step("status"), "x"), (gboard.step("secret"), "x")]))
                assert board.step("status").get() == "ready"
                refused(lambda: grace.transaction(expect=[(gboard.step("secret"), "new codes")], set=[(gboard.step("status"), "x")]), "conflict")
                grace.transaction(expect=[(gboard.step("status"), "ready")], set=[(gboard.step("status"), "ready")])

                # Open transactions: a line of real commits, squashed into one when it closes.
                public = lambda: ada.step("store").step("public").read(ANY)[0]["rows"]
                add = lambda *values: [{"scope": "public", "add": list(values), "remove": []}]
                before = ada.step("node").read()[0]["commit"]
                t = ada.begin()
                t.commit("public", add("t1", "t2"))
                t.commit("public", [{"scope": "public", "add": ["t3"], "remove": ["t1"]}])   # added inside, removed inside
                t.set(a, 100)
                assert t.get(a) == 100 and a.get() == 4              # seen only through the transaction
                # Reads inside are ordinary reads where the transaction stands: any query, any scope, the graph.
                inside = t.query("public", ANY)["rows"]
                assert "t2" in inside and "t3" in inside and "t1" not in inside and "t2" not in public()
                t.commit("public", moves=[{"scope": "public", "name": "doc", "target": {"value": "draft"}}])
                assert [p["name"] for p in t.pointers("public", "doc")] == ["doc"]
                assert ada.step("store").step("public").read({"language": "pointers", "prefix": "doc"})[0]["pointers"] == []
                t.commit("facts", [{"scope": "facts", "add": ["in another scope"], "remove": []}])
                assert "in another scope" in t.query("facts", ANY)["rows"]
                assert {"state", "previous", "message"} <= {row[1].get("text") for row in t.fetch()["rows"]}
                assert t.fetch("previous", "message")["rows"] == []
                assert t.eval(R("ada", "board", "a")) == [100] and ada.eval(R("ada", "board", "a")) == [4]
                # A commit inside is checked when it is made: a second move of the same name from the old state conflicts.
                stale = t.head()
                t.commit("public", moves=[{"scope": "public", "name": "doc", "target": {"value": "second"}}])
                refused(lambda: t.commit("public", moves=[{"scope": "public", "name": "doc", "target": {"value": "third"}}], base=stale), "conflict")
                refused(lambda: t.commit("public", add("x"), base="e" * 64), "unknown_base")
                assert t.pointers("public", "doc")[0]["target"]["value"] == "second"
                # A transaction inside it closes into it.
                inner = t.begin()
                inner.commit("public", add("t4"))
                inner.set(a, 200)
                assert t.get(a) == 100 and inner.get(a) == 200
                assert inner.close()["into"] == t.id and t.get(a) == 200
                # One that is aborted leaves nothing.
                dropped = t.begin()
                dropped.commit("public", add("discarded"))
                dropped.set(a, 999)
                refused(lambda: t.close(), "open_inside")
                dropped.abort()
                refused(lambda: grace.step("cap").step("transaction").step("close").read({"id": t.id}), "unknown_transaction")
                assert ada.step("node").read()[0]["commit"] == before    # nothing has been committed outside yet
                closed = t.close(message="squashed")
                rows = public()
                assert {"t2", "t3", "t4"} <= set(r for r in rows if isinstance(r, str)) and "t1" not in rows and "discarded" not in rows
                assert a.get() == 200
                # Exactly one commit was made, whose predecessor is where things stood before.
                made = ada.step("node").read()[0]
                assert made["commit"] == closed["commit"] != before
                assert [row[0] for row in made["rows"] if row[1].get("text") == "message"] == [{"kind": "str", "text": "squashed"}]
                counted = []
                counter = ada.step("sub").step("public").subscribe(counted.append, cursor=before)
                time.sleep(0.5)
                assert [e.get("replay") for e in counted] == [True, None], counted
                counter.cancel()
                refused(lambda: t.set(a, 1), "unknown_transaction")

                # Closing is a merge request. The store moves on while a transaction is open.
                doc = lambda value: [{"scope": "public", "name": "doc", "target": {"value": value}}]
                current = lambda: ada.step("store").step("public").read({"language": "pointers", "prefix": "doc"})[0]["pointers"][0]["target"]["value"]
                m = ada.begin()
                m.commit("public", add("made inside"), doc("mine"))
                m.set(a, 250)
                outside = ada.step("node").read()[0]["commit"]
                ada.step("commit").step("public").read({"transaction": {"base": outside, "message": "meanwhile",
                    "changes": add("made outside"), "moves": doc("theirs")}})
                try:
                    m.close()
                    raise AssertionError("closed over a conflict")
                except graphlang.Refused as e:
                    assert e.reason == "conflict", (e.reason, e.detail)
                    (held,) = e.detail
                    assert (held["scope"], held["name"], held["theirs"]["value"]) == ("public", "doc", "theirs"), held
                # What merged cleanly is in the transaction now, along with what happened outside.
                merged = m.query("public", ANY)["rows"]
                assert "made inside" in merged and "made outside" in merged and m.get(a) == 250
                assert m.pointers("public", "doc")[0]["target"]["value"] == "theirs"
                refused(lambda: m.close(), "unresolved")              # not until the conflict is settled
                assert current() == "theirs" and "made inside" not in public()
                assert m.resolve("public", name="doc", take="mine") == []
                m.close(message="merged")
                assert current() == "mine" and {"made inside", "made outside"} <= set(r for r in public() if isinstance(r, str))
                assert a.get() == 250
                # Taking theirs drops mine.
                m2 = ada.begin()
                m2.commit("public", moves=doc("mine again"))
                at = ada.step("node").read()[0]["commit"]
                ada.step("commit").step("public").read({"transaction": {"base": at, "message": "meanwhile", "changes": [], "moves": doc("theirs again")}})
                refused(lambda: m2.close(), "conflict")
                m2.resolve("public", name="doc", take="theirs")
                m2.close()
                assert current() == "theirs again"
                # With `with`: closed at the end, aborted if the block raises.
                with ada.begin() as tx:
                    tx.set(a, 300)
                assert a.get() == 300
                try:
                    with ada.begin() as tx:
                        tx.set(a, 400)
                        raise RuntimeError("changed my mind")
                except RuntimeError:
                    pass
                assert a.get() == 300

                # A pool: nothing is created or lost, and a lease is settled once.
                pool = caps.step("ada").step("credits")
                pool.bind({"balance": 10}, manifest={"pool": True})
                assert pool.get() == {"balance": 10, "held": 0, "spent": 0}
                lease = pool.reserve(4)
                assert lease["amount"] == 4 and pool.get() == {"balance": 6, "held": 4, "spent": 0}
                try:
                    pool.reserve(7)
                    raise AssertionError("reserved more than there is")
                except graphlang.Refused as e:
                    assert e.reason == "insufficient" and e.detail == {"requested": 7, "available": 6}
                assert pool.consume(lease) == {"balance": 6, "held": 0, "spent": 4}
                refused(lambda: pool.consume(lease), "unknown_lease")
                refused(lambda: pool.release(lease), "unknown_lease")
                assert pool.release(pool.reserve(6)) == {"balance": 6, "held": 0, "spent": 4}
                pool.reserve(1, seconds=1)
                time.sleep(2.1)
                assert pool.get() == {"balance": 6, "held": 0, "spent": 4}      # it ran out and was released
                assert pool.deposit(5)["balance"] == 11
                refused(lambda: pool.set(100), "is_pool")

                # A contract: arguments must fit the inputs, and the answer the outcomes.
                def capture(args, caller):
                    about = "t9" if args.get("cheat") else args["target"]["id"]
                    return {"photo": {"type": "Photo", "id": "p1", "indices": [about]}}

                shoot = caps.step("ada").step("capture")
                shoot.serve(capture, {"inputs": [["target", "Target"], ["arrival", "Arrival", "target"]],
                                      "outcomes": [["photo", "Photo", "target"]]})
                target = {"type": "Target", "id": "t1"}
                arrived = {"type": "Arrival", "id": "a1", "indices": ["t1"]}
                assert shoot.read({"target": target, "arrival": arrived})[0]["photo"]["indices"] == ["t1"]
                elsewhere = {"type": "Arrival", "id": "a2", "indices": ["t2"]}
                refused(lambda: shoot.read({"target": target, "arrival": elsewhere}), "contract")
                refused(lambda: shoot.read({"target": target}), "contract")
                refused(lambda: shoot.read({"target": target, "arrival": arrived, "cheat": True}), "contract_broken")

                ada.detach("site", "observer", "o1", "grace")
                ada.detach("site", "operator", "x1", "grace")
                refused(lambda: gboard.step("status").get())

            # Stated without a handler, so kept in the store across the restart below.
            ada.attach("lobby:6", "pilot", "p9", "grace")
            ada.step("cap").step("ada").step("motd").bind("hello")

        # A message that changed something is still absorbed after a restart: the chain is on disk.
        def change(text):
            return {"transaction": {"base": EMPTY, "message": text, "changes": [
                {"scope": "public", "add": [text], "remove": []}]}}

        raw = graphlang.Connection(55441)
        key = (("commit", "public"), token)
        raw.send(["commit", "public"], "goal", change("before"), token)
        prev_of_last = raw.heads[key]
        raw.send(["commit", "public"], "goal", change("last"), token)
        raw.close()

        # A transaction left open across the restart below, with a commit and a write in it.
        opener = graphlang.connect(55441, token)
        left_open = opener.begin()
        left_open.commit("public", [{"scope": "public", "add": ["kept open"], "remove": []}])
        left_open.set(opener.step("cap").step("ada").step("motd"), "changed inside")
        left_open_id = left_open.id
        opener.close()

        # A connection that serves and subscribes, kept across the restart below.
        keeper = graphlang.login(55441, "ada", env["GRAPHLANG_PASSWORD"])
        kept_events = []
        keeper.step("cap").step("ada").step("double").serve(lambda args, caller: args["n"] * 2)
        keeper.step("sub").step("facts").subscribe(kept_events.append)

        # The instance is stopped and started again. Facts are on disk; chains are not, and
        # the driver resyncs from the head the instance reports.
        server.terminate()
        server.wait()
        server = subprocess.Popen([binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
        time.sleep(1)
        with graphlang.connect(55441, token) as node:
            store = facts.FactStore(node, scope="facts")
            assert [f[0] for f in store.load_sync()] == ["station:1/camera"]
            store.persist_sync("station:1/arm", {"value": 1}, "")
            assert len(store.load_sync()) == 2
        # The kept connection found the instance again and declared itself again.
        time.sleep(3)
        with graphlang.connect(55441, token) as node:
            assert node.step("cap").step("ada").step("double").read({"n": 21}) == [42]
            seen = len(kept_events)
            facts.FactStore(node, scope="facts").persist_sync("station:3/x", {"value": 0}, "")
            time.sleep(0.5)
            assert len(kept_events) == seen + 1 and kept_events[-1]["names"] == ["station:3/x"], kept_events
        keeper.close()
        # Roles, attachments and stated values were kept; what a connection answered for was not.
        with graphlang.connect(55441, token) as node, graphlang.login(55441, "grace", "another long password 1") as grace:
            caps = node.step("cap")
            assert caps.step("ada").step("motd").inspect()["value"] == "hello"
            assert caps.step("role").step("pilot").inspect()["value"]["obligations"] == ["audio/produce"]
            names = {tuple(f["path"]) for f in caps.list()}
            assert ("attach", "lobby:6", "pilot", "p9", "grace") in names and ("attach", "lobby:5", "pilot", "c1", "crew") in names
            assert ("lobby:3", "arm", "move") not in names
            caps.step("lobby:6").step("arm").step("move").serve(lambda args, caller: caller["login"])
            assert grace.step("cap").step("lobby:6").step("arm").step("move").read({}) == ["grace"]
        # The open transaction is still open, with what was made in it, and closes.
        with graphlang.connect(55441, token) as node:
            again = graphlang.Transaction.resume(node, left_open_id)
            motd = node.step("cap").step("ada").step("motd")
            assert "kept open" in again.query("public", ANY)["rows"] and again.get(motd) == "changed inside"
            assert "kept open" not in node.step("store").step("public").read(ANY)[0]["rows"] and motd.get() == "hello"
            again.close(message="closed after a restart")
            assert "kept open" in node.step("store").step("public").read(ANY)[0]["rows"] and motd.get() == "changed inside"
        # A revoked step is still revoked.
        try:
            graphlang.signed(55441, revoked_chain, revoked_key).step("cap").step("ada").step("board").step("status").get()
            raise AssertionError("a revoked chain worked after the restart")
        except graphlang.Refused as e:
            assert e.reason == "forbidden", e.reason
        # Resending the last commit exactly as it was sent before the restart changes nothing.
        again = graphlang.Connection(55441)
        again.heads[key] = prev_of_last
        try:
            again.send(["commit", "public"], "goal", change("last"), token)
            raise AssertionError("a replayed commit was accepted")
        except graphlang.Duplicate:
            pass
        finally:
            again.close()
        print("driver tests passed")
    finally:
        server.terminate()


if __name__ == "__main__":
    main(sys.argv[1])
