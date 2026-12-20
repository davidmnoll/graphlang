"""End-to-end test for Robo1 dev-station routing & effect-handler/modal checks.

Usage: python3 test_station_routing.py /abs/path/to/graphlang-node

Exercises:
1. Effect-handler checking in `cap/eval` (linear exact-once enforcement before handler invocation,
   input/outcome contract enforcement, opaque vs structural modes, manifest `stream`/`mode` checks).
2. Scoped non-admin live role attachment (`station_editor` admits viewers and swaps `cue_sender`
   without global admin rights, while blocked from other scopes and global role definitions).
3. Full Robo1 station-routing trial:
   - Persistent rules saved while station is empty.
   - Phone camera host + 2 viewers + 1 cue-sending rider connect with `stream` manifests.
   - Routing handler (authenticated by Ed25519 delegation chain + heartbeats) opens ONE camera
     uplink fanned out to both admitted viewers and binds cues only to the selected rider.
   - Live cue-sender swap updates cue route while both viewers keep watching uninterrupted.
   - Routing handler restart cleanly reloads saved rules, resyncs chains, and reconciles live routes.
   - Silent half-open host disconnect (no TCP FIN; stopped heartbeat) is caught by server
     `GRAPHLANG_IDLE_MS` timeout, automatically withdrawing capabilities and tearing down all routes.
   - Full `graphlang-node` restart preserves saved rules and roles with zero stale ephemeral routes.
"""
import os
import subprocess
import sys
import tempfile
import threading
import time

import graphlang

PORT = 55449


def wait_until(pred, timeout=6.0, interval=0.05, msg="condition timed out"):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if pred():
            return
        time.sleep(interval)
    raise AssertionError(msg)


class StationRouter:
    """Simulated Robo1 routing handler backed by GraphLang rules + live capability subscriptions."""

    def __init__(self, handle, station="station1"):
        self.handle = handle
        self.station = station
        self._lock = threading.Lock()
        self.rules = []
        self.facts = {}           # tuple(path) -> fact dict
        self.attachments = {}     # (role, login) -> True
        self.uplinks = {}         # host_path -> set(viewer_logins)
        self.cue_routes = set()   # (sender_login, host_cue_path)
        self._subs = []

    def start(self):
        self.handle.start_heartbeat(interval=0.4)
        # Load saved durable rules
        self.rules = self.handle.step("cap").step(self.station).step("rules").get()
        # Subscribe to live station capabilities AND role attachments
        self._subs.append(
            self.handle.step("cap").step(self.station).watch(self._on_station_event)
        )
        self._subs.append(
            self.handle.step("cap").step("attach").step(self.station).watch(self._on_attach_event)
        )

    def stop(self):
        for s in self._subs:
            try:
                s.cancel()
            except Exception:
                pass
        self.handle.close()

    def _on_station_event(self, ev):
        with self._lock:
            if "facts" in ev:
                self.facts = {tuple(f["path"]): f for f in ev["facts"]}
            else:
                p = tuple(ev["path"])
                if ev["fact"] is None:
                    self.facts.pop(p, None)
                else:
                    self.facts[p] = ev["fact"]
            self._reconcile_locked()

    def _on_attach_event(self, ev):
        with self._lock:
            if "facts" in ev:
                self.attachments.clear()
                for f in ev["facts"]:
                    p = f["path"]
                    if len(p) == 5 and p[0] == "attach" and p[1] == self.station:
                        self.attachments[(p[2], p[4])] = True
            else:
                p = ev["path"]
                if len(p) == 5 and p[0] == "attach" and p[1] == self.station:
                    key = (p[2], p[4])
                    if ev["fact"] is None:
                        self.attachments.pop(key, None)
                    else:
                        self.attachments[key] = True
            self._reconcile_locked()

    def _reconcile_locked(self):
        # Update durable rules if they changed in facts
        rules_fact = self.facts.get((self.station, "rules"))
        if rules_fact and isinstance(rules_fact.get("value"), list):
            self.rules = rules_fact["value"]

        admitted_viewers = {login for (role, login) in self.attachments if role == "viewer"}
        cue_senders = {login for (role, login) in self.attachments if role == "cue_sender"}

        # Connected live streams advertised by active connections
        video_sources = [
            f for f in self.facts.values()
            if (f.get("manifest") or {}).get("stream", {}).get("kind") == "video"
            and (f.get("manifest") or {}).get("stream", {}).get("direction") == "send"
            and f.get("online", False)
            and f.get("ready", True)
        ]
        connected_viewers = {
            f["owner"] for f in self.facts.values()
            if (f.get("manifest") or {}).get("stream", {}).get("kind") == "video"
            and (f.get("manifest") or {}).get("stream", {}).get("direction") == "recv"
            and f.get("online", False)
            and f["owner"] in admitted_viewers
        }
        cue_sinks = [
            f for f in self.facts.values()
            if (f.get("manifest") or {}).get("stream", {}).get("kind") == "cues"
            and (f.get("manifest") or {}).get("stream", {}).get("direction") == "recv"
            and f.get("online", False)
            and f.get("ready", True)
        ]

        new_uplinks = {}
        new_cues = set()
        for rule in self.rules:
            if rule["kind"] == "video":
                for src in video_sources:
                    if connected_viewers:
                        # Exactly ONE uplink per host source, fanned out to all admitted connected viewers
                        new_uplinks[tuple(src["path"])] = set(connected_viewers)
            elif rule["kind"] == "cues":
                for sink in cue_sinks:
                    for sender in cue_senders:
                        new_cues.add((sender, tuple(sink["path"])))
        self.uplinks = new_uplinks
        self.cue_routes = new_cues

    def snapshot(self):
        with self._lock:
            return (
                {k: set(v) for k, v in self.uplinks.items()},
                set(self.cue_routes),
            )


def start_server(binary, root, env):
    proc = subprocess.Popen([binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
    # Wait until port accepts connections
    deadline = time.monotonic() + 5.0
    while time.monotonic() < deadline:
        try:
            with graphlang.login(PORT, "ada", env["GRAPHLANG_PASSWORD"]) as h:
                h.ping()
                return proc
        except Exception:
            time.sleep(0.1)
    proc.terminate()
    raise RuntimeError("graphlang-node did not become ready")


def test_effect_handler_and_modal_checks(ada):
    # 1. Manifest stream/mode validation
    for bad in (
        {"stream": 123},
        {"stream": {"kind": ""}},
        {"stream": {"kind": "video", "direction": "sideways"}},
        {"mode": "bogus"},
    ):
        try:
            ada.step("cap").step("ada").step("bad_cap").serve(lambda a, c: a, manifest=bad)
            raise AssertionError(f"bad manifest accepted: {bad}")
        except graphlang.Refused as e:
            assert e.reason == "invalid_manifest", (bad, e.reason)

    # 2. Linear effect handler in cap/eval: called ONCE for 1 ref, NEVER called for 2 refs
    calls = []
    ada.step("cap").step("ada").step("lin_tok").serve(
        lambda a, c: (calls.append(1), "secret_once")[1],
        manifest={"mode": "linear"},
    )
    # Duplicated reference in term must be rejected BEFORE invoking handler
    try:
        ada.eval([graphlang.ref("ada", "lin_tok"), graphlang.ref("ada", "lin_tok")])
        raise AssertionError("duplicated linear handler ref accepted")
    except graphlang.Refused as e:
        assert e.reason == "rejected_by_constraints", e.reason
    assert len(calls) == 0, f"linear handler should not have been called on 2-ref term: {calls}"

    # Single reference succeeds and calls handler exact once
    res = ada.eval_modal({"tok": graphlang.ref("ada", "lin_tok")})
    assert res["status"] == "terminated" and res["values"] == [{"tok": "secret_once"}], res
    assert len(calls) == 1, calls

    # 3. Input and outcome contract checks inside cap/eval
    contract_calls = []
    ada.step("cap").step("ada").step("needs_arg").serve(
        lambda a, c: (contract_calls.append(1), "ok")[1],
        manifest={"inputs": [["target", "Target"]]},
    )
    try:
        ada.eval(graphlang.ref("ada", "needs_arg"))
        raise AssertionError("missing contract inputs accepted in eval")
    except graphlang.Refused as e:
        assert e.reason == "contract", e.reason
    assert len(contract_calls) == 0, "handler invoked despite failed input contract"

    ada.step("cap").step("ada").step("bad_out").serve(
        lambda a, c: {"not": "valid"},
        manifest={"outcomes": [["token", "Token"]]},
    )
    try:
        ada.eval(graphlang.ref("ada", "bad_out"))
        raise AssertionError("broken outcome contract accepted in eval")
    except graphlang.Refused as e:
        assert e.reason == "contract_broken", e.reason

    # 4. Opaque vs structural evaluation modes & linear variable check
    ada.step("cap").step("ada").step("x").bind(42)
    op = ada.eval_modal({"nested": graphlang.ref("ada", "x")}, mode="opaque")
    assert op["status"] == "suspended" and op["unbound"] == [["ada", "x"]], op
    st = ada.eval_modal({"nested": graphlang.ref("ada", "x")}, mode="structural")
    assert st["status"] == "terminated" and st["values"] == [{"nested": 42}], st
    try:
        ada.eval_modal(1, linear=[["ada", "x"]])
        raise AssertionError("0-use linear variable accepted")
    except graphlang.Refused as e:
        assert e.reason == "rejected_by_constraints", e.reason

    # 5. Dependent modal `outcomeType` checked by `MDep.check` BEFORE resuming continuation
    # Record type: {target: {"t1" | "t2"}, photo: Photo(target), token: Unit (linear)}
    target_ty = {"rows": [[1, "t1_tag"]]}
    photo_t1 = {"rows": [[1, "p1_tag"]]}
    photo_t2 = {"rows": [[1, "p2_tag"]]}
    photo_family = {"rows": [[photo_t1, "t1"], [photo_t2, "t2"]]}
    lin_unit = {"unit": True}
    album_outcome_spec = {
        "type": {
            "target": target_ty,
            "photo": photo_family,
            "token": lin_unit,
        },
        "readings": [
            {"node": target_ty, "kind": "enum", "values": ["t1", "t2"]},
            {"node": photo_t1, "kind": "enum", "values": ["p1"]},
            {"node": photo_t2, "kind": "enum", "values": ["p2"]},
            {"node": photo_family, "kind": "dep", "depDepth": 0, "depSlot": "target"},
            {"node": lin_unit, "kind": "any", "mode": "linear"},
        ],
    }
    next_album = [{"target": "t1", "photo": "p1", "token": 1}]
    ada.step("cap").step("ada").step("fetch_album").serve(
        lambda a, c: next_album[0],
        manifest={"outcomeType": album_outcome_spec},
    )
    # Valid dependent record with linear token passes MDep.check and resumes continuation
    got = ada.eval({"got": graphlang.ref("ada", "fetch_album")})
    assert got == [{"got": {"target": "t1", "photo": "p1", "token": 1}}], got

    # Wrong photo for target "t1" is rejected BEFORE resuming continuation
    next_album[0] = {"target": "t1", "photo": "p2", "token": 1}
    try:
        ada.eval({"got": graphlang.ref("ada", "fetch_album")})
        raise AssertionError("ill-typed dependent handler answer resumed continuation")
    except graphlang.Refused as e:
        assert e.reason == "type_error", e.reason

    # Missing linear token is rejected BEFORE resuming continuation
    next_album[0] = {"target": "t1", "photo": "p1"}
    try:
        ada.eval({"got": graphlang.ref("ada", "fetch_album")})
        raise AssertionError("handler answer missing linear token resumed continuation")
    except graphlang.Refused as e:
        assert e.reason == "type_error", e.reason

    # 6. Dependent continuation codomain C(a, v) resolved against handler's returned v in frame 0
    picked = ["t1"]
    ada.step("cap").step("ada").step("pick_target").serve(lambda a, c: picked[0])
    cont_family = {"rows": [[photo_t1, "t1"], [photo_t2, "t2"]]}
    cont_expected_spec = {
        "type": {
            "target": target_ty,
            "photo": cont_family,
        },
        "readings": [
            {"node": target_ty, "kind": "enum", "values": ["t1", "t2"]},
            {"node": photo_t1, "kind": "enum", "values": ["p1"]},
            {"node": photo_t2, "kind": "enum", "values": ["p2"]},
            # depDepth=1 reads frame 0 pushed by the handler (since the product itself pushes frame 0)
            {"node": cont_family, "kind": "dep", "depDepth": 1, "depSlot": "ada/pick_target"},
        ],
    }
    ok_cont = ada.eval(
        {"target": graphlang.ref("ada", "pick_target"), "photo": "p1"},
        expected_type=cont_expected_spec,
    )
    assert ok_cont == [{"target": "t1", "photo": "p1"}], ok_cont
    # Now handler returns "t2" while continuation supplies "p1" -> fails C(a, v) at v :: fs
    picked[0] = "t2"
    try:
        ada.eval(
            {"target": graphlang.ref("ada", "pick_target"), "photo": "p1"},
            expected_type=cont_expected_spec,
        )
        raise AssertionError("continuation result failing dependent codomain C(a, v) accepted")
    except graphlang.Refused as e:
        assert e.reason == "type_error", e.reason

    # 7. Direct dependent effect call Π (a : D), B(a): outcome checked against call's arg frame
    direct_ans = ["p1"]
    direct_outcome_spec = {
        "type": photo_family,
        "readings": [
            {"node": photo_t1, "kind": "enum", "values": ["p1"]},
            {"node": photo_t2, "kind": "enum", "values": ["p2"]},
            {"node": photo_family, "kind": "dep", "depDepth": 0, "depSlot": "target"},
        ],
    }
    ada.step("cap").step("ada").step("photo_for").serve(
        lambda a, c: direct_ans[0],
        manifest={"outcomeType": direct_outcome_spec},
    )
    assert ada.step("cap").step("ada").step("photo_for").read({"target": "t1"}) == ["p1"]
    direct_ans[0] = "p2"
    try:
        ada.step("cap").step("ada").step("photo_for").read({"target": "t1"})
        raise AssertionError("direct call returning wrong dependent photo accepted")
    except graphlang.Refused as e:
        assert e.reason == "type_error", e.reason

    # 8. Unified ContractBridge (`inputs`/`outcomes` telescope checked through `MDep.check`)
    receipt_indices = [["t-1", "p-1"]]
    ada.step("cap").step("ada").step("inspect_photo").serve(
        lambda a, c: {"receipt": {"type": "Receipt", "id": "r-1", "indices": receipt_indices[0]}},
        manifest={
            "inputs": [["target", "Target"], ["photo", "Photo", "target"]],
            "outcomes": [["receipt", "Receipt", "target", "photo"]],
        },
    )
    ok_contract = ada.step("cap").step("ada").step("inspect_photo").read({
        "target": {"type": "Target", "id": "t-1", "indices": []},
        "photo": {"type": "Photo", "id": "p-1", "indices": ["t-1"]},
    })
    assert ok_contract == [{"receipt": {"type": "Receipt", "id": "r-1", "indices": ["t-1", "p-1"]}}], ok_contract
    # Wrong input index rejected via unified MDep.check
    try:
        ada.step("cap").step("ada").step("inspect_photo").read({
            "target": {"type": "Target", "id": "t-1", "indices": []},
            "photo": {"type": "Photo", "id": "p-1", "indices": ["t-OTHER"]},
        })
        raise AssertionError("mismatched input telescope index accepted")
    except graphlang.Refused as e:
        assert e.reason == "contract", e.reason
    # Wrong outcome index rejected via unified MDep.check
    receipt_indices[0] = ["t-1", "p-OTHER"]
    try:
        ada.step("cap").step("ada").step("inspect_photo").read({
            "target": {"type": "Target", "id": "t-1", "indices": []},
            "photo": {"type": "Photo", "id": "p-1", "indices": ["t-1"]},
        })
        raise AssertionError("mismatched outcome telescope index accepted")
    except graphlang.Refused as e:
        assert e.reason == "contract_broken", e.reason

    # 9. Nested runtime modal boxes (`graphlang.box` / `ModalSystem.EvalModeOrder.allowBox`)
    ada.step("cap").step("ada").step("secret_tok").bind("one-shot-key")
    # 9a) Structural outer term with nested opaque box AND closed linear box
    boxed_res = ada.eval_modal(
        {
            "expanded": graphlang.ref("ada", "x"),
            "kept_opaque": graphlang.box({"nested": graphlang.ref("ada", "x")}, mode="opaque"),
            "sealed_secret": graphlang.box(
                {"key": graphlang.ref("ada", "secret_tok")},
                mode="structural",
                linear=[["ada", "secret_tok"]],
            ),
        },
        mode="structural",
    )
    assert boxed_res["status"] == "terminated", boxed_res
    assert boxed_res["values"] == [{
        "expanded": 42,
        "kept_opaque": {"nested": {"quote": {"ref": ["ada", "x"]}}},
        "sealed_secret": {"key": "one-shot-key"},
    }], boxed_res

    # 9b) Inner linear box duplicating its linear token is rejected
    try:
        ada.eval_modal(
            graphlang.box(
                [graphlang.ref("ada", "secret_tok"), graphlang.ref("ada", "secret_tok")],
                mode="structural",
                linear=[["ada", "secret_tok"]],
            ),
            mode="structural",
        )
        raise AssertionError("nested linear box duplicating token was accepted")
    except graphlang.Refused as e:
        assert e.reason == "rejected_by_constraints", e.reason

    # 9c) Mode escalation (`structural` box inside `opaque` outer mode) is forbidden
    try:
        ada.eval_modal(
            graphlang.box(graphlang.ref("ada", "x"), mode="structural"),
            mode="opaque",
        )
        raise AssertionError("mode escalation (structural inside opaque) was accepted")
    except graphlang.Refused as e:
        assert e.reason == "mode_escalation", e.reason


def main(binary):
    root = tempfile.mkdtemp(prefix="graphlang-station-")
    pw = "correct horse battery staple"
    env = dict(
        os.environ,
        GRAPHLANG_PASSWORD=pw,
        GRAPHLANG_PORT=str(PORT),
        GRAPHLANG_IDLE_MS="1500",
        GRAPHLANG_PING_MS="500",
    )
    subprocess.run([binary, "add-admin", "ada"], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([binary, "open"], cwd=root, env=env, check=True)
    server = start_server(binary, root, env)
    try:
        with graphlang.login(PORT, "ada", pw) as ada:
            ada.start_heartbeat(interval=0.4)
            test_effect_handler_and_modal_checks(ada)

            # Register non-admin accounts for the dev station
            for user in ("alice", "phone_host", "rider1", "rider2", "router"):
                graphlang.register(PORT, user, pw)

            # Admin defines station roles ONCE (asymmetric client/server/editor group model)
            ada.define_role(
                "station_editor",
                grants=["{scope}/*"],
                exports=["/{scope}/*", "/attach/{scope}/viewer/*", "/attach/{scope}/cue_sender/*"],
                views=["{scope}/*", "/attach/{scope}/*"],
            )
            ada.define_role(
                "host",
                grants=["{scope}/*"],
                exports=["/{scope}/host/*"],
                views=["{scope}/*"],
            )
            ada.define_role(
                "viewer",
                grants=["{scope}/view/*"],
                exports=["/{scope}/viewers/{instance}/*"],
                views=["{scope}/host/*", "{scope}/rules"],
            )
            ada.define_role(
                "cue_sender",
                grants=["{scope}/host/cues"],
                exports=[],
                views=["{scope}/host/*"],
            )
            ada.define_role(
                "router_role",
                grants=["{scope}/*"],
                exports=[],
                views=["{scope}/*", "/attach/{scope}/*"],
            )

            # Admin grants scoped authority to alice (station_editor), host, and router
            ada.attach("station1", "station_editor", "main", "alice")
            ada.attach("station1", "host", "cam0", "phone_host")
            ada.attach("station1", "router_role", "main", "router")

            # Prepare long-lived Ed25519 delegation chain for the routing handler
            router_key = graphlang.Key.generate(os.path.join(root, "router_key"))
            with graphlang.login(PORT, "router", pw) as router_login:
                router_chain = router_login.delegate(
                    router_key.public,
                    caveats=[
                        {"path": ["cap", "ping"], "verbs": ["goal"]},
                        {"path": ["cap", "station1", "**"], "verbs": ["goal"]},
                        {"path": ["sub", "manifest", "station1", "**"], "verbs": ["goal"]},
                        {"path": ["sub", "manifest", "attach", "station1", "**"], "verbs": ["goal"]},
                        {"path": ["end", "sub", "manifest", "**"], "verbs": ["proof"]},
                    ],
                    seconds=86400,
                )

            # Step A: Non-admin station editor saves persistent rules while station is empty
            with graphlang.login(PORT, "alice", pw) as editor:
                editor.start_heartbeat(interval=0.4)
                rules = [
                    {"id": "cam_to_viewers", "kind": "video", "fromRole": "host", "toRole": "viewer", "singleUplink": True},
                    {"id": "cues_to_host", "kind": "cues", "fromRole": "cue_sender", "toRole": "host"},
                ]
                editor.step("cap").step("station1").step("rules").bind(rules)

                # Non-admin editor MUST NOT define global roles or attach in another station
                try:
                    editor.define_role("rogue", grants=["*"])
                    raise AssertionError("non-admin editor defined a global role")
                except graphlang.Refused as e:
                    assert e.reason == "forbidden", e.reason
                try:
                    editor.attach("station2", "viewer", "v1", "rider1")
                    raise AssertionError("editor attached viewer in unauthorized station2")
                except graphlang.Refused as e:
                    assert e.reason == "forbidden", e.reason

                # Non-admin editor admits rider1 & rider2 as viewers and selects rider1 for cues
                editor.attach("station1", "viewer", "r1", "rider1")
                editor.attach("station1", "viewer", "r2", "rider2")
                editor.attach("station1", "cue_sender", "active", "rider1")

                # Step B: Start routing handler under signed delegation chain
                router_handle = graphlang.signed(PORT, router_chain, router_key)
                router = StationRouter(router_handle, "station1")
                router.start()

                # Connect phone camera host + 2 viewers
                received_cues = []
                phone = graphlang.login(PORT, "phone_host", pw)
                phone.start_heartbeat(interval=0.4)
                phone.step("cap").step("station1").step("host").step("camera").serve(
                    lambda a, c: {"track": "cam0-h264"},
                    manifest={"stream": {"kind": "video", "direction": "send"}},
                    value={"codec": "h264", "fps": 30},
                )
                phone.step("cap").step("station1").step("host").step("cues").serve(
                    lambda a, c: (received_cues.append((c["login"], a)), {"accepted": True})[1],
                    manifest={"stream": {"kind": "cues", "direction": "recv"}},
                )

                r1 = graphlang.login(PORT, "rider1", pw)
                r1.start_heartbeat(interval=0.4)
                r1.step("cap").step("station1").step("viewers").step("r1").step("display").serve(
                    lambda a, c: {"ok": True},
                    manifest={"stream": {"kind": "video", "direction": "recv"}},
                )

                r2 = graphlang.login(PORT, "rider2", pw)
                r2.start_heartbeat(interval=0.4)
                r2.step("cap").step("station1").step("viewers").step("r2").step("display").serve(
                    lambda a, c: {"ok": True},
                    manifest={"stream": {"kind": "video", "direction": "recv"}},
                )

                # Verify: 1 camera uplink fanned out to BOTH viewers, cues ONLY for rider1
                wait_until(
                    lambda: router.snapshot() == (
                        {("station1", "host", "camera"): {"rider1", "rider2"}},
                        {("rider1", ("station1", "host", "cues"))},
                    ),
                    msg=f"unexpected initial routes: {router.snapshot()}",
                )

                # Rider1 sends cue -> succeeds; Rider2 sends cue -> forbidden
                ack = r1.step("cap").step("station1").step("host").step("cues").read({"move": "forward"})[0]
                assert ack == {"accepted": True} and received_cues[-1] == ("rider1", {"move": "forward"})
                try:
                    r2.step("cap").step("station1").step("host").step("cues").read({"move": "left"})
                    raise AssertionError("unauthorized rider2 sent cue")
                except graphlang.Refused as e:
                    assert e.reason == "forbidden", e.reason

                # Step C: Swap cue sender live from rider1 -> rider2 via non-admin editor
                editor.detach("station1", "cue_sender", "active", "rider1")
                editor.attach("station1", "cue_sender", "active", "rider2")

                wait_until(
                    lambda: router.snapshot() == (
                        {("station1", "host", "camera"): {"rider1", "rider2"}},
                        {("rider2", ("station1", "host", "cues"))},
                    ),
                    msg=f"cue swap did not update routes: {router.snapshot()}",
                )
                # Old cue sender refused; new cue sender succeeds
                try:
                    r1.step("cap").step("station1").step("host").step("cues").read({"move": "stop"})
                    raise AssertionError("revoked rider1 still sent cue")
                except graphlang.Refused as e:
                    assert e.reason == "forbidden", e.reason
                ack2 = r2.step("cap").step("station1").step("host").step("cues").read({"move": "right"})[0]
                assert ack2 == {"accepted": True} and received_cues[-1] == ("rider2", {"move": "right"})

                # Step C2: Unified store/station1 query joining stored RouteRule.mk with live Capability.mk
                head_now = ada.step("node").read()[0]["commit"]
                ada.step("commit").step("station1").read({"transaction": {
                    "base": head_now,
                    "message": "store declarative RouteRule objects",
                    "changes": [{"scope": "station1", "add": [
                        {"RouteRule.mk": {"direction": "send", "ruleId": "cam_to_viewers", "streamKind": "video"}},
                        {"RouteRule.mk": {"direction": "recv", "ruleId": "cues_to_host", "streamKind": "cues"}},
                    ], "remove": []}],
                }})
                # 1) Type query with includeLive=True returns BOTH stored RouteRule.mk AND live Capability.mk
                combined_rows = ada.step("store").step("station1").read({
                    "language": "type",
                    "includeLive": True,
                    "spec": {"shapes": ["any"], "refined": False},
                })[0]["rows"]
                live_paths = {
                    r["Capability.mk"]["path"]
                    for r in combined_rows
                    if isinstance(r, dict) and "Capability.mk" in r
                }
                rule_ids = {
                    r["RouteRule.mk"]["ruleId"]
                    for r in combined_rows
                    if isinstance(r, dict) and "RouteRule.mk" in r
                }
                assert {"station1/host/camera", "station1/host/cues"} <= live_paths, live_paths
                assert {"cam_to_viewers", "cues_to_host"} <= rule_ids, rule_ids

                # 2) Single Datalog query joins stored RouteRule.mk with live connected Capability.mk
                aliases = [
                    ["RouteRule", {
                        "shapes": [
                            {"sum": {"ctors": [["RouteRule.mk", [
                                ["direction", 1], ["ruleId", 1], ["streamKind", 1],
                            ]]]}},
                            "str",
                        ],
                        "refined": False,
                    }],
                    ["Capability", {
                        "shapes": [
                            {"sum": {"ctors": [["Capability.mk", [
                                ["mode", 1], ["online", 2], ["owner", 1], ["path", 1],
                                ["ready", 2], ["scope", 1], ["streamDirection", 1],
                                ["streamKind", 1], ["variable", 2],
                            ]]]}},
                            "str",
                            {"sum": {"ctors": [["Bool.true", []], ["Bool.false", []]]}},
                        ],
                        "refined": False,
                    }],
                ]
                joined = ada.step("store").step("station1").read({
                    "language": "datalog",
                    "includeLive": True,
                    "aliases": aliases,
                    "spec": {
                        "sources": [
                            {"relation": "rule", "type": "RouteRule", "fields": [".ruleId", ".streamKind", ".direction"]},
                            {"relation": "cap", "type": "Capability", "fields": [".path", ".owner", ".streamKind", ".streamDirection", ".online", ".ready"]},
                        ],
                        "rules": [{
                            "head": {"relation": "active_route", "terms": ["$ruleId", "$path", "$owner"]},
                            "body": [
                                {"relation": "rule", "terms": ["$ruleId", "$kind", "$dir"]},
                                {"relation": "cap", "terms": ["$path", "$owner", "$kind", "$dir", {"Bool.true": {}}, {"Bool.true": {}}]},
                            ],
                        }],
                        "output": "active_route",
                    },
                })[0]["rows"]
                joined_set = {tuple(row) for row in joined}
                assert joined_set == {
                    ("cam_to_viewers", "station1/host/camera", "phone_host"),
                    ("cues_to_host", "station1/host/cues", "phone_host"),
                }, joined_set

                # 3) language="facts" filters live video capabilities directly under store/station1
                live_vid = ada.step("store").step("station1").read({
                    "language": "facts", "online": True, "streamKind": "video",
                })[0]["facts"]
                assert {tuple(f["path"]) for f in live_vid} == {
                    ("station1", "host", "camera"),
                    ("station1", "viewers", "r1", "display"),
                    ("station1", "viewers", "r2", "display"),
                }, live_vid
                live_host_vid = ada.step("store").step("station1").read({
                    "language": "facts", "online": True, "streamKind": "video", "prefix": "host",
                })[0]["facts"]
                assert [f["path"] for f in live_host_vid] == [["station1", "host", "camera"]], live_host_vid

                # 4) language="pointers" with includeLive=True returns live alongside pointers
                ptr_live = ada.step("store").step("station1").read({
                    "language": "pointers", "includeLive": True,
                })[0]
                assert "pointers" in ptr_live and any(
                    f["path"] == ["station1", "host", "camera"] for f in ptr_live["live"]
                ), ptr_live

                # Step D: Restart the routing handler (brand-new connection, empty chain heads, same delegation key)
                router.stop()
                router2 = StationRouter(graphlang.signed(PORT, router_chain, router_key), "station1")
                router2.start()
                wait_until(
                    lambda: router2.snapshot() == (
                        {("station1", "host", "camera"): {"rider1", "rider2"}},
                        {("rider2", ("station1", "host", "cues"))},
                    ),
                    msg=f"restarted router did not recover live routes: {router2.snapshot()}",
                )

                # Step E: Simulate silent phone disconnect (stop heartbeat, DO NOT close socket!)
                # Server GRAPHLANG_IDLE_MS=1500 must detect dead socket, withdraw host caps, and drop all routes
                phone.stop_heartbeat()
                # Also pause reader recovery on the simulated dead phone so it does not auto-reconnect
                phone._connection._closing = True
                wait_until(
                    lambda: router2.snapshot() == ({}, set()),
                    timeout=5.0,
                    msg=f"stale routes survived dead host timeout: {router2.snapshot()}",
                )

                # Clean up live clients
                phone.close()
                r1.close()
                r2.close()
                router2.stop()

        # Step F: Full server restart — saved rules and roles survive, zero stale device caps,
        # and nothing is kept beside the graphs: `.graphlang` holds them and their indexes only
        kept = sorted(os.listdir(os.path.join(root, ".graphlang")))
        assert kept == ["own.graph", "own.graph.index", "store.graph", "store.graph.index"], kept
        server.terminate()
        server.wait(timeout=5)
        server = start_server(binary, root, env)
        with graphlang.login(PORT, "alice", pw) as editor_after:
            saved = editor_after.step("cap").step("station1").step("rules").get()
            assert len(saved) == 2 and saved[0]["id"] == "cam_to_viewers" and saved[1]["id"] == "cues_to_host", saved
            live_host_caps = [
                f for f in editor_after.step("cap").step("station1").step("host").list()
            ]
            assert live_host_caps == [], f"stale ephemeral host capabilities survived restart: {live_host_caps}"
        kept = sorted(os.listdir(os.path.join(root, ".graphlang")))
        assert kept == ["own.graph", "own.graph.index", "store.graph", "store.graph.index"], kept
        print("station routing, unified query & seam-collapse E2E tests passed")
    finally:
        server.terminate()
        try:
            server.wait(timeout=5)
        except subprocess.TimeoutExpired:
            server.kill()


if __name__ == "__main__":
    main(sys.argv[1])
