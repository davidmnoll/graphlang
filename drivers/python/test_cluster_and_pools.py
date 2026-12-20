"""Multi-instance quorum replication, cross-instance live subscriptions,
linearizable pool concurrency stress tests, and hard-crash recovery tests.

Usage: python3 test_cluster_and_pools.py PATH_TO_graphlang-node
"""
import concurrent.futures
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

import graphlang

EMPTY = "0" * 64
ANY = {"language": "type", "spec": {"shapes": ["any"], "refined": False}}
PORTS = [55461, 55462, 55463]
CLUSTER_SECRET = "cluster-test-shared-secret-2026"
PW = "correct horse battery staple"


def wait_until(pred, timeout=5.0, interval=0.05, msg="condition timed out"):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if pred():
            return
        time.sleep(interval)
    raise AssertionError(msg)


def start_node(binary, root, port, peer_ports, quorum=2, place="", bind="127.0.0.1", advertise=""):
    env = dict(
        os.environ,
        GRAPHLANG_PASSWORD=PW,
        GRAPHLANG_PORT=str(port),
        GRAPHLANG_PEERS=",".join(str(p) for p in peer_ports),
        GRAPHLANG_QUORUM=str(quorum),
        GRAPHLANG_CLUSTER_SECRET=CLUSTER_SECRET,
        GRAPHLANG_PREPARE_TTL_MS="500",
        GRAPHLANG_PLACE=place,
        GRAPHLANG_BIND=bind,
        GRAPHLANG_ADVERTISE=advertise,
    )
    proc = subprocess.Popen([binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
    deadline = time.monotonic() + 5.0
    while time.monotonic() < deadline:
        try:
            with graphlang.login(port, "ada", PW) as h:
                h.ping()
                return proc
        except Exception:
            time.sleep(0.08)
    proc.terminate()
    raise RuntimeError(f"graphlang-node on port {port} did not become ready")


def main(binary):
    base_dir = tempfile.mkdtemp(prefix="graphlang-cluster-")
    roots = [os.path.join(base_dir, f"node{i+1}") for i in range(3)]
    for r in roots:
        os.makedirs(r, exist_ok=True)

    # Initialize account authority once on node1 (admin `ada` + 8 distinct customers `cust0`..`cust7`),
    # then clone `.pudding` into node2 & node3 so all 3 cluster replicas share identical accounts & keys.
    init_env = dict(os.environ, GRAPHLANG_PASSWORD=PW)
    subprocess.run([binary, "add-admin", "ada"], cwd=roots[0], env=init_env, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([binary, "open"], cwd=roots[0], env=init_env, check=True, stdout=subprocess.DEVNULL)
    token = subprocess.run(
        [binary, "token", "ada"], cwd=roots[0], env=init_env, check=True, capture_output=True, text=True
    ).stdout.strip()
    cust_tokens = []
    for ci in range(8):
        cname = f"cust{ci}"
        subprocess.run([binary, "add-admin", cname], cwd=roots[0], env=init_env, check=True, stdout=subprocess.DEVNULL)
        ctok = subprocess.run(
            [binary, "token", cname], cwd=roots[0], env=init_env, check=True, capture_output=True, text=True
        ).stdout.strip()
        cust_tokens.append(ctok)
    for dst in roots[1:]:
        shutil.copytree(os.path.join(roots[0], ".pudding"), os.path.join(dst, ".pudding"), dirs_exist_ok=True)

    procs = [None, None, None]
    try:
        for i in range(3):
            peers = [p for j, p in enumerate(PORTS) if j != i]
            procs[i] = start_node(binary, roots[i], PORTS[i], peers, quorum=2, place=f"node{i+1}")

        with (
            graphlang.connect(PORTS[0], token) as n1,
            graphlang.connect(PORTS[1], token) as n2,
            graphlang.connect(PORTS[2], token) as n3,
        ):
            # 1. Cross-instance commit replication & live sub/<scope> fanout
            n2_events = []
            n3_events = []
            sub2 = n2.step("sub").step("public").subscribe(n2_events.append)
            sub3 = n3.step("sub").step("public").subscribe(n3_events.append)
            wait_until(lambda: len(n2_events) >= 1 and len(n3_events) >= 1, msg="initial sub handshake")
            base_n2, base_n3 = len(n2_events), len(n3_events)

            n1.step("commit").step("public").read({"transaction": {
                "base": EMPTY, "message": "from node1",
                "changes": [{"scope": "public", "add": ["from-node-1"], "remove": []}],
            }})

            wait_until(
                lambda: len(n2_events) > base_n2 and len(n3_events) > base_n3,
                msg=f"cross-instance sub fanout missed: n2={n2_events}, n3={n3_events}",
            )
            assert "from-node-1" in n2.step("store").step("public").read(ANY)[0]["rows"]
            assert "from-node-1" in n3.step("store").step("public").read(ANY)[0]["rows"]

            # 2. Cross-instance durable pool replication & live sub/manifest fanout
            n2_facts = []
            fsub2 = n2.step("sub").step("manifest").step("ada").subscribe(n2_facts.append)
            wait_until(lambda: len(n2_facts) >= 1, msg="initial manifest sub handshake")

            slot_pool_n1 = n1.step("cap").step("ada").step("last_slot")
            slot_pool_n1.bind({"balance": 1}, manifest={"pool": True})
            wait_until(
                lambda: any(
                    isinstance(e, dict) and e.get("path") == ["ada", "last_slot"]
                    for e in n2_facts
                ),
                msg=f"cross-instance manifest sub missed pool bind: {n2_facts}",
            )
            assert n2.step("cap").step("ada").step("last_slot").get()["balance"] == 1
            assert n3.step("cap").step("ada").step("last_slot").get()["balance"] == 1

            # 2b. Cross-node ephemeral capability presence & invocation forwarding
            ephem_conn = graphlang.connect(PORTS[0], token)
            ephem_conn.step("cap").step("ada").step("remote_echo").serve(
                lambda args, caller: {"echo": args.get("msg"), "via": caller["login"]},
                manifest={"stream": {"kind": "cues", "direction": "recv"}},
            )
            wait_until(
                lambda: any(
                    isinstance(e, dict) and e.get("path") == ["ada", "remote_echo"]
                    and e.get("fact") and e["fact"].get("online") is True
                    for e in n2_facts
                ),
                msg=f"Node 2 did not receive live remote presence from Node 1: {n2_facts}",
            )
            # Rider on Node 2 invokes handler hosted on Node 1
            fwd_res = n2.step("cap").step("ada").step("remote_echo").read({"msg": "hello-across-nodes"})
            assert fwd_res == [{"echo": "hello-across-nodes", "via": "ada"}], fwd_res
            # Closing handler on Node 1 withdraws presence on Node 2
            ephem_conn.close()
            wait_until(
                lambda: any(
                    isinstance(e, dict) and e.get("path") == ["ada", "remote_echo"] and e.get("fact") is None
                    for e in n2_facts
                ),
                msg="Node 2 did not receive remote withdrawal after Node 1 handler closed",
            )

            # 2c. Cross-node delegation revocation (revoke on Node 1 -> immediately revoked on Node 2!)
            del_key = graphlang.Key.generate(os.path.join(base_dir, "del_key"))
            del_chain = n1.delegate(del_key.public, [{"path": ["cap", "ada", "**"]}], seconds=3600)
            with graphlang.signed(PORTS[1], del_chain, del_key) as delegated_n2:
                assert delegated_n2.step("cap").step("ada").step("last_slot").get()["balance"] == 1
            n1.revoke_step(del_chain["steps"][0]["id"])
            try:
                with graphlang.signed(PORTS[1], del_chain, del_key) as revoked_n2:
                    revoked_n2.step("cap").step("ada").step("last_slot").get()
                raise AssertionError("revoked delegation still worked on peer Node 2!")
            except graphlang.Refused as e:
                assert e.reason == "forbidden", e.reason

            # 2d. Live Spatial Modality (`PlaceMode`: mobile, atPlace, quorum) across the 3-node cluster
            # Register a live ephemeral sensor pinned ONLY to Node 2, and a local handler on Node 1.
            n1_local_conn = graphlang.connect(PORTS[0], token)
            n1_local_conn.step("cap").step("ada").step("node1_local").serve(
                lambda args, caller: {"place": "node1", "tick": 7}
            )
            n2_sensor_conn = graphlang.connect(PORTS[1], token)
            n2_sensor_conn.step("cap").step("ada").step("node2_sensor").serve(
                lambda args, caller: {"place": "node2", "temp": 22, "caller": caller["login"]}
            )
            n1.step("cap").step("ada").step("shared_tag").bind("cluster-v1")
            wait_until(
                lambda: n2.step("cap").step("ada").step("shared_tag").get() == "cluster-v1"
                and n3.step("cap").step("ada").step("shared_tag").get() == "cluster-v1",
                msg="shared_tag did not replicate to all 3 nodes",
            )
            # Single distributed program run from Node 1 combining:
            #   - `place="mobile"` reading a pure durable variable
            #   - `place={"at": "node2"}` executing Node 2's pinned sensor remotely
            #   - `place={"at": "node1"}` executing Node 1's own pinned local handler
            #   - `place={"quorum": 2}` reading durable state agreed across >= 2 replicas
            spatial_res = n1.eval_modal(
                {
                    "portable": graphlang.box(
                        graphlang.ref("ada", "shared_tag"),
                        mode="structural",
                        place="mobile",
                    ),
                    "remote_sensor": graphlang.box(
                        graphlang.ref("ada", "node2_sensor"),
                        mode="structural",
                        place={"at": "node2"},
                    ),
                    "local_tick": graphlang.box(
                        graphlang.ref("ada", "node1_local"),
                        mode="structural",
                        place={"at": "node1"},
                    ),
                    "agreed": graphlang.box(
                        graphlang.ref("ada", "shared_tag"),
                        mode="structural",
                        place={"quorum": 2},
                    ),
                },
                mode="structural",
            )
            assert spatial_res["status"] == "terminated", spatial_res
            assert spatial_res["values"] == [
                {
                    "portable": "cluster-v1",
                    "remote_sensor": {"place": "node2", "temp": 22, "caller": "ada"},
                    "local_tick": {"place": "node1", "tick": 7},
                    "agreed": "cluster-v1",
                }
            ], spatial_res

            # Spatial discipline negative checks (ModalSystem.spatialMode_box_discipline):
            # (a) `place="mobile"` cannot invoke a pinned local handler -> place_violation
            try:
                n1.eval_modal(
                    graphlang.box(graphlang.ref("ada", "node1_local"), mode="structural", place="mobile"),
                    mode="structural",
                )
                raise AssertionError("mobile box invoked pinned local handler!")
            except graphlang.Refused as e:
                assert e.reason == "place_violation", e.reason

            # (b) `place="mobile"` cannot nest `place={"at": "node2"}` -> place_violation
            try:
                n1.eval_modal(
                    graphlang.box(
                        graphlang.box(graphlang.ref("ada", "node2_sensor"), place={"at": "node2"}),
                        mode="structural",
                        place="mobile",
                    ),
                    mode="structural",
                )
                raise AssertionError("mobile box nested at(node2)!")
            except graphlang.Refused as e:
                assert e.reason == "place_violation", e.reason

            # (c) `place={"at": "node1"}` cannot directly invoke a handler pinned to `node2` -> place_violation
            try:
                n1.eval_modal(
                    graphlang.box(graphlang.ref("ada", "node2_sensor"), mode="structural", place={"at": "node1"}),
                    mode="structural",
                )
                raise AssertionError("at(node1) box directly invoked handler pinned to node2!")
            except graphlang.Refused as e:
                assert e.reason == "place_violation", e.reason

            # (d) `place={"quorum": 2}` cannot invoke a pinned single-node handler -> place_violation
            try:
                n1.eval_modal(
                    graphlang.box(graphlang.ref("ada", "node2_sensor"), mode="structural", place={"quorum": 2}),
                    mode="structural",
                )
                raise AssertionError("quorum box invoked pinned handler!")
            except graphlang.Refused as e:
                assert e.reason == "place_violation", e.reason

            # (e) Unknown place name -> unknown_place
            try:
                n1.eval_modal(
                    graphlang.box(graphlang.ref("ada", "shared_tag"), mode="structural", place={"at": "ghost_node"}),
                    mode="structural",
                )
                raise AssertionError("unknown place succeeded!")
            except graphlang.Refused as e:
                assert e.reason == "unknown_place", e.reason

            n1_local_conn.close()
            n2_sensor_conn.close()

            sub2.cancel()
            sub3.cancel()
            fsub2.cancel()

            # 3a. Linearizable last-slot booking race (8 distinct simultaneous customers across Node 1, 2, 3!)
            barrier = threading.Barrier(8)

            def race_last_slot(idx):
                port = PORTS[idx % 3]
                with graphlang.connect(port, cust_tokens[idx]) as c:
                    barrier.wait()
                    try:
                        res = c.step("cap").step("ada").step("last_slot").reserve(1)
                        return ("ok", res["lease"])
                    except graphlang.Refused as e:
                        return ("refused", e.reason)

            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
                results = list(ex.map(race_last_slot, range(8)))
            wins = [r for r in results if r[0] == "ok"]
            losses = [r for r in results if r[0] == "refused"]
            assert len(wins) == 1, f"expected strictly 1 winner on last slot, got {len(wins)}: {results}"
            assert len(losses) == 7 and all(r[1] in ("insufficient", "conflict") for r in losses), losses
            for idx, node in enumerate((n1, n2, n3), start=1):
                st = node.step("cap").step("ada").step("last_slot").get()
                assert (st["balance"], st["held"], st["spent"]) == (0, 1, 0), (f"node{idx}", st)

            # 3b. Multi-slot concurrent booking race (8 distinct customers across all 3 replicas for 5 slots)
            n1.step("cap").step("ada").step("five_slots").bind({"balance": 5}, manifest={"pool": True})
            barrier2 = threading.Barrier(8)

            def race_five(idx):
                port = PORTS[idx % 3]
                with graphlang.connect(port, cust_tokens[idx]) as c:
                    barrier2.wait()
                    for _ in range(10):
                        try:
                            res = c.step("cap").step("ada").step("five_slots").reserve(1)
                            return ("ok", res["lease"])
                        except graphlang.Refused as e:
                            if e.reason == "conflict":
                                time.sleep(0.03 * (1 + (idx % 3)))
                                continue
                            return ("refused", e.reason)
                    return ("refused", "conflict")

            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
                results5 = list(ex.map(race_five, range(8)))
            wins5 = [r for r in results5 if r[0] == "ok"]
            assert len(wins5) == 5, f"expected strictly 5 winners for 5 slots, got {len(wins5)}: {results5}"
            for idx, node in enumerate((n1, n2, n3), start=1):
                st = node.step("cap").step("ada").step("five_slots").get()
                assert (st["balance"], st["held"], st["spent"]) == (0, 5, 0), (f"node{idx}", st)

            # 4. Payment callback retry after hard SIGKILL crash of Node 1 -> credited EXACT ONCE
            n1.step("cap").step("ada").step("wallet").bind({"balance": 0}, manifest={"pool": True})
            raw1 = graphlang.Connection(PORTS[0])
            wallet_path = ["cap", "ada", "wallet"]
            chain_key = (tuple(wallet_path), token)
            prev_before_deposit = raw1.heads.get(chain_key, graphlang.GENESIS)
            deposit_body = {"deposit": 100}
            dep_res = raw1.send(wallet_path, "goal", deposit_body, token)
            assert dep_res[0]["balance"] == 100, dep_res
            raw1.close()

            # Hard-kill Node 1 immediately (SIGKILL)
            os.kill(procs[0].pid, signal.SIGKILL)
            procs[0].wait(timeout=5)
            procs[0] = None

            # Client fails over to Node 2 and replays the EXACT SAME deposit envelope
            raw2 = graphlang.Connection(PORTS[1])
            raw2.heads[chain_key] = prev_before_deposit
            try:
                raw2.send(wallet_path, "goal", deposit_body, token)
                raise AssertionError("replayed wallet deposit was credited a second time after failover!")
            except graphlang.Duplicate:
                pass
            finally:
                raw2.close()
            assert n2.step("cap").step("ada").step("wallet").get()["balance"] == 100
            assert n3.step("cap").step("ada").step("wallet").get()["balance"] == 100

            # 5. Quorum (2/3) continues while Node 1 is down; restarted Node 1 catches up
            head_n2 = n2.step("node").read()[0]["commit"]
            n2.step("commit").step("public").read({"transaction": {
                "base": head_n2, "message": "while node1 down",
                "changes": [{"scope": "public", "add": ["while-node1-down"], "remove": []}],
            }})
            n2.step("cap").step("ada").step("wallet").deposit(25)
            assert n2.step("cap").step("ada").step("wallet").get()["balance"] == 125
            assert n3.step("cap").step("ada").step("wallet").get()["balance"] == 125

            # Restart Node 1 -> automatic catchup from peers
            procs[0] = start_node(binary, roots[0], PORTS[0], [PORTS[1], PORTS[2]], quorum=2, place="node1")
            with graphlang.connect(PORTS[0], token) as n1_restarted:
                wait_until(
                    lambda: "while-node1-down" in n1_restarted.step("store").step("public").read(ANY)[0]["rows"]
                    and n1_restarted.step("cap").step("ada").step("wallet").get()["balance"] == 125,
                    timeout=5.0,
                    msg="restarted Node 1 failed to catch up missed commits & wallet deposit",
                )

                # 6. Minority partition safety: kill Node 2 & Node 3 -> Node 1 refuses writes with no_quorum
                for idx in (1, 2):
                    os.kill(procs[idx].pid, signal.SIGKILL)
                    procs[idx].wait(timeout=5)
                    procs[idx] = None

                head_iso = n1_restarted.step("node").read()[0]["commit"]
                try:
                    n1_restarted.step("commit").step("public").read({"transaction": {
                        "base": head_iso, "message": "split brain attempt",
                        "changes": [{"scope": "public", "add": ["split-brain"], "remove": []}],
                    }})
                    raise AssertionError("isolated minority node accepted store commit!")
                except graphlang.Refused as e:
                    assert e.reason == "no_quorum", e.reason

                try:
                    n1_restarted.step("cap").step("ada").step("wallet").deposit(999)
                    raise AssertionError("isolated minority node accepted wallet deposit!")
                except graphlang.Refused as e:
                    assert e.reason == "no_quorum", e.reason

                # Local state must be completely untouched by refused minority writes
                assert "split-brain" not in n1_restarted.step("store").step("public").read(ANY)[0]["rows"]
                assert n1_restarted.step("cap").step("ada").step("wallet").get()["balance"] == 125

                # Spatial quorum(2) read must also fail with no_quorum on the isolated minority node
                try:
                    n1_restarted.eval_modal(
                        graphlang.box(graphlang.ref("ada", "shared_tag"), mode="structural", place={"quorum": 2}),
                        mode="structural",
                    )
                    raise AssertionError("isolated minority node satisfied spatial quorum(2)!")
                except graphlang.Refused as e:
                    assert e.reason == "no_quorum", e.reason

        # 7. Non-mesh 3-hop sub-spatial routing (`edge1 — relay — leaf`) + spatial authority non-widening!
        # `edge1` peers ONLY with `relay`; `leaf` peers ONLY with `relay` (`edge1` cannot reach `leaf` directly).
        chain_ports = [55471, 55472, 55473]
        chain_roots = [os.path.join(base_dir, name) for name in ("edge1", "relay", "leaf")]
        for r in chain_roots:
            os.makedirs(r, exist_ok=True)
            shutil.copytree(os.path.join(roots[0], ".pudding"), os.path.join(r, ".pudding"), dirs_exist_ok=True)
        chain_procs = []
        try:
            # Exercise real host:port + DNS (`localhost:<port>`) + explicit BIND/ADVERTISE
            chain_procs.append(start_node(binary, chain_roots[0], chain_ports[0], [f"localhost:{chain_ports[1]}"], quorum=1, place="edge1", bind="127.0.0.1", advertise=f"localhost:{chain_ports[0]}"))
            chain_procs.append(start_node(binary, chain_roots[1], chain_ports[1], [f"localhost:{chain_ports[0]}", f"localhost:{chain_ports[2]}"], quorum=1, place="relay", bind="127.0.0.1", advertise=f"localhost:{chain_ports[1]}"))
            chain_procs.append(start_node(binary, chain_roots[2], chain_ports[2], [f"localhost:{chain_ports[1]}"], quorum=1, place="leaf", bind="127.0.0.1", advertise=f"localhost:{chain_ports[2]}"))
            with (
                graphlang.connect(chain_ports[0], token) as edge1,
                graphlang.connect(chain_ports[2], token) as leaf,
            ):
                leaf.step("cap").step("ada").step("leaf_public").bind("ok-from-leaf")
                leaf.step("cap").step("ada").step("leaf_secret").bind("top-secret-leaf")
                leaf.step("cap").step("ada").step("leaf_sensor").serve(
                    lambda args, caller: {"from": "leaf", "temp": 19, "caller": caller["login"]}
                )
                leaf.step("cap").step("ada").step("leaf_secret_op").serve(
                    lambda args, caller: "leaked!"
                )
                # (a) `edge1` cannot reach `leaf` directly (non-mesh topology)
                try:
                    edge1.eval_modal(
                        graphlang.box(graphlang.ref("ada", "leaf_sensor"), mode="structural", place={"at": "leaf"}),
                        mode="structural",
                    )
                    raise AssertionError("edge1 reached non-peer leaf directly!")
                except graphlang.Refused as e:
                    assert e.reason == "unknown_place", e.reason

                # (b) Multi-hop route `{"at": ["relay", "leaf"]}` reaches `leaf` through `relay`!
                hop_res = edge1.eval_modal(
                    graphlang.box(graphlang.ref("ada", "leaf_sensor"), mode="structural", place={"at": ["relay", "leaf"]}),
                    mode="structural",
                )
                assert hop_res == {"status": "terminated", "values": [{"from": "leaf", "temp": 19, "caller": "ada"}]}, hop_res

                # (c) Equivalent nested sub-spatial box `@relay (@leaf ...)` also succeeds!
                nested_res = edge1.eval_modal(
                    graphlang.box(
                        graphlang.box(graphlang.ref("ada", "leaf_sensor"), mode="structural", place={"at": "leaf"}),
                        mode="structural",
                        place={"at": "relay"},
                    ),
                    mode="structural",
                )
                assert nested_res == {"status": "terminated", "values": [{"from": "leaf", "temp": 19, "caller": "ada"}]}, nested_res

                # (d) Spatial authority non-widening (`Mesh/Judge.spatial_transport_no_widening`):
                # Delegate a key on `edge1` whose caveats allow ONLY `cap/eval`, `cap/ada/leaf_public`,
                # and `cap/ada/leaf_sensor` (NOT `leaf_secret` or `leaf_secret_op`).
                hop_key = graphlang.Key.generate(os.path.join(base_dir, "hop_key"))
                hop_chain = edge1.delegate(
                    hop_key.public,
                    [
                        {"path": ["cap", "eval"]},
                        {"path": ["cap", "ada", "leaf_public"]},
                        {"path": ["cap", "ada", "leaf_sensor"]},
                    ],
                    seconds=3600,
                )
                with graphlang.signed(chain_ports[0], hop_chain, hop_key) as scoped_edge:
                    # Allowed across 2 hops!
                    ok_pub = scoped_edge.eval_modal(
                        {
                            "pub": graphlang.box(graphlang.ref("ada", "leaf_public"), place={"at": ["relay", "leaf"]}),
                            "sen": graphlang.box(graphlang.ref("ada", "leaf_sensor"), place={"at": ["relay", "leaf"]}),
                        },
                        mode="structural",
                    )
                    assert ok_pub == {
                        "status": "terminated",
                        "values": [{"pub": "ok-from-leaf", "sen": {"from": "leaf", "temp": 19, "caller": "ada"}}],
                    }, ok_pub

                    # Secret variable on `leaf` MUST remain hidden (no authority widening across hops!)
                    try:
                        scoped_edge.eval_modal(
                            graphlang.box(graphlang.ref("ada", "leaf_secret"), place={"at": ["relay", "leaf"]}),
                            mode="structural",
                        )
                        raise AssertionError("delegated caveat widened across spatial hop to read leaf_secret!")
                    except graphlang.Refused as e:
                        assert e.reason in ("unbound", "forbidden"), e.reason

                    # Secret handler on `leaf` MUST remain unreachable (no authority widening across hops!)
                    try:
                        scoped_edge.eval_modal(
                            graphlang.box(graphlang.ref("ada", "leaf_secret_op"), place={"at": ["relay", "leaf"]}),
                            mode="structural",
                        )
                        raise AssertionError("delegated caveat widened across spatial hop to invoke leaf_secret_op!")
                    except graphlang.Refused as e:
                        assert e.reason in ("unbound", "forbidden"), e.reason

                # 8. Cursor-based disk capability streaming (`cap/persist`: cursor, locate, readAt, slice, eval)
                big_text = "x" * 2000 + "MIDDLE-CURSOR-SLICE" + "y" * 2000
                persist = edge1.step("cap").step("persist")
                persist.read({"keep": [{"scope": "blobs", "key": "doc1", "node": big_text}]})
                cur = persist.read({"cursor": ["blobs", "doc1"]})[0]["cursor"]
                assert cur is not None and isinstance(cur["offset"], int) and len(cur["hash"]) == 64, cur
                loc = persist.read({"locate": cur["hash"]})[0]["cursor"]
                assert loc == cur, (loc, cur)
                entry = persist.read({"readAt": cur})[0]
                assert entry["byteLength"] == len(big_text) and entry["inline"] is None, entry
                sliced = persist.read({"slice": {"offset": cur["offset"], "hash": cur["hash"], "start": 2000, "len": 19}})[0]
                assert sliced["text"] == "MIDDLE-CURSOR-SLICE" and sliced["totalBytes"] == len(big_text), sliced
                ev_cur = persist.read({"eval": {
                    "scope": "blobs",
                    "term": {"found": graphlang.ref("doc1")},
                    "bindings": [[["doc1"], "doc1"]],
                    "linear": [["doc1"]],
                    "mode": "structural",
                }})[0]
                assert ev_cur["status"] == "terminated" and ev_cur["values"] == [{"found": big_text}], ev_cur
        finally:
            for p in chain_procs:
                p.terminate()
                try:
                    p.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    p.kill()

        # 9. Version-aware quorum boxes: two replicas with the SAME value at DIFFERENT store commit
        # versions MUST NOT satisfy `place: {"quorum": 2}`!
        vports = [55481, 55482]
        vroots = [os.path.join(base_dir, name) for name in ("ver_a", "ver_b")]
        for r in vroots:
            os.makedirs(r, exist_ok=True)
            shutil.copytree(os.path.join(roots[0], ".pudding"), os.path.join(r, ".pudding"), dirs_exist_ok=True)
        vprocs = []
        try:
            # Start `ver_b` isolated (no peers) and `ver_a` pointing at `ver_b` with quorum=1.
            # Commit a doc on `ver_b` only -> `ver_b` has a different commit head than `ver_a`.
            vprocs.append(start_node(binary, vroots[1], vports[1], [], quorum=1, place="ver_b"))
            with graphlang.connect(vports[1], token) as vb:
                vb.step("commit").step("public").read({"transaction": {
                    "base": EMPTY, "message": "only-on-b",
                    "changes": [{"scope": "public", "add": ["diverged-b"], "remove": []}],
                }})
                vb.step("cap").step("ada").step("same_val").bind("identical")
            vprocs.append(start_node(binary, vroots[0], vports[0], [f"localhost:{vports[1]}"], quorum=1, place="ver_a"))
            with graphlang.connect(vports[0], token) as va:
                va.step("cap").step("ada").step("same_val").bind("identical")
                # Both replicas return "identical", but their store heads differ -> quorum(2) MUST fail!
                try:
                    va.eval_modal(
                        graphlang.box(graphlang.ref("ada", "same_val"), mode="structural", place={"quorum": 2}),
                        mode="structural",
                    )
                    raise AssertionError("quorum(2) succeeded despite mismatched replica commit versions!")
                except graphlang.Refused as e:
                    assert e.reason == "no_quorum", (e.reason, e.detail)
        finally:
            for p in vprocs:
                p.terminate()
                try:
                    p.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    p.kill()

        print("cluster replication, spatial modalities, multi-hop routes, authority non-widening, version-aware quorums, cursor streaming, pool concurrency & crash-recovery tests passed")
    finally:
        for p in procs:
            if p is not None:
                p.terminate()
                try:
                    p.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    p.kill()
        shutil.rmtree(base_dir, ignore_errors=True)


if __name__ == "__main__":
    main(sys.argv[1])
