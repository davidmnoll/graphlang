"""Effects and leases inside transactions, against a real instance: a payment provider as
a pair of capabilities (`charge`, and `refund` as its `undo`) and a wallet as a pool.
Usage: python3 test_compensation.py PATH_TO_graphlang-node"""
import os
import subprocess
import sys
import tempfile
import time

import graphlang

PORT = 55447
PW = "correct horse battery staple"


def wait_until(pred, timeout=5.0, msg="condition timed out"):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if pred():
            return
        time.sleep(0.05)
    raise AssertionError(msg)


def start(binary, root, env):
    server = subprocess.Popen([binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
    time.sleep(1)
    return server


def refused(reason, do):
    try:
        do()
    except graphlang.Refused as e:
        assert e.reason == reason, (e.reason, e.detail)
        return e
    raise AssertionError(f"expected {reason}")


def main(binary):
    root = tempfile.mkdtemp()
    env = dict(os.environ, GRAPHLANG_PASSWORD=PW, GRAPHLANG_PORT=str(PORT), GRAPHLANG_RETRY_MS="600")
    subprocess.run([binary, "add-admin", "ada"], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    token = subprocess.run([binary, "token", "ada"], cwd=root, env=env, check=True,
                           capture_output=True, text=True).stdout.strip()
    subprocess.run([binary, "open"], cwd=root, env=env, check=True)
    server = start(binary, root, env)
    try:
        # The provider's own books: what has been charged and what refunded, by goal.
        charged, refunded = {}, {}
        refund_fails = [False]

        def charge(args, caller):
            charged[args["order"]] = args["amount"]
            return {"charge": "ch_" + args["order"], "amount": args["amount"]}

        def refund(args, caller):
            if refund_fails[0]:
                raise graphlang.Refused("provider_down")
            effect = args["undo"]
            # The goal is the same on a repeat, so a refund is made once.
            if effect["goal"] not in refunded:
                refunded[effect["goal"]] = effect["args"]["amount"]
            return {"refunded": effect["args"]["order"]}

        sessions = [0]

        def serve_provider(with_refund=True):
            # Each connection states its own session, so restating is not a repeat.
            sessions[0] += 1
            conn = graphlang.connect(PORT, token)
            conn.step("cap").step("ada").step("stripe").step("charge").serve(
                charge, manifest={"undo": ["ada", "stripe", "refund"], "session": sessions[0]})
            if with_refund:
                conn.step("cap").step("ada").step("stripe").step("refund").serve(
                    refund, manifest={"session": sessions[0]})
            return conn

        with graphlang.connect(PORT, token) as node:
            wallet = node.step("cap").step("ada").step("wallet")
            wallet.bind({"balance": 100}, manifest={"pool": True})
            charge_cap = node.step("cap").step("ada").step("stripe").step("charge")
            owed_dir = node.step("cap").step("ada").step("owed")
            state = lambda: (lambda w: (w["balance"], w["held"], w["spent"]))(wallet.get())
            provider = serve_provider()

            # A manifest cannot claim to be an obligation, and `undo` is a path.
            refused("invalid_manifest", lambda: node.step("cap").step("ada").step("fake").bind(1, manifest={"owed": True}))
            refused("invalid_manifest", lambda: node.step("cap").step("ada").step("fake").bind(1, manifest={"undo": "x"}))

            # 1. It closes: the funds are spent, the charge stands, nothing is refunded.
            tx = node.begin()
            lease = tx.reserve(wallet, 30)
            assert state() == (70, 30, 0), state()
            assert tx.invoke(charge_cap, {"order": "o1", "amount": 30}) == [{"charge": "ch_o1", "amount": 30}]
            # Held funds are linear: the transaction cannot close without settling them,
            refused("unsettled", tx.close)
            assert tx.consume(wallet, lease)["settles"] == "consume"
            # and cannot settle them twice.
            refused("settled", lambda: tx.release(wallet, lease))
            assert state() == (70, 30, 0), state()
            tx.close()
            assert state() == (70, 0, 30), state()
            assert charged == {"o1": 30} and refunded == {}, (charged, refunded)

            # 2. It aborts with the provider there: the funds go back and the charge is refunded.
            tx = node.begin()
            lease = tx.reserve(wallet, 20)
            tx.invoke(charge_cap, {"order": "o2", "amount": 20})
            tx.consume(wallet, lease)
            out = tx.abort()
            assert len(out["undone"]) == 1 and out["owed"] == [], out
            assert state() == (70, 0, 30), state()
            assert list(refunded.values()) == [20], refunded
            assert owed_dir.list() == [], owed_dir.list()

            # A charge the provider refuses did not happen, and is not reversed.
            def declined(args, caller):
                raise graphlang.Refused("card_declined")
            node.step("cap").step("ada").step("stripe").step("decline").serve(
                declined, manifest={"undo": ["ada", "stripe", "refund"]})
            tx = node.begin()
            refused("card_declined", lambda: tx.invoke(node.step("cap").step("ada").step("stripe").step("decline"), {"order": "o0", "amount": 1}))
            assert tx.abort() == {"aborted": tx.id, "undone": [], "owed": []}
            assert len(refunded) == 1, refunded

            # 3. It aborts while refunds fail: the refund is owed, as a capability with no handler.
            refund_fails[0] = True
            tx = node.begin()
            inner = tx.begin()
            lease = inner.reserve(wallet, 10)
            inner.invoke(charge_cap, {"order": "o3", "amount": 10})
            inner.release(wallet, lease)
            inner.close()
            # What the inner one did is now the outer one's to reverse.
            assert state() == (60, 10, 30), state()
            out = tx.abort()
            assert out["undone"] == [] and len(out["owed"]) == 1, out
            assert out["owed"][0]["reason"] == "provider_down", out
            assert state() == (70, 0, 30), state()
            owed_path = out["owed"][0]["owed"]
            owed = node.step("cap")
            for part in owed_path:
                owed = owed.step(part)
            fact = owed.inspect()
            assert fact["manifest"]["owed"] is True and fact["online"] is False, fact
            assert owed.get()["args"] == {"order": "o3", "amount": 10, "in": inner.id}, owed.get()
            # It cannot be stated away, and trying again while refunds fail leaves it.
            refused("owed", lambda: owed.bind(0))
            refused("provider_down", owed.discharge)
            assert len(owed_dir.list()) == 1
            # When refunds work again it is discharged, once.
            refund_fails[0] = False
            assert owed.discharge()["answer"] == {"refunded": "o3"}
            assert owed_dir.list() == [] and sorted(refunded.values()) == [10, 20], refunded
            refused("unbound", owed.discharge)

            # 4. An effect with no `undo` is owed as soon as it is aborted.
            node.step("cap").step("ada").step("email").serve(lambda args, caller: {"sent": True})
            tx = node.begin()
            tx.invoke(node.step("cap").step("ada").step("email"), {"to": "x"})
            out = tx.abort()
            assert len(out["owed"]) == 1 and out["owed"][0]["reason"] == "no_undo", out
            owed_dir.list()[0]  # it stays; an administrator may write it off
            for fact in owed_dir.list():
                h = node.step("cap")
                for part in fact["path"]:
                    h = h.step(part)
                h.withdraw()
            assert owed_dir.list() == []

            # 5. An effect reached by evaluating a term inside a transaction is journaled too.
            unsent = []
            node.step("cap").step("ada").step("unsend").serve(
                lambda args, caller: unsent.append(args["undo"]["answer"]) or {"unsent": True})
            node.step("cap").step("ada").step("send").serve(
                lambda args, caller: {"sent": 1}, manifest={"undo": ["ada", "unsend"]})
            tx = node.begin()
            assert tx.eval({"got": graphlang.ref("ada", "send")}) == [{"got": {"sent": 1}}]
            out = tx.abort()
            assert len(out["undone"]) == 1 and unsent == [{"sent": 1}], (out, unsent)

            # 6. Transaction-locked leases: a lease reserved inside an open transaction cannot
            # be consumed or released from outside that transaction.
            tx_lock = node.begin()
            locked_lease = tx_lock.reserve(wallet, 10)
            refused("lease_locked", lambda: wallet.consume(locked_lease))
            refused("lease_locked", lambda: wallet.release(locked_lease))
            tx_lock.release(wallet, locked_lease)
            tx_lock.close()

            # 7. Periodic background retry timer: an owed obligation whose undo handler stays
            # online (recovering from transient errors without reconnecting) is discharged
            # automatically by `GRAPHLANG_RETRY_MS` without manual `discharge: true`.
            refund_fails[0] = True
            tx_retry = node.begin()
            tx_retry.invoke(charge_cap, {"order": "o5", "amount": 7})
            out_retry = tx_retry.abort()
            assert len(out_retry["owed"]) == 1, out_retry
            assert len(owed_dir.list()) == 1, owed_dir.list()
            refund_fails[0] = False
            wait_until(lambda: owed_dir.list() == [], timeout=5.0,
                       msg="background retry timer did not discharge owed obligation")
            assert sorted(refunded.values()) == [7, 10, 20], refunded

            # 8. It aborts with no refund capability at all, and the instance restarts.
            provider.close()
            provider = serve_provider(with_refund=False)
            tx = node.begin()
            tx.invoke(charge_cap, {"order": "o4", "amount": 5})
            out = tx.abort()
            assert len(out["owed"]) == 1 and out["owed"][0]["reason"] == "handler_gone", out
            provider.close()

        server.terminate()
        server.wait()
        server = start(binary, root, env)
        with graphlang.connect(PORT, token) as node:
            owed_dir = node.step("cap").step("ada").step("owed")
            assert len(owed_dir.list()) == 1, owed_dir.list()
            # The refund capability arriving is enough: what it is owed for is discharged.
            provider = serve_provider()
            wait_until(lambda: owed_dir.list() == [], msg="the obligation was not discharged when its undo arrived")
            assert sorted(refunded.values()) == [5, 7, 10, 20], refunded

            provider.close()
        print("compensation: ok")
    finally:
        server.terminate()


if __name__ == "__main__":
    main(sys.argv[1])
