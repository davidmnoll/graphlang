"""A durable fact table on a graphlang instance.

Each fact is a named pointer in one scope: the name is the fact's path, and it refers to
`Fact.mk {head, json}`. Every write is a commit, so the table has history and can be
subscribed to and replicated like anything else in the store.

`persist` and `load` have the shape of robo1's `persist_fact` and `load_facts` hooks:

    store = FactStore(graphlang.connect(port, token), scope="facts")
    broker = CapBroker(persist_fact=store.persist, load_facts=store.load, ...)
"""
import asyncio
import json
import threading

import graphlang

EMPTY = "0" * 64


class FactStore:
    def __init__(self, root, scope="facts"):
        self._pointers = root.step("store").step(scope)
        self._commits = root.step("commit").step(scope)
        self._scope = scope
        self._lock = threading.Lock()

    def _read(self, prefix=""):
        reply = self._pointers.read({"language": "pointers", "prefix": prefix})[0]
        return reply["id"], {p["name"]: p["target"] for p in reply["pointers"]}

    def persist_sync(self, path, fact, head):
        """Set the fact at `path`, or remove it when `fact` is None."""
        with self._lock:
            for _ in range(5):
                base, found = self._read(path)
                if fact is None:
                    if path not in found:
                        return
                    target = None
                else:
                    target = {"value": {"Fact.mk": {"head": head or "", "json": json.dumps(fact, sort_keys=True)}}}
                    if found.get(path, {}).get("value") == target["value"]:
                        return
                move = {"scope": self._scope, "name": path, "target": target}
                try:
                    self._commits.read({"transaction": {
                        "base": base, "message": f"fact {path}", "changes": [], "moves": [move]}})
                    return
                except graphlang.Refused as e:
                    if e.reason not in ("conflict", "unknown_base"):
                        raise
            raise RuntimeError(f"could not persist {path}")

    def load_sync(self):
        """Every fact, as (path, fact, head)."""
        with self._lock:
            _, found = self._read()
        out = []
        for name, target in found.items():
            row = target["value"]["Fact.mk"]
            out.append((name, json.loads(row["json"]), row["head"]))
        return out

    async def persist(self, path, fact, head):
        await asyncio.get_running_loop().run_in_executor(None, self.persist_sync, path, fact, head)

    async def load(self):
        return await asyncio.get_running_loop().run_in_executor(None, self.load_sync)
