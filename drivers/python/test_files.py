"""Runs the directory-sync module against a real instance and a real directory.
Usage: python3 test_files.py PATH_TO_graphlang-node PATH_TO_graphlang-files-module"""
import os
import subprocess
import sys
import tempfile
import time

import graphlang

PORT = 55449


def main(node_binary, module_binary):
    root = tempfile.mkdtemp()
    folder = tempfile.mkdtemp()
    password = "correct horse battery staple"
    env = dict(os.environ, GRAPHLANG_PASSWORD=password, GRAPHLANG_PORT=str(PORT))
    for name in ("ada", "files"):
        subprocess.run([node_binary, "add-admin", name], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    server = subprocess.Popen([node_binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
    module = None

    def write(path, text):
        full = os.path.join(folder, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w") as f:
            f.write(text)

    def read(path):
        with open(os.path.join(folder, path)) as f:
            return f.read()

    def until(condition, what, seconds=10):
        deadline = time.time() + seconds
        while time.time() < deadline:
            try:
                if condition():
                    return
            except (FileNotFoundError, KeyError, IndexError):
                pass
            time.sleep(0.2)
        raise AssertionError(f"timed out waiting for: {what}")

    try:
        time.sleep(1)
        write("list.md", "# Shopping\n\n- [ ] milk\n- [x] bread\n")
        write("notes/site.yml", "title: Home\ntags:\n  - a\n  - b\n")
        write("plain.txt", "just text\n")
        start = lambda: subprocess.Popen([module_binary], cwd=root, stdout=subprocess.DEVNULL,
                                         env=dict(env, GRAPHLANG_DIR=folder))
        module = start()
        with graphlang.login(PORT, "ada", password) as ada:
            store = ada.step("store").step("files")
            pointers = lambda: {p["name"]: p["target"] for p in store.read({"language": "pointers", "prefix": ""})[0]["pointers"]}
            head = lambda: ada.step("node").read()[0]["commit"]

            def move(name, target, message="edit in the store"):
                ada.step("commit").step("files").read({"transaction": {
                    "base": head(), "message": message, "changes": [],
                    "moves": [{"scope": "files", "name": name, "target": target}]}})

            # The directory is in the store: one pointer per file, documents as values.
            until(lambda: set(pointers()) == {"list.md", "notes/site.yml", "plain.txt"}, "the files to be stored")
            stored = pointers()
            assert stored["plain.txt"] == {"value": "just text\n", "layout": None} or stored["plain.txt"]["value"] == "just text\n"
            assert stored["list.md"]["value"] != "# Shopping\n\n- [ ] milk\n- [x] bread\n"      # parsed, not text
            assert "milk" in str(stored["list.md"]["value"]) and stored["list.md"].get("layout") is not None

            ada.include("cap", "ada", "inputs").serve("query", lambda *_: {
                "id": "1", "target": {"value": "plain.txt"}})
            plan = {"Lookup.mk": {"source": ["cap", "ada", "inputs"], "scope": "files",
                                  "name": "selection", "fields": []}}
            assert ada.lookup(plan)["rows"] == ["just text\n"]

            public = ada.include("store", "public")
            public.commit({"base": head(), "message": "catalog", "changes": [], "moves": [
                {"scope": "public", "name": "doc", "target": {"value": {
                    "Document.mk": {"path": "plain.txt", "title": "Notes"}}}}]})
            joined = {"language": "sql", "modules": {"d": ["store", "public"], "f": ["store", "files"],
                      "i": ["cap", "ada", "inputs"]}, "params": {"key": "selection"},
                      "spec": "SELECT d.value.title, f.value FROM f,d,i WHERE i.name = $key "
                              "AND d.value.path = i.value AND f.name = d.value.path"}
            steps = public.query(dict(joined, mode="explain"))[0]["plan"]
            assert [(s["alias"], s["access"]) for s in steps] == [
                ("i", "pointer"), ("d", "scan"), ("f", "pointer")]
            assert public.query(joined)[0]["rows"] == [{"d.value.title": "Notes", "f.value": "just text\n"}]

            # A change on disk reaches the store.
            write("plain.txt", "changed on disk\n")
            until(lambda: pointers()["plain.txt"]["value"] == "changed on disk\n", "the disk edit to be stored")
            assert ada.lookup(plan)["rows"] == ["changed on disk\n"]
            assert public.query(joined)[0]["rows"][0]["f.value"] == "changed on disk\n"
            with public.stream(joined) as stream:
                assert stream.take(2) == [{"d.value.title": "Notes", "f.value": "changed on disk\n"}]
                assert stream.exhaustive
            write("new.txt", "a new file\n")
            until(lambda: "new.txt" in pointers(), "the new file to be stored")
            os.remove(os.path.join(folder, "new.txt"))
            until(lambda: "new.txt" not in pointers(), "the deleted file to leave the store")

            # A change in the store reaches the disk.
            move("plain.txt", {"value": "changed in the store\n"})
            until(lambda: read("plain.txt") == "changed in the store\n", "the store edit to be written")
            move("made/in-store.txt", {"value": "created in the store\n"})
            until(lambda: read("made/in-store.txt") == "created in the store\n", "the new pointer to be written")
            move("made/in-store.txt", None)
            until(lambda: not os.path.exists(os.path.join(folder, "made/in-store.txt")), "the removed pointer's file to go")

            # A document is changed as a value in the store; the file is printed with its spelling kept.
            def rename(value):
                if value == "milk":
                    return "oat milk"
                if isinstance(value, list):
                    return [rename(x) for x in value]
                if isinstance(value, dict):
                    return {k: rename(v) for k, v in value.items()}
                return value

            doc = pointers()["list.md"]
            move("list.md", {"value": rename(doc["value"]), "layout": doc["layout"]})
            until(lambda: read("list.md") == "# Shopping\n\n- [ ] oat milk\n- [x] bread\n", "the edited document to be printed")

            # The module says what its last sync did, and syncs when asked.
            assert ada.step("cap").step("files").step("sync").read({}) == [{"scheduled": True}]
            until(lambda: ada.step("cap").step("files").step("report").get()["conflicts"] == [], "a report")

            files = ada.include("store", "files")
            assert files.query({"language": "pointers"})[0]["pointers"] == store.read({"language": "pointers"})[0]["pointers"]
            assert ada.include("cap", "files", "sync").invoke({}) == [{"scheduled": True}]
            report = ada.include("cap", "files", "report")
            assert report.query()[0]["conflicts"] == []
            try:
                report.query({"set": {"forged": True}})
                raise AssertionError("module query accepted set")
            except graphlang.Refused as exc:
                assert exc.reason == "invalid_query", exc
            sync = ada.step("cap").step("files").step("sync")
            assert sync.inspect()["manifest"]["mode"] == "linear"
            assert sync.read({}) == [{"scheduled": True}]
            try:
                ada.step("cap").step("files").step("report").set({"forged": True})
                raise AssertionError("the report accepted an external write")
            except graphlang.Refused as exc:
                assert exc.reason == "read_only", exc

            # Changed on both sides while the module was away: a conflict, and neither side is touched.
            module.terminate()
            module.wait()
            write("plain.txt", "disk says this\n")
            move("plain.txt", {"value": "store says that\n"})
            write("notes/site.yml", "title: Changed\ntags:\n  - a\n  - b\n")           # changed on one side only
            module = start()
            until(lambda: ada.step("cap").step("files").step("report").get()["conflicts"] == ["plain.txt"], "the conflict to be reported")
            assert read("plain.txt") == "disk says this\n" and pointers()["plain.txt"]["value"] == "store says that\n"
            # Settled by making the two agree; then everything else goes through.
            write("plain.txt", "store says that\n")
            until(lambda: ada.step("cap").step("files").step("report").get()["conflicts"] == [], "the conflict to clear")
            until(lambda: "Changed" in str(pointers()["notes/site.yml"]["value"]), "the one-sided change to be stored")
        print("files module tests passed")
    finally:
        server.terminate()
        if module is not None:
            module.terminate()


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
