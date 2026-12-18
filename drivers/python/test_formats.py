"""Runs the formats module against a real instance.
Usage: python3 test_formats.py PATH_TO_graphlang-node PATH_TO_graphlang-format-module"""
import os
import subprocess
import sys
import tempfile
import time

import graphlang

FIXTURES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "formats", "tests", "fixtures")
PORT = 55447


def texts(value):
    """Every string anywhere in a value."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for x in value:
            yield from texts(x)
    elif isinstance(value, dict):
        for x in value.values():
            yield from texts(x)


def main(node_binary, module_binary):
    root = tempfile.mkdtemp()
    password = "correct horse battery staple"
    env = dict(os.environ, GRAPHLANG_PASSWORD=password, GRAPHLANG_PORT=str(PORT))
    subprocess.run([node_binary, "add-admin", "ada"], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([node_binary, "open"], cwd=root, env=env, check=True)
    server = subprocess.Popen([node_binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
    module = None
    try:
        time.sleep(1)
        # The module is an ordinary account; its login is the namespace its capabilities live under.
        module_password = "a module's long password 1"
        graphlang.register(PORT, "format", module_password)
        module_env = dict(env, GRAPHLANG_PASSWORD=module_password)
        start = lambda: subprocess.Popen([module_binary], cwd=root, env=module_env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        module = start()
        time.sleep(2)
        with graphlang.login(PORT, "ada", password) as ada:
            formats = ada.step("cap").step("format")
            names = {tuple(f["path"]) for f in formats.list()}
            assert {("format", k, op) for k in ("markdown", "html", "yaml", "latex", "text") for op in ("parse", "print")} <= names, names

            def round_trip(kind, text):
                parsed = formats.step(kind).step("parse").read({"text": text})[0]
                printed = formats.step(kind).step("print").read(parsed)[0]["text"]
                assert printed == text, f"{kind}: what was parsed did not print back to the same text"
                return parsed

            # What is parsed prints back to the same text, on real documents.
            for path, kind in (("README.md", "markdown"), ("pudding-db/README.md", "markdown"),
                               ("docs/index.md.tpl", "markdown"), ("docs/site.yml", "yaml")):
                with open(os.path.join(FIXTURES, path)) as f:
                    round_trip(kind, f.read())
            page = round_trip("html", "<!doctype html>\n<html><body>\n  <h1 class=\"t\">Title</h1>\n  <p>Some <em>text</em>.</p>\n</body></html>\n")
            round_trip("latex", "\\section{Intro}\nSome text with $x^2$.\n\\begin{itemize}\n\\item one\n\\end{itemize}\n")
            round_trip("text", "anything at all\n")
            assert "Title" in set(texts(page["value"]))

            # The parsed document is a value like any other: its structure can be read and changed.
            doc = round_trip("markdown", "# Shopping\n\n- [ ] milk\n- [x] bread\n")
            assert {"Shopping", "milk", "bread"} <= set(texts(doc["value"])), list(texts(doc["value"]))

            def rename(value):
                if value == "milk":
                    return "oat milk"
                if isinstance(value, list):
                    return [rename(x) for x in value]
                if isinstance(value, dict):
                    return {k: rename(v) for k, v in value.items()}
                return value

            changed = formats.step("markdown").step("print").read({"value": rename(doc["value"]), "layout": doc["layout"]})[0]["text"]
            assert changed == "# Shopping\n\n- [ ] oat milk\n- [x] bread\n", repr(changed)
            # A document parsed here can be kept in the store and queried there like any value.
            head = ada.step("node").read()[0]["commit"]
            ada.step("commit").step("public").read({"transaction": {"base": head, "message": "a document", "changes": [],
                "moves": [{"scope": "public", "name": "shopping.md", "target": doc}]}})
            kept = ada.step("store").step("public").read({"language": "pointers", "prefix": "shopping"})[0]["pointers"]
            assert kept[0]["name"] == "shopping.md" and kept[0]["target"]["value"] == doc["value"]

            # The module is stopped and started again; its capabilities come back, and it
            # answers although its hash chains started over.
            module.terminate()
            module.wait()
            time.sleep(0.5)
            try:
                formats.step("text").step("parse").read({"text": "x"})
                raise AssertionError("a module that is gone still answered")
            except graphlang.Refused as e:
                assert e.reason == "unbound", e.reason
            module = start()
            time.sleep(2)
            round_trip("yaml", "a: 1\nb:\n  - x\n  - y\n")

        # The instance is stopped and started again; the module finds it and declares itself again.
        server.terminate()
        server.wait()
        server = subprocess.Popen([node_binary], cwd=root, env=env, stdout=subprocess.DEVNULL)
        time.sleep(4)
        with graphlang.login(PORT, "ada", password) as ada:
            parsed = ada.step("cap").step("format").step("markdown").step("parse").read({"text": "# Again\n"})[0]
            assert "Again" in set(texts(parsed["value"]))
        print("formats module tests passed")
    finally:
        server.terminate()
        if module is not None:
            module.terminate()


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
