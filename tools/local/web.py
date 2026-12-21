"""Serve only the local demo assets and authorize a browser-generated key."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import secrets
import subprocess
import threading

import graphlang

HERE = Path(__file__).resolve().parent
INPUTS = ["local", "browser", "inputs"]
RIGHTS = [{"path": ["store", "public"], "verbs": ["goal"]},
          {"path": ["end", "store", "public"], "verbs": ["proof"]},
          {"path": ["sub", "public"], "verbs": ["goal"]},
          {"path": ["end", "sub", "public"], "verbs": ["proof"]},
          {"path": ["cap", *INPUTS], "verbs": ["goal"]},
          {"path": ["manifest", *INPUTS], "verbs": ["proof"]},
          *({"path": [verb, "cap", *INPUTS], "verbs": ["proof"]}
            for verb in ("answer", "end", "refuse"))]


def serve(stack, port, password):
    driver = subprocess.check_output([
        "node", "--disable-warning=ExperimentalWarning", "--input-type=module", "-e",
        "import {stripTypeScriptTypes} from 'node:module';"
        "import fs from 'node:fs';process.stdout.write(stripTypeScriptTypes(fs.readFileSync(0,'utf8')))"
    ], input=(HERE.parents[1] / "drivers/typescript/graphlang.ts").read_bytes())
    assets = {"/": ("text/html", (HERE / "index.html").read_bytes()),
              "/driver.js": ("text/javascript", driver),
              "/inputs.js": ("text/javascript", (HERE / "inputs.js").read_bytes())}
    wasm = HERE.parents[1] / "wasm"
    for asset in ("graphlang-wasm.mjs", "dist/graphlang.mjs", "dist/graphlang.wasm"):
        mime = "application/wasm" if asset.endswith(".wasm") else "text/javascript"
        if not (wasm / asset).is_file():
            raise SystemExit("Build the browser module first with wasm/build.sh")
        assets["/" + asset] = (mime, (wasm / asset).read_bytes())
    ticket = secrets.token_urlsafe(32)

    class Page(BaseHTTPRequestHandler):
        def respond(self, mime, data):
            self.send_response(200)
            self.send_header("Content-Type", mime if mime == "application/wasm" else mime + "; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Frame-Options", "DENY")
            self.end_headers()
            self.wfile.write(data)

        def do_GET(self):
            if self.path not in assets or self.headers.get("Host") != host:
                return self.send_error(404)
            self.respond(*assets[self.path])

        def do_POST(self):
            if (self.path != "/delegate" or self.headers.get("Host") != host
                    or self.headers.get("Origin") != "http://" + host
                    or self.headers.get("Authorization") != "Bearer " + ticket):
                return self.send_error(403)
            try:
                size = int(self.headers.get("Content-Length", "0"))
                if not 0 < size < 256:
                    return self.send_error(400)
                key = self.rfile.read(size).decode("ascii")
                with graphlang.login(port, "local", password) as admin:
                    chain = admin.delegate(key, RIGHTS, seconds=3600)
                self.respond("application/json", json.dumps({"port": port, "chain": chain}).encode())
            except (ValueError, graphlang.Refused):
                self.send_error(400)

    server = stack.enter_context(ThreadingHTTPServer(("127.0.0.1", 0), Page))
    host = f"127.0.0.1:{server.server_port}"
    threading.Thread(target=server.serve_forever, daemon=True).start()
    stack.callback(server.shutdown)
    print(f"Open this private local URL in one tab: http://{host}/#{ticket}", flush=True)
