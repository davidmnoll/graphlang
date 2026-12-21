"""Exercise both profiles, including the actual browser module over WebSocket from Node."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess
import tempfile

CLI = Path(__file__).resolve().with_name("graphlang")


def command(*args):
    return json.loads(subprocess.check_output([CLI, *args], timeout=20))


@contextmanager
def running(*args):
    proc = subprocess.Popen([CLI, "start", *args], stdout=subprocess.PIPE, text=True)
    try:
        for line in proc.stdout:
            if line.startswith("Ready on") and "--web" not in args:
                yield None
                return
            if line.startswith("Open this private"):
                yield line.split()[-1]
                return
        raise RuntimeError("startup failed")
    finally:
        proc.terminate()
        proc.wait(timeout=20)


with tempfile.TemporaryDirectory() as tmp:
    os.environ["GRAPHLANG_HOME"] = tmp
    with running():
        command("put", "message", "from server")
        assert command("get", "message") == "from server"
    with running("--web") as url:
        assert command("ls") == {"message": "from server"}
        script = """
          import assert from 'node:assert/strict';
          const url = new URL(process.env.DEMO);
          const source = async path => (await fetch(new URL(path,url))).text();
          const data = text => 'data:text/javascript;base64,'+Buffer.from(text).toString('base64');
          const driver = data(await source('/driver.js'));
          const {Inputs,attach} = await import(data((await source('/inputs.js')).replace('./driver.js',driver)));
          const inputs = new Inputs();
          const node = await attach(inputs, async key => {
            const r = await fetch(new URL('/delegate',url),{method:'POST',body:key,
              headers:{Origin:url.origin,Authorization:'Bearer '+url.hash.slice(1)}});
            assert.equal(r.status,200);
            return r.json();
          },()=>{});
          const [snapshot] = await node.include('store','public').query({language:'pointers'});
          assert.equal(snapshot.pointers[0].target.value,'from server');
          await assert.rejects(node.include('store','other').query({language:'pointers'}), e=>e.reason==='forbidden');
          await assert.rejects(node.include('store','public').commit({}), e=>e.reason==='forbidden');
          inputs.put('message','from browser');
          console.log('attached');
          process.stdin.once('data',()=>{node.close(); process.exit(0)});
        """
        web = subprocess.Popen(["node", "--input-type=module", "-e", script],
                               env=dict(os.environ, DEMO=url), stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, text=True)
        try:
            assert web.stdout.readline().strip() == "attached"
            assert command("inputs") == {"message": "from browser"}
            assert command("ls") == {"message": "from server"}
            web.communicate("done\n", timeout=5)
        finally:
            web.terminate()
            web.wait()
        command("delete", "message")
        assert command("ls") == {}
    with running("--cluster"):
        command("put", "answer", "42", "--json", "--cluster")
        for i in ("2", "3"):
            assert command("get", "answer", "--cluster", "--node", i) == 42
        command("put", "next", "replicated", "--cluster", "--node", "3")
        assert command("get", "next", "--cluster") == "replicated"
    print("local launcher, persistence, browser module and cluster passed")
