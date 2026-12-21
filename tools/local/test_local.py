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
        program = {"language": "datalog", "modules": {"d": ["store", "public"]},
                   "spec": {"sources": [], "output": "nat", "rules": [
                       {"head": {"relation": "nat", "terms": [0]}, "body": []},
                       {"head": {"relation": "nat", "terms": [{"$ctor": "Succ", "fields": {"n": "$x"}}]},
                        "body": [{"relation": "nat", "terms": ["$x"]}]}]}}
        result = json.loads(subprocess.check_output([CLI, "query", "-", "--take", "2"],
                                                    input=json.dumps(program), text=True, timeout=10))
        assert result["rows"] == [[0], [{"Succ": {"n": 0}}]] and not result["exhaustive"]
    with running("--web") as url:
        assert command("ls") == {"message": "from server"}
        script = """
          import assert from 'node:assert/strict';
          const url = new URL(process.env.DEMO);
          import {writeFile} from 'node:fs/promises';
          import {pathToFileURL} from 'node:url';
          for (const asset of ['driver.js','inputs.js','graphlang-wasm.mjs','dist/graphlang.mjs','dist/graphlang.wasm']) {
            const response = await fetch(new URL('/'+asset,url));
            assert.equal(response.status,200);
            await writeFile(process.env.DIST+'/'+asset,new Uint8Array(await response.arrayBuffer()));
          }
          const {Inputs,attach,watchLookup,watchQuery} = await import(pathToFileURL(process.env.DIST+'/inputs.js'));
          const {load} = await import(pathToFileURL(process.env.DIST+'/graphlang-wasm.mjs'));
          const inputs = new Inputs(await load());
          assert.throws(()=>inputs.read({language:"put",name:"x",value:"y"}));
          const pageReads = [];
          const node = await attach(inputs, async key => {
            const r = await fetch(new URL('/delegate',url),{method:'POST',body:key,
              headers:{Origin:url.origin,Authorization:'Bearer '+url.hash.slice(1)}});
            assert.equal(r.status,200);
            return r.json();
          },(_,answer)=>pageReads.push(answer));
          const [snapshot] = await node.include('store','public').query({language:'pointers'});
          assert.equal(snapshot.pointers[0].target.value,'from server');
          await assert.rejects(node.include('store','other').query({language:'pointers'}), e=>e.reason==='forbidden');
          await assert.rejects(node.include('store','public').commit({}), e=>e.reason==='forbidden');
          inputs.put('message','from browser');
          const plan = {'Lookup.mk':{source:['cap','local','browser','inputs'],
            name:'selectedDocument',scope:'public',fields:[]}};
          // Delay two replies while selection changes, then stop with a third in flight.
          const pending = [], seen = [];
          let notify, cancelled = false;
          const mock = {
            lookup:()=>new Promise(resolve=>pending.push(resolve)),
            include:()=>({subscribe:async fn=>{notify=fn;return {cancel:()=>{cancelled=true}}}})
          };
          const testInputs = new Inputs(await load());
          const cancel = await watchLookup(mock,testInputs,plan,x=>seen.push(x),assert.fail);
          testInputs.put('selectedDocument','one');
          testInputs.put('selectedDocument','two');
          pending.shift()('old');
          await Promise.resolve();
          assert.deepEqual(seen,[]);
          pending.shift()('new');
          await Promise.resolve();
          testInputs.put('other','three');
          notify({names:['one']});
          assert.equal(pending.length,0);
          notify({names:['two']});
          await cancel();
          assert(cancelled);
          pending.shift()('late');
          await Promise.resolve();
          assert.deepEqual(seen,['new']);
          const timer = setTimeout(()=>process.exit(2),15000);
          const sql = {language:'sql', modules:{d:['store','public'],i:plan['Lookup.mk'].source},
            spec:'SELECT d.value FROM d,i WHERE i.name = $name AND d.name = i.value',
            params:{name:'selectedDocument'}};
          inputs.put('second','another');
          const all = {language:'type', modules:sql.modules, reads:{i:{prefix:''}, d:{name:'missing'}},
            spec:{shapes:['str'],refined:false}};
          const store = node.include('store','public');
          for await (const row of store.stream(all)) {
            assert.equal(row.name,'message');
            break;
          }
          assert.equal(pageReads.length,1);
          assert.equal(pageReads[0].pointers.length,1);
          const names = [];
          for await (const row of store.stream(all)) names.push(row.name);
          assert.deepEqual(names,['message','second']);
          inputs.delete('second');
          const stop = await watchQuery(node,inputs,sql,({rows})=>{
            if (!rows.length) setTimeout(()=>inputs.put('selectedDocument','message'),0);
            else if (rows[0]['d.value']==='from server') console.log('attached');
            else if (rows[0]['d.value']==='edited') console.log('updated');
          },e=>{console.error(e.message);process.exit(1)});
          process.stdin.once('data',async ()=>{await stop(); clearTimeout(timer); node.close(); process.exit(0)});
        """
        Path(tmp, "dist").mkdir()
        web = subprocess.Popen(["node", "--input-type=module", "-e", script],
                               env=dict(os.environ, DEMO=url, DIST=tmp), stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, text=True)
        try:
            assert web.stdout.readline().strip() == "attached"
            assert command("inputs") == {"message": "from browser", "selectedDocument": "message"}
            assert command("selected")["rows"] == ["from server"]
            assert command("ls") == {"message": "from server"}
            command("put", "message", "edited")
            assert web.stdout.readline().strip() == "updated"
            command("put", "message", '{"Document.mk":{"title":"Hello","body":"World","extra":"skip"}}', "--json")
            assert command("selected", "--field", "title", "--field", "body")["rows"] == [
                {"title": "Hello", "body": "World"}]
            result = command("sql", "SELECT d.value.title FROM i,d WHERE i.name startsWith $pre "
                             "AND d.name = i.value", "--module", "d=store/public",
                             "--module", "i=cap/local/browser/inputs", "--params", '{"pre":"selected"}')
            assert result["rows"] == [{"d.value.title": "Hello"}]
            request = {"language": "type", "spec": {"shapes": ["str"], "refined": False},
                       "reads": {"i": {"name": "selectedDocument"}},
                       "modules": {"i": ["cap", "local", "browser", "inputs"], "d": ["store", "public"]}}
            result = json.loads(subprocess.check_output([CLI, "query", "-"], input=json.dumps(request),
                                                        text=True, timeout=10))
            assert result["rows"] == [{"module": "i", "name": "selectedDocument", "value": "message"}]
            web.communicate("done\n", timeout=5)
            assert web.returncode == 0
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
