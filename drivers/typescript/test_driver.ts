// Runs the driver against a real instance. Usage: node test_driver.ts PATH_TO_graphlang-node
import { spawn, execFileSync } from "node:child_process";
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import assert from "node:assert/strict";
import { login, signed, ref, Key, Signed, Refused } from "./graphlang.ts";

const binary = process.argv[2];
const root = mkdtempSync(join(tmpdir(), "graphlang-ts-"));
const env = { ...process.env, GRAPHLANG_PASSWORD: "correct horse battery staple", GRAPHLANG_PORT: "55443" };
execFileSync(binary, ["add-admin", "ada"], { cwd: root, env });
const server = spawn(binary, [], { cwd: root, env, stdio: "ignore" });
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const refused = async (action: () => Promise<unknown>, reason: string) => {
  await assert.rejects(action, (e: unknown) => e instanceof Refused && e.reason === reason);
};

try {
  await sleep(1000);
  const ada = await login(55443, "ada", env.GRAPHLANG_PASSWORD);

  // The same instance over a WebSocket, which is all a browser has.
  const web = await login("ws://127.0.0.1:55443", "ada", env.GRAPHLANG_PASSWORD);
  assert.equal((await web.session()).login, "ada");
  await web.step("cap").step("ada").step("web").bind("x".repeat(70000));     // a message longer than 64 KiB
  assert.equal((await ada.step("cap").step("ada").step("web").get()).length, 70000);
  const pushed: any[] = [];
  await web.step("cap").step("ada").step("web").watch((e) => pushed.push(e));
  await ada.step("cap").step("ada").step("web").set("over tcp");
  await sleep(300);
  assert.equal(pushed.at(-1).fact.value, "over tcp");
  await web.step("cap").step("ada").step("served").serve(async () => "from a websocket");
  assert.deepEqual(await ada.step("cap").step("ada").step("served").read({}), ["from a websocket"]);

  assert.equal((await ada.session()).login, "ada");
  await refused(() => login(55443, "ada", "wrong"), "unauthorized");

  // Store: commit, then query by type. The hash chain is kept without help.
  const commits = ada.step("commit").step("public");
  const empty = "0".repeat(64);
  const [{ id }] = await commits.read({ transaction: { base: empty, message: "one", changes: [{ scope: "public", add: ["héllo\t😀"], remove: [] }] } });
  await commits.read({ transaction: { base: id, message: "two", changes: [{ scope: "public", add: [7], remove: [] }] } });
  const [{ rows }] = await ada.step("store").step("public").read({ language: "type", spec: { shapes: ["any"], refined: false } });
  assert.ok(rows.includes("héllo\t😀") && rows.includes(7));

  // A store import uses native store, sub and commit rights across transports.
  const records = web.include("store", "public");
  const changes: any[] = [];
  const recordsWatch = await records.subscribe(event => changes.push(event));
  const [before] = await records.query({language: "pointers"});
  const [after] = await records.commit({base: before.id, message: "via module",
    changes: [{scope: "public", add: ["module row"], remove: []}]});
  assert.equal(changes.at(-1).commit, after.id);
  await recordsWatch.cancel();
  await web.include("cap", "ada", "browser", "inputs").serve("query", req => req.name);
  const inputs = ada.include("cap", "ada", "browser", "inputs");
  assert.deepEqual(await inputs.query({name: "tab"}), ["tab"]);
  await refused(() => inputs.invoke({}), "not_exported");
  await web.include("cap", "ada", "apply").serve("invoke", () => "done");
  assert.deepEqual(await ada.include("cap", "ada", "apply").invoke({}), ["done"]);

  // Variables, unbound names, evaluation.
  const board = ada.step("cap").step("ada").step("board");
  await board.step("status").bind("idle");
  assert.equal(await board.step("status").get(), "idle");
  assert.equal(await board.step("status").set("busy"), "busy");
  await refused(() => board.step("nothing").get(), "unbound");
  assert.deepEqual(await ada.eval({ now: ref("ada", "board", "status"), n: [1, -2] }), [{ now: "busy", n: [1, -2] }]);
  await refused(() => ada.eval(ref("ada", "nowhere")), "unbound");

  // A capability served on one connection and invoked from another; evaluation continues with its answer.
  await board.step("clock").serve(async (args, caller) => ({ by: caller.login, tick: 41 }));
  const other = await login(55443, "ada", env.GRAPHLANG_PASSWORD);
  assert.deepEqual(await other.step("cap").step("ada").step("board").step("clock").read({}), [{ by: "ada", tick: 41 }]);
  assert.deepEqual(await other.eval([ref("ada", "board", "clock"), ref("ada", "board", "status")]), [[{ by: "ada", tick: 41 }, "busy"]]);

  // Following changes.
  const seen: any[] = [];
  const watch = await board.watch((e) => seen.push(e));
  await other.step("cap").step("ada").step("board").step("status").set("ready");
  await sleep(300);
  assert.equal(seen.at(-1).fact.value, "ready");
  await watch.cancel();

  // A pool.
  const pool = ada.step("cap").step("ada").step("credits");
  await pool.bind({ balance: 5 }, { pool: true });
  const lease = await pool.reserve(3);
  await refused(() => pool.reserve(3), "insufficient");
  assert.deepEqual(await pool.consume(lease), { balance: 2, held: 0, spent: 3 });
  await refused(() => pool.consume(lease), "unknown_lease");

  // Signed delegation, with keys and signatures made here.
  const k1 = await Key.generate(), k2 = await Key.generate();
  const chain = await ada.delegate(k1.public, [{ path: ["cap", "ada", "board", "**"] }, { path: ["cap", "eval"] }], 3600);
  const bot = signed(55443, chain, k1);
  assert.equal(await bot.step("cap").step("ada").step("board").step("status").get(), "ready");
  assert.deepEqual(await bot.eval(ref("ada", "board", "status")), ["ready"]);
  await refused(() => bot.eval(ref("ada", "credits")), "unbound");
  await refused(() => bot.step("store").step("public").read({}), "forbidden");
  await refused(() => signed(55443, chain, k2).step("cap").step("ada").step("board").step("status").get(), "bad_signature");
  const onward = await new Signed(chain, k1).extend(k2.public, [{ path: ["cap", "ada", "board", "status"], verbs: ["goal"] }]);
  const sub = signed(55443, onward, k2);
  assert.equal(await sub.step("cap").step("ada").step("board").step("status").get(), "ready");
  await refused(() => sub.step("cap").step("ada").step("board").step("clock").read({}), "forbidden");
  await ada.revokeStep(chain.steps[0].id);
  await refused(() => sub.step("cap").step("ada").step("board").step("status").get(), "forbidden");

  // A signed chain over the WebSocket too.
  const again = await ada.delegate(k1.public, [{ path: ["cap", "session"] }], 60);
  assert.equal((await signed("ws://127.0.0.1:55443", again, k1).session()).login, "ada");
  for (const h of [ada, other, bot, sub, web]) h.close();
  console.log("typescript driver tests passed");
} finally {
  server.kill();
}
