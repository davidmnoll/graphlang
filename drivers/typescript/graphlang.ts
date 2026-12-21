// graphlang driver for TypeScript (Node).
//
// One kind of handle, as in docs/protocol.md section 9: a position and the grant that
// reached it. Requests are issued only through handles.
//
//   const node = await login(port, "ada", password);
//   const rows = await node.step("store").step("notes").read({ language: "type", spec });
//   await node.step("cap").step("ada").step("echo").serve(async (args, caller) => args);
//
// No dependencies. Hashing and Ed25519 use WebCrypto, so this runs in Node and in browsers.
// Keys and signatures are in OpenSSH's formats. A number is a TCP port (Node only); a
// `ws://` or `wss://` address is a WebSocket (Node and browsers).

export type Json = null | boolean | number | string | Json[] | { [key: string]: Json };

type Bytes = Uint8Array<ArrayBuffer>;
const utf8 = (text: string): Bytes => new TextEncoder().encode(text) as Bytes;
const concat = (...parts: Uint8Array[]): Bytes => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out as Bytes;
};
const hex = (bytes: Uint8Array) => Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
const base64 = (bytes: Uint8Array) => btoa(Array.from(bytes, (b) => String.fromCharCode(b)).join(""));
const digest = async (algorithm: string, data: Bytes) => new Uint8Array(await crypto.subtle.digest(algorithm, data)) as Bytes;
const sha256 = async (data: Bytes) => hex(await digest("SHA-256", data));
/** The head of a chain nothing has been written to: the hash of nothing. */
export const GENESIS = "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

const byCodePoint = (a: string, b: string) => {
  const x = Array.from(a), y = Array.from(b);
  for (let i = 0; i < Math.min(x.length, y.length); i++) {
    const d = x[i].codePointAt(0)! - y[i].codePointAt(0)!;
    if (d !== 0) return d;
  }
  return x.length - y.length;
};

/** The form that is hashed. Matches the instance's `canonical`. */
export function canonical(value: Json): string {
  if (value === null || typeof value === "boolean") return String(value);
  if (typeof value === "number") {
    if (!Number.isInteger(value)) throw new Error("fractional numbers have no canonical form yet");
    return String(value);
  }
  if (typeof value === "string") return JSON.stringify(value);
  if (Array.isArray(value)) return "[" + value.map(canonical).join(",") + "]";
  return "{" + Object.keys(value).sort(byCodePoint)
    .map((k) => JSON.stringify(k) + ":" + canonical(value[k])).join(",") + "}";
}

export async function messageHash(path: string[], verb: string, body: Json, prev: string, auth: Json): Promise<string> {
  return "sha256:" + await sha256(utf8(canonical({ v: 0, path, verb, body, prev, auth })));
}

export class Refused extends Error {
  reason: string;
  detail: Json;
  constructor(reason: string, detail: Json = null) {
    super(detail === null ? reason : `${reason}: ${JSON.stringify(detail)}`);
    this.reason = reason;
    this.detail = detail;
  }
}

/** A message that changes something was already delivered on an earlier connection. */
export class Duplicate extends Error {}

// -- keys and signatures, in OpenSSH's formats ------------------------------------------

const u32 = (n: number): Bytes => new Uint8Array([n >>> 24, n >>> 16, n >>> 8, n].map((x) => x & 255)) as Bytes;
const sshString = (b: Uint8Array | string) => { const x = typeof b === "string" ? utf8(b) : b; return concat(u32(x.length), x); };

export class Key {
  readonly public: string;
  private readonly blob: Bytes;
  private readonly secret: CryptoKey;
  private constructor(secret: CryptoKey, raw: Bytes) {
    this.secret = secret;
    this.blob = concat(sshString("ssh-ed25519"), sshString(raw));
    this.public = "ssh-ed25519 " + base64(this.blob);
  }
  static async generate(): Promise<Key> {
    const pair = await crypto.subtle.generateKey("Ed25519", true, ["sign", "verify"]) as CryptoKeyPair;
    return new Key(pair.privateKey, new Uint8Array(await crypto.subtle.exportKey("raw", pair.publicKey)) as Bytes);
  }
  /** An SSHSIG signature of `data` in `namespace`, as `ssh-keygen -Y sign` writes it. */
  async sign(namespace: string, data: Bytes): Promise<string> {
    const signed = concat(utf8("SSHSIG"), sshString(namespace), sshString(""), sshString("sha512"), sshString(await digest("SHA-512", data)));
    const signature = new Uint8Array(await crypto.subtle.sign("Ed25519", this.secret, signed));
    const blob = concat(utf8("SSHSIG"), u32(1), sshString(this.blob), sshString(namespace), sshString(""),
      sshString("sha512"), sshString(concat(sshString("ssh-ed25519"), sshString(signature))));
    const lines = base64(blob).match(/.{1,70}/g)!;
    return "-----BEGIN SSH SIGNATURE-----\n" + lines.join("\n") + "\n-----END SSH SIGNATURE-----\n";
  }
}

export type Caveat = { path: string[]; verbs?: string[] };
type Step = { id: string; to: string; caveats: Caveat[]; expires?: number; sig: string };
export type Chain = { root: string; steps: Step[] };

const stepBytes = (root: string, prev: string, step: Omit<Step, "sig">) =>
  utf8(canonical({ root, prev, id: step.id, to: step.to, caveats: step.caveats as unknown as Json, expires: step.expires ?? null }));

/** A delegation chain and the key it was delegated to. Messages sent with it are signed. */
export class Signed {
  readonly token: Chain;
  readonly key: Key;
  constructor(token: Chain, key: Key) { this.token = token; this.key = key; }
  /** Delegate onward, asking nobody: a longer chain that can do only what `caveats` leaves. */
  async extend(toPublic: string, caveats: Caveat[], expires?: number): Promise<Chain> {
    let prev = "";
    for (const step of this.token.steps) prev = "sha256:" + await sha256(stepBytes(this.token.root, prev, step));
    const id = hex(crypto.getRandomValues(new Uint8Array(16)));
    const step: Omit<Step, "sig"> = { id, to: toPublic, caveats, ...(expires === undefined ? {} : { expires }) };
    const sig = await this.key.sign("graphlang-delegation", stepBytes(this.token.root, prev, step));
    return { root: this.token.root, steps: [...this.token.steps, { ...step, sig }] };
  }
}

export type Auth = string | null | Signed;
const wire = (auth: Auth): Json => (auth instanceof Signed ? (auth.token as unknown as Json) : auth);
const authKey = (auth: Auth) => (auth instanceof Signed ? canonical(auth.token as unknown as Json) : String(auth));

// -- the connection ---------------------------------------------------------------------

type Envelope = { v: number; path: string[]; verb: string; body: any; prev: string; auth: Json; sig?: string };

/** Frames in, frames out. TCP here; a WebSocket would implement the same three things. */
export interface Transport {
  send(envelope: Envelope): void;
  close(): void;
  onFrame: (envelope: Envelope) => void;
  onClose: () => void;
}

class TcpTransport implements Transport {
  onFrame: (e: Envelope) => void = () => {};
  onClose: () => void = () => {};
  private pending: Bytes = new Uint8Array(0) as Bytes;
  private socket: any;
  private constructor(socket: any) {
    this.socket = socket;
    socket.on("data", (chunk: Uint8Array) => {
      this.pending = concat(this.pending, chunk);
      while (this.pending.length >= 4) {
        const n = new DataView(this.pending.buffer, this.pending.byteOffset).getUint32(0);
        if (this.pending.length < 4 + n) break;
        const frame = new TextDecoder().decode(this.pending.subarray(4, 4 + n));
        this.pending = this.pending.slice(4 + n) as Bytes;
        this.onFrame(JSON.parse(frame));
      }
    });
    socket.on("close", () => this.onClose());
    socket.on("error", () => {});
  }
  static async open(port: number, host: string): Promise<TcpTransport> {
    const net = await import("node:net");
    return new Promise((resolve, reject) => {
      const socket = net.connect(port, host);
      socket.once("connect", () => resolve(new TcpTransport(socket)));
      socket.once("error", reject);
    });
  }
  send(envelope: Envelope) {
    const data = utf8(JSON.stringify(envelope));
    this.socket.write(concat(u32(data.length), data));
  }
  close() { this.socket.destroy(); }
}

/** One envelope per text message. The only transport a browser has. */
class WebSocketTransport implements Transport {
  onFrame: (e: Envelope) => void = () => {};
  onClose: () => void = () => {};
  private socket: WebSocket;
  private constructor(socket: WebSocket) {
    this.socket = socket;
    socket.onmessage = (event) => this.onFrame(JSON.parse(event.data as string));
    socket.onclose = () => this.onClose();
  }
  static open(url: string): Promise<WebSocketTransport> {
    return new Promise((resolve, reject) => {
      const socket = new WebSocket(url);
      socket.onopen = () => resolve(new WebSocketTransport(socket));
      socket.onerror = () => reject(new Error(`could not connect to ${url}`));
    });
  }
  send(envelope: Envelope) { this.socket.send(JSON.stringify(envelope)); }
  close() { this.socket.close(); }
}

/** Where an instance is: a TCP port on this machine, or a WebSocket address. */
export type Where = number | string;

type Waiter = { push: (e: Envelope | null) => void };
export type Handler = (args: any, caller: { id: string; login: string }) => any;

export class Subscription {
  goal = "";
  private connection: Connection;
  readonly path: string[];
  readonly auth: Auth;
  readonly callback: (event: any) => void;
  cursor?: string;
  constructor(connection: Connection, path: string[], auth: Auth, callback: (event: any) => void, cursor?: string) {
    this.connection = connection; this.path = path; this.auth = auth; this.callback = callback; this.cursor = cursor;
  }
  cancel() { return this.connection.cancel(this); }
}

const READS = ["store", "node"];
const REPEATABLE = ["cap/login", "cap/session"];
const NOT_DELIVERED = ["unauthorized", "forbidden", "invalid_envelope", "diverged", "bad_signature", "unsigned", "expired"];
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));

export class Connection {
  private transport: Transport | null = null;
  private opening: Promise<Transport> | null = null;
  private heads = new Map<string, string>();
  private chains = new Map<string, Promise<unknown>>();
  private waiting = new Map<string, Waiter>();
  private subs = new Map<string, Subscription>();
  private served = new Map<string, { path: string[]; fn: Handler; stated: Json; auth: Auth }>();
  private closing = false;

  readonly where: Where;
  constructor(where: Where) { this.where = where; }

  private async open(): Promise<Transport> {
    if (this.transport) return this.transport;
    const opened: Promise<Transport> = typeof this.where === "number"
      ? TcpTransport.open(this.where, "127.0.0.1") : WebSocketTransport.open(this.where);
    this.opening ??= opened.then((t) => {
      t.onFrame = (e) => this.dispatch(e);
      t.onClose = () => this.lost(t);
      this.transport = t;
      this.opening = null;
      return t;
    }, (err) => { this.opening = null; throw err; });
    return this.opening;
  }

  close() { this.closing = true; this.transport?.close(); this.transport = null; }

  private lost(t: Transport) {
    if (this.transport === t) this.transport = null;
    for (const w of this.waiting.values()) w.push(null);
    if (!this.closing && (this.served.size || this.subs.size)) void this.recover();
  }

  /** What this connection serves and follows goes with it on the instance's side, so it
   * is declared again once the instance is reachable. */
  private async recover() {
    while (!this.closing) {
      try {
        await this.open();
        for (const s of this.served.values()) await this.send(["manifest", ...s.path.slice(1)], "proof", s.stated, s.auth);
        for (const sub of [...this.subs.values()]) { this.subs.delete(sub.goal); await this.subscribe(sub); }
        return;
      } catch { await sleep(1000); }
    }
  }

  private dispatch(env: Envelope) {
    const kind = env.path[0];
    if (kind === "cap" && env.verb === "goal") { void this.invoked(env.path, env.body); return; }
    const goal = env.body?.goal;
    const waiter = this.waiting.get(goal);
    if (waiter) return waiter.push(env);
    const sub = this.subs.get(goal);
    if (!sub) return;
    if (kind === "answer") { sub.cursor = env.body.value?.commit ?? sub.cursor; sub.callback(env.body.value); }
    else this.subs.delete(goal);
  }

  /** One message at a time per chain. */
  private serial<T>(key: string, work: () => Promise<T>): Promise<T> {
    const next = (this.chains.get(key) ?? Promise.resolve()).then(work, work);
    this.chains.set(key, next.catch(() => {}));
    return next;
  }

  private deliver(path: string[], verb: string, body: Json, auth: Auth, firstOnly = false, timeout = 60000):
      Promise<{ goal: string; replies: Envelope[]; rest: Envelope[] }> {
    const key = path.join("\n") + "\n" + authKey(auth);
    return this.serial(key, async () => {
      for (let attempt = 0; attempt < 6; attempt++) {
        const prev = this.heads.get(key) ?? GENESIS;
        const goal = await messageHash(path, verb, body, prev, wire(auth));
        const queue: (Envelope | null)[] = [];
        let wake: (() => void) | null = null;
        this.waiting.set(goal, { push: (e) => { queue.push(e); wake?.(); } });
        let keep = false;
        try {
          const envelope: Envelope = { v: 0, path, verb, body, prev, auth: wire(auth) };
          if (auth instanceof Signed) envelope.sig = await auth.key.sign("graphlang-message", utf8(goal));
          try { (await this.open()).send(envelope); } catch { await sleep(200); continue; }
          const replies: Envelope[] = [];
          let lost = false;
          const deadline = Date.now() + timeout;
          for (;;) {
            if (!queue.length) {
              // The timer is cleared once an answer comes, so it does not keep the process alive.
              let timer: ReturnType<typeof setTimeout> | undefined;
              await Promise.race([new Promise<void>((r) => (wake = r)),
                new Promise<void>((r) => (timer = setTimeout(r, Math.max(0, deadline - Date.now()))))]);
              clearTimeout(timer);
              wake = null;
              if (!queue.length) throw new Error(`no answer on ${path.join("/")}`);
            }
            const reply = queue.shift()!;
            if (reply === null) { lost = true; break; }
            replies.push(reply);
            if (firstOnly || reply.path[0] === "end" || reply.path[0] === "refuse") break;
          }
          if (lost) { await sleep(200); continue; }
          const last = replies[replies.length - 1];
          if (last.path[0] === "refuse") {
            const { reason, detail } = last.body;
            if (reason === "diverged" && detail?.head !== prev) { this.heads.set(key, detail.head); continue; }
            if (!NOT_DELIVERED.includes(reason)) this.heads.set(key, goal);
            throw new Refused(reason, detail ?? null);
          }
          this.heads.set(key, goal);
          if (last.path[0] === "end" && last.body.duplicate) {
            if (READS.includes(path[0]) || REPEATABLE.includes(path.join("/")) ||
                (path[0] === "modules" && path[2] === "store" && ["query", "subscribe"].includes(path[1]))) continue;
            throw new Duplicate(path.join("/"));
          }
          keep = firstOnly && last.path[0] === "answer";
          return { goal, replies, rest: queue.filter((e): e is Envelope => e !== null) };
        } finally {
          if (!keep) this.waiting.delete(goal);
        }
      }
      throw new Error("could not deliver the message");
    });
  }

  /** Send one message and return its answers. */
  async send(path: string[], verb: string, body: Json, auth: Auth, timeout = 60000): Promise<any[]> {
    const { replies } = await this.deliver(path, verb, body, auth, false, timeout);
    return replies.filter((r) => r.path[0] === "answer").map((r) => r.body.value);
  }

  async *stream(path: string[], request: Record<string, Json>, auth: Auth): AsyncGenerator<Json> {
    if (!request.modules && request.language !== "lookup") throw new Error("Expected a module query");
    const {goal, replies, rest} = await this.deliver(path, "goal", {...request, stream:true, credit:0}, auth, true);
    if (!replies[0]?.body?.value?.ready) throw new Error("Expected a query cursor");
    const queue: (Envelope | null)[] = rest;
    let wake: (() => void) | undefined;
    let ended = false;
    this.waiting.set(goal, {push: e => {queue.push(e); wake?.();}});
    try {
      for (;;) {
        await this.send(path, "goal", {goal, credit:1}, auth);
        if (!queue.length) await new Promise<void>(resolve => {wake = resolve;});
        wake = undefined;
        const env = queue.shift();
        if (!env) throw new Error("Connection lost during query");
        if (env.path[0] === "answer") { yield env.body.value; continue; }
        ended = true;
        if (env.path[0] === "refuse") throw new Refused(env.body.reason, env.body.detail);
        if (!env.body.exhaustive) throw new Error("Query stopped before exhaustion");
        return;
      }
    } finally {
      this.waiting.delete(goal);
      if (!ended) {
        try { await this.send(["end", ...path.slice(2)], "proof", {goal}, auth); }
        catch (e) { if (!(e instanceof Refused)) throw e; }
      }
    }
  }

  async subscribe(sub: Subscription): Promise<Subscription> {
    const body = sub.cursor === undefined ? {} : { cursor: sub.cursor };
    const { goal, replies, rest } = await this.deliver(sub.path, "goal", body, sub.auth, true);
    sub.goal = goal;
    this.waiting.delete(goal);
    this.subs.set(goal, sub);
    for (const env of [...replies, ...rest]) if (env.path[0] === "answer") {
      sub.cursor = env.body.value?.commit ?? sub.cursor;
      sub.callback(env.body.value);
    }
    return sub;
  }

  async cancel(sub: Subscription) {
    if (!this.subs.delete(sub.goal)) return;
    const path = sub.path[0] === "modules" && sub.path[1] === "subscribe"
      ? ["sub", ...sub.path.slice(3)] : sub.path;
    try { await this.send(["end", ...path], "proof", { goal: sub.goal }, sub.auth); } catch (e) { if (!(e instanceof Refused)) throw e; }
  }

  async serve(path: string[], fn: Handler, stated: Json, auth: Auth) {
    this.served.set(path.join("\n"), { path, fn, stated, auth });
    await this.send(["manifest", ...path.slice(1)], "proof", stated, auth);
  }

  unserve(path: string[]) { this.served.delete(path.join("\n")); }

  private async invoked(path: string[], body: any) {
    const entry = this.served.get(path.join("\n"));
    if (!entry) return;
    const goal = body.goal;
    try {
      const result = await entry.fn(body.args, body.from);
      const many = result && typeof result[Symbol.iterator] === "function" && typeof result.next === "function";
      for (const value of many ? result : [result]) await this.send(["answer", ...path], "proof", { goal, value: value ?? null }, entry.auth);
      await this.send(["end", ...path], "proof", { goal }, entry.auth);
    } catch (e) {
      const refusal = e instanceof Refused ? { goal, reason: e.reason, detail: e.detail } : { goal, reason: "handler_error", detail: (e as Error)?.name ?? null };
      try { await this.send(["refuse", ...path], "proof", refusal, entry.auth); } catch { /* the asker has been told */ }
    }
  }
}

/** An included endpoint always sends with the caller's original grant. */
export class Module {
  private root: Handle;
  readonly path: readonly string[];
  constructor(root: Handle, ...path: string[]) {
    if (root.path.length || !path.every(k => typeof k === "string" && k.length) ||
        !(path[0] === "store" && path.length === 2 || path[0] === "cap" && path.length >= 3))
      throw new Error("include store/<scope> or cap/<owner>/<resource...> at a root");
    this.root = root;
    this.path = Object.freeze(path);
  }
  private operation(op: string) {
    if (op !== "query" && (op === "invoke") !== (this.path[0] === "cap"))
      throw new Error("unsupported module operation");
    return this.path.reduce((h, key) => h.step(key), this.root.step("modules").step(op));
  }
  query(request: Json = null) { return this.operation("query").read(request); }
  stream(request: Record<string, Json>) {
    if (this.path[0] !== "store") throw new Error("Expected a store");
    return this.operation("query").stream(request);
  }
  commit(transaction: Json) { return this.operation("commit").read({transaction}); }
  subscribe(callback: (event: any) => void, cursor?: string) {
    return this.operation("subscribe").subscribe(callback, cursor);
  }
  invoke(request: Json = null) { return this.operation("invoke").read(request); }
  serve(operation: "query" | "invoke", fn: Handler, manifest: Record<string, Json> = {}) {
    if (this.path[0] !== "cap") throw new Error("only capabilities can serve");
    const mode = operation === "invoke" ? "linear" : "persistent";
    return this.path.reduce((h, key) => h.step(key), this.root).serve(fn, {...manifest, module: operation, mode});
  }
}

/** A position and the grant that reached it. */
export class Handle {
  private connection: Connection;
  private auth: Auth;
  readonly path: string[];
  constructor(connection: Connection, auth: Auth, path: string[] = []) { this.connection = connection; this.auth = auth; this.path = path; }
  private at(...path: string[]) { return new Handle(this.connection, this.auth, path); }
  private about() {
    if (this.path[0] !== "cap") throw new Error("capabilities live under cap/");
    return this.at("manifest", ...this.path.slice(1));
  }

  include(...path: string[]) { return new Module(this, ...path); }
  async lookup(plan: {"Lookup.mk": {source: string[], name: string, scope: string, fields: string[]}}) {
    const store = this.include("store", plan["Lookup.mk"].scope);
    return (await store.query({language: "lookup", spec: plan}))[0];
  }
  step(key: string | number) { return this.at(...this.path, String(key)); }
  stream(request: Record<string, Json>) {
    if (this.path.slice(0,3).join("/") !== "modules/query/store") throw new Error("Use an included store");
    return this.connection.stream(this.path, request, this.auth);
  }
  /** Send a goal here. Returns the answers. */
  read(body: Json = null, timeout?: number) { return this.connection.send(this.path, "goal", body, this.auth, timeout); }
  /** Send a proof here. Returns the answers. */
  write(body: Json = null, timeout?: number) { return this.connection.send(this.path, "proof", body, this.auth, timeout); }

  subscribe(callback: (event: any) => void, cursor?: string) {
    return this.connection.subscribe(new Subscription(this.connection, this.path, this.auth, callback, cursor));
  }
  watch(callback: (event: any) => void) { return this.at("sub", "manifest", ...this.path.slice(1)).subscribe(callback); }

  /** Answer invocations here with `fn(args, caller)`. A generator yields several answers. */
  serve(fn: Handler, manifest: Record<string, Json> = {}, value?: Json) {
    if (this.path[0] !== "cap") throw new Error("capabilities live under cap/");
    return this.connection.serve(this.path, fn, value === undefined ? { manifest } : { manifest, value }, this.auth);
  }
  /** Bind a variable here, with the instance as its handler. */
  bind(value: Json = null, manifest: Record<string, Json> = {}) { return this.about().write({ manifest: { ...manifest, variable: true }, value }); }
  publish(value: Json) { return this.about().write({ value }); }
  withdraw() { this.connection.unserve(this.path); return this.about().write({ tombstone: true }); }
  async inspect() { return (await this.about().read())[0]; }
  async list() { return (await this.about().read({ list: true }))[0].facts as any[]; }
  async get() { return (await this.read())[0]; }
  async set(value: Json) { return (await this.read({ set: value }))[0]; }

  async deposit(amount: number) { return (await this.read({ deposit: amount }))[0]; }
  async reserve(amount: number, seconds?: number) { return (await this.read(seconds === undefined ? { reserve: amount } : { reserve: amount, seconds }))[0]; }
  async consume(lease: { lease: string }) { return (await this.read({ consume: lease.lease }))[0]; }
  async release(lease: { lease: string }) { return (await this.read({ release: lease.lease }))[0]; }

  /** Evaluate a term among the variables this account can see. `ref(...)` refers to one. */
  async eval(term: Json, fuel?: number) { return (await this.at("cap", "eval").read(fuel === undefined ? { term } : { term, fuel }))[0].values as any[]; }
  async session() { return (await this.at("cap", "session").read())[0]; }
  async group(operation: string, args: Record<string, Json> = {}) { return (await this.at("cap", "group", operation).read(args))[0]; }
  defineRole(name: string, role: { grants?: string[]; exports?: string[]; obligations?: string[]; views?: string[] }) {
    return this.at("manifest", "role", name).write({ manifest: { variable: true },
      value: { grants: role.grants ?? [], exports: role.exports ?? [], obligations: role.obligations ?? [], views: role.views ?? [] } });
  }
  attach(scope: string, role: string, instance: string, holder: string) { return this.at("manifest", "attach", scope, role, instance, holder).write({ manifest: { variable: true }, value: {} }); }
  detach(scope: string, role: string, instance: string, holder: string) { return this.at("manifest", "attach", scope, role, instance, holder).write({ tombstone: true }); }

  /** Start a delegation chain to the key written as `toPublic`. */
  async delegate(toPublic: string, caveats: Caveat[], seconds?: number): Promise<Chain> {
    return (await this.at("cap", "delegate").read({ to: toPublic, caveats: caveats as unknown as Json, ...(seconds === undefined ? {} : { seconds }) }))[0];
  }
  revokeStep(id: string) { return this.at("revoke").write({ id }); }
  close() { this.connection.close(); }
}

export const ref = (...path: string[]): Json => ({ ref: path });

export function connect(where: Where, token: string) { return new Handle(new Connection(where), token); }
export function signed(where: Where, chain: Chain, key: Key) { return new Handle(new Connection(where), new Signed(chain, key)); }
export async function login(where: Where, name: string, password: string) {
  const connection = new Connection(where);
  const [{ token }] = await connection.send(["cap", "login"], "goal", { login: name, password }, null);
  return new Handle(connection, token);
}
