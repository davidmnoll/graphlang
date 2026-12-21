import {Key, Refused, signed} from "./driver.js";

// This store belongs to the page. Only an incoming query crosses the socket.
export class Inputs {
  #store;
  constructor(store) { this.#store = store; }
  put(name, value) { return this.#store.store({op:"put", name, value}); }
  delete(name) { return this.#store.store({op:"delete", name}); }
  subscribe(fn) { return this.#store.subscribe(fn); }

  read({language, name, prefix = "", after, limit} = {}) {
    if (language === "pointer" && typeof name === "string" && name)
      return this.#store.store({op:"pointer", name});
    if (language === "pointers" && typeof prefix === "string")
      return this.#store.store({op:"pointers", prefix, after, limit});
    throw new Refused("invalid_query");
  }
}

// Subscribe first. Collapse changes during a read and discard superseded replies.
async function watch(node, scopes, inputs, run, localChange, remoteChange, onResult, onError) {
  let revision = 0, running = false, closed = false;
  async function refresh() {
    if (closed) return;
    revision++;
    if (running) return;
    running = true;
    try {
      while (!closed) {
        const current = revision;
        let result;
        try { result = await run(); }
        catch (error) {
          if (current !== revision) continue;
          if (!closed) onError(error);
          break;
        }
        if (current !== revision) continue;
        if (!closed) onResult(result);
        if (current === revision) break;
      }
    } finally { running = false; }
  }
  const subscriptions = [];
  let ready = false;
  const stop = inputs.subscribe(event => { if (ready && localChange(event)) refresh(); });
  async function close() {
    closed = true;
    stop();
    await Promise.all(subscriptions.map(s => s.cancel()));
  }
  try {
    for (const scope of new Set(scopes)) {
      subscriptions.push(await node.include("store", scope).subscribe(event => {
        if (ready && remoteChange(event)) refresh();
      }));
    }
    ready = true;
    refresh();
    return close;
  } catch (error) {
    await close();
    throw error;
  }
}

export function watchLookup(node, inputs, plan, onResult, onError) {
  const {scope, name} = plan["Lookup.mk"];
  return watch(node, [scope], inputs, () => node.lookup(plan), event => event.name === name,
    event => !event?.names?.length || event.names.includes(inputs.read({language:"pointer", name}).target?.value),
    onResult, onError);
}

// All native stores supply notifications. This tab supplies local input changes.
export async function watchQuery(node, inputs, request, onResult, onError) {
  const paths = Object.values(request.modules);
  const scopes = paths.filter(p => p[0] === "store").map(p => p[1]);
  const store = node.include("store", scopes[0]);
  const [{plan}] = await store.query({...request, mode:"explain"});
  const reads = plan.filter(s => s.request).map(s => s.request);
  const affectsInput = ({name}) => reads.some(r => r.language === "pointer"
    ? name === r.name : name.startsWith(r.prefix));
  return watch(node, scopes, inputs, async () => (await store.query(request))[0],
    affectsInput, () => true, onResult, onError);
}

export async function attach(inputs, authorize, onQuery) {
  const key = await Key.generate();
  const {port, chain} = await authorize(key.public);
  const node = signed("ws://127.0.0.1:" + port, chain, key);
  const local = node.include("cap", "local", "browser", "inputs");
  await local.serve("query", (query, caller) => {
    const answer = inputs.read(query);
    onQuery(caller, answer);
    return answer;
  });
  return node;
}
