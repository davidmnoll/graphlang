import {Key, Refused, signed} from "./driver.js";

// This store belongs to the page. Only an incoming query crosses the socket.
export class Inputs {
  #store;
  constructor(store) { this.#store = store; }
  put(name, value) { return this.#store.store({op:"put", name, value}); }
  delete(name) { return this.#store.store({op:"delete", name}); }
  subscribe(fn) { return this.#store.subscribe(fn); }

  read({language, name, prefix = ""} = {}) {
    if (language === "pointer" && typeof name === "string" && name)
      return this.#store.store({op:"pointer", name});
    if (language === "pointers" && typeof prefix === "string")
      return this.#store.store({op:"pointers", prefix});
    throw new Refused("invalid_query");
  }
}

// Subscribe first. Collapse changes during a read and discard superseded replies.
export async function watchLookup(node, inputs, plan, onResult, onError) {
  const {scope, name} = plan["Lookup.mk"];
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
        try { result = await node.lookup(plan); }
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
  const remote = await node.include("store", scope).subscribe(event => {
    if (event?.names?.length) {
      const key = inputs.read({language:"pointer", name}).target?.value;
      if (!event.names.includes(key)) return;
    }
    refresh();
  });
  const stop = inputs.subscribe(event => { if (event.name === name) refresh(); });
  if (!revision) refresh();
  return () => { closed = true; stop(); return remote.cancel(); };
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
