import {Key, Refused, signed} from "./driver.js";

// This store belongs to the page. Only an incoming query crosses the socket.
export class Inputs {
  #entries = new Map();
  #id = crypto.randomUUID();

  put(name, value) {
    if (!name) throw new Error("Enter a name");
    this.#entries.set(name, value);
    this.#id = crypto.randomUUID();
  }

  read({language, prefix = ""} = {}) {
    if (language !== "pointers" || typeof prefix !== "string")
      throw new Refused("invalid_query");
    const pointers = [...this.#entries].filter(([name]) => name.startsWith(prefix))
      .map(([name, value]) => ({name, target: {value, layout: null}}));
    return {id: this.#id, pointers};
  }
}

export async function attach(inputs, authorize, onQuery) {
  const key = await Key.generate();
  const {port, chain} = await authorize(key.public);
  const node = signed("ws://127.0.0.1:" + port, chain, key);
  const local = node.step("cap").step("local").step("browser").step("inputs");
  await local.serve((query, caller) => {
    const answer = inputs.read(query);
    onQuery(caller, answer);
    return answer;
  }, {mode: "persistent"});
  return node;
}
