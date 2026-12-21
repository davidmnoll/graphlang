// The evaluator, compiled to WebAssembly. Works in Node and in a page.
//
//   import { load } from './graphlang-wasm.mjs'
//   const graphlang = await load()
//   graphlang.eval({ term: { ref: ['x'] }, bound: [{ path: ['x'], value: 3 }] })
//   // → { values: [3], unbound: [] }
import create from './dist/graphlang.mjs'

export async function load(options = {}) {
  const module = await create(options)
  if (module._graphlang_start() !== 0) throw new Error('graphlang: the evaluator did not start')
  const invoke = (fn, text) => {
    const input = module.stringToNewUTF8(text)
    const output = fn(input)
    module._free(input)
    const answer = module.UTF8ToString(output)
    module._free(output)
    return answer
  }
  const call = text => invoke(module._graphlang_call, text)
  const listeners = new Set()
  function store(request) {
    const answer = JSON.parse(invoke(module._graphlang_store, JSON.stringify(request)))
    if (answer.error !== undefined) throw new Error(answer.error)
    if (request.op === 'put' || request.op === 'delete') {
      for (const listener of [...listeners]) listener(answer)
    }
    return answer
  }
  return {
    store,
    subscribe(listener) {
      listeners.add(listener)
      return () => listeners.delete(listener)
    },
    /** Takes and returns JSON text. */
    call,
    /** `{term, bound?, fuel?}` → `{values, unbound}`; throws on a malformed request. */
    eval(request) {
      const answer = JSON.parse(call(JSON.stringify(request)))
      if (answer.error !== undefined) throw new Error(answer.error)
      return answer
    },
  }
}
