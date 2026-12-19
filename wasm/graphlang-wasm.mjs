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
  const call = (text) => {
    const input = module.stringToNewUTF8(text)
    const output = module._graphlang_call(input)
    module._free(input)
    const answer = module.UTF8ToString(output)
    module._free(output)
    return answer
  }
  return {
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
