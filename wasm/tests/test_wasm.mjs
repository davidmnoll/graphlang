// Checks the WebAssembly evaluator against the native one, case by case.
// Run: (cd server && lake env lean --run ../wasm/tests/Native.lean ../wasm/tests/cases.jsonl) > expected.txt
//      node wasm/tests/test_wasm.mjs expected.txt
import { readFileSync } from 'node:fs'
import { load } from '../graphlang-wasm.mjs'

// one request per line, passed as text so large integers stay exact
const cases = readFileSync(new URL('./cases.jsonl', import.meta.url), 'utf8').trimEnd().split('\n')
const expected = readFileSync(process.argv[2], 'utf8').trimEnd().split('\n')
if (expected.length !== cases.length) throw new Error('expected one native answer per case')
const graphlang = await load()
let failed = 0
cases.forEach((c, i) => {
  const got = graphlang.call(c)
  if (got !== expected[i]) {
    failed++
    console.error(`case ${i}: ${c}\n  native ${expected[i]}\n  wasm   ${got}`)
  }
})
// many calls, to see that memory is handed back
for (let i = 0; i < 20000; i++) graphlang.call(cases[4])
const answer = graphlang.eval({ term: { ref: ['x'] }, bound: [{ path: ['x'], value: 3 }] })
if (JSON.stringify(answer) !== '{"unbound":[],"values":[3]}') { failed++; console.error('eval:', JSON.stringify(answer)) }
if (failed) { console.error(`${failed} failed`); process.exit(1) }
console.log(`wasm tests passed (${cases.length} cases match the native evaluator)`)
