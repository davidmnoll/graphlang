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

import assert from 'node:assert/strict'
const events = []
const stop = graphlang.subscribe(event => events.push(event))
const pointer = {op:'pointer', name:'doc'}
const value = {'Document.mk':{title:'Hello', body:['a', 3]}}
graphlang.store({...pointer, op:'put', value})
assert.deepEqual(graphlang.store(pointer), {id:'1', target:{value, layout:null}})
assert.equal((await load()).store(pointer).target, null)
assert.throws(() => graphlang.store({...pointer, op:'put'}))
assert.equal(graphlang.store(pointer).id, '1')
assert.deepEqual(events, [{id:'1',name:'doc'}])
stop()
for (let i=0; i<2000; i++) graphlang.store({op:'put',name:'other',value:i})
assert.deepEqual(graphlang.store({op:'pointers',prefix:'do'}).pointers, [{name:'doc',target:{value,layout:null}}])
const page = graphlang.store({op:'pointers', limit:1})
assert.equal(page.next, 'doc')
assert.equal(page.pointers.length, 1)
const last = graphlang.store({op:'pointers', limit:1, after:page.next})
assert.equal(last.next, undefined)
assert.equal(last.pointers[0].name, 'other')
graphlang.store({...pointer, op:'delete'})
assert.equal(graphlang.store(pointer).target, null)
assert.equal(events.length, 1)
console.log('wasm pointer store tests passed')
