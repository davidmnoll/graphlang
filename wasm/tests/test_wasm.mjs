import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load} from '../dist/graphlang-wasm.mjs'

const binary = readFileSync(new URL('../dist/graphlang.wasm',import.meta.url))
assert.deepEqual(WebAssembly.Module.imports(new WebAssembly.Module(binary)),[])
// Artificial identities allow cyclic and virtual inputs in the evaluator tests.
function memoryStore() {
  const nodes = new Map(), ids = new Map()
  return {
    make(rows) {
      const pairs = Array.from(rows, ([l,r]) => [l,r])
      pairs.sort(([a,b],[c,d]) => b < d ? -1 : b > d ? 1 : a < c ? -1 : a > c ? 1 : 0)
      const sorted = pairs.filter(([l,r],i) => !i || l !== pairs[i-1][0] || r !== pairs[i-1][1])
      const key = sorted.flat().join(' ')
      if (ids.has(key)) return ids.get(key)
      const id = crypto.randomUUID()
      nodes.set(id, Object.freeze(sorted.map(Object.freeze)))
      ids.set(key,id)
      return id
    },
    *seek(h,key) {
      const rows = this.rows(h)
      let lo = 0, hi = rows.length
      while (lo < hi) {
        const mid = Math.floor((lo+hi)/2)
        if (rows[mid][1] < key) lo = mid+1
        else hi = mid
      }
      for (let i=lo; i<rows.length && rows[i][1] === key; i++) yield [i,...rows[i]]
    },
    rows(h) {
      if (!nodes.has(h)) throw new Error('unknown node ' + h)
      return nodes.get(h)
    }
  }
}

const backing = memoryStore(), reads = []
const virtual = new Map()
const store = {...backing,rows(h) {
  reads.push(h)
  return virtual.has(h) ? virtual.get(h)() : backing.rows(h)
}}
const graph = await load({bytes:binary,store})
const {stream,first,index,record,at,apply,stdlib,resolve,lookup,call,bind,named,evaluate,capability,symbol} = graph
const evaluator = await lookup(stdlib,'eval')
const z = await index(0), u = await index(1)
const left = store.make([[u,z]]), right = store.make([[z,u]])
const all = async root => Array.fromAsync(stream(await root))
const one = async root => at(await first(await root),0)
const step = (scope,term,plan) => all(apply(evaluator,{scope,term,evaluator:plan}))
const value = async ev => at(await at(ev,0),0)
const hits = async ev => at(await at(ev,0),1)
assert.deepEqual(await step(z,z),[])
const [hit,id] = await step(u,z)
assert.equal(await value(hit),z)
assert.equal(await value(id),z)
assert.equal(await hits(id),z)
const h = await at(await hits(hit),0)
assert.equal(await at(h,1),u)
assert.equal(await at(h,2),z)
assert.equal(await at(h,3),z)
const chain = store.make([[right,left]])
const [answer] = await step(chain,z)
assert.equal(await value(answer),z)
const path = async n => at(await at(await at(await hits(answer),n),0),0)
assert.equal(await at(await path(0),2),z)
assert.equal(await at(await path(1),3),z)
assert.equal((await step(store.make([[u,u]]),z)).length,4)
assert.equal((await step(store.make([[u,left]]),store.make([[z,z],[u,z]]))).length,116)
// Change just the evaluator graph, including the rules used by premises.
const rules = await lookup(stdlib,'rules')
const full = await lookup(rules,'full'), exact = await lookup(rules,'exact')
const planFor = body => store.make([[body,z]])
const rule = async (name,child=z) => store.make([[child,await lookup(rules,name)]])
assert.deepEqual(await step(u,z,planFor(exact)),[hit])
assert.deepEqual(await step(u,z,planFor(await rule('id'))),[id])
assert.deepEqual(await step(u,z,planFor(z)),[])
assert.deepEqual(await step(chain,z,planFor(await lookup(rules,'cut'))),[answer])
const rowL = planFor(await rule('rowLeft',exact)), rowR = planFor(await rule('rowRight',exact))
const runRule = async (term,plan) => Promise.all((await step(left,term,plan)).map(value))
assert.deepEqual(await runRule(u,rowL),[left])
assert.deepEqual(await runRule(u,rowR),[right])
assert.deepEqual(await runRule(right,rowR),[])
assert.deepEqual(await runRule(right,planFor(await rule('rowRight',await rule('rowLeft',exact)))),[store.make([[z,left]])])
for(const [count,expected] of [[u,hit],[z,id]]) {
  const policy = store.make([[count,left]])
  assert.deepEqual(await step(u,z,store.make([[full,policy]])),[expected])
}
const base = await call('commit',{state:u})
const tip = await call('commit',{state:left,previous:base})
assert.equal(await call('state',tip),left)
assert.equal(await call('parents',tip),base)
assert.equal(await call('ancestor',{tip,base}),u)
assert.equal(await call('value',await call('eval',{scope:u,term:z})),z)
assert.equal(await call('hits',await at(hit,0)),await hits(hit))
const good = {base:z,local:left,incoming:right}
assert.equal(await call('merge',good),store.make([[u,z],[z,u]]))
assert.equal((await Array.fromAsync(evaluate(await lookup(stdlib,'changes'),good))).length,2)
assert.equal(await call('merge',{base:left,local:left,incoming:z}),z)
await assert.rejects(call('merge',{base:z,local:left,incoming:u}),/Unresolved/)
const commit = await lookup(stdlib,'commit')
const a = await bind(z,'save',commit)
const b = await bind(z,'save',await lookup(stdlib,'state'))
assert.equal(await bind(a,'save',commit),a)
assert.equal(await call('save',{state:u},{scope:a}),base)
assert.equal(await call('save',base,{scope:b}),u)
await assert.rejects(bind(a,'save',u),/already bound/)
await assert.rejects(lookup(z,'save'),/Missing binding/)
const alias = await symbol('save')
await assert.rejects(lookup(store.make([[z,alias],[u,alias]]),'save'),/Ambiguous/)
const unicode = await named({'Δ':u,'δ':z})
assert.equal(await lookup(unicode,'Δ'),u)
assert.equal(await lookup(unicode,'δ'),z)
const cap = await symbol('custom')
const external = await capability(cap)
const scope = await bind(z,'custom',external)
await assert.rejects(call('custom',u,{scope}),/No handler in scope/)
assert.equal(await call('custom',u,{scope,handlers:new Map([[cap,async input=>input]])}),u)
await assert.rejects(call('custom',u,{scope}),/No handler in scope/)
assert.equal(await call('eval',{scope:z,term:z}),undefined)
console.log('Passed scoped graph aliases, callable exports and handler isolation')
const within = async name => ({scope:await lookup(stdlib,name)})
const nat = await within('nat'), list = await within('list')
const zero = await lookup(nat.scope,'zero')
assert.equal(zero,z)
assert.equal(await call('pred',zero,nat),undefined)
const bitsOf = async n => {
  const bits = []
  for (n=BigInt(n); n!==0n && n!==-1n; n>>=1n) bits.push(n&1n ? u : z)
  return record(...bits)
}
const integer = await within('int')
const signed = async n => record(await bitsOf(n),n<0 ? u : z)
{
  const data = await within('data')
  const seen = new Set()
  for (const [type,value] of [['string',z],['list',z],['int',await signed(0)]]) {
    const row = await call(type,{value},data)
    const kind = await lookup((await within(type)).scope,'type')
    assert.deepEqual(store.rows(row),[[kind,value]])
    assert.equal(await call('kind',row,data),kind)
    assert.equal(await call('payload',row,data),value)
    seen.add(row)
  }
  const ctor = await call('constructor',{value:await symbol('string')},data)
  const instance = store.make([[ctor,z]])
  assert.equal(await call('kind',instance,data),ctor)
  assert.equal(await call('payload',ctor,data),await symbol('string'))
  seen.add(instance)
  assert.equal(seen.size,4)
  const last = await record(u,z)
  const root = await named({height:u,pages:await record(crypto.randomUUID(),last)})
  const value = await call('page',{root,path:await record(u)},data)
  assert.equal(value,last)
  assert.equal(await call('at',{value,index:u},list),z)
  console.log('Passed constructor-left values and direct page selection')
}
assert.equal(await lookup(nat.scope,'one'),await bitsOf(1))
assert.equal(await lookup(integer.scope,'minusOne'),await signed(-1))
assert.equal(await lookup(integer.scope,'zero'),await signed(0))
for (const n of [0,1,2,3,4,7,8,1000000,2n**70n-1n]) {
  const bits = await bitsOf(n)
  const next = await call('succ',{value:bits},nat)
  assert.equal(next,await bitsOf(BigInt(n)+1n))
  assert.equal(await call('pred',next,nat),bits)
  assert.equal(await call('fromNat',bits,integer),await signed(n))
}
assert.equal(store.rows(await bitsOf(1000000)).length,20)
for (const n of [-1000000,-9,-8,-3,-2,-1,0,1,2,3,7,8,1000000]) {
  const bits = await bitsOf(n), extension = n<0 ? u : z
  const value = await call('make',{bits,extension},integer)
  assert.equal(value,await signed(n))
  assert.equal(await call('bits',value,integer),bits)
  assert.equal(await call('extension',value,integer),extension)
  assert.equal(await call('head',value,integer),n&1 ? u : z)
  assert.equal(await call('succ',{value},integer),await signed(n+1))
  assert.equal(await call('pred',value,integer),await signed(n-1))
  for (const i of [0,1,25]) assert.equal(await call('bitAt',{value,index:await index(i)},integer),(n>>i)&1 ? u : z)
}
for (const invalid of [await record(z),await record(left),store.make([[u,u]]),store.make([[u,z],[z,z]])])
  await assert.rejects(call('succ',{value:invalid},nat),/Unresolved/)
await assert.rejects(call('make',{bits:await record(u),extension:u},integer),/Unresolved/)
assert.equal(await call('make',{bits:z,extension:left},integer),undefined)
assert.equal(await call('converse',await call('converse',unicode)),unicode)
const nil = await lookup(list.scope,'nil')
const single = await call('cons',{head:z,tail:nil},list)
const repeated = await call('cons',{head:z,tail:single},list)
assert.equal(single,await record(z))
assert.equal(repeated,await record(z,z))
assert.equal(await call('at',{value:repeated,index:u},list),z)
assert.equal(await call('at',{value:repeated,index:await index(2)},list),undefined)
assert.equal(await call('cons',{head:left,tail:repeated},list),await record(left,z,z))
assert.equal(await call('tail',nil,list),undefined)
assert.equal(await call('head',nil,list),undefined)
assert.equal(await call('head',repeated,list),z)
assert.equal(await call('tail',repeated,list),single)
assert.equal(await call('tail',single,list),nil)
// Replace the transition and final projection while retaining the successor's
// input layout and handler. This makes it drop the first item instead.
const [[succConfig,scanCap]] = store.rows(await lookup(nat.scope,'succ'))
const [[tailConfig,tailCap]] = store.rows(await lookup(list.scope,'tail'))
assert.equal(scanCap,tailCap)
const replacements = new Map(store.rows(tailConfig).map(([v,k])=>[k,v]))
const changedScan = store.make(store.rows(succConfig).map(([v,k]) => [replacements.get(k) ?? v,k]))
assert.equal(await one(apply(store.make([[changedScan,scanCap]]),{value:await record(left,u,z)})),await record(u,z))
const product = await within('product'), sum = await within('sum'), option = await within('option')
assert.equal(await call('pair',{first:z,second:single},product),await record(z,single))
const some = await call('some',{value:z},option)
assert.equal(await call('unwrap',some,option),z)
assert.equal(await call('unwrap',await lookup(option.scope,'none'),option),undefined)
assert.equal(await call('left',{value:z},sum),some)
assert.equal(await call('fromRight',some,sum),undefined)
const bool = await within('bool')
const branches = await call('branches',{whenFalse:left,whenTrue:right},bool)
for (const [key,expected] of [['false',left],['true',right]]) {
  const choice = await lookup(bool.scope,key)
  const witness = await call('select',{scope:branches,term:choice},bool)
  assert.equal(await call('value',witness),expected)
}
const string = await within('string')
assert.equal(await graph.text(''),await lookup(string.scope,'empty'))
assert.equal(await graph.text('Δ'),await symbol('Δ'))
const text = await graph.text('\0Δ')
const byte = await within('byte')
const octet = b => record(...Array.from({length:8},(_,i)=>b&(1<<i) ? u : z))
assert.equal(await lookup(byte.scope,'zero'),await octet(0))
assert.equal(await call('head',text,string),await octet(0))
assert.equal(await call('firstByte',text,string),await octet(0))
assert.equal(text,await record(await octet(0),await octet(0xce),await octet(0x94)))
assert.equal(await call('head',await octet(0x81),byte),u)
assert.equal(await call('head',await octet(0x80),byte),z)
const secondByte = await call('byteAt',{scope:text,term:u},string)
assert.equal(await call('value',secondByte),await call('firstByte',await symbol('Δ'),string))
// The provider knows a single slot and cannot traverse the sequence.
{
  const seq = crypto.randomUUID(), slot = await index(97), seek = store.seek
  const element = await octet(0x94)
  let expected = slot, item = element, count = 0
  virtual.set(seq,()=>assert.fail('enumerated a keyed sequence'))
  store.seek = function* (h,k) {
    if (h!==seq) return yield* seek.call(this,h,k)
    assert.equal(k,expected,'read an unrelated position')
    count++
    if (item!==undefined) yield [0,item,k]
  }
  try {
    assert.equal(await call('at',{value:seq,index:slot},list),element)
    const seen = []
    await graph.query('byteAt',{scope:seq,term:slot},async w=>{ seen.push(await call('value',w)) },string)
    assert.deepEqual(seen,[element])
    item = z
    const value = await record(seq,u)
    assert.equal(await call('bitAt',{value,index:slot},integer),z)
    item = undefined
    assert.equal(await call('bitAt',{value,index:slot},integer),u)
    expected = await index(7)
    item = u
    assert.equal(await call('at',{value:seq,index:expected},byte),u)
    assert.equal(count,5)
    delete store.seek
    await assert.rejects(at(seq,7),/store.seek/)
  } finally { store.seek = seek; virtual.delete(seq) }
}
const task = await within('task')
const request = await call('request',{context:u,goal:z},task)
assert.equal(await call('run',request,task),await call('eval',{scope:u,term:z}))
const {query} = graph
const edge = (value,key) => store.make([[value,key]])
const taskView = await within('taskOutline')
const parentKey = await symbol('parent'), leafKey = await symbol('leaf')
const leaf = await named({title:await graph.text('Buy tea'),rank:await graph.text('a'),children:z})
const parent = await named({title:await graph.text('Shop'),children:edge(leaf,leafKey)})
const tree = await named({children:edge(parent,parentKey)})
const levels = []
async function expand(node) {
  await query('rows',node,async answer => {
    const child = await lookup(answer,'value')
    const key = await lookup(answer,'key')
    const proof = await lookup(answer,'witness')
    const relation = await lookup(node,'children')
    assert.equal(proof,await call('lookup',{scope:relation,term:key}))
    const hit = await call('first',await call('hits',proof),await within('record'))
    assert.equal(await call('environment',hit),relation)
    assert.equal(await call('slot',hit),key)
    assert.equal(await call('activation',hit),z)
    assert.equal(await call('row',hit),z)
    const view = await call('describe',child,taskView)
    assert.equal(await lookup(view,'label'),await lookup(child,'title'))
    levels.push(child)
    await expand(child)
  },taskView)
}
await expand(tree)
{
  const ref = await within('reference')
  const meta = {previous:tip,other:base,state:left,author:u,message:right,base}
  const version = await call('commit',meta,ref)
  assert.equal(await call('details',version,ref),await named(meta))
  assert.equal(await call('details',base,ref),await named({state:u}))
  for (const [field,v] of Object.entries(meta)) assert.equal(await call(field,version,ref),v)
  assert.equal(await call('author',base,ref),undefined)
  await assert.rejects(call('publish',meta,ref),/No handler/)
  let head = tip
  store.publish = async (name,expected,next)=>{
    assert.equal(name,'outline')
    if (head !== expected) return false
    head = next
    return true
  }
  const publication = await graph.reference('outline')
  assert.equal(await call('publish',meta,publication),version)
  assert.equal(await call('publish',meta,publication),undefined)
  await assert.rejects(call('publish',{previous:version},publication),/Unresolved/)
  delete store.publish
  assert.equal(head,version)
}
{
  const prefix = await within('prefix')
  const put = (root,path,value) => call('put',{root,path,value},prefix)
  const get = (root,path) => call('get',{root,path},prefix)
  const drop = (root,path) => call('remove',{root,path},prefix)
  const [stem,june,july,other] = await Promise.all(['Δ/','Δ/june','Δ/july','unrelated'].map(symbol))
  const trie = await put(await put(await put(await put(z,stem,z),june,left),july,u),other,right)
  assert.equal(await get(trie,stem),z)
  assert.equal(await get(trie,june),left)
  assert.equal(await get(await put(trie,june,right),june),right)
  await assert.rejects(call('put',{root:trie,path:stem},prefix),/Unresolved/)
  const entries = new Map()
  const unrelated = await call('firstByte',other,string)
  const unrelatedChild = await call('value',await call('lookup',{scope:await lookup(trie,'edges'),term:unrelated}))
  const oldSeek = store.seek
  store.seek = function(h,key) {
    assert.notEqual(h,unrelatedChild,'opened unrelated subtree')
    return oldSeek.call(this,h,key)
  }
  const start = reads.length
  await query('under',{root:trie,path:await symbol('Δ/ju')},async item=>{
    entries.set(await lookup(item,'key'),await lookup(item,'value'))
  },prefix)
  store.seek = oldSeek
  assert.ok(!reads.slice(start).includes(unrelatedChild))
  assert.deepEqual(entries,new Map([[june,left],[july,u]]))
  assert.equal(await query('under',{root:trie,path:stem},()=>false,prefix),false)
  const pruned = await drop(trie,stem)
  assert.equal(await get(pruned,stem),undefined)
  assert.equal(await get(pruned,july),u)
  assert.equal(await drop(await drop(pruned,june),july),await put(z,other,right))
  assert.equal(await get(await put(z,z,u),z),u)
  assert.equal(await get(await put(z,await record(z,left),u),await record(z,left)),u)
}
{
  const path = await record(parentKey,leafKey)
  assert.equal(await call('atPath',{root:tree,path},taskView),leaf)
  assert.equal(await call('atPath',{root:tree,path:z},taskView),tree)
  assert.equal(await call('atPath',{root:tree,path:await record(leafKey)},taskView),undefined)
  const revised = await named({title:await symbol('Buy coffee'),children:z})
  const root = await call('changeAt',{root:tree,path,before:leaf,after:revised},taskView)
  assert.equal(root,await named({children:edge(await named({title:await symbol('Shop'),
    children:edge(revised,leafKey)}),parentKey)}))
  assert.equal(await call('atPath',{root,path},taskView),revised)
  await assert.rejects(call('changeAt',{root,path,before:leaf,after:z},taskView),/Unresolved/)
  const blank = await call('changeAt',{root,path,before:revised,after:z},taskView)
  assert.equal(await call('atPath',{root:blank,path},taskView),z)
  assert.equal(await call('changeAt',{root,path:z,before:root,after:tree},taskView),tree)
  const manual = await lookup(taskView.scope,'manual')
  const requestFor = context => call('request',{context,goal:leafKey,evaluator:manual},task)
  const open = await named({request:await requestFor(z)})
  const closed = await named({request:await requestFor(edge(left,leafKey))})
  assert.equal(await call('completed',open,taskView),undefined)
  const proof = await call('completed',closed,taskView)
  assert.equal(await call('value',proof),left)
  assert.notEqual(await call('hits',proof),z)
  assert.equal(await call('completed',leaf,taskView),undefined)
  const under = children => named({children})
  const level = async (a,b) => under(store.make([[a,leafKey],[b,parentKey]]))
  const original = await level(open,parent), edited = await level(closed,parent)
  const delta = async (before,after,keys) => {
    const changes = []
    await query('delta',{before,after,keys},d=>{changes.push(d)},taskView)
    return changes
  }
  const [edit] = await delta(original,edited)
  const grouped = await call('delta',{before:store.make([[left,u],[right,u]]),after:edge(left,u)})
  assert.equal(grouped,store.make([[left,await symbol('before')],[right,await symbol('before')],
    [left,await symbol('after')],[u,await symbol('key')]]))
  assert.equal(edit,await named({key:leafKey,before:open,after:closed}))
  const children = await lookup(original,'children')
  const start = reads.length
  // memoryStore.seek uses this.rows internally. Count driver calls only.
  const seek = store.seek
  store.seek = seek.bind(backing)
  assert.deepEqual(await delta(original,edited,edge(z,leafKey)),[edit])
  store.seek = seek
  assert.ok(!reads.slice(start).includes(children),'keyed delta scanned whole level')
  assert.deepEqual(await delta(original,edited,edge(z,parentKey)),[])
  assert.deepEqual(await delta(original,original),[])
  const empty = await under(z)
  assert.deepEqual(await delta(empty,tree),[await named({key:parentKey,after:parent})])
  assert.deepEqual(await delta(tree,empty),[await named({key:parentKey,before:parent})])
  const concurrent = {base:original,local:edited,incoming:await level(open,leaf)}
  await assert.rejects(call('merge',concurrent),/Unresolved/)
  assert.equal(await call('merge',concurrent,taskView),await level(closed,leaf))
  const nested = async value => under(edge(value,parentKey))
  assert.equal(await call('merge',{base:await nested(original),local:await nested(edited),
    incoming:await nested(concurrent.incoming)},taskView),await nested(await level(closed,leaf)))
  const title = t => named({title:t})
  const collision = {base:await title(u),local:await title(left),incoming:await title(right)}
  await assert.rejects(call('merge',collision,taskView),/Unresolved/)
  await assert.rejects(call('merge',{base:original,local:tree,incoming:edited},taskView),/Unresolved/)
  const rules = await lookup(stdlib,'mergeRules')
  for (const choice of ['local','incoming']) {
    const policy = await named({root:await named({rule:await lookup(rules,choice)})})
    assert.equal(await call('mergeWith',{...collision,policy}),collision[choice])
  }
}
console.log('Passed version projections, scoped publication, prefix paths, task proofs, level deltas and graph merge policies')
assert.deepEqual(levels,[parent,leaf])
const sharedKey = store.make([[left,u],[right,u]])
const rawRows = []
await query('rows',sharedKey,async answer => {
  assert.equal(await lookup(answer,'key'),u)
  const proof = await lookup(answer,'witness')
  assert.equal(await lookup(answer,'value'),await call('value',proof))
  rawRows.push(proof)
})
assert.deepEqual(rawRows,await Array.fromAsync(evaluate(await lookup(stdlib,'lookup'),{scope:sharedKey,term:u})))
const before = edge(left,u), after = edge(parent,parentKey)
assert.equal(await call('add',{node:edge(right,u),after:before}),sharedKey)
assert.equal(await call('add',{node:sharedKey,after:before}),sharedKey)
const changed = await call('change',{node:sharedKey,before,after})
assert.equal(changed,store.make([[right,u],[parent,parentKey]]))
assert.equal(await call('remove',{node:changed,before:after}),edge(right,u))
await assert.rejects(call('change',{node:changed,before,after}),/Unresolved/)
await assert.rejects(call('remove',{node:changed,before}),/Unresolved/)
await query('changes',good,async change => {
  const key = await call('key',change)
  assert.equal(await call('first',await call('values',change),await within('record')),key===z?u:z)
})
const shallow = crypto.randomUUID(), unopened = crypto.randomUUID()
virtual.set(shallow,function* () {
  yield [unopened,z]
  throw new Error('eager scan')
})
assert.equal(await query('rows',shallow,async row => {
  assert.equal(await lookup(row,'value'),unopened)
  return false
}),false)
assert.ok(!reads.includes(unopened))
console.log('Passed witnessed levels, task observations, cancellation and exact row edits')
const proofs = []
assert.equal(await query('run',request,async proof => {
  assert.equal(await call('value',proof),z)
  proofs.push(proof)
},task),true)
assert.deepEqual(proofs,[await at(hit,0),await at(id,0)])
assert.equal(await query('pred',zero,assert.fail,nat),true)
await assert.rejects(query('missing',z,assert.fail),/Missing binding/)
await assert.rejects(query('merge',{base:z,local:left,incoming:u},assert.fail),/Unresolved/)
const source = crypto.randomUUID()
let advanced = 0, closed = 0
virtual.set(source,function* () {
  try {
    advanced++
    yield [z,z]
    advanced++
    yield [z,u]
  } finally { closed++ }
})
const ready = Promise.withResolvers(), resume = Promise.withResolvers()
const waiting = query('rows',source,async answer => {
  ready.resolve(await lookup(answer,'value'))
  await resume.promise
  return false
})
assert.equal(await ready.promise,z)
assert.equal(await call('pred',await bitsOf(1),nat),z)
assert.equal(advanced,1)
resume.resolve()
assert.equal(await waiting,false)
assert.equal(closed,1)
const failure = new Error('callback failed')
await assert.rejects(query('rows',source,async () => { throw failure }),e => e === failure)
const controller = new AbortController()
await assert.rejects(query('rows',source,() => controller.abort(),
  {signal:controller.signal}),{name:'AbortError'})
assert.equal(advanced,3)
assert.equal(closed,3)
console.log('Passed scoped callbacks, reentrancy, backpressure and cursor cleanup')
const inventory = await within('inventory')
const stock = await named({a:left,b:left}), take = await named({a:left})
const rest = await call('withdraw',{stock,take},inventory)
assert.equal(rest,await named({b:left}))
assert.equal(await call('deposit',{stock:rest,add:take},inventory),stock)
await assert.rejects(call('deposit',{stock,add:take},inventory),/Unresolved/)
await assert.rejects(call('withdraw',{stock:rest,take},inventory),/Unresolved/)
await assert.rejects(call('withdraw',{stock,take:await named({a:right})},inventory),/Unresolved/)
console.log('Passed structural data, task witnesses and keyed inventory transitions')
let calls = 0
const grant = {graph:left,handle(v){ calls++; assert.equal(v,u); return left }}
const pending = resolve(z,z,[grant,grant])
assert.ok(await at((await pending.next()).value,1))
assert.equal(calls,0)
assert.equal(await value((await pending.next()).value),u)
await pending.return()
assert.equal(calls,1)
await Array.fromAsync(resolve(u,z,[grant]))
assert.equal(calls,1)
const unknown = crypto.randomUUID()
const lazyCons = await call('cons',{head:u,tail:await record(unknown)},list)
assert.equal(await call('head',lazyCons,list),u)
assert.equal(await call('tail',lazyCons,list),await record(unknown))
assert.ok(!reads.includes(unknown))
const partial = store.make([[u,z],[unknown,unknown]])
const cursor = stream(await apply(evaluator,{scope:partial,term:z}))
reads.length = 0
assert.equal(await value((await cursor.next()).value),u)
await cursor.return()
assert.ok(!reads.includes(unknown))
await assert.rejects(step(partial,z),/unknown node/)
const guarded = await capability(z,store.make([[u,z],[unknown,right]]))
assert.equal(await one(apply(guarded,u)),u)
await assert.rejects(all(apply(guarded,z)),/unknown node/)
const loop = crypto.randomUUID()
virtual.set(loop,()=>z < loop ? [[u,z],[loop,loop]] : [[loop,loop],[u,z]])
assert.equal(await value(await first(await apply(evaluator,{scope:loop,term:z}))),u)
let generated = 0
function spine() {
  const h = crypto.randomUUID()
  virtual.set(h,()=>{
    generated++
    const rows = [[spine(),z]]
    virtual.set(h,()=>rows)
    return rows
  })
  return h
}
const infinite = stream(await apply(evaluator,{scope:u,term:spine()}))
for(let i=0;i<12;i++) {
  assert.equal((await infinite.next()).done,false)
  assert.equal(generated,i)
}
await infinite.return()
assert.equal(generated,11)
console.log('Passed WASM graph witnesses, modalities, stdlib, grants and infinite demand')

// A directory shared with the native process, including its version heads.
{
  const {mkdtemp,rm,readFile,writeFile} = await import('node:fs/promises')
  const {tmpdir} = await import('node:os')
  const {join} = await import('node:path')
  const {execFileSync} = await import('node:child_process')
  const {fileURLToPath} = await import('node:url')
  const exe = fileURLToPath(new URL('../../formal/.lake/build/bin/graphlang',import.meta.url))
  const name = await mkdtemp(join(tmpdir(),'graphlang-store-'))
  try {
    const versions = new Map(), g = await load({name,versions}), b = await load({name})
    const native = input => execFileSync(exe,['--store',name],{input:input+'\n',encoding:'utf8'}).split('\n.\n')[0]
    const other = 'FOREIGN-'+g.stdlib.split('-')[1]
    assert.equal(native('version '+other),'FOREIGN')
    assert.equal(g.versionOf(other),'FOREIGN')
    assert.match(native('rows '+other),/no handler in scope for data version FOREIGN/)
    await assert.rejects(Array.fromAsync(g.store.rows(other)),/No handler in scope/)
    const child = 'FOREIGN-'+g.empty.split('-')[1]
    const legacy = new Map([[other,[[child,child]]],[child,[]]])
    versions.set('FOREIGN',{dataVersion:'FOREIGN',store:{
      rows:h=>legacy.get(h),
      seek:(h,k)=>legacy.get(h).flatMap(([v,r],i)=>k===r?[[i,v,r]]:[])
    }})
    assert.deepEqual(await Array.fromAsync(g.store.rows(other)),[[child,child]])
    assert.deepEqual(await Array.fromAsync(g.store.seek(other,child)),[[0,child,child]])
    await assert.rejects(g.store.make([[other,g.empty]]),/Migrate/)
    const copied = await g.migrate(other)
    assert.equal(copied,await g.store.make([[g.empty,g.empty]]))
    assert.equal(g.versionOf(copied),g.dataVersion)
    assert.deepEqual(legacy.get(other),[[child,child]])
    versions.delete('FOREIGN')
    await assert.rejects(Array.fromAsync(g.store.rows(other)),/No handler in scope/)
    assert.equal(native('stdlib'),g.stdlib)
    const branch = await g.symbol('outline')
    const state = await g.named({title:await g.text('Graph — Δ'),children:g.empty})
    const version = await g.call('publish',{state},await g.reference('outline'))
    assert.equal(native('head '+branch),version)
    assert.equal(native('query '+g.stdlib+' state '+version),state)
    assert.equal(await b.store.head('outline'),version)
    assert.equal(await b.call('state',version),state)
    const replacement = native('symbol from-native')
    assert.equal(native('publish '+branch+' '+version+' '+replacement),'+')
    assert.equal(await b.store.head('outline'),replacement)
    assert.equal(await b.text('from-native'),replacement)
    const outcomes = await Promise.all([g.store.publish('outline',replacement,state),b.store.publish('outline',replacement,version)])
    assert.deepEqual(outcomes.sort(),[false,true])
    const wide = await g.store.make(await Promise.all(Array.from({length:16},async (_,i)=>[state,await g.index(i)])))
    await g.store.save(wide)
    const file = join(name,'graph.pack'), data = await readFile(file)
    const start = Number(data.readBigUInt64BE(data.length-64))*128
    assert.equal(BigInt('0x'+data.subarray(-128,-96).toString('hex')),BigInt(wide.split('-')[1]))
    const last = (await Array.fromAsync(b.store.rows(wide))).at(-1)[1]
    data[start] ^= 1
    await writeFile(file,data)
    assert.deepEqual(await Array.fromAsync(b.store.seek(wide,last)),[[15,state,last]])
    await assert.rejects(Array.fromAsync(b.store.rows(wide)),/damaged/)
    const ref = join(name,'ref-'+branch), bytes = await readFile(ref)
    assert.equal(bytes.subarray(0,-96).toString(),b.dataVersion)
    bytes[0] ^= 1
    await writeFile(ref,bytes)
    await assert.rejects(b.store.head('outline'),/damaged root/)
    console.log('Passed native/WASM interop, concurrent publication and authenticated seeks')
  } finally { await rm(name,{recursive:true,force:true}) }
}

// Exercise the HTTP adapter and both directions without a network socket.
{
  const {EventEmitter} = await import('node:events')
  const previous = globalThis.EventSource, originalFetch = globalThis.fetch
  let source, allow = true, traffic = []
  globalThis.EventSource = class {
    constructor(url) { this.url = url; source = this }
    close() { this.closed = true }
  }
  const response = () => Object.assign(new EventEmitter(), {
    status:200,
    writeHead(status) { this.status = status; return this },
    setHeader() {}, end(body) { this.body = body; this.emit('close') },
    write(body) {
      if (body.startsWith('data: ask ')) assert.match(body,/^data: ask [a-f0-9-]+\n\n$/)
      this.delivered = source.onmessage({data:body.slice(6).trim()})
    }
  })
  const {mkdtemp,rm} = await import('node:fs/promises')
  const {tmpdir} = await import('node:os')
  const {join} = await import('node:path')
  const dir = await mkdtemp(join(tmpdir(),'graphlang-context-'))
  const server = await load({name:join(dir,'server')})
  const host = {authenticate:req=>{
    if (!req.headers.authorization) return
    assert.equal(req.headers.authorization,'Bearer verified-token')
    if (allow) return {user:'alice',device:'phone'}
  }}
  const post = async (url,{body,headers})=>{
    const res = response()
    traffic.push(body.split(' ')[0])
    await server.register(Object.assign([body],{method:'POST',socket:{},url:url.href,
      headers:{host:'localhost',origin:'http://localhost',authorization:headers.Authorization,
        'x-graphlang-session':headers['X-Graphlang-Session']}}),res,host)
    return {ok:res.status===200,text:async()=>res.body}
  }
  globalThis.fetch = post
  async function connect(credentials) {
    const client = await load({endpoint:'http://localhost/graphlang',credentials,name:join(dir,crypto.randomUUID())})
    const req = {method:'GET',url:source.url.href,socket:{},
      headers:{host:'localhost',accept:'text/event-stream',origin:'https://elsewhere.invalid'}}
    const denied = response()
    await server.register(req,denied,host)
    assert.equal(denied.status,403)
    req.headers.origin = 'http://localhost'
    const advertised = new URL(req.url)
    advertised.searchParams.set('stdlib','FOREIGN-'+client.stdlib.split('-')[1])
    req.url = advertised.href
    const res = response()
    await server.register(req,res,host)
    assert.equal(res.status,200)
    await res.delivered
    const [[entry,peer]] = await Array.fromAsync(server.store.rows(await server.peers()))
    assert.equal(await server.lookup(entry,'dataVersion'),await server.text('FOREIGN'))
    assert.notEqual(await client.peers(),client.empty)
    return {client,peer,close:async()=>{
      res.end()
      source.onerror()
      assert.equal(await client.peers(),client.empty)
      assert.equal(await server.peers(),server.empty)
      client.close()
      assert.ok(source.closed)
    }}
  }
  try {
    const tasks = await server.symbol('tasks')
    const alice = await server.text('alice'), bob = await server.text('bob')
    const role = await server.symbol('client'), phone = await server.text('phone')
    const aliceFields = {user:alice,role,device:phone}
    const info = await server.named({title:await server.text('Private')})
    const data = await server.named({info})
    const initial = await server.clause(aliceFields,data)
    await server.rewrite(tasks,undefined,initial)
    const bobOnly = await server.clause({user:bob},info)
    await server.rewrite(tasks,undefined,bobOnly)
    const pub = await server.symbol('public')
    await server.rewrite(pub,undefined,await server.clause({},info))
    const secret = await server.symbol('local')
    await server.rewrite(secret,undefined,await server.clause({local:server.empty},data))
    const seen = []
    await server.depend(secret,view=>seen.push(view.root))
    assert.deepEqual(seen,[data])
    const reopen = await load({name:join(dir,'server')})
    await reopen.depend(tasks,view=>seen.push(view.root),{context:await reopen.frame({user:bob})})
    assert.deepEqual(seen,[data,info])
    reopen.close()
    const guest = await connect()
    await guest.client.depend(tasks,assert.fail,{peer:guest.peer})
    const publicResults = []
    await guest.client.depend(pub,v=>{publicResults.push(v.root)},{peer:guest.peer})
    assert.deepEqual(publicResults,[info])
    await guest.close()
    const {client,peer,close} = await connect(()=>({user:'alice',device:'phone',token:'verified-token'}))
    await client.depend(secret,assert.fail,{peer})
    await assert.rejects(client.depend(tasks,assert.fail,{peer,context:bob}),/supplies/)
    const wrong = await server.symbol('wrong')
    await server.rewrite(wrong,undefined,await server.clause({...aliceFields,device:bob},info))
    await server.rewrite(wrong,undefined,await server.clause({...aliceFields,role:await server.text('server')},info))
    await client.depend(wrong,assert.fail,{peer})
    traffic = []
    const updates = [], removed = Promise.withResolvers()
    const cancel = await client.depend(tasks,(view,old)=>{
      updates.push(view ?? old)
      if (updates.length === 3) removed.resolve()
    },{peer,live:true})
    assert.equal(updates.length,1)
    const [view] = updates
    assert.equal(view.root,data)
    assert.ok(!traffic.includes('read'))
    assert.equal(await view.lookup(view.root,'info'),info)
    assert.equal(await view.lookup(info,'title'),await client.text('Private'))
    assert.ok(traffic.includes('read'))
    await assert.rejects(view.lookup(await server.text('Unrelated'),'secret'),/unavailable/)
    const identities = []
    const off = server.onPeer((key,identity,signal)=>{ identities.push({key,identity,signal}) })
    await Promise.resolve()
    assert.equal(identities.length,1)
    assert.deepEqual(identities[0].identity,{user:'alice',device:'phone'})
    assert.equal(identities[0].key,peer)
    // An acknowledged answer can't be used to start a new bulk copy.
    await assert.rejects(client.adopt(view,data),/unavailable/)
    const unrelated = await server.text('Outside this answer')
    await client.depend(pub,async result=>{
      await assert.rejects(client.adopt(result,unrelated),/unavailable/)
    },{peer})

    // A copy owns only the current delivery. Replace the answer before
    // reading it, then verify that the next callback receives the new one.
    const history = await server.symbol('history')
    const wide = await server.text('Repeated data '.repeat(40))
    const v1 = await server.named({body:wide,meta:info})
    const v2 = await server.named({body:wide,previous:v1})
    const before = await server.clause(aliceFields,v1)
    await server.rewrite(history,undefined,before)
    traffic = []
    const received = [], complete = Promise.withResolvers()
    const leave = await client.depend(history,async response=>{
      if (!response) return
      try {
        if (response.root === v1) await server.rewrite(history,before,await server.clause(aliceFields,v2))
        received.push(await client.adopt(response,response.root))
        if (response.root === v2) complete.resolve()
      } catch (e) { complete.reject(e) }
    },{peer,live:true})
    await complete.promise
    await leave()
    assert.deepEqual(received,[v1,v2])
    assert.equal(await client.lookup(v2,'body'),wide)
    assert.equal(await client.lookup(v2,'previous'),v1)
    const pulls = traffic.filter(op=>op==='pull').length
    assert.ok(pulls>1 && pulls<25,'expected paged transfer, got '+pulls)
    assert.ok(!traffic.includes('read') && !traffic.includes('size'))
    console.log('Copied two versions with a mid-copy edit in',pulls,'page requests')
    const input = await client.symbol('input')
    const inputRow = await client.clause({role:await client.text('server'),user:alice},
      await client.named({draft:await client.text('Live')}))
    const incoming = Promise.withResolvers()
    const stop = await server.depend(input,async v=>{
      try { incoming.resolve(await server.lookup(await server.adopt(v,v.root),'draft')) }
      catch (error) { incoming.reject(error) }
    },{peer,live:true})
    await client.rewrite(input,undefined,inputRow)
    assert.equal(await incoming.promise,await server.text('Live'))
    await stop()
    await server.rewrite(tasks,bobOnly,await server.clause({user:bob},data))
    await server.rewrite(tasks,initial,await server.clause(aliceFields,info))
    await removed.promise
    assert.deepEqual(updates.filter(x=>x.root).map(x=>x.root),[data,info])
    assert.deepEqual(updates.filter(x=>!x.root),[data])
    await cancel()
    await assert.rejects(view.lookup(view.root,'info'),/unavailable/)
    allow = false
    await assert.rejects(client.depend(pub,assert.fail,{peer}),/unavailable/)
    await close()
    assert.ok(identities[0].signal.aborted)
    off()
    await assert.rejects(server.depend(input,assert.fail,{peer}),/not connected/)
    console.log('Passed scoped variables, persisted definitions, isolated bilateral rewrites and revocation')
  } finally {
    server.close()
    await rm(dir,{recursive:true,force:true})
    globalThis.fetch=originalFetch
    if (previous) globalThis.EventSource = previous
    else delete globalThis.EventSource
  }
}

// Run against a disposable PostgreSQL database selected with libpq's PG*.
if (process.env.GRAPHLANG_TEST_POSTGRES === '1') {
  const {spawn,execFileSync} = await import('node:child_process')
  const {createInterface} = await import('node:readline')
  const {fileURLToPath} = await import('node:url')
  const exe = fileURLToPath(new URL('../../formal/.lake/build/bin/graphlang',import.meta.url))
  const cli = input => execFileSync(exe,['--postgres'],{input:input+'\n',encoding:'utf8'}).split('\n.\n')[0]
  const session = async () => {
    const child = spawn('psql',['-X','-qAtw','-v','ON_ERROR_STOP=1'],{stdio:['pipe','pipe','inherit']})
    const lines = createInterface({input:child.stdout})[Symbol.asyncIterator]()
    const query = async statement => {
      child.stdin.write(statement+';\n')
      const line = await lines.next()
      assert.ok(!line.done,'psql closed')
      return {rows:[{value:line.value}]}
    }
    try {
      const graph = await load({postgres:{query}})
      return {...graph,end:()=>{graph.close();child.stdin.end()}}
    } catch (e) { child.stdin.end(); throw e }
  }
  const branch = crypto.randomUUID()
  const {mkdtemp,rm,readdir} = await import('node:fs/promises')
  const {tmpdir} = await import('node:os')
  const {join} = await import('node:path')
  const cwd = await mkdtemp(join(tmpdir(),'graphlang-pg-'))
  try {
    const env = {...process.env,GRAPHLANG_POSTGRES:'1'}
    const output = execFileSync(exe,[],{input:'symbol '+branch+'\n',encoding:'utf8',cwd,env})
    assert.deepEqual(await readdir(cwd),[])
    assert.equal(output.split('\n')[0],cli('symbol '+branch))
    assert.match(cli('make 0 0'),/invalid address/)
    const missing = output.split('-')[0]+'-'+'0'.repeat(78)
    assert.match(cli('make '+missing+' '+missing),/unknown child/)
  } finally { await rm(cwd,{recursive:true,force:true}) }
  const first = await session()
  let key,root
  try {
    key = await first.symbol(branch)
    root = await first.named({title:await first.text('survives a restart')})
    assert.equal(await first.store.publish(branch,undefined,root),true)
    assert.equal(await first.store.publish(branch,undefined,root),false)
  } finally { first.end() }
  assert.equal(cli('head '+key),root)
  const a = await session(), b = await session()
  try {
    assert.equal(await a.lookup(await a.store.head(branch),'title'),await a.text('survives a restart'))
    const x = await a.text('writer one'), y = await b.text('writer two')
    const outcomes = await Promise.all([a.store.publish(branch,root,x),b.store.publish(branch,root,y)])
    assert.equal(outcomes.filter(Boolean).length,1)
    const winner = outcomes[0]?x:y
    assert.equal(cli('publish '+key+' '+root+' '+root),'-')
    assert.equal(cli('publish '+key+' '+winner+' '+root),'+')
    assert.equal(await b.store.head(branch),root)
    const fromNative = cli('symbol inserted by Lean')
    assert.equal(await a.call('firstByte',fromNative,{scope:await a.lookup(a.stdlib,'string')}),
      await a.call('firstByte',await a.text('inserted by Lean'),{scope:await a.lookup(a.stdlib,'string')}))
    console.log('Passed PostgreSQL restart, native/WASM interop and competing publishers')
  } finally { a.end(); b.end() }
}
