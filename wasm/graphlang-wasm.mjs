const encoder = new TextEncoder()
const decoder = new TextDecoder()

async function read(url) {
  if (url.protocol === 'file:' && globalThis.process?.versions?.node)
    return (await import('node:fs/promises')).readFile(url)
  const response = await fetch(url)
  if (!response.ok) throw new Error(`Loading Graphlang failed: ${response.status}`)
  return response.arrayBuffer()
}

const hex = bytes => bytes.length ? bytes.toHex() : '-'
const unhex = data => Uint8Array.fromHex(data === '-' ? '' : data)
async function indexed(name) {
  const request = req => new Promise((resolve,reject) => {
    req.onsuccess = () => resolve(req.result)
    req.onerror = () => reject(req.error)
  })
  const opening = indexedDB.open(name,1)
  opening.onupgradeneeded = () => opening.result.createObjectStore('blocks')
  const db = await request(opening)
  db.onversionchange = () => db.close()
  const get = key => request(db.transaction('blocks').objectStore('blocks').get(key))
  return {
    head: key => get('ref-'+key),
    async open(h) {
      const size = await get(h)
      if (size === undefined) throw new Error('Unknown node '+h)
      return {size,read:i=>get([h,i])}
    },
    async write(batch,ref) {
      const tx = db.transaction('blocks','readwrite',{durability:'strict'})
      const target = tx.objectStore('blocks')
      let moved = false
      const done = new Promise((resolve,reject) => {
        tx.oncomplete = () => resolve(moved)
        tx.onabort = () => reject(tx.error ?? new Error('Storage transaction aborted'))
      })
      for (const [h,{bytes}] of batch) {
        target.put(bytes.length,h)
        for (let i=0;i<bytes.length;i+=128) target.put(bytes.slice(i,i+128),[h,i/128])
      }
      if (ref) {
        const k = 'ref-'+ref.key
        const current = target.get(k)
        current.onsuccess = () => {
          const old = current.result
          if (old === undefined ? ref.old === undefined : ref.old && hex(old) === hex(ref.old)) {
            target.put(ref.bytes,k)
            moved = true
          }
        }
      }
      return done
    },
    close: () => db.close()
  }
}

// The native store owns the file lock, fsync and atomic directory updates.
// A single batch runs without starting an application or its scheduler.
async function directory(path,exchange) {
  const fs = await import('node:fs/promises')
  const {resolve,join} = await import('node:path')
  const {spawn} = await import('node:child_process')
  const {fileURLToPath} = await import('node:url')
  const local = fileURLToPath(new URL('../../formal/.lake/build/bin/graphlang',import.meta.url))
  const exe = await fs.access(local).then(()=>local,()=>'graphlang')
  path = resolve(path)
  return {
    async head(key) {
      try { return await fs.readFile(join(path,'ref-'+key)) }
      catch (e) { if (e.code !== 'ENOENT') throw e }
    },
    async open(h) {
      const file = await fs.open(join(path,'graph.pack'))
      try {
        const read = async i => {
          const bytes = new Uint8Array(128)
          const {bytesRead} = await file.read(bytes,0,128,128*i)
          if (bytesRead !== 128) throw new Error('Short storage record')
          return bytes
        }
        const {size} = await file.stat()
        for await (const [start,count] of exchange('store locate '+h+' '+size,{file:{read}})) {
          return {size:Number(count)*128,close:()=>file.close(),read:i=>read(Number(start)+i)}
        }
        throw Error('Unknown node')
      } catch (e) { await file.close(); throw e }
    },
    async write(batch,ref) {
      if (!batch.size && !ref) return
      const child = spawn(exe,['--batch',path],{stdio:['pipe','pipe','inherit']})
      let out = ''
      child.stdout.setEncoding('utf8').on('data',s=>{out+=s})
      const done = new Promise((resolve,reject)=>{
        child.once('error',reject)
        child.stdin.once('error',reject)
        child.once('close',code=>code===0 ? resolve() : reject(new Error('Graphlang store exited '+code)))
      })
      for (const {words} of batch.values()) child.stdin.write('make'+words+'\n')
      if (ref) child.stdin.write('publish '+ref.key+' '+(ref.expected ?? '-')+' '+ref.next+'\n')
      child.stdin.end()
      await done
      const answers = out.split('\n.\n')
      let i = 0
      for (const h of batch.keys()) {
        if (answers[i++] !== h) throw new Error('Graphlang write failed: '+answers[i-1])
      }
      if (ref && answers[i] !== '+' && answers[i] !== '-') throw new Error(answers[i])
      return answers[i] === '+'
    }
  }
}
// The caller owns the PostgreSQL pool. Only the storage reactor receives
// this capability. Evaluated programs and peer messages cannot submit SQL.
async function postgresStore(pool,exchange) {
  if (!globalThis.process?.versions?.node || typeof pool?.query !== 'function')
    throw Error('Expected a server-side PostgreSQL client or pool')
  const sql = async statement => {
    const reply = await pool.query(statement)
    const {rows} = Array.isArray(reply) ? reply.at(-1) : reply
    const value = rows.length === 1 && Object.values(rows[0])[0]
    if (typeof value !== 'string' || !value) throw Error('Invalid PostgreSQL response')
    return value
  }
  async function run(command) {
    for await (const [answer] of exchange('store pg'+command,{sql})) return answer
    throw Error('Missing PostgreSQL response')
  }
  if (await run('Init') !== 'ok') throw Error('PostgreSQL initialization failed')
  return {
    async head(key) {
      const data = await run('Head '+key)
      if (data !== '-') return unhex(data)
    },
    async open(h) {
      const size = Number(await run('Size '+h))
      if (!Number.isSafeInteger(size) || size < 0) throw Error('Unknown node '+h)
      return {size,read:async i=>unhex(await run('Read '+h+' '+i))}
    },
    async write(batch,ref) {
      for (const [h,{words}] of batch)
        if (await run('Put'+words) !== h) throw Error('PostgreSQL write failed')
      if (!ref) return
      const result = await run(['Publish',ref.key,ref.expected ?? '-',ref.next].join(' '))
      if (!['+','-'].includes(result)) throw Error('Invalid publication response')
      return result === '+'
    }
  }
}

const provider = Symbol('storage')
const storage = new WeakMap()
const reactors = new WeakMap()

function versionOf(h) {
  const match = typeof h === 'string' && /^([A-Za-z0-9]+)-([0-9]{78})$/.exec(h)
  if (!match || BigInt(match[2]) >= 1n<<256n) throw Error('Invalid Graphlang address')
  return match[1]
}
// A bulk copy is an explicit observation of an answer. Send only requested
// descendants, in transport pages. No page size bounds graph evaluation.
const copies = new WeakMap()
const pageBytes = 64 * 1024
async function* pages(store,allowed,keys) {
  let page = ''
  for (const h of keys) {
    if (!allowed.delete(h)) throw Error('Not a descendant of this answer')
    for await (const [value,key] of store.rows(h)) {
      allowed.add(value)
      allowed.add(key)
      page += value+key
      if (page.length >= pageBytes) { yield '+'+page; page = '' }
    }
    page += '.'
  }
  yield '='+page
}

async function adopt(target,from,root,migrate=false) {
  const pull = copies.get(from)
  const seen = new Set(), pending = new Set([root])
  const missing = async h => {
    if (seen.has(h)) return false
    seen.add(h)
    if (migrate) return true
    const open = storage.get(target)
    if (!open) return true
    try {
      const file = await open(h)
      await file.close?.()
      return false
    } catch (e) {
      if (e.code === 'ENOENT' || /^(unknown node|missing node)/i.test(e.message)) return true
      throw e
    }
  }
  const needed = new Set()
  while (pending.size) {
    const batch = []
    for (const h of pending) {
      pending.delete(h)
      if (await missing(h)) { batch.push(h); needed.add(h) }
      if (batch.length * (h.length+1) >= pageBytes) break
    }
    if (!batch.length) continue
    if (pull) await pull(batch)
    for (const h of batch) {
      for await (const [v,k] of await from.store.rows(h)) {
        if (!seen.has(v)) pending.add(v)
        if (!seen.has(k)) pending.add(k)
      }
    }
  }
  // Install only complete subgraphs. A failed transfer cannot make an
  // incomplete parent look like an existing local node on the next attempt.
  const translated = new Map()
  async function install(h) {
    if (translated.has(h)) return translated.get(h)
    if (!needed.delete(h)) return h
    const rows = []
    for await (const [v,k] of await from.store.rows(h)) {
      rows.push([await install(v),await install(k)])
    }
    const next = await target.make(rows)
    if (!migrate && next !== h) throw Error('Copied node address mismatch')
    translated.set(h,next)
    return next
  }
  return install(root)
}

function persistent(io,exchange,symbol,address,reader) {
  const staged = new Map(), made = new Map(), saved = new Set()
  async function first(command) {
    for await (const result of exchange('store '+command)) return result
    throw new Error('Missing store response')
  }
  async function make(rows) {
    const flat = Array.from(rows,([v,k])=>[v,k]).flat()
    for (const h of flat) address(h)
    const words = flat.length ? ' '+flat.join(' ') : ''
    if (made.has(words)) return made.get(words)
    const [h,block] = await first('block'+words)
    if (!staged.has(h)) staged.set(h,{words,children:new Set(flat),bytes:unhex(block)})
    made.set(words,h)
    return h
  }
  function open(h) {
    address(h)
    const bytes = staged.get(h)?.bytes
    return bytes ? {size:bytes.length,read:i=>bytes.subarray(i*128,i*128+128)} : io.open(h)
  }
  async function* range(h,lower,upper) {
    address(h)
    const item = staged.get(h)
    // Only memoize completed observations of transient immutable nodes.
    // Disk cursors authenticate each requested record on every open.
    const key = lower+' '+upper
    const known = item?.cache?.get(key)
    if (known) { yield* known; return }
    const seen = item && []
    const file = await open(h)
    try {
      for await (const [i,v,k] of exchange(`store range ${h} ${file.size} ${lower} ${upper}`,{file})) {
        const row = Object.freeze([Number(i),v,k])
        if (!item) io.observed?.(h,row[1],row[2])
        seen?.push(row)
        yield row
      }
      if (seen?.length) (item.cache ??= new Map()).set(key,seen)
    } finally { await file.close?.() }
  }
  async function write(roots,ref) {
    const batch = new Map(), seen = new Set(), stack = roots.map(h=>[h,false])
    while (stack.length) {
      const [h,ready] = stack.pop()
      address(h)
      const item = staged.get(h)
      if (ready) { batch.set(h,item); continue }
      if (seen.has(h) || saved.has(h)) continue
      seen.add(h)
      if (!item) {
        const file = await io.open(h)
        await file.close?.()
        continue
      }
      stack.push([h,true])
      for (const child of item.children) stack.push([child,false])
    }
    const moved = await io.write(batch,ref)
    for (const h of batch.keys()) saved.add(h)
    return moved
  }
  const store = {
    make,
    async *rows(h) {
      const source = reader(h)
      if (source !== store) { yield* await source.rows(h); return }
      for await (const [,v,k] of range(h,0,1n<<256n)) yield [v,k]
    },
    seek(h,key) {
      const source = reader(h)
      if (source !== store) return source.seek(h,key)
      const n = address(key)
      return range(h,n,n+1n)
    },
    save(h) { return write([h]) },
    async head(name) {
      const key = await symbol(name), bytes = await io.head(key)
      if (bytes === undefined) return
      const [h] = await first('decodeHead '+key+' '+hex(bytes))
      const file = await io.open(h)
      await file.close?.()
      return h
    },
    async publish(name,expected,next) {
      const key = await symbol(name)
      const encode = async h => {
        address(h)
        return unhex((await first('encodeHead '+key+' '+h))[0])
      }
      const old = expected === undefined ? undefined : await encode(expected)
      return write([next,key],{key,expected,next,old,bytes:await encode(next)})
    },
    close: () => io.close?.()
  }
  storage.set(store,open)
  return store
}

export async function load({bytes,store,postgres,versions=new Map(),name='.graphlang',endpoint,credentials,[provider]:source}={}) {
  bytes ??= await read(new URL('./graphlang.wasm', import.meta.url))
  const {instance} = await WebAssembly.instantiate(bytes,{})
  const wasm = instance.exports
  wasm._initialize()
  if (wasm.graphlang_start() !== 0) throw new Error('Lean initialization failed')
  function call(text) {
    const data = encoder.encode(text)
    const input = wasm.malloc(data.length + 1)
    if (!input) throw new Error('Allocation failed')
    let output
    try {
      const buf = new Uint8Array(wasm.memory.buffer, input, data.length + 1)
      buf.set(data)
      buf[data.length] = 0
      output = wasm.graphlang_call(input, data.length)
      if (!output) throw new Error('Allocation failed')
      const view = new Uint8Array(wasm.memory.buffer, output)
      return decoder.decode(view.subarray(0, view.indexOf(0)))
    } finally {
      wasm.free(input)
      if (output) wasm.free(output)
    }
  }
  const handle = h => {
    if (typeof h !== 'string' || !h || /[\s\0]/.test(h)) throw new Error('invalid link')
    return h
  }
  async function* scan(h,key) {
    if (key !== undefined) {
      if (!store.seek) throw Error('A keyed query requires a store.seek handler')
      yield* await store.seek(h,key)
      return
    }
    let i = 0
    for await (const [l,r] of await store.rows(h)) yield [i++,l,r]
  }
  const emptyDigest = crypto.subtle.digest('SHA-256',new Uint8Array()).then(b=>hex(new Uint8Array(b)))
  async function* exchange(request, {handlers, signal, file, sql} = {}) {
    const token = crypto.randomUUID()
    const cursors = new Map()
    let data = request
    try {
      for (;;) {
        signal?.throwIfAborted()
        const [op,...args] = call(token + ' ' + data).split(' ')
        if (op === 'done') return
        if (op === 'sql' && sql && request.startsWith('store pg')) {
          data = await sql(args.join(' '))
        } else if (op === 'sha256') {
          data = args[0] === '-' ? await emptyDigest : hex(new Uint8Array(await crypto.subtle.digest('SHA-256',unhex(args[0]))))
        } else if (op === 'read') {
          const record = await file.read(Number(args[0]))
          if (!record) throw new Error('Missing storage record')
          data = hex(record)
        } else if (op === 'open') {
          data = crypto.randomUUID()
          cursors.set(data,scan(...args))
        } else if (op === 'next') {
          const {value,done} = await cursors.get(args[0]).next()
          if (done) cursors.delete(args[0])
          data = done ? '-' : [value[0],handle(value[1]),handle(value[2])].join(' ')
        } else if (op === 'make') {
          const rows = []
          for (let i=0; i<args.length; i+=2) rows.push([args[i],args[i+1]])
          data = handle(await store.make(rows))
        } else if (op === 'invoke') {
          const [cap,config,input] = args
          const handler = handlers?.get(cap)
          if (typeof handler !== 'function') throw new Error('No handler in scope for capability ' + cap)
          const reply = await handler(input, config)
          data = reply === undefined ? '-' : handle(reply)
        } else if (op === 'result') {
          yield request.startsWith('store ') ? args : args[0]
          data = '+'
        } else throw new Error(args.join(' '))
      }
    } finally {
      call(token + ' ')
      for (const cursor of cursors.values()) await cursor.return()
    }
  }
  async function firstOf(iter) {
    for await (const h of iter) return h
  }
  const stream = (request, options) => exchange(handle(request), options)
  const first = (request, options) => firstOf(stream(request, options))
  const dataVersion = await firstOf(exchange('dataVersion'))
  function handler(h) {
    const version = versionOf(h)
    if (version === dataVersion) return graph
    const other = versions.get(version)
    if (!other || other.dataVersion !== version) throw Error('No handler in scope for data version '+version)
    return other
  }
  const reader = h => versionOf(h) === dataVersion ? store : handler(h).store
  function address(h) {
    if (versionOf(h) !== dataVersion) {
      handler(h)
      throw Error('Migrate the foreign node before using it in a local row')
    }
    return BigInt(h.slice(dataVersion.length+1))
  }
  if (postgres !== undefined) {
    if (store || source) throw Error('Multiple storage handlers')
    store = persistent(await postgresStore(postgres,exchange),exchange,symbol,address,reader)
  }
  if (!store) {
    const io = source ?? (globalThis.process?.versions?.node ? await directory(name,exchange) : await indexed(name))
    store = persistent(io,exchange,symbol,address,reader)
  }
  const stdlib = await firstOf(exchange('stdlib'))
  const symbols = new Map()
  function text(value) {
    if (typeof value !== 'string') throw new Error('Expected a string')
    return firstOf(exchange('symbol ' + value))
  }
  function symbol(name) {
    if (typeof name !== 'string' || !name || name.includes('\0')) throw new Error('Invalid alias')
    if (!symbols.has(name)) symbols.set(name,text(name))
    return symbols.get(name)
  }
  // A scope is just a relation. Only its demanded alias has to be functional.
  async function lookup(scope, name) {
    const term = await symbol(name)
    let found
    for await (const witness of evaluate(wholeKey, {scope,term})) {
      if (found !== undefined) throw new Error('Ambiguous binding ' + name)
      found = await at(witness,0)
    }
    if (found === undefined) throw new Error('Missing binding ' + name)
    return found
  }
  async function bind(scope, name, value) {
    const binding = await store.make([[handle(value),await symbol(name)]])
    try {
      return await invoke('bind',{scope,binding})
    } catch (error) {
      if (error.event === undefined) throw error
      throw new Error('Alias already bound in scope: ' + name,{cause:error})
    }
  }
  async function named(fields) {
    const rows = []
    for (const [name,value] of Object.entries(fields)) {
      if (value !== undefined) rows.push([handle(value),await symbol(name)])
    }
    return store.make(rows)
  }
  const indices = [await store.make([])]
  async function index(n) {
    if (!Number.isSafeInteger(n) || n < 0) throw new Error('invalid position')
    while (indices.length <= n) {
      const i = indices.length
      indices[i] = await store.make([[indices[0],indices[i-1]]])
    }
    return indices[n]
  }
  async function record(...values) {
    const rows = []
    for (const [i,v] of values.entries()) if (v !== undefined) rows.push([handle(v),await index(i)])
    return store.make(rows)
  }
  async function at(h,i) {
    for await (const [,v] of scan(h,await index(i))) return v
  }
  async function apply(program,input) {
    const argument = typeof input === 'string' ? handle(input) : await named(input)
    return store.make([[argument,handle(program)]])
  }
  async function* evaluate(program,input,options) {
    for await (const event of stream(await apply(program,input),options)) {
      const result = await at(event,0)
      if (result === undefined) {
        const error = new Error('Unresolved graph request')
        error.event = event
        throw error
      }
      yield result
    }
  }
  // Await each consumer before requesting another proof. Leaving the loop
  // closes the reactor continuation and any suspended provider cursors.
  async function query(name,input,onResult,options) {
    if (typeof onResult !== 'function') throw new TypeError('Expected a result callback')
    const signal = options?.signal
    signal?.throwIfAborted()
    const program = await lookup(options?.scope ?? stdlib,name)
    signal?.throwIfAborted()
    for await (const answer of evaluate(program,input,options)) {
      signal?.throwIfAborted()
      if (await onResult(answer) === false) return false
    }
    return true
  }
  async function invoke(name,input,options) {
    let first
    await query(name,input,result => { first = result; return false },options)
    return first
  }
  // Only grant graphs enter the request. Handler authority stays local.
  async function* resolve(scope,term,grants=[],evaluator=undefined) {
    const handlers = new Map(), graphs = []
    for (const [i,{graph,handle}] of grants.entries()) {
      handlers.set(await index(i),handle)
      graphs.push(graph)
    }
    const program = await lookup(stdlib,'eval')
    const root = await apply(program,{scope,term,evaluator,grants:await record(...graphs)})
    for await (const event of stream(root)) {
      const request = await at(event,2)
      if (!request) { yield event; continue }
      const handler = handlers.get(await at(request,0))
      if (typeof handler !== 'function') throw new Error('No handler in scope for grant')
      const witness = await at(request,1)
      const rows = await handler(await at(witness,0),witness)
      if (rows !== undefined) yield* stream(await apply(program,{scope,term,evaluator,rows}))
    }
  }
  // Bootstrap the whole-key evaluator with the store's exact-key cursor.
  let wholeKey
  for await (const [,program] of scan(stdlib,await symbol('lookup'))) {
    if (wholeKey !== undefined) throw new Error('Ambiguous stdlib lookup')
    wholeKey = program
  }
  if (!wholeKey) throw new Error('Missing stdlib lookup')
  const empty = await index(0)
  const capability = async (key,plan = empty) => store.make([[await record(plan),handle(key)]])
  // Authorize exactly one mutable head. The graph constructs the version
  // and selects its predecessor. A failed compare-exchange yields no answer.
  async function reference(branch) {
    if (typeof store.publish !== 'function') throw new Error('Store cannot publish')
    const scope = await lookup(stdlib,'reference')
    const cap = await lookup(scope,'compareExchange')
    const handlers = new Map([[cap,async version => {
      let previous
      await query('previous',version,v => {
        if (previous !== undefined) throw new Error('Ambiguous previous version')
        previous = v
      },{scope})
      if (await store.publish(branch,previous,version)) return version
    }]])
    return {scope,handlers}
  }
  // Parallel.push, declaration and reference are ordinary rows. The HTTP
  // boundary constructs its own frame and never accepts one from a caller.
  const pair = (v,k) => store.make([[handle(v),handle(k)]])
  async function frame(fields,outer=empty) {
    const declarations = [], args = []
    for (const [name,value] of Object.entries(fields)) {
      const slot = await symbol(name)
      declarations.push([slot,slot])
      args.push([handle(value),slot])
    }
    return pair(await pair(await store.make(declarations),await store.make(args)),outer)
  }
  // Session identity is independent of the principal's local graph encoding.
  const sessionIdentity = identity => identity
    ? encodeURIComponent(identity.user)+'/'+encodeURIComponent(identity.device ?? '') : '-'
  async function principalFor(role,{user,device}) {
    if (typeof user !== 'string' || !user ||
        device !== undefined && (typeof device !== 'string' || !device)) throw Error('Invalid principal')
    const fields = {role:await symbol(role),user:await text(user)}
    if (device !== undefined) fields.device = await text(device)
    return frame(fields)
  }
  async function clause(fields,value) {
    const left = [], bound = []
    for (const [name,arg] of Object.entries(fields)) {
      const slot = await symbol(name), ref = await pair(empty,slot)
      left.push([slot,ref])
      bound.push([handle(arg),ref])
    }
    return pair(await store.make(left),await pair(value,await store.make(bound)))
  }
  const contextHead = 'graphlang.context'
  const contextScope = async () => (await store.head(contextHead)) ?? empty
  const local = {demands:new Map(), sinks:new Map()}
  const denied = () => { throw Error('Object unavailable in this modality') }
  async function runIn(scope,term,context,emit) {
    return query('instantiate',{scope,term,context},async proof=>emit(await invoke('value',proof),proof))
  }
  // A subscription belongs to the authenticated channel. Only transport
  // continuations are ephemeral. Definitions survive reopening the store.
  function refresh(sub,scope) {
    sub.pending = sub.pending.then(async()=>{
      if (!sub.active) return
      const results = []
      const deliver = async (value,old) => {
        if (sub.active && await sub.emit(value,old) === false) sub.active = false
        return sub.active
      }
      await runIn(await scope,sub.term,sub.context,async (root,proof)=>{
        if (sub.live) results.push([root,proof])
        return sub.results === undefined ? deliver(root) : sub.active
      })
      if (!sub.live || !sub.active) return
      const after = await store.make(results)
      if (sub.results !== undefined) {
        await query('delta',{before:sub.results,after},async change=>{
          for await (const [,root] of scan(change,await symbol('before')))
            if (!await deliver(undefined,root)) return false
          for await (const [,root] of scan(change,await symbol('after')))
            if (!await deliver(root)) return false
          return sub.active
        })
      }
      sub.results = after
    })
    return sub.pending
  }
  // The graph maps demands to continuation identities. JS retains only
  // the live endpoints and outstanding deliveries for each identity.
  let listeners = Promise.resolve(empty)
  const endpoints = new Map()
  function editListener(edit) {
    const pending = listeners.then(node=>invoke('change',{node,...edit}))
    const prior = listeners
    listeners = pending.catch(()=>prior)
    return pending
  }
  async function listen(ch,id,term,context,emit,live) {
    if (ch.demands.has(id)) return denied()
    const sub = {term,context,emit,live,active:true,pending:Promise.resolve()}
    ch.demands.set(id,sub)
    try {
      if (live) {
        const token = await text(crypto.randomUUID())
        const row = await pair(token,term)
        if (!sub.active) return
        await editListener({after:row})
        if (!sub.active) { await editListener({before:row}); return }
        sub.token = token
        sub.row = row
        endpoints.set(token,{ch,id,sub})
      }
      await refresh(sub,contextScope())
    } catch (e) { sub.active = false; throw e }
    finally { if ((!live || !sub.active) && ch.demands.get(id) === sub) stop(ch,id) }
  }
  function stop(ch,id) {
    const sub = ch.demands.get(id)
    if (sub?.delivery) ch.copies.delete(sub.delivery)
    if (sub) sub.active = false
    if (sub?.row) {
      endpoints.delete(sub.token)
      editListener({before:sub.row})
    }
    ch.demands.delete(id)
  }
  function release(ch) {
    ch.lifetime?.abort()
    ch.copies?.clear()
    for (const id of ch.demands.keys()) stop(ch,id)
    ch.sinks.clear()
  }
  async function rewrite(term,before,after) {
    if (!before && !after) throw Error('Expected a rewrite')
    const prior = before && await pair(before,term), next = after && await pair(after,term)
    for (;;) {
      const head = await store.head(contextHead)
      const scope = await invoke('change',
        {node:head ?? empty,before:prior,after:next})
      if (!await store.publish(contextHead,head,scope)) continue
      await query('route',{scope:await listeners,term},token=>{
        const target = endpoints.get(token)
        if (!target) return
        const {ch,id,sub} = target
        const retire = () => { if (ch.demands.get(id) === sub) stop(ch,id) }
        refresh(sub,scope).then(()=>{if (!sub.active) retire()},retire)
      })
      return scope
    }
  }
  async function depend(term,onResult,{peer,live=false,context,signal}={}) {
    signal?.throwIfAborted()
    const id = crypto.randomUUID()
    const ch = peer === undefined ? local : channels.get(peer)
    if (!ch) throw Error('Peer is not connected')
    if (ch !== local && context !== undefined) throw Error('Peer supplies the context')
    const cancel = async () => {
      signal?.removeEventListener('abort',cancel)
      if (ch === local) stop(ch,id)
      else if (ch.sinks.delete(id) && live) await ch.send('cancel '+id).catch(()=>{})
    }
    signal?.addEventListener('abort',cancel,{once:true})
    try {
      if (ch === local) {
        const env = context ?? await frame({local:empty})
        signal?.throwIfAborted()
        await listen(ch,id,term,env,(root,old)=>onResult(root && {store,root,lookup,query,call:invoke},old),live)
      } else {
        ch.sinks.set(id,async (root,old,token)=>onResult(root && await view(ch.send,term,root,token),old))
        handler(term)
        await ch.send([live?'listen':'query',id,term].join(' '))
      }
      signal?.throwIfAborted()
      if (!live) await cancel()
      return cancel
    } catch (e) { await cancel(); throw e }
  }
  async function supply(message,ch) {
    const [op,alias,root,offset,...path] = message.split(' ')
    const context = ch.principal ?? empty
    if (op === 'cancel') { stop(ch,alias); return 'ok' }
    if (op === 'pull') {
      const copy = ch.copies?.get(alias)
      if (!copy || copy.busy) return denied()
      copy.busy = true
      try {
        if (root) {
          if (copy.stream) return denied()
          copy.stream = pages(store,copy.allowed,message.split(' ').slice(2))
        }
        if (!copy.stream) return denied()
        const {value} = await copy.stream.next()
        if (!value || !ch.copies.has(alias)) return denied()
        if (value.startsWith('=')) copy.stream = undefined
        return value
      } finally { copy.busy = false }
    }
    if (op === 'answer' || op === 'retract') {
      const sink = ch.sinks.get(alias)
      if (!sink) return 'stop'
      handler(root)
      const more = op === 'answer' ? await sink(root,undefined,offset) : await sink(undefined,root)
      if (more === false) ch.sinks.delete(alias)
      return more === false ? 'stop' : 'ok'
    }
    if (op === 'listen' || op === 'query') {
      if (!/^[0-9a-f-]{36}$/.test(alias)) return denied()
      address(root)
      await listen(ch,alias,root,context,async (value,old)=>{
        if (!value) return await ch.send('retract '+alias+' '+old) === 'ok'
        const token = crypto.randomUUID()
        const sub = ch.demands.get(alias)
        if (!sub?.active) return false
        sub.delivery = token
        const copy = {allowed:new Set([value])}
        ch.copies ??= new Map()
        ch.copies.set(token,copy)
        try { return await ch.send(['answer',alias,value,token].join(' ')) === 'ok' }
        finally {
          delete sub.delivery
          ch.copies.delete(token)
          await copy.stream?.return()
        }
      },op==='listen')
      return 'ok'
    }
    if (op !== 'read' && op !== 'size') return denied()
    address(alias)
    address(root)
    let h
    await runIn(await contextScope(),alias,context,value=>{
      if (value === root) { h = value; return false }
    })
    if (!h || path.length % 3) return denied()
    for (let i=0;i<path.length;i+=3) {
      const [v,k,side] = path.slice(i,i+3)
      address(v); address(k)
      let found = false
      for await (const [,value] of store.seek(h,k)) if (v === value) { found = true; break }
      if (!found) return denied()
      h = side === 'v' ? v : k
    }
    const file = await storage.get(store)(h)
    try {
      if (op === 'size') return String(file.size)
      const i = Number(offset)
      if (op !== 'read' || !Number.isSafeInteger(i) || i < 0 || i*128 >= file.size) return denied()
      return hex(await file.read(i))
    } finally { await file.close?.() }
  }
  // Keep the result cursor isolated. Each read must still follow a live
  // derivation and exact edges from its answer.
  async function view(send,alias,root,token) {
    const routes = new Map([[root,'']])
    const io = {
      observed(h,v,k) {
        if (!routes.has(h)) return
        const path = routes.get(h)+' '+v+' '+k
        if (!routes.has(v)) routes.set(v,path+' v')
        if (!routes.has(k)) routes.set(k,path+' k')
      },
      async open(h) {
        const path = routes.get(h)
        if (path === undefined) return denied()
        const rpc = (op,i) => send([op,alias,root,i].join(' ')+path)
        const size = Number(await rpc('size',0))
        if (!Number.isSafeInteger(size) || size<0) throw Error('Invalid block size')
        return {size,read:async i=>unhex(await rpc('read',i))}
      },
      head:denied,write:denied
    }
    const width = root.length
    const decoder = reactors.get(handler(root))
    if (!decoder) throw Error('Missing remote reader for '+versionOf(root))
    const result = {...await load({bytes:decoder,[provider]:io}),root}
    copies.set(result,async keys=>{
      let request = 'pull '+token+' '+keys.join(' ')
      let rows = [], index = 0
      for (;;) {
        const page = await send(request)
        if (!/^[+=]/.test(page)) return denied()
        for (let i=1;i<page.length;) {
          if (page[i]==='.') {
            if (await result.store.make(rows) !== keys[index++]) throw Error('Invalid answer address')
            rows = []
            i++
          } else {
            if (page.length-i < 2*width) throw Error('Incomplete answer row')
            rows.push([page.slice(i,i+width),page.slice(i+width,i+2*width)])
            i += 2*width
          }
        }
        if (page.startsWith('=')) break
        request = 'pull '+token
      }
      if (rows.length || index !== keys.length) throw Error('Incomplete answer')
    })
    return result
  }
  // The stream ticket is private transport state, never the principal or
  // the public graph key. Reauthenticate on every request, including replies.
  const channels = new Map(), tickets = new Map()
  const observers = new Set()
  function notify(observer,ch) {
    const {signal} = ch.lifetime
    Promise.resolve().then(()=>{
      if (!signal.aborted && observers.has(observer)) return observer(ch.key,ch.identity,signal)
    }).catch(e=>{ if (!signal.aborted) console.error(e) })
  }
  function joined(ch,identity) {
    ch.lifetime = new AbortController()
    ch.identity = identity && Object.freeze({user:identity.user,device:identity.device})
    channels.set(ch.key,ch)
    for (const observer of observers) notify(observer,ch)
  }
  function onPeer(observer) {
    observers.add(observer)
    for (const ch of new Set(channels.values())) if (ch.lifetime) notify(observer,ch)
    return ()=>observers.delete(observer)
  }
  let peers = empty, updates = Promise.resolve()
  function presence(id,library,principal) {
    const update = updates.then(async()=>{
      const key = await symbol(id)
      if (library) {
        const peer = await named({stdlib:await text(library),dataVersion:await text(versionOf(library)),principal})
        peers = await invoke('bind',{scope:peers,binding:await store.make([[peer,key]])})
      } else {
        const peer = await lookup(peers,id)
        peers = await invoke('remove',{node:peers,before:await store.make([[peer,key]])})
      }
    })
    updates = update.catch(()=>{})
    return update
  }
  async function register(req,res,{origin,authenticate}={}) {
    const from = req.headers.origin
    if (from && from !== (origin ?? (req.socket.encrypted ? 'https://' : 'http://')+req.headers.host)) {
      res.writeHead(403).end()
      return
    }
    if (from) res.setHeader('Access-Control-Allow-Origin',from)
    res.setHeader('Cache-Control','no-store')
    if (req.method === 'OPTIONS') {
      res.writeHead(204,{'Access-Control-Allow-Methods':'POST, GET',
        'Access-Control-Allow-Headers':'Authorization, X-Graphlang-Session'}).end()
      return
    }
    if (req.method === 'POST') {
      const ticket = req.headers['x-graphlang-session']
      const ch = tickets.get(ticket)
      if (!ch || (ch.origin && ch.origin !== from)) return res.writeHead(403).end()
      const revoke = () => {
        ch.res.end()
        res.writeHead(401).end()
      }
      let principal,identity
      try {
        identity = await authenticate?.(req)
        if (!identity && req.headers.authorization) return revoke()
        if (identity) principal = await principalFor('client',identity)
      } catch { return revoke() }
      try {
        let message = ''
        for await (const chunk of req) message += chunk.toString()
        if (!tickets.has(ticket)) return denied()
        if (message === 'join') {
          if (ch.joined) return denied()
          ch.joined = true
          ch.principal = principal
          await presence(ch.id,ch.library,principal)
          if (!tickets.has(ticket)) return denied()
          joined(ch,identity)
          return res.end(sessionIdentity(identity))
        }
        if (!ch.joined || principal !== ch.principal) return revoke()
        if (message.startsWith('receive ')) {
          const request = ch.pending.get(message.slice(8))
          if (!request) return denied()
          return res.end(request.message)
        }
        if (message.startsWith('reply ')) {
          const [,id,result] = message.split(' ')
          const pending = ch.pending.get(id)
          if (!pending) return denied()
          ch.pending.delete(id)
          if (!result || result === '-') pending.reject(Error('Object unavailable in this modality'))
          else pending.resolve(result)
          return res.end('ok')
        }
        const answer = await supply(message,ch)
        if (!tickets.has(ticket)) return denied()
        res.end(answer)
      } catch { res.writeHead(403).end() }
      return
    }
    const params = new URL(req.url,'http://localhost').searchParams
    const library = params.get('stdlib')
    try { versionOf(library) } catch { return res.writeHead(400).end() }
    if (req.method !== 'GET' || req.headers.accept !== 'text/event-stream') {
      res.writeHead(400).end()
      return
    }
    const id = crypto.randomUUID(), ticket = crypto.randomUUID(), key = await symbol(id)
    if (res.destroyed) return
    const pending = new Map()
    const ch = {id,key,library,demands:new Map(),sinks:new Map(),pending,origin:from,res,send:message=>new Promise((resolve,reject)=>{
      if (res.destroyed || !tickets.has(ticket)) return reject(Error('Disconnected'))
      const seq = crypto.randomUUID()
      pending.set(seq,{resolve,reject,message})
      res.write(`data: ask ${seq}\n\n`)
    })}
    tickets.set(ticket,ch)
    res.once('close',()=>{
      release(ch)
      tickets.delete(ticket)
      channels.delete(key)
      for (const item of pending.values()) item.reject(Error('Disconnected'))
      if (ch.joined) presence(id).catch(e=>console.error(e))
    })
    res.writeHead(200,{'Content-Type':'text/event-stream','X-Accel-Buffering':'no'})
    res.write(`data: hello ${id} ${ticket} ${stdlib}\n\n`)
  }
  let events, session, detach, connect
  const waiting = new Set()
  function connected() {
    if (session?.joined) return Promise.resolve(session.key)
    if (!events) return Promise.reject(Error('Peer is not connected'))
    return new Promise((resolve,reject)=>waiting.add({resolve,reject}))
  }
  function disconnect() {
    if (!session) return
    const {id,key,joined} = session
    release(session)
    session = undefined
    channels.delete(key)
    channels.delete(undefined)
    if (joined) presence(id).catch(e=>console.error(e))
  }
  function suspend() {
    events?.close()
    events = undefined
    for (const waiter of waiting) waiter.reject(Error('Peer is not connected'))
    waiting.clear()
    disconnect()
  }
  if (endpoint) {
    const url = new URL(endpoint,globalThis.location?.href)
    if (!['http:','https:'].includes(url.protocol)) throw new Error('Expected an HTTP endpoint')
    url.searchParams.set('stdlib',stdlib)
    connect = () => {
      if (events) return
      const source = new EventSource(url)
      events = source
      source.onerror = () => { if (events === source) disconnect() }
      source.onmessage = async ({data}) => {
        if (events !== source) return
        const [op,id,...args] = data.split(' ')
        if (op === 'ask' && session) {
          const current = session
          if (!current.joined) {
            try { await connected() } catch { return }
            if (session !== current) return
          }
          const {send} = session
          let result = '-'
          try {
            result = await supply(await send('receive '+id),current)
          } catch {}
          await send('reply '+id+' '+result).catch(()=>{ if (session === current) disconnect() })
          return
        }
        const [ticket,library] = args
        try { versionOf(library) } catch { return suspend() }
        if (op !== 'hello' || session || !/^[0-9a-f-]{36}$/.test(id) ||
            !/^[0-9a-f-]{36}$/.test(ticket)) return
        const ch = session = {id,demands:new Map(),sinks:new Map()}
        try {
          const identity = await credentials?.()
          const send = async body=>{
            const current = await credentials?.()
            if (session !== ch || current?.user !== identity?.user || current?.device !== identity?.device) return denied()
            const headers = {'X-Graphlang-Session':ticket}
            if (current) {
              if (!current.token || (url.protocol !== 'https:' &&
                  !['localhost','127.0.0.1','[::1]'].includes(url.hostname))) return denied()
              headers.Authorization = 'Bearer '+current.token
            }
            const response = await fetch(url,{method:'POST',headers,body,credentials:'omit',redirect:'error'})
            if (response.status === 401 && session === ch) suspend()
            if (!response.ok || session !== ch) return denied()
            return response.text()
          }
          if (await send('join') !== sessionIdentity(identity)) return denied()
          const principal = identity && await principalFor('server',identity)
          const key = await symbol(id)
          if (session !== ch) return
          Object.assign(ch,{key,principal,send,joined:true})
          await presence(id,library,principal)
          if (session === ch) {
            joined(ch,identity)
            for (const waiter of waiting) waiter.resolve(key)
            waiting.clear()
          }
        } catch (e) {
          if (session === ch) { suspend(); console.error(e) }
        }
      }
    }
    connect()
    globalThis.addEventListener?.('pagehide',suspend)
    globalThis.addEventListener?.('pageshow',connect)
    detach = () => {
      globalThis.removeEventListener?.('pagehide',suspend)
      globalThis.removeEventListener?.('pageshow',connect)
    }
  }
  async function reconnect() {
    if (!connect) throw Error('Missing endpoint')
    suspend()
    connect()
    return connected()
  }
  function close() {
    observers.clear()
    release(local)
    for (const {res} of tickets.values()) res.end()
    detach?.()
    connect = undefined
    suspend()
    store.close?.()
  }
  const graph = {store,stdlib,dataVersion,versionOf,handler,
    migrate:(root,from=handler(root))=>adopt(store,from,root,true),
    empty,adopt:(from,root)=>adopt(store,from,root),reference,register,onPeer,connected,reconnect,frame,clause,rewrite,depend,close,peers:async()=>{await updates;return peers},text,symbol,lookup,bind,named,evaluate,query,call:invoke,capability,
    index,record,at,apply,stream,first,resolve}
  reactors.set(graph,bytes)
  return graph
}
