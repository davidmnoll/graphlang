const optional = name => import(/* @vite-ignore */ name)
const encoder = new TextEncoder()
const isRead = message=>typeof message==='string' && /^(account )?read /.test(message)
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
const digestTextBytes = async bytes=>hex(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)))
const digestText = value=>digestTextBytes(encoder.encode(value))
const encodeField = value=>hex(encoder.encode(value))
const nativePrefix = 'gl1.', visitorPrefix = 'glv1.'
const deviceCredential = login => [nativePrefix,visitorPrefix].some(prefix=>login?.token?.startsWith(prefix))
async function credential(client,user,app,prefix=nativePrefix) {
  if (typeof client !== 'string' || !client || client.includes('\0')) throw Error('Expected a client identifier')
  const secret = hex(crypto.getRandomValues(new Uint8Array(32)))
  const token = [prefix.slice(0,-1),encodeField(user),encodeField(client),encodeField(app ?? ''),secret].join('.')
  return {user,client,...(app ? {app} : {}),token}
}
function issuerOrigin(issuer) {
  const url = new URL(issuer)
  if (url.origin !== issuer || !(url.protocol === 'https:' ||
    (url.protocol === 'http:' && ['localhost','127.0.0.1','[::1]'].includes(url.hostname))))
    throw Error('Expected HTTPS issuer origin or local development server')
  return issuer
}
export function authClient(issuer,{request=fetch}={}) {
  issuerOrigin(issuer)
  async function post(path,fields,token) {
    const response = await request(issuer+path,{method:'POST',redirect:'error',credentials:'omit',
      headers:token ? {Authorization:'Bearer '+token} : {},body:new URLSearchParams(fields)})
    if (!response.ok) throw Error('Account request denied')
    return response.json()
  }
  function passwordFields({password,confirmPassword}) {
    if (!password || password!==confirmPassword) throw Error('Passwords must match')
    return {password,confirmPassword}
  }
  return {
    async register({username,activation,...fields}) {
      return post('/register',{username,...passwordFields(fields),...(activation ? {activation} : {})})
    },
    login:({username,password,client})=>post('/login',{username,password,client}),
    guest:(client=crypto.randomUUID())=>post('/guest',{client}),
    promote:(token,{username,...fields})=>post('/promote',{username,...passwordFields(fields)},token),
    changePassword:(token,{currentPassword,...fields})=>post('/change-password',
      {currentPassword,...passwordFields(fields)},token),
    resetPassword:(token,fields)=>post('/reset-password',passwordFields(fields),token),
    deleteAccount:(token,currentPassword)=>post('/delete-account',{currentPassword},token),
    createLink:(name,token,{once=false,readOnly=false,expiresAt}={})=>post('/links',
      {name,once:String(once),readOnly:String(readOnly),...(expiresAt===undefined ? {} : {expiresAt:String(expiresAt)})},token),
    redeem:(link,client=crypto.randomUUID())=>post('/redeem',{link,client}),
    revokeLink:(link,token)=>post('/revoke-link',{link},token),
    provision:(username,token)=>post('/accounts',{username},token),
    // Use the verified ID token subject. The opaque bearer identifies this client.
    appCredentials:async (app,user,token)=>({app,user,client:await digestText(token),token})
  }
}


async function browserKeys(secret,name) {
  const material = await crypto.subtle.importKey('raw',secret,'HKDF',false,['deriveKey'])
  const derive = (label,algorithm,usages)=>crypto.subtle.deriveKey({
    name:'HKDF',hash:'SHA-256',salt:encoder.encode(name),info:encoder.encode(label)
  },material,algorithm,false,usages)
  return {
    index:await derive('graphlang.index',{name:'HMAC',hash:'SHA-256',length:256},['sign']),
    data:await derive('graphlang.records',{name:'AES-GCM',length:256},['encrypt','decrypt'])
  }
}

async function indexed(name,indexedDB,keys) {
  // Encrypt independently seekable records. Authenticate their position too.
  const slot = async id => keys
    ? hex(new Uint8Array(await crypto.subtle.sign('HMAC',keys.index,encoder.encode(id)))) : id
  const params = (id,iv)=>({name:'AES-GCM',iv,additionalData:encoder.encode(JSON.stringify(id))})
  async function seal(id,value) {
    if (!keys) return value
    const iv = crypto.getRandomValues(new Uint8Array(12))
    const ciphertext = await crypto.subtle.encrypt(params(id,iv),keys.data,value)
    return new Uint8Array([...iv,...new Uint8Array(ciphertext)])
  }
  async function open(id,value) {
    if (!keys || value === undefined) return value
    return new Uint8Array(await crypto.subtle.decrypt(params(id,value.slice(0,12)),keys.data,value.slice(12)))
  }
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
    async device(identity,value) {
      const id = await slot('device')
      if (value === undefined) return open([id,identity],await get(id))
      const wrapped = value && await seal([id,identity],value)
      const tx = db.transaction('blocks','readwrite',{durability:'strict'})
      const target = tx.objectStore('blocks')
      if (wrapped) target.put(wrapped,id)
      else target.delete(id)
      await new Promise((resolve,reject)=>{
        tx.oncomplete = resolve
        tx.onabort = ()=>reject(tx.error)
      })
    },
    async head(key) {
      const id = await slot('ref-'+key)
      return open(id,await get(id))
    },
    async open(h) {
      h = await slot(h)
      const size = await get(h)
      if (size === undefined) throw new Error('Unknown node '+h)
      return {size,read:async i=>open([h,i],await get([h,i]))}
    },
    async write(batch,ref) {
      const records = []
      for (const [node,{bytes}] of batch) {
        const h = await slot(node)
        records.push([h,bytes.length])
        for (let i=0;i<bytes.length;i+=128) {
          const id = [h,i/128]
          records.push([id,await seal(id,bytes.slice(i,i+128))])
        }
      }
      // Crypto awaits cannot run inside an IDB transaction. Compare the
      // exact ciphertext we authenticated before entering the write.
      const k = ref && await slot('ref-'+ref.key)
      const prior = ref && await get(k)
      const matches = ref && (prior === undefined ? ref.old === undefined :
        ref.old && hex(await open(k,prior)) === hex(ref.old))
      const next = ref && await seal(k,ref.bytes)
      const tx = db.transaction('blocks','readwrite',{durability:'strict'})
      const target = tx.objectStore('blocks')
      let moved = false
      const done = new Promise((resolve,reject) => {
        tx.oncomplete = () => resolve(moved)
        tx.onabort = () => reject(tx.error ?? new Error('Storage transaction aborted'))
      })
      for (const [id,data] of records) target.put(data,id)
      if (matches) {
        const current = target.get(k)
        current.onsuccess = () => {
          const old = current.result
          if (old === undefined ? prior === undefined : prior && hex(old) === hex(prior)) {
            target.put(next,k)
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
async function executable() {
  const fs = await import('node:fs/promises')
  const {fileURLToPath} = await import('node:url')
  const local = fileURLToPath(new URL('../../formal/.lake/build/bin/graphlang',import.meta.url))
  return await fs.access(local).then(()=>local,()=>'graphlang')
}

// Keep the descriptor alive until explicit close, or reclaim it if the
// entire reader (including any active cursors) becomes unreachable.
const abandonedPacks = new FinalizationRegistry(file=>file.close().catch(console.error))
async function directory(path,exchange) {
  const fs = await import('node:fs/promises')
  const {resolve,join} = await import('node:path')
  const {spawn} = await import('node:child_process')
  const exe = await executable()
  path = resolve(path)
  const {watch} = await import('node:fs')
  // Share the in-flight open too. The pack is append-only, so positions
  // remain valid while each new lookup observes the latest file size.
  let pack, closing
  const reader = {
    async watch(key,notify) {
      await fs.mkdir(path,{recursive:true})
      const watcher = watch(path,(_,file)=>{
        if (!file || file==='ref-'+key) notify()
      })
      watcher.on('error',error=>console.error('Graphlang file notifications stopped',error))
      return ()=>watcher.close()
    },
    async head(key) {
      try { return await fs.readFile(join(path,'ref-'+key)) }
      catch (e) { if (e.code !== 'ENOENT') throw e }
    },
    async open(h) {
      if (closing) throw Error('Store closed')
      pack ??= fs.open(join(path,'graph.pack'),'r').then(file=>{
        abandonedPacks.register(reader,file,reader)
        return file
      },error=>{
        pack = undefined
        throw error
      })
      const file = await pack
      const read = async i => {
        const bytes = new Uint8Array(128)
        const {bytesRead} = await file.read(bytes,0,128,128*i)
        if (bytesRead !== 128) throw new Error('Short storage record')
        return bytes
      }
      const {size,nlink} = await file.stat()
      if (!nlink) throw Error('Store pack removed')
      for await (const [start,count] of exchange('store locate '+h+' '+size,{file:{read}})) {
        return {size:Number(count)*128,read:i=>read(Number(start)+i)}
      }
      throw Error('Unknown node')
    },
    close() {
      return closing ??= pack ? pack.then(file=>{
        abandonedPacks.unregister(reader)
        return file.close()
      },()=>{}) : Promise.resolve()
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
  return reader
}
// The caller owns the PostgreSQL pool. Only the storage reactor receives
// this capability. Evaluated programs and peer messages cannot submit SQL.
async function postgresStore(pool,exchange,owner) {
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
    for await (const [answer] of exchange('store '+(owner ? 'account '+owner+' ' : '')+'pg'+command,{sql})) return answer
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

const hosting = Symbol('trusted local mount')
const provider = Symbol('storage')
const workspace = Symbol('account')
const connections = new WeakMap()
const storage = new WeakMap()
// The source instance supplies the kernel and local policy for a transfer.
const transferChecks = new WeakMap()
const reactors = new WeakMap()

function versionOf(h) {
  const match = typeof h === 'string' && /^([A-Za-z0-9]+)-([0-9]{78})$/.exec(h)
  if (!match || BigInt(match[2]) >= 1n<<256n) throw Error('Invalid Graphlang address')
  return match[1]
}
// A bulk copy walks only the offered root. Insertion order defines the
// wire dictionary, so a page can span any number of dependency levels.
const senders = new WeakMap()
const upstream = new WeakMap()
const pageBytes = 64 * 1024
// A receipt belongs to a receiving store and a live channel. It records
// complete checked closures only. A local CID alone proves no possession.
const transfers = new WeakMap()
function receipts(send,target,source) {
  if (!source || !target || upstream.has(target)) return
  if (!transfers.has(send)) transfers.set(send,new WeakMap())
  const stores = transfers.get(send)
  if (!stores.has(target)) stores.set(target,new Map())
  const peers = stores.get(target)
  if (!peers.has(source)) peers.set(source,new Set())
  return peers.get(source)
}

async function present(store,h) {
  try {
    const file = await storage.get(store).open(h)
    await file.close?.()
    return true
  } catch (e) {
    if (e.code==='ENOENT' || /^(unknown node|missing node)/i.test(e.message)) return false
    throw e
  }
}

// Bound concurrent node observations per channel, including separate
// transfers. This controls IO pressure only, never evaluation depth.
const pools = new WeakMap()
function transferPool(send,limit) {
  if (!pools.has(send)) {
    const waiting = []
    let active = 0
    pools.set(send,async run=>{
      if (active===limit) await new Promise(resolve=>waiting.push(resolve))
      else active++
      try { return await run() }
      finally {
        if (waiting.length) waiting.shift()()
        else active--
      }
    })
  }
  return pools.get(send)
}

// A challenge covers one block's canonical rows. Its children are
// independently checked or fetched before any new blocks are installed.
async function evidence(store,h,nonce,children) {
  let data = 'Graphlang rows '+nonce+' '+h+' '
  for await (const [v,k] of store.rows(h)) {
    children.add(v).add(k)
    data += v+k
    if (data.length>=pageBytes) data = await digestText(data)
  }
  return digestText(data)
}

async function* pages(copy,h) {
  const ids = new Map()
  function encode(key) {
    if (ids.has(key)) return '@'+ids.get(key)+';'
    ids.set(key,ids.size)
    copy.reached.add(key)
    return key
  }
  let page = ''
  for await (const [v,k] of copy.from.rows(h)) {
    page += encode(v)+encode(k)
    if (page.length>=pageBytes) { yield '+'+page; page='' }
  }
  yield '='+page
}

async function adopt(target,from,root,migrate=false,options) {
  const remote = upstream.get(from.store)
  if (target!==from.store && !remote) await transferChecks.get(from.store)?.(root)
  if (remote && !remote.routes.has(root) && !storage.get(from.store).staged.has(root))
    throw Error('Object unavailable in this modality')
  if (remote && remote.routes.has(root)) {
    const destination = !migrate && storage.get(target)
    const copy = await remote.collect(root,destination && target,false,options)
    if (!copy) return
    const {keys,blocks,known} = copy
    if (destination) {
      destination.install(blocks)
      for (const h of keys) {
        remote.verified(target).add(h)
        known?.add(h)
      }
      return root
    }
  }
  const local = !migrate && !upstream.has(target) && !remote && storage.has(target)
  const translated = new Map()
  async function install(h) {
    if (translated.has(h)) return translated.get(h)
    translated.set(h,h)
    if (local && await present(target,h)) return h
    // An edit made in a view has local ancestors and remote leaves.
    // Only a complete transfer can promote a remote edge into this store.
    if (remote && !migrate && h!==root && remote.routes.has(h) && storage.has(target)) {
      // A completed background copy has already installed this exact
      // closure in this destination. Promotion only needs the edited path.
      if (remote.verified(target).has(h)) return h
      const installed = await adopt(target,from,h,false,options)
      translated.set(h,installed)
      return installed
    }
    const rows = []
    for await (const [v,k] of await from.store.rows(h)) {
      const left = await install(v)
      if (left===undefined) return
      const right = await install(k)
      if (right===undefined) return
      rows.push([left,right])
    }
    const next = await target.make(rows)
    if (!migrate && next !== h) throw Error('Copied node address mismatch')
    remote?.verified(target).add(h)
    translated.set(h,next)
    return next
  }
  return install(root)
}

// Only the public library index and its verified immutable blocks are shared.
// Addresses in the index use the same byte order as the native pack.
function libraryIndex(module) {
  const [buffer] = WebAssembly.Module.customSections(module,'graphlang.stdlib')
  if (!buffer) throw Error('Missing Graphlang library index. Rebuild the WASM binary and wrapper together.')
  const table = new DataView(buffer)
  const word = i=>table.getUint32(i,true)
  const count = word(0), offset = i=>8+36*i, edges = offset(count)
  const digest = i=>BigInt('0x'+hex(new Uint8Array(buffer,offset(i),32)))
  const start = i=>i===count ? buffer.byteLength : edges+word(offset(i)+32)
  return {blocks:new Map(),root:digest(word(4)),rows(n,version) {
    let lo=0, hi=count
    while (lo<hi) {
      const mid=Math.floor((lo+hi)/2)
      if (digest(mid)<n) lo=mid+1
      else hi=mid
    }
    if (lo===count || digest(lo)!==n) return
    const cid = pos=>version+'-'+digest(word(pos)).toString().padStart(78,'0')
    const rows=[]
    for (let p=start(lo),end=start(lo+1);p<end;p+=8) rows.push([cid(p),cid(p+4)])
    return rows
  }}
}

function persistent(io,exchange,symbol,address,reader,library) {
  const staged = new Map(), made = new Map(), saved = new Set(), building = new Map()
  async function first(command) {
    for await (const result of exchange('store '+command)) return result
    throw new Error('Missing store response')
  }
  async function make(rows,blocks=staged,index=made,previous) {
    const flat = Array.from(rows,([v,k])=>[v,k]).flat()
    for (const h of flat) address(h)
    const words = flat.length ? ' '+flat.join(' ') : ''
    if (made.has(words)) return made.get(words)
    if (index.has(words)) return index.get(words)
    // Reuse a serialization only after the kernel asks to construct
    // exactly these rows again. Reads never consult a previous frame.
    const prior = previous?.deref()
    const cid = prior?.index.get(words)
    if (cid && prior.blocks.has(cid)) {
      blocks.set(cid,prior.blocks.get(cid))
      index.set(words,cid)
      return cid
    }
    // Parallel frames may construct the same intermediate. Share its
    // encoding, but install it only in frames that supplied all the links.
    let job = building.get(words)
    if (!job) {
      job = first('block'+words).then(([h,block,...order])=>{
        const children = []
        for (const i of order) children.push(flat[2*i],flat[2*i+1])
        return [h,{words,children,bytes:unhex(block)}]
      }).finally(()=>building.delete(words))
      building.set(words,job)
    }
    const [h,item] = await job
    if (!staged.has(h)) blocks.set(h,item)
    index.set(words,h)
    return h
  }
  async function materialize(h) {
    const known = staged.get(h) ?? library.blocks.get(h)
    if (known) return known
    const rows = library.rows(address(h),versionOf(h))
    if (!rows) return
    // Lean constructs the block and checks the build-time address on demand.
    if (await make(rows)!==h) throw Error('Invalid embedded library address')
    const block = staged.get(h)
    library.blocks.set(h,block)
    return block
  }
  function blockFile(h,item) {
    const bytes = item?.bytes
    return bytes ? {size:bytes.length,read:i=>bytes.subarray(i*128,i*128+128)} : io.open(h)
  }
  async function open(h) {
    address(h)
    return blockFile(h,await materialize(h))
  }
  async function* range(h,key,local) {
    address(h)
    const lower = key===undefined ? 0n : address(key)
    let item = local ?? await materialize(h)
    if (!item && key===undefined && io.level) item = await io.level(h)
    if (item) {
      // A constructed block is a complete index, including absent keys.
      // Handles in one version use fixed-width, zero-padded addresses.
      const links = item.children
      let start = 0, end = links.length/2
      if (key!==undefined) while (start<end) {
        const mid = Math.floor((start+end)/2)
        if (links[2*mid+1]<key) start=mid+1
        else end=mid
      }
      for (let i=start; i<links.length/2; i++) {
        const k = links[2*i+1]
        if (key!==undefined && k!==key) break
        io.observed?.(h,links[2*i],k)
        yield [i,links[2*i],k]
      }
      return
    }
    // Disk and remote observations still authenticate each demanded path.
    const upper = key===undefined ? 1n<<256n : lower+1n
    const file = await io.open(h)
    try {
      for await (const [i,v,k] of exchange(`store range ${h} ${file.size} ${lower} ${upper}`,{file})) {
        io.observed?.(h,v,k)
        yield [Number(i),v,k]
      }
    } finally { await file.close?.() }
  }
  async function write(roots,ref,incoming) {
    const checkSession=storage.get(store).checkSession
    if (checkSession) for (const root of roots) await checkSession(root,incoming)
    const remote = upstream.get(incoming?.store)
    const batch = new Map(), seen = new Set(), stack = roots.map(h=>[h,false])
    while (stack.length) {
      const [h,ready] = stack.pop()
      address(h)
      if (ready) { batch.set(h,await materialize(h)); continue }
      if (seen.has(h)) continue
      seen.add(h)
      // Only retained edges cross the durability boundary. A local hit
      // cannot substitute for proof that the sender possesses that subtree.
      if (remote?.routes.has(h) && !library.blocks.has(h) && !remote.verified(store).has(h)) {
        await adopt(store,incoming,h)
      }
      if (saved.has(h)) continue
      const item = await materialize(h)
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
  // Each suspended evaluation owns its scratch blocks. Only reachable
  // outputs and values crossing a handler boundary escape the frame.
  let recent
  function frame(tracking=false) {
    const blocks = new Map(), index = new Map(), previous = recent
    recent = new WeakRef({blocks,index})
    return {
      make:rows=>make(rows,blocks,index,previous),
      async *rows(h) {
        if (!blocks.has(h)) { yield* store.rows(h); return }
        for await (const [,v,k] of range(h,undefined,blocks.get(h))) yield [v,k]
      },
      seek(h,key) {
        if (!blocks.has(h)) return store.seek(h,key)
        return range(h,key,blocks.get(h))
      },
      block:h=>blocks.get(h) ?? staged.get(h) ?? library.blocks.get(h),
      dependencies:tracking ? new Map() : undefined,
      observed(h) {
        if (!this.dependencies || blocks.has(h) || library.blocks.has(h)) return
        const item = staged.get(h)
        if (!item) this.dependencies = undefined
        else if (!this.dependencies.has(h)) this.dependencies.set(h,new WeakRef(item))
      },
      last(h,key,i) {
        const links = (blocks.get(h) ?? staged.get(h))?.children
        return links && (2*i+2===links.length || (key!==undefined && links[2*i+3]!==key))
      },
      retain(...stack) {
        while (stack.length) {
          const h = stack.pop(), item = blocks.get(h)
          if (!item || staged.has(h)) continue
          staged.set(h,item)
          made.set(item.words,h)
          for (const child of item.children) stack.push(child)
        }
      }
    }
  }
  const store = {
    make:rows=>make(rows),
    async *rows(h) {
      const source = reader(h)
      if (source !== store) { yield* await source.rows(h); return }
      for await (const [,v,k] of range(h)) yield [v,k]
    },
    seek(h,key) {
      const source = reader(h)
      if (source !== store) return source.seek(h,key)
      return range(h,key)
    },
    watch:io.watch,
    // Drop reconstructible blocks only. Unpublished edits and their new
    // ancestors stay pinned until their owner releases the view.
    evict() {
      const remote = upstream.get(store)
      let count = 0
      for (const [h,item] of staged) {
        if (library.blocks.has(h)) continue
        if (!saved.has(h) && !(remote?.routes.has(h) && remote.received.delete(h))) continue
        staged.delete(h)
        count++
      }
      if (count) {
        for (const [words,h] of made) if (!staged.has(h)) made.delete(words)
        recent = undefined
      }
      return count
    },
    save(h) { return write([h]) },
    async head(name) {
      const key = typeof name==='string' ? await symbol(name) : name.key
      const draft = upstream.get(store)?.draft
      if (draft) return draft(key)
      const bytes = await io.head(key)
      if (bytes === undefined) return
      const [h] = await first('decodeHead '+key+' '+hex(bytes))
      const file = await io.open(h)
      await file.close?.()
      return h
    },
    async publish(name,expected,next,incoming) {
      const key = typeof name==='string' ? await symbol(name) : name.key
      const draft = upstream.get(store)?.draft
      if (draft) return draft(key,{expected,next})
      const encode = async h => {
        address(h)
        return unhex((await first('encodeHead '+key+' '+h))[0])
      }
      const old = expected === undefined ? undefined : await encode(expected)
      return write([next,key],{key,expected,next,old,bytes:await encode(next)},incoming)
    },
    close() {
      if (upstream.has(store)) {
        upstream.get(store).draft = undefined
        staged.clear()
        made.clear()
        recent = undefined
      }
      return io.close?.()
    }
  }
  storage.set(store,{open,staged,frame,install(blocks) {
    for (const [h,block] of blocks) {
      address(h)
      if (!block) throw Error('Incomplete answer')
    }
    for (const [h,block] of blocks) {
      if (staged.has(h)) continue
      staged.set(h,block)
      made.set(block.words,h)
    }
  }})
  return store
}

function instantiate(module) {
  const instance = new WebAssembly.Instance(module,{})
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
  return {call,module,library:libraryIndex(module)}
}

// Each worker owns a separate Lean heap. The owner keeps all cursors,
// handlers and credentials. Only the existing reactor protocol crosses.
const workerName = 'graphlang-reactor'
const nodeRuntime = !!globalThis.process?.versions?.node
if (nodeRuntime && import.meta.main) {
  const {workerData,parentPort} = await optional('node:worker_threads')
  if (workerData?.graphlang === workerName) {
    const {call} = await instantiate(workerData.module)
    parentPort.on('message',text=>parentPort.postMessage(call(text)))
  }
} else if (typeof WorkerGlobalScope !== 'undefined' && globalThis instanceof WorkerGlobalScope &&
           globalThis.name === workerName) {
  globalThis.onmessage = ({data})=>{
    const {call} = instantiate(data)
    globalThis.onmessage = ({data})=>globalThis.postMessage(call(data))
  }
}

async function reactorPool(core,parallelism=globalThis.navigator?.hardwareConcurrency ?? 1) {
  if (!Number.isSafeInteger(parallelism) || parallelism<1) throw RangeError('Expected positive parallelism')
  const Worker = nodeRuntime ? (await optional('node:worker_threads')).Worker : globalThis.Worker
  const lanes = [{active:0,call:core.call}]
  let draining = false
  function spawn() {
    const worker = new Worker(new URL(import.meta.url),nodeRuntime
      ? {workerData:{graphlang:workerName,module:core.module},execArgv:[]}
      : {type:'module',name:workerName})
    const pending = []
    let failure
    function receive(data) {
      pending.shift()?.resolve(data)
      if (!pending.length) worker.unref?.()
    }
    function stop(error=Error('Graph closed')) {
      if (failure) return
      failure = error
      for (const p of pending.splice(0)) p.reject(error)
      lanes.splice(lanes.indexOf(lane),1)
      worker.terminate()
    }
    const lane = {active:0,stop,call(text) {
      if (failure) throw failure
      const result = Promise.withResolvers()
      worker.ref?.()
      worker.postMessage(text)
      pending.push(result)
      return result.promise
    }}
    lanes.push(lane)
    if (nodeRuntime) {
      worker.on('message',receive)
      worker.on('error',stop)
      worker.on('exit',()=>stop(Error('Graph worker exited')))
    } else {
      worker.onmessage = e=>receive(e.data)
      worker.onerror = e=>stop(Error(e.message))
      worker.postMessage(core.module)
    }
    return lane
  }
  return {...core,parallelism,reserve() {
    if (draining) return null
    let lane = lanes.reduce((a,b)=>a.active<=b.active?a:b)
    if (lane.active && Worker && lanes.length<parallelism) lane = spawn()
    lane.active++
    return lane
  },release(lane) {
    if (!--lane.active && draining) lane.stop?.()
  },close() {
    // Session detachment can still be evaluating on these heaps.
    draining = true
    for (const lane of lanes.slice(1)) if (!lane.active) lane.stop()
  }}
}

export async function load(options={}) {
  const bytes = options.bytes ?? await read(new URL('./graphlang.wasm', import.meta.url))
  const runtime = await reactorPool(instantiate(await WebAssembly.compile(bytes)),options.parallelism)
  return openGraph(runtime,{...options,bytes},true)
}

// Binary postorder deltas. A reference names an earlier definition in one
// direction of one stream. No remote store handles cross this boundary.
function check(ok) { if (!ok) throw Error('Invalid graph frame or graph limit exceeded') }
function frameReader(data) {
  let i=0
  function get() {
    let n=0
    for (let scale=1;scale<=2**28;scale*=128) {
      check(i<data.length)
      const b=data[i++]
      n+=(b%128)*scale
      if (b<128) {
        check((b || scale===1) && n<=2147483647)
        return n
      }
    }
    check(false)
  }
  return {get,rest:()=>data.subarray(i)}
}
async function readGraph(store,s,data,active=()=>true) {
  const {get,rest}=frameReader(data)
  const count=get()
  check(s.nodes.length+count<=65536)
  for (let i=0;i<count;i++) {
    if (!active()) return
    const pairs=[], size=get()
    s.edges+=size
    check(s.edges<=131072)
    for (let j=0;j<size;j++) {
      const v=get(), k=get()
      check(v<s.nodes.length && k<s.nodes.length)
      pairs.push([s.nodes[v],s.nodes[k]])
    }
    s.nodes.push(await store.make(pairs))
  }
  const root=get()
  check(root<s.nodes.length && !rest().length)
  return s.nodes[root]
}

export function graphSocket(graph,url,receive,{Socket=WebSocket,onError=console.error}={}) {
  const {store} = graph
  const endpoint = new URL(url.pathname,url.origin)
  endpoint.protocol = url.protocol==='https:' ? 'wss:' : 'ws:'
  const socket = new Socket(endpoint)
  socket.binaryType = 'arraybuffer'
  const streams = new Set(), ready = Promise.withResolvers()
  let closed = false, next = 1
  const chunk = 16384, limit = 1048576
  function put(out,n) {
    while (n>=128) { out.push(128+n%128); n=Math.floor(n/128) }
    out.push(n)
  }
  function write(s,flags,data=new Uint8Array()) {
    if (!s.id) { check(next<=2147483647); s.id=next++ }
    const header=[]
    put(header,s.id)
    header.push(flags)
    put(header,data.length)
    const frame=new Uint8Array(header.length+data.length)
    frame.set(header)
    frame.set(data,header.length)
    socket.send(frame)
  }
  function drop(s,error) {
    if (!streams.delete(s)) return
    s.request?.reject(error)
    s.ids.clear()
    s.nodes=[]
    s.parts=[]
  }
  function close(error=Object.assign(Error('Graph connection closed'),{closed:true})) {
    if (closed) return
    closed=true
    ready.resolve()
    for (const s of streams) drop(s,error)
    socket.close()
  }
  function fail(error) {
    if (closed) return
    close(error)
    onError(error)
  }
  socket.onopen=()=>ready.resolve()
  socket.onerror=socket.onclose=()=>fail(Object.assign(Error('Graph connection closed'),{closed:true}))
  async function deliver(s,kind,data) {
    const root=await readGraph(store,s,data,()=>streams.has(s))
    if (!streams.has(s)) return
    await s.receive(root)
    if (!streams.has(s)) return
    write(s,4)
    s.busy=false
    if (kind===2) {
      s.request.resolve()
      s.request=null
    }
  }
  socket.onmessage=({data})=>{
    try {
      check(data instanceof ArrayBuffer)
      const {get,rest}=frameReader(new Uint8Array(data))
      const id=get(), flags=get(), size=get(), bytes=rest()
      check(id && id<next && size===bytes.length && size<=chunk)
      const s=Array.from(streams).find(s=>s.id===id)
      if (!s) return // cancelled while bytes were in flight
      if (flags===6 && !size) {
        const error=Error('Graph stream rejected')
        drop(s,error)
        onError(error)
        return
      }
      const kind=flags%8
      check(!s.busy && size && flags<32 && (kind===3 || (kind===2 && s.request)))
      check(!s.parts.length || (flags<16 && kind===s.kind))
      if (flags&16) { s.nodes=[]; s.edges=0 }
      s.kind=kind
      s.parts.push(bytes)
      s.size+=size
      check(s.size<=limit)
      if (flags&8) return
      const body=new Uint8Array(s.size)
      let at=0
      for (const part of s.parts) { body.set(part,at); at+=part.length }
      s.parts=[]
      s.size=0
      s.busy=true
      deliver(s,kind,body).catch(error=>{
        if (!streams.has(s)) return
        drop(s,error)
        write(s,5)
        onError(error)
      })
    } catch (error) { fail(error) }
  }
  async function transmit(s,root) {
    await ready.promise
    await transferChecks.get(store)?.(root)
    const reset=s.ids.size>32768 || s.sent>65536
    if (reset) { s.ids.clear(); s.sent=0 }
    const ids=s.ids, before=ids.size, rows=[], stack=[[root]]
    while (stack.length) {
      if (!streams.has(s)) return
      const [h,pairs]=stack.pop()
      if (ids.has(h)) continue
      if (!pairs) {
        const children=[]
        stack.push([h,children])
        for await (const [v,k] of store.rows(h)) {
          check(++s.sent<=131072)
          children.push([v,k])
        }
        for (let i=children.length-1;i>=0;i--) {
          const [v,k]=children[i]
          if (!ids.has(k)) stack.push([k])
          if (!ids.has(v)) stack.push([v])
        }
      } else {
        check(ids.size<65536)
        put(rows,pairs.length)
        for (const [v,k] of pairs) { put(rows,ids.get(v)); put(rows,ids.get(k)) }
        ids.set(h,ids.size)
      }
    }
    const header=[]
    put(header,ids.size-before)
    put(rows,ids.get(root))
    check(header.length+rows.length<=limit)
    const body=Uint8Array.from(header.concat(rows))
    for (let i=0;i<body.length;i+=chunk) {
      while (streams.has(s) && socket.bufferedAmount>=65536)
        await new Promise(resolve=>setTimeout(resolve,4))
      if (!streams.has(s)) return
      const more=i+chunk<body.length
      write(s,1+(more?8:0)+(reset && !i?16:0),body.subarray(i,i+chunk))
      if (more) await new Promise(resolve=>setTimeout(resolve,0))
    }
  }
  function open(receive) {
    check(!closed && streams.size<8)
    const s={receive,ids:new Map(),sent:0,nodes:[],edges:0,parts:[],size:0}
    streams.add(s)
    function cancel(error=Error('Graph stream cancelled')) {
      if (!streams.has(s)) return
      drop(s,error)
      if (s.id && socket.readyState===1) write(s,5)
    }
    let tail=Promise.resolve(), queued=0
    async function send(root) {
      if (queued>=8) throw Error('Graph stream queue full')
      queued++
      const done=Promise.withResolvers()
      const previous=tail
      tail=done.promise.catch(()=>{})
      await previous
      if (!streams.has(s)) done.reject(Error('Graph stream closed'))
      else {
        s.request=done
        transmit(s,root.cid ?? root).catch(cancel)
      }
      try { await done.promise } finally { queued-- }
    }
    return {send,cancel}
  }
  return {...open(receive),open,close}
}

// Same typed DOM values as HTTP bodies. Only the local view program supplies
// element and attribute names. Model strings always pass through text nodes.
async function renderView(graph,model) {
  const nodes = await graph.decodeValue(await graph.call('webView',model))
  const escape = s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;')
    .replaceAll('>','&gt;').replaceAll('"','&quot;')
  const single = new Set('area base br col embed hr img input link meta param source track wbr'.split(' '))
  const emit = ({name,fields})=>{
    if (name==='Html.Node.doctype') return '<!DOCTYPE html>'
    if (name==='Html.Node.text') return escape(fields.value)
    const {name:tag,attributes,children}=fields
    if (name!=='Html.Node.element' || !/^[a-zA-Z][\w-]*$/.test(tag)) throw Error('Invalid DOM element')
    let start='<'+tag
    for (const {fields:{name,value}} of attributes) {
      if (!/^[\w:-]+$/.test(name)) throw Error('Invalid DOM attribute')
      start+=' '+name
      if (value.name==='Option.some') start+='="'+escape(value.fields.val)+'"'
    }
    start+='>'
    if (single.has(tag)) return start
    if (tag==='style') {
      const css=children.map(child=>child.fields.value).join('')
      if (/<\/style/i.test(css)) throw Error('Unexpected closing tag in CSS')
      return start+css+'</style>'
    }
    return start+children.map(emit).join('')+'</'+tag+'>'
  }
  return nodes.map(emit).join('')
}

// One isolated heap for the lifetime of the mounted document.
function pageGraph(bytes,parallelism=1) {
  return load({bytes,parallelism,[provider]:{
    head:()=>undefined,
    open:()=>{throw Error('Outside the received graph')}
  }})
}

export async function webPage(url,{bytes,Socket,render,onError=console.error}={}) {
  const graph = await pageGraph(bytes,2)
  const first = Promise.withResolvers()
  let channel, loaded = false, pending = false
  const close = ()=>{channel?.close(); return graph.close()}
  const request = async fields=>{
    const params = Object.create(null)
    for (const [name,value] of fields)
      if (name && !name.includes('\0') && typeof value==='string')
        params[name] = await graph.bytes(encoder.encode(value))
    const root = await graph.call('webRequest',params)
    channel ??= graphSocket(graph,url,async model=>{
      const html = await renderView(graph,model)
      render?.(html)
      loaded = true
      pending = false
      first.resolve(html)
    },{Socket,onError:error=>{
      channel?.close()
      channel = undefined
      if (!loaded) first.reject(error)
      else onError(error,{pending})
    }})
    pending = true
    await channel.send(root)
  }
  const timeout = setTimeout(()=>first.reject(Error('Graph request timed out')),30000)
  try {
    request(url.searchParams).catch(first.reject)
    const html = await first.promise
    if (render) return {request,close}
    return html
  } finally {
    clearTimeout(timeout)
    if (!render || !loaded) await close()
  }
}

// A document grants only its explicitly named DOM nodes. Event continuations
// and state observers use the same graph subscription protocol as other inputs.
export async function mountDOM(root,pack,{bytes,onError=console.error}={}) {
  const g=await pageGraph(bytes)
  const refs=new Map(), stops=[], signals=new Map()
  const lifetime=new AbortController(), {signal}=lifetime
  let observer, socket, state=g.empty, pending=Promise.resolve(), frame
  const fields=h=>g.row(h).asObject()
  const get=key=>{
    const node=refs.get(key)
    if (!node || !root.contains(node)) throw Error('Unavailable DOM reference '+key)
    return node
  }
  // The module uses the ordinary imports.live / imports.resolve protocol.
  // Only the named references in this mount can be read through its grant.
  let dom, catalog, imports
  const handlers=new Map()
  async function read(ref) {
    const node=get(ref)
    const attrs=Object.create(null)
    for (const {name,value} of node.attributes) if (!name.startsWith('data-gl-')) attrs[name]=await g.text(value)
    const children=[]
    for (const child of node.children ?? []) {
      const key=child.dataset.glRef
      if (refs.get(key)===child) children.push(await g.symbol(key))
    }
    return g.named({
      name:await g.text(node.localName),attributes:await g.named(attrs),children:await g.record(...children),
      text:node.childElementCount ? undefined : await g.text(node.textContent),
      value:typeof node.value==='string' ? await g.text(node.value) : undefined,
      checked:'checked' in node ? await g.text(String(node.checked)) : undefined
    })
  }
  async function apply(patch) {
    const writes=[]
    for (const [ref,row] of Object.entries(await patch.asObject())) {
      const node=get(ref)
      const {text,value,checked,disabled,attributes,remove,focus,reset,showModal,close}=await row.asObject()
      if (disabled && 'disabled' in node) {
        const next=await disabled.asString()==='true'
        writes.push(()=>{if (node.disabled!==next) node.disabled=next})
      }
      if (reset && node.localName==='form') writes.push(()=>HTMLFormElement.prototype.reset.call(node))
      if (showModal && node.localName==='dialog') writes.push(()=>{if (!node.open) node.showModal()})
      if (close && node.localName==='dialog') writes.push(()=>{if (node.open) node.close()})
      if (focus) writes.push(()=>node.focus())
      if (text) {
        if (node.childElementCount || ['script','style'].includes(node.localName)) throw Error('Expected a text leaf')
        const next=await text.asString()
        writes.push(()=>{if (node.textContent!==next) node.textContent=next})
      }
      if (value && 'value' in node) {
        const next=await value.asString()
        writes.push(()=>{if (node.value!==next) node.value=next})
      }
      if (checked && 'checked' in node) {
        const next=await checked.asString()==='true'
        writes.push(()=>{if (node.checked!==next) node.checked=next})
      }
      for (const entries of [attributes,remove]) if (entries) {
        for (const [name,field] of Object.entries(await entries.asObject())) {
          if (!/^(?:class|title|hidden|disabled|readonly|placeholder|tabindex|aria-[\w-]+|data-(?!gl-)[\w-]+)$/.test(name))
            throw Error('Unavailable DOM attribute '+name)
          const next=entries===remove ? null : await field.asString()
          writes.push(()=>{
            if (next===null) node.removeAttribute(name)
            else if (node.getAttribute(name)!==next) node.setAttribute(name,next)
          })
        }
      }
    }
    if (!signal.aborted) for (const write of writes) write()
  }
  function enqueue(job) {
    pending=pending.then(()=>{if (!signal.aborted) return job()}).catch(error=>{
      if (!signal.aborted) onError(error)
    })
    return pending
  }
  async function dispatch(binding,detail={}) {
    const {term,ref,type,stop}=binding
    const input=await g.named({dom,catalog,imports,state,target:await g.symbol(ref),event:await g.symbol(type),...detail})
    await g.emit(term,await g.clause({local:g.empty},input))
    await stop.flush()
  }
  function notify(name,detail) {
    for (const binding of signals.get(name) ?? []) enqueue(()=>dispatch(binding,detail))
  }
  async function receive(view) {
    if (!view || signal.aborted) return
    const result=await fields(view.root)
    if (result.patch) await apply(result.patch)
    if (result.state && result.state.cid!==state) {
      state=result.state.cid
      notify('state')
    }
    if (result.frame && frame===undefined) frame=requestAnimationFrame(time=>{
      frame=undefined
      enqueue(async()=>notify('frame',{time:await g.text(String(time))}))
    })
    if (result.request && signals.has('response')) {
      socket ??= graphSocket(g,new URL(location.href),response=>notify('response',{response}),{onError})
      socket.send(result.request).catch(onError)
    }
  }
  async function close() {
    if (signal.aborted) return
    lifetime.abort()
    observer?.disconnect()
    socket?.close()
    if (frame!==undefined) cancelAnimationFrame(frame)
    await Promise.all(stops.map(stop=>stop()))
    await pending
    await g.close()
  }
  try {
    const manifest=await readGraph(g.store,{nodes:[],edges:0},pack)
    for (const el of root.querySelectorAll('[data-gl-ref]')) {
      const ref=el.dataset.glRef
      if (refs.has(ref)) throw Error('Ambiguous DOM reference '+ref)
      refs.set(ref,el)
    }
    imports=await g.lookup(g.stdlib,'imports')
    const location=await g.symbol(crypto.randomUUID()), alias=await g.symbol('dom')
    catalog=await g.named({dom:location})
    const targets=new Map(), module=Object.create(null)
    for (const ref of refs.keys()) {
      const target=await g.symbol(ref)
      targets.set(target,ref)
      module[ref]=await g.call('live',{store:alias,target},{scope:imports})
    }
    dom=await g.named(module)
    handlers.set(await g.lookup(imports,'readHead'),async request=>{
      if (signal.aborted || await g.lookup(request,'location')!==location) return
      const ref=targets.get(await g.lookup(request,'target'))
      if (ref!==undefined) return read(ref)
    })
    const entries=[]
    for (let i=0;;i++) {
      const binding=await g.at(manifest,i)
      if (binding===undefined) break
      const ref=await g.readText(await g.at(binding,0)), type=await g.readText(await g.at(binding,1))
      const node=get(ref), program=await g.at(binding,2), prevent=await g.at(binding,3)!==g.empty
      const term=await g.record(manifest,await g.index(i))
      const stop=await g.depend(term,receive,{signal,handlers,continuation:await g.continuation(program)})
      stops.push(stop)
      entries.push({ref,type,term,stop,node,prevent})
    }
    for (const binding of entries) {
      const {node,type,prevent}=binding
      if (['state','mount','frame','response','mutation'].includes(type)) {
        if (!signals.has(type)) signals.set(type,[])
        signals.get(type).push(binding)
        continue
      }
      node.addEventListener(type,event=>{
        if (prevent) event.preventDefault()
        const key=event.key, value=typeof node.value==='string' ? node.value : undefined
        // Capture successful controls synchronously, before another listener
        // can reset the form. URL encoding keeps duplicate names in order.
        const data=type==='submit' && node.localName==='form'
          ? new FormData(node,event.submitter ?? undefined) : undefined
        enqueue(async()=>{
          const detail={}
          if (key!==undefined) detail.key=await g.text(key)
          if (value!==undefined) detail.value=await g.text(value)
          if (data) {
            const params=new URLSearchParams()
            for (const [name,entry] of data) {
              const normalize=text=>text.replace(/\r\n|\r|\n/g,'\r\n')
              params.append(normalize(name),normalize(typeof entry==='string' ? entry : entry.name))
            }
            const raw=encoder.encode(params.toString())
            detail.encoded=await g.bytes(raw)
            detail.form=await g.form(raw)
          }
          return dispatch(binding,detail)
        })
      },{signal})
    }
    if (signals.has('mutation')) {
      observer=new MutationObserver(records=>{
        for (const b of signals.get('mutation'))
          if (records.some(r=>r.target===b.node || b.node.contains(r.target))) enqueue(()=>dispatch(b))
      })
      for (const {node} of signals.get('mutation'))
        observer.observe(node,{attributes:true,characterData:true,childList:true,subtree:true})
    }
    notify('mount')
    return {dom,catalog,imports,handlers,graph:g,close,async flush(){
      for (;;) { const current=pending; await current; if (current===pending) return }
    }}
  } catch (error) { await close(); throw error }
}

if (typeof document!=='undefined') {
  const script=[...document.querySelectorAll('script[data-gl-dom]')].find(el=>el.src===import.meta.url)
  if (script) {
    const mounted=mountDOM(document,Uint8Array.fromBase64(script.dataset.glDom))
    mounted.then(()=>document.dispatchEvent(new Event('graphlang-ready')),console.error)
    addEventListener('pagehide',e=>{if (!e.persisted) mounted.then(client=>client.close(),()=>{})},{once:true})
  }
}

if (typeof document!=='undefined' &&
    [...document.querySelectorAll('script[data-graphlang]')].some(script=>script.src===import.meta.url)) {
  function render(html) {
    document.querySelector('[data-offline]')?.remove()
    const page = new DOMParser().parseFromString(html,'text/html')
    const updates = [...page.querySelectorAll('[data-region]')]
    const current = new Map([...document.querySelectorAll('[data-region]')].map(el=>[el.dataset.region,el]))
    if (!updates.length || current.size!==updates.length || updates.some(el=>!current.has(el.dataset.region))) {
      document.documentElement.replaceWith(page.documentElement)
      return
    }
    for (const next of updates) {
      const old = current.get(next.dataset.region)
      if (!old.isEqualNode(next)) old.replaceChildren(...next.childNodes)
    }
  }
  const error = reason=>{
    console.error(reason)
    let message = document.querySelector('[data-offline]')
    if (!message) {
      message = document.createElement('p')
      message.dataset.offline = ''
      message.setAttribute('role','alert')
      document.body.append(message)
    }
    message.textContent = 'Connection lost. Submit again to reconnect.'
  }
  const page = webPage(new URL(location.href),{render,onError:(reason,{pending})=>{
    // Ordinary idle connections reopen on the next submission.
    if (!reason.closed || pending || document.querySelector('[data-region][aria-live]')) error(reason)
  }})
  page.catch(error)
  const submit = fields=>page.then(client=>client.request(fields)).catch(error)
  document.addEventListener('submit',event=>{
    const form = event.target
    if (!form.matches('form[data-live]')) return
    event.preventDefault()
    submit(new FormData(form,event.submitter))
  })
  document.addEventListener('click',event=>{
    const link = event.target.closest('a[data-live]')
    if (!link || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return
    event.preventDefault()
    submit(new URL(link.href).searchParams)
  })
  addEventListener('pagehide',()=>page.then(client=>client.close(),()=>{}),{once:true})
}

async function callId(g,...args) { return (await g.call(...args))?.cid }

async function openGraph(runtime,{bytes,store,postgres,transferConcurrency=6,deviceKey:signingKey,versions=new Map(),name='.graphlang',endpoint,credentials,indexedDB=globalThis.indexedDB,[provider]:source,[workspace]:access,[hosting]:checkout,parallelism}={},ownsRuntime=false) {
  if (!Number.isSafeInteger(transferConcurrency) || transferConcurrency<1) throw RangeError('Expected positive transferConcurrency')
  const {call,library} = runtime
  const check = ()=>access?.signal.throwIfAborted()
  const handle = h => {
    h = h?.cid ?? h
    if (typeof h !== 'string' || !h || /[\s\0]/.test(h)) throw new Error('invalid link')
    return h
  }
  async function* scan(h,key,source=store) {
    if (key !== undefined) {
      if (!source.seek) throw Error('A keyed query requires a store.seek handler')
      yield* await source.seek(h,key)
      return
    }
    let i = 0
    for await (const [l,r] of await source.rows(h)) yield [i++,l,r]
  }
  const emptyDigest = crypto.subtle.digest('SHA-256',new Uint8Array()).then(b=>hex(new Uint8Array(b)))
  async function* exchange(request, {handlers, signal, file, sql, incoming, scratch, transient, opaqueMissing} = {}, scheduled=false, imports=new Map()) {
    check()
    const token = crypto.randomUUID()
    const lane = scheduled ? runtime.reserve() : null
    const step = lane?.call ?? call
    const cursors = new Map()
    const child = request.startsWith('job ')
    let batch
    let data = request, tick = Date.now(), sequence = 0
    try {
      for (;;) {
        check()
        signal?.throwIfAborted()
        const reply = step(token + ' ' + data)
        const [op,...args] = (typeof reply === 'string' ? reply : await reply).split(' ')
        // A session can end while a worker is computing its next request.
        check()
        signal?.throwIfAborted()
        if (op === 'done') return
        if (op === 'sql' && sql && request.startsWith('store ')) {
          data = await sql(args.join(' '))
        } else if (op === 'sha256') {
          data = args[0] === '-' ? await emptyDigest : hex(new Uint8Array(await crypto.subtle.digest('SHA-256',unhex(args[0]))))
        } else if (op === 'read') {
          const record = await file.read(Number(args[0]))
          if (!record) throw new Error('Missing storage record')
          data = hex(record)
        } else if (op === 'open' || op === 'next') {
          const id = op==='open' ? String(sequence++) : args[0]
          if (op==='open') {
            const [h,key] = args
            const remote = upstream.get(incoming?.store)
            const origin = imports.get(h)
            const reader = origin ?? (remote?.routes.has(h) ? incoming.store : scratch ?? store)
            cursors.set(id,{cursor:scan(h,key,reader),origin,h,key,local:reader===scratch})
          }
          // An unbounded chain of already-resolved reads can starve worker
          // replies and abort events. Yield a turn without advancing a cursor.
          if ((lane || child) && Date.now() !== tick) {
            if (globalThis.scheduler?.yield) await globalThis.scheduler.yield()
            else await new Promise(globalThis.setImmediate ?? setTimeout)
            tick = Date.now()
            check()
            signal?.throwIfAborted()
          }
          const {cursor,origin,h,key,local} = cursors.get(id)
          let value, done
          try { ({value,done} = await cursor.next()) }
          catch (e) {
            if (opaqueMissing && (e.code==='ENOENT' || /^(unknown node|missing node|read-only import)/i.test(e.message))) done = true
            else throw e
          }
          if (local) scratch.observed(h)
          if (done) {
            cursors.delete(id)
            data = '-'
          } else {
            const [i,v,k] = value
            if (origin) for (const link of [v,k]) imports.set(link,origin)
            const last = local && scratch.last(h,key,i)
            if (last) { cursors.delete(id); await cursor.return() }
            data = [last ? '-' : id,i,handle(v),handle(k)].join(' ')
          }
          // A worker may reuse a complete scratch read within this job.
          // Never replay a live cursor, imported row or external store read.
          if (child && local && op==='open' && !cursors.has(id) && scratch.block(h))
            data='!'+data
        } else if (op === 'make' || op === 'constant') {
          const rows = []
          for (let i=0; i<args.length; i+=2) rows.push([args[i],args[i+1]])
          data = handle(await (op==='constant' ? store : scratch ?? store).make(rows))
        } else if (op === 'fork') {
          // The kernel partitions the plan. Each child has a private
          // reactor token and cursors, with the parent's immutable handles.
          if (!batch) {
            const controller=new AbortController()
            batch=nested(controller.signal,{signal,controller,jobs:new Map()})
          }
          const id=String(sequence++)
          // Local scratch reads can overlap on one reactor without paying
          // a worker message per lookup. Explicit worker counts opt in.
          const useWorker=batch.jobs.size>0 && (!scratch || parallelism!==undefined)
          const work=exchange('job '+args.join(' '),{scratch,signal:batch.signal},useWorker,imports)
          batch.jobs.set(id,firstOf(work).then(value=>({value}),error=>({error})))
          data=id
        } else if (op === 'join') {
          const job=await batch.jobs.get(args[0])
          batch.jobs.delete(args[0])
          if ('error' in job) throw job.error
          data=job.value
        } else if (op === 'derive') {
          // Lean has established that this application is itself a first
          // observation. Re-enter the same kernel only for retained links.
          const [input,program] = args
          const blocks = storage.get(store).staged
          const argument = blocks.get(input), fn = blocks.get(program) ?? library.blocks.get(program)
          if (!argument || !fn || !scratch.dependencies) data = '?'
          else {
            data = await firstOf(evaluate(program,input,undefined,false,true)) ?? '-'
            const child = derived.get(argument)?.get(fn)
            if (!child) scratch.dependencies = undefined
            else for (const [h,ref] of child.dependencies) scratch.dependencies.set(h,ref)
          }
        } else if (op === 'invoke') {
          const [cap,config,input] = args
          const handler = handlers?.get(cap)
          if (typeof handler !== 'function') throw new Error('No handler in scope for capability ' + cap)
          if (!transient) scratch?.retain(cap,config,input)
          const reply = await handler(input, config, incoming)
          if (reply?.store) {
            if (reply.store!==store) await transferChecks.get(reply.store)?.(reply.root)
            imports.set(handle(reply.root),reply.store)
          }
          data = reply === undefined ? '-' : handle(reply?.root ?? reply)
        } else if (op === 'result') {
          yield request.startsWith('store ') ? args : child ? args.join(' ') : args[0]
          data = '+'
        } else throw new Error(args.join(' '))
      }
    } finally {
      try {
        if (batch?.jobs.size) {
          batch.controller.abort()
          await Promise.all(batch.jobs.values())
        }
        await step(token + ' ')
      }
      finally {
        if (lane) runtime.release(lane)
        for (const {cursor} of cursors.values()) await cursor.return()
      }
    }
  }
  async function firstOf(iter) {
    for await (const h of iter) return h
  }
  const stream = (request, options) => exchange(handle(request), options,true)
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
    check()
    if (versionOf(h) !== dataVersion) {
      handler(h)
      throw Error('Migrate the foreign node before using it in a local row')
    }
    return BigInt(h.slice(dataVersion.length+1))
  }
  const custom = !!store
  if (postgres !== undefined) {
    if (store || source) throw Error('Multiple storage handlers')
    store = persistent(await postgresStore(postgres,exchange,access?.owner),exchange,symbol,address,reader,library)
  }
  if (!store) {
    const io = (typeof source === 'function' ? await source(exchange) : source) ??
      (indexedDB ? await indexed(name,indexedDB,access?.key) : await directory(name,exchange))
    store = persistent(io,exchange,symbol,address,reader,library)
  }
  // A shared reference lives in the owner's store. Its keys cannot alias
  // ordinary branch names. Proposals use one owner-wide relation.
  if (access?.changes) {
    const write = store.publish
    store.publish = async (branch,expected,next,incoming)=>{
      const moved = await write(branch,expected,next,incoming)
      if (moved) {
        const key = typeof branch==='string' ? await symbol(branch) : branch.key
        for (const notify of access.changes) notify(access.owner,key)
      }
      return moved
    }
  }
  const durable = {head:store.head,publish:store.publish}
  const proposals = 'graphlang.proposals'
  if (access?.shared) {
    const head = store.head
    const branch = key=>'graphlang.share.'+access.shared+'.'+key
    store.head = key=>head(branch(key))
    store.publish = (key,...args)=>durable.publish(branch(key),...args)
  }
  // External stores assign their own node identities.
  const stdlib = custom ? await firstOf(exchange('stdlib')) : dataVersion+'-'+library.root.toString().padStart(78,'0')
  const byteRecord = async (raw,scratch)=>(await firstOf(exchange('store bytes '+hex(raw),{scratch})))[0]
  const form = async raw=>(await firstOf(exchange('store form '+hex(raw))))[0]
  let sessionScope, sessionEdits=Promise.resolve()
  async function confine(node,{session=false}={}) {
    const value=handle(node), scope=await lookup(stdlib,'modality')
    if (!session) {
      const handlers=await headGrant('graphlang.private',{write:true})
      const next=await invoke('mark',{value},{scope,handlers})
      if (!next) return denied()
      return next
    }
    if (!storage.has(store)) throw Error('Session confinement requires a managed store')
    const edit=sessionEdits.then(async()=>{
      const next=await invoke('restrict',{current:sessionScope ?? empty,value,mode:await lookup(scope,'session')},{scope})
      if (!next) return denied()
      sessionScope=next
      return next
    })
    sessionEdits=edit.catch(()=>{})
    return edit
  }
  async function checkTransfer(root,scratch,copy,localWrite=false,incoming=undefined) {
    const policy=localWrite || upstream.has(store) ? undefined : await store.head?.('graphlang.private')
    const ownerPolicy=access?.shared && !localWrite ? await durable.head('graphlang.private') : undefined
    const session=sessionScope
    if (copy?.checked && copy.policy===policy && copy.ownerPolicy===ownerPolicy && copy.session===session) return
    const request=['store transferable',localWrite ? 'persist' : 'transfer',handle(root),policy,ownerPolicy,session].filter(Boolean).join(' ')
    if ((await firstOf(exchange(request,{scratch,incoming,opaqueMissing:true})))[0]!=='+') return denied()
    if (copy) Object.assign(copy,{policy,ownerPolicy,session,checked:true})
  }
  transferChecks.set(store,checkTransfer)
  if (storage.has(store)) storage.get(store).checkSession=(root,incoming)=>checkTransfer(root,undefined,undefined,true,incoming)
  const octets = async (h,layout,scratch)=>unhex((await firstOf(exchange(
    (custom ? 'store structuralBytes ' : 'store octets ')+handle(h)+(layout ? ' '+handle(layout) : ''),{scratch})))[0])
  // Bound UDPMessage streams. A second endpoint grants one fixed destination
  // and expiring return paths. Both ports share a serialized graph invocation.
  async function udp(program,listener,link) {
    const ip = host=>{
      const parts = host?.split('.')
      if (parts?.length!==4 || parts.some(x=>!/^\d{1,3}$/.test(x) || +x>255))
        throw new TypeError('Expected IPv4 address')
      return Uint8Array.from(parts)
    }
    const word = n=>Uint8Array.of(n>>>8,n)
    const port = n=>Number.isInteger(n) && n>0 && n<=65535
    const hmac = raw=>crypto.subtle.importKey('raw',raw,{name:'HMAC',hash:'SHA-1'},false,['sign','verify'])
    const sign = async (key,bytes)=>new Uint8Array(await crypto.subtle.sign('HMAC',key,bytes))
    const routes = new Map(), controller = new AbortController()
    let salt,active=false,queue=Promise.resolve()
    const writers = []
    async function receive({data,remoteAddress,remotePort},side) {
      if (!port(remotePort) || (side && (remoteAddress!==link.remoteAddress || remotePort!==link.remotePort))) return
      const scratch = storage.get(store)?.frame(), dest = scratch ?? store
      const encode = data=>byteRecord(data,scratch)
      const decode = h=>octets(h,undefined,scratch)
      const raw = async (h,i)=>decode(await at(h,i,dest))
      const number = async (h,i)=>{
        const b = await raw(h,i)
        if (b.length!==2) throw Error('Expected network-order uint16')
        return b[0]*256+b[1]
      }
      const fields = [await encode(data),await encode(ip(remoteAddress)),await encode(word(remotePort))]
      const handlers = new Map()
      if (link) {
        const now = performance.now(), owners=[], values=[]
        for (const [slot,r] of routes) {
          if (now>=r.expires) { routes.delete(slot); continue }
          owners.push([await encode(r.origin),slot])
          values.push([await encode(r.value),slot])
        }
        if (!salt || (active && !routes.size)) salt=await hmac(crypto.getRandomValues(new Uint8Array(32)))
        active=routes.size>0
        const origin = Uint8Array.of(...ip(remoteAddress),...word(remotePort))
        fields.push(await index(side),await encode(ip(link.localAddress)),await encode(word(link.localPort)),
          await encode(ip(link.remoteAddress)),await encode(word(link.remotePort)),
          await encode(encoder.encode(hex(await sign(salt,origin)))),await encode(origin),
          await dest.make(owners),await dest.make(values),await encode(word(data.length)))
        handlers.set(await symbol('hmac-sha1'),async h=>encode(await sign(link.key,await decode(h))))
        handlers.set(await symbol('verify-sha1'),async h=>
          await crypto.subtle.verify('HMAC',link.key,await raw(h,1),await raw(h,0)) ? empty : undefined)
        handlers.set(await symbol('lease'),async h=>{
          const slot=await at(h,0,dest), ttl=await number(h,1)
          if (side || slot===empty) return
          if (ttl) routes.set(slot,{origin,remoteAddress,remotePort,value:await raw(h,2),expires:performance.now()+ttl*1000})
          else routes.delete(slot)
          return empty
        })
        handlers.set(await symbol('send'),async h=>{
          await checkTransfer(h,scratch)
          const slot=await at(h,0,dest), header=await raw(h,1), body=await raw(h,2)
          const start=await number(h,3), size=await number(h,4)
          if (start+size!==body.length || header.length+size>65507) return
          const target=slot===empty ? link : routes.get(slot)
          if (!target || (slot!==empty && performance.now()>=target.expires)) return
          const data=new Uint8Array(header.length+size)
          data.set(header)
          data.set(body.subarray(start),header.length)
          await writers[slot===empty ? 1 : 0].write({data,remoteAddress:target.remoteAddress,remotePort:target.remotePort})
        })
      }
      const input = await dest.make(await Promise.all(fields.map(async (v,i)=>[v,await index(i)])))
      for await (const event of stream(await apply(program,input,dest),{scratch,handlers,transient:true})) {
        const result = await at(event,0,dest)
        if (!side && result!==undefined) {
          await checkTransfer(result,scratch)
          await writers[0].write({data:await decode(result),remoteAddress,remotePort})
        }
      }
      if (routes.size) active=true
    }
    try {
      if (link && (!port(link.remotePort) || !port(link.localPort) || link.key?.algorithm?.hash?.name!=='SHA-1' ||
          link.key.algorithm.name!=='HMAC' || link.key.algorithm.length<128)) throw Error('Invalid UDP link grant')
      const sockets = link ? [listener,link] : [listener]
      for (const socket of sockets) writers.push(socket.writable.getWriter())
      await Promise.all(sockets.map(({readable},side)=>readable.pipeTo(new WritableStream({
        write(message) { return queue=queue.then(()=>receive(message,side)) }
      }),{signal:controller.signal,preventCancel:true})))
    } finally {
      controller.abort()
      for (const writer of writers) writer.releaseLock()
    }
  }
  const readText = async (h,layout)=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(await octets(h,layout))
  const symbols = new Map(), labels = new Map()
  function text(value) {
    if (typeof value !== 'string') throw new Error('Expected a string')
    return firstOf(exchange('symbol ' + value))
  }
  function symbol(name) {
    check()
    if (typeof name !== 'string' || !name || name.includes('\0')) throw new Error('Invalid alias')
    if (!symbols.has(name)) symbols.set(name,text(name).then(h=>{labels.set(h,name);return h}))
    return symbols.get(name)
  }
  // A scope is just a relation. Only its demanded alias has to be functional.
  async function bindingIn(scope, name) {
    const term = await symbol(name)
    // Only complete, functional projections on local immutable blocks.
    // No replay of effectful queries, remote reads or witness streams.
    const block = custom ? undefined : storage.get(store).staged.get(scope) ?? library.blocks.get(scope)
    const cached = block?.bindings?.get(wholeKey)?.get(term)
    if (cached) return cached
    let found
    for await (const value of evaluate(wholeKey, {scope,term}, undefined, true)) {
      if (found !== undefined) throw new Error('Ambiguous binding ' + name)
      found = value
    }
    if (block && found) {
      block.bindings ??= new Map()
      if (!block.bindings.has(wholeKey)) block.bindings.set(wholeKey,new Map())
      block.bindings.get(wholeKey).set(term,found)
    }
    return found
  }
  async function lookup(scope, name) {
    const found = await bindingIn(scope,name)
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
  async function named(fields,dest=store) {
    const rows = []
    for (const [name,value] of Object.entries(fields)) {
      if (value !== undefined) rows.push([handle(value),await symbol(name)])
    }
    return dest.make(rows)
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
  async function at(h,i,src=store) {
    for await (const [,v] of scan(h,await index(i),src)) return v
  }
  async function apply(program,input,dest=store) {
    const argument = typeof input === 'string' || input instanceof Result ? handle(input) : await named(input,dest)
    return dest.make([[argument,handle(program)]])
  }
  // Cache kernel observations over retained immutable dependencies using
  // incremental prefixes, matching Native.lean's (application, prefix) memo:
  // even a partially consumed or infinite stream shares its computed prefix,
  // while `exhausted` (equivalent to empty node 0) marks proven completion.
  const firstAnswers = new Map(), derived = new WeakMap()
  async function* evaluate(program,input,options,valueOnly=false,one=false) {
    check()
    const local = storage.get(store)
    const pure = !valueOnly && !custom && !source && !versions.size && !options?.handlers &&
      !options?.incoming && !options?.onMissing && !options?.signal
    const scratch = local?.frame(pure)
    if (pure && typeof input!=='string' && !(input instanceof Result)) input = await named(input,scratch)
    const argument = pure && scratch.block(handle(input))
    const fn = argument && scratch.block(program)
    const prior = fn && derived.get(argument)?.get(fn)
    let cachedPrefix
    if (prior) {
      let valid = true
      for (const [h,ref] of prior.dependencies) {
        if (!local.staged.has(h) || ref.deref()!==local.staged.get(h)) { valid=false; break }
      }
      if (!valid) derived.get(argument).delete(fn)
      else {
        const proofs = Array.isArray(prior.prefix) ? prior.prefix : prior.prefix?.deref()
        if (one) {
          if (proofs?.length) { yield proofs[0]; return }
          if (prior.exhausted) return
          if (prior.answer!==undefined || prior.hasFirst) {
            if (prior.answer!==undefined) yield prior.answer
            return
          }
        } else if (proofs) {
          if (prior.exhausted) { yield* proofs; return }
          if (proofs.length) cachedPrefix = proofs
        }
      }
    }
    const request = handle(await apply(program,input,scratch))
    function remember(answer,prefix,exhausted=false,hasFirst=false) {
      if (!fn || !scratch.dependencies) return
      if (!derived.has(argument)) derived.set(argument,new WeakMap())
      const existing = derived.get(argument).get(fn)
      const keepPrefix = prefix ?? existing?.prefix
      const keepExhausted = exhausted || Boolean(existing?.exhausted)
      derived.get(argument).set(fn,{
        answer:answer ?? existing?.answer,
        hasFirst:hasFirst || Boolean(existing?.hasFirst),
        prefix:keepPrefix,
        exhausted:keepExhausted,
        dependencies:scratch.dependencies
      })
    }
    if (pure && one) {
      let pending = firstAnswers.get(request)
      if (!pending) {
        pending = firstOf(answers('first '+request,scratch,options,valueOnly)).then(answer=>{
          remember(answer,answer!==undefined ? [answer] : undefined,answer===undefined,true)
          return answer
        }).finally(()=>firstAnswers.delete(request))
        firstAnswers.set(request,pending)
      }
      const answer = await pending
      if (answer!==undefined) yield answer
      return
    }
    // Reuse any valid partial prefix immediately; only continue into WASM
    // if the consumer demands witnesses beyond the cached prefix.
    let skip = 0
    if (cachedPrefix) {
      for (const proof of cachedPrefix) { yield proof; skip++ }
    }
    // No read-ahead. Large unbounded in-progress streams use a WeakRef so GC
    // can reclaim them; completed finite streams stay cached with the WeakMap entry.
    const prefixArr = cachedPrefix ? [...cachedPrefix] : []
    let prefixRef = fn ? prefixArr : undefined
    let index = 0
    for await (const proof of answers(request,scratch,options,valueOnly)) {
      if (index++ < skip) continue
      if (prefixRef && scratch.dependencies) {
        const arr = Array.isArray(prefixRef) ? prefixRef : prefixRef.deref()
        arr?.push(proof)
        if (Array.isArray(prefixRef) && prefixRef.length > 64) prefixRef = new WeakRef(prefixRef)
        remember(prefixArr[0],prefixRef,false,true)
      }
      yield proof
    }
    const finalArr = Array.isArray(prefixRef) ? prefixRef : prefixRef?.deref()
    if (finalArr) remember(finalArr[0],finalArr,true,true)
  }
  async function* answers(request,scratch,options,valueOnly,retain=true) {
    let command=valueOnly ? 'value '+request : request
    if (runtime.parallelism>1 && !valueOnly && !options?.incoming) {
      // Avoid starting every hardware lane for a single small collection.
      const width=parallelism ?? Math.min(2,runtime.parallelism)
      command='parallel '+width+(options?.handlers ? ' granted ' : ' ')+command
    }
    for await (const event of exchange(command,{...options,scratch},!valueOnly)) {
      const result = await at(event,0,scratch)
      if (result === undefined) {
        scratch?.retain(event)
        const missingKey = await at(event,3)
        if (missingKey !== undefined && options?.onMissing) {
          await options.onMissing(missingKey)
          return
        }
        const error = new Error('Unresolved graph request')
        error.event = event
        error.conflicts = await at(event,1)
        error.missingKey = missingKey
        throw error
      }
      if (retain) scratch?.retain(result)
      yield result
    }
  }
  // A pattern is a scope of ordinary programs. A path starts with a field
  // projection, then applies each supplied callable to the preceding result.
  const context = async opts=>opts?.view ? lookup(stdlib,opts.view) : handle(opts?.scope ?? stdlib)
  async function pattern(fields,options) {
    const scope = await lookup(stdlib,'template')
    const entries = [], projection = [], guards = []
    for (const [name,path] of Object.entries(fields)) {
      const [field,...steps] = Array.isArray(path) ? path : [path]
      const key = await symbol(field)
      guards.push([key,await index(1)])
      projection.push([key,key])
      let args = await invoke('input',{key},{scope})
      for (const step of steps) {
        const fn = typeof step==='string' ? await lookup(await context(options),step) : handle(step)
        args = await invoke('call',{fn,args},{scope})
      }
      entries.push([args,await symbol(name)])
    }
    // An ordinary guarded image. Only a matching record reaches the
    // programs in the output scope, whose applications remain lazy.
    const plan = await store.make([[await store.make(projection),empty]])
    const config = await store.make([[plan,empty],[await store.make(guards),await index(7)]])
    return named({match:await store.make([[config,empty]]),fields:await store.make(entries)})
  }
  const types = new Map()
  function type(name) {
    if (!types.has(name)) types.set(name,lookup(stdlib,name).then(scope=>lookup(scope,'type')))
    return types.get(name)
  }
  // WASM checks the typed rows and page layout. Link the returned DAG once,
  // retaining sharing even when many elements use the same attribute or text.
  async function decodeValue(root) {
    const h=handle(root), data=await lookup(stdlib,'data')
    const spec=await Promise.all([type('string'),type('list'),type('int'),
      lookup(data,'namedType'),lookup(data,'layout')])
    const values=new Map(), links=[]
    const utf8=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true})
    const string=raw=>utf8.decode(unhex(raw))
    for await (const [id,kind,...args] of exchange(['store value',custom ? 'structural' : 'cid',h,...spec].join(' '))) {
      if (kind==='s') values.set(id,string(args[0]))
      else if (kind==='i') values.set(id,BigInt(args[0]))
      else if (kind==='l') {
        values.set(id,args)
        links.push(args)
      } else if (kind==='c') {
        const fields=Object.create(null)
        for (let i=1;i<args.length;i+=2) fields[string(args[i])]=args[i+1]
        values.set(id,{name:string(args[0]),fields})
        links.push(fields)
      } else throw Error('Unexpected value frame')
    }
    for (const fields of links)
      for (const key of Object.keys(fields)) fields[key]=values.get(fields[key])
    return values.get(h)
  }
  async function payload(h,kind) {
    // Raw field encodings carry their type in the surrounding record.
    // A standalone typed value is the singleton (constructor, payload).
    let found
    for await (const [,tag,value] of scan(h)) {
      if (found!==undefined) throw Error('Ambiguous typed value')
      if (tag!==await type(kind)) return
      found = value
    }
    return found
  }
  async function number(h,kind,rhs) {
    if (kind!=='int' && kind!=='nat') throw TypeError('Expected int or nat')
    if (rhs!==undefined && typeof rhs!=='bigint' && !Number.isSafeInteger(rhs))
      throw TypeError('Expected a safe integer or bigint')
    const value = await payload(h,kind) ?? h
    const [n] = await firstOf(exchange('store number '+kind+' '+value+' '+(rhs ?? 'value')))
    return BigInt(n)
  }
  async function columns(plan,options) {
    if (typeof plan==='object' && !(plan instanceof Result)) plan = await pattern(plan,options)
    const {match,fields} = await row(handle(plan)).asObject()
    return {plan:handle(plan),match:match.cid,fields:Object.entries(await fields.asObject())}
  }
  class Result {
    #cid
    #signal
    constructor(cid,signal) {
      this.#cid = handle(cid)
      this.#signal = signal
      Object.freeze(this)
    }
    get cid() {
      check()
      this.#signal?.throwIfAborted()
      return this.#cid
    }
    async field(name) {
      const h = await bindingIn(this.cid,name)
      return h===undefined ? undefined : row(h,this.#signal)
    }
    async has(name) {
      for await (const _ of scan(this.cid,await symbol(name))) return true
      return false
    }
    async isEmpty() {
      for await (const _ of scan(this.cid)) return false
      return true
    }
    async size() {
      let n = 0
      for await (const _ of scan(this.cid)) { this.#signal?.throwIfAborted(); n++ }
      return n
    }
    async asObject() {
      const fields = Object.create(null)
      for await (const [,v,k] of scan(this.cid)) {
        this.#signal?.throwIfAborted()
        const name = labels.get(k) ?? await readText(k)
        if (Object.hasOwn(fields,name)) throw Error('Ambiguous field '+name)
        fields[name] = row(v,this.#signal)
      }
      return fields
    }
    async asString() {
      const h = this.cid
      if (labels.has(h)) return labels.get(h)
      const value = await payload(h,'string')
      if (value===undefined) return readText(h)
      return readText(value,await lookup(await lookup(stdlib,'data'),'layout'))
    }
    asInt() { return number(this.cid,'int') }
    asNat() { return number(this.cid,'nat') }
    async equals(kind,value) {
      if (value===undefined) return this.cid===handle(kind)
      if (kind==='string') return await this.asString()===value
      return await number(this.cid,kind,value)===0n
    }
    async gte(kind,value) {
      if (value===undefined) throw TypeError('Expected a comparison value')
      return await number(this.cid,kind,value)>=0n
    }
    query(name,emit,opts) { return results.query(name,this.cid,emit,nested(this.#signal,opts)) }
    call(name,opts) { return results.call(name,this.cid,nested(this.#signal,opts)) }
    async bind(plan,opts) { return firstOf(bindings(this.cid,await columns(plan,opts),this.#signal)) }
  }
  const row = (cid,signal)=>new Result(cid,signal)
  function nested(signal,opts) {
    if (!signal) return opts
    return {...opts,signal:opts?.signal ? AbortSignal.any([signal,opts.signal]) : signal}
  }
  // Bind one lazy application per name. Repeated observations of a binding
  // see the same first witness. query(callback) streams all its alternatives.
  async function* bindings(input,{match,fields},signal) {
    for await (const record of evaluate(match,input,{signal}))
      yield Object.fromEntries(fields.map(([name,program])=>[name,binding(record,program.cid,signal)]))
  }
  function binding(input,fn,signal) {
    let selected
    const first = ()=>selected ??= firstOf(results.evaluate(fn,input,{signal},true))
    const value = {
      first,
      async exists() { return (await first())!==undefined },
      query(name,emit,opts) {
        if (typeof name==='function')
          return deliverRows(results.evaluate(fn,input,nested(signal,emit)),name,emit)
        return first().then(row=>row?.query(name,emit,opts))
      }
    }
    for (const method of ['asString','asInt','asNat','asObject','has','field','isEmpty','size','equals','gte','call','bind'])
      value[method] = async (...args)=>(await first())?.[method](...args)
    return Object.freeze(value)
  }
  // Only demanded observations are decoded. Each concurrent callback
  // occupies a slot until it settles, including on early exit or failure.
  async function deliverRows(source,emit,{concurrency=1}={},control) {
    if (typeof emit!=='function') throw TypeError('Expected a result callback')
    if (!Number.isSafeInteger(concurrency) || concurrency<1) throw RangeError('Expected positive concurrency')
    const pending = new Set()
    let stopped = false, failure, wake
    const stop = reason=>{
      // Preserve the first failure when cancelling sibling reactors.
      if (control?.signal.aborted) return
      if (reason) failure ??= reason
      stopped=true
      control?.abort()
    }
    try {
      for await (const answer of source) {
        if (stopped) break
        if (concurrency===1) {
          if (await emit(answer)===false) return false
          continue
        }
        const job = Promise.resolve(emit(answer)).then(ok=>{
          if (ok===false) stop()
        },error=>stop({error})).finally(()=>{pending.delete(job); wake?.()})
        pending.add(job)
        if (pending.size>=concurrency) await new Promise(resolve=>{wake=resolve})
        if (stopped) break
      }
    } catch (error) {
      stop({error})
    } finally { await Promise.all(pending) }
    if (failure) throw failure.error
    return !stopped
  }
  // Same port layout as the native runner. The endpoint only sees leaves.
  async function continuation(program,next=empty) {
    return named({answer:await pair(next,program)})
  }
  async function* presentAnswer(cid,fields,options) {
    if (options.type!==undefined && await invoke('check',{result:options.type,value:cid},
      {scope:await lookup(stdlib,'io'),signal:options.signal})===undefined) throw TypeError('Unexpected result type')
    options.signal?.throwIfAborted()
    if (fields) yield* bindings(cid,fields,options.signal)
    else yield row(cid,options.signal)
  }
  // A handle can name either immutable data or a rewrite relation, even
  // in a custom store with opaque handles. Never infer this from its bytes.
  const relation = Symbol('rewrite source')
  const results = {row,pattern,continuation,rewrites:term=>({[relation]:handle(term)}),
    async *evaluate(program,input,options={},one=false) {
      const fields = options.pattern && await columns(options.pattern,options)
      if (options.continuation) {
        input = await record(await pair(options.continuation,await apply(program,input)))
        program = options.stream ?? await lookup(stdlib,'stream')
      }
      for await (const cid of evaluate(handle(program),input,options,false,one && !fields))
        yield* presentAnswer(cid,fields,options)
    },
    async query(name,input,emit,options={}) {
      options.signal?.throwIfAborted()
      const program = await lookup(await context(options),name)
      if (input?.[relation] || options.live || options.since!==undefined || options.checkpoint!==undefined) {
        input = input?.[relation] ?? input
        const fields = options.pattern && await columns(options.pattern,options)
        return depend(input,async (view,old,meta)=>{
          for await (const answer of presentAnswer(view?.root ?? old,fields,options))
            if (await emit(view ? answer : undefined,view ? undefined : answer,meta)===false) return false
        },{...options,pattern:fields?.plan,continuation:await continuation(program,options.continuation)})
      }
      if (options.concurrency>1 && options.continuation && !options.stream) {
        // Schedule each independent premise as soon as it arrives. Re-enter
        // the ordinary graph stream with that one answer. Custom streams
        // may inspect the original request and must receive it intact.
        const project = await invoke('input',{key:await symbol('payload')},
          {scope:await lookup(stdlib,'template'),signal:options.signal})
        const control = new AbortController()
        const branch = nested(control.signal,options)
        const source = results.evaluate(program,input,{...branch,continuation:undefined,pattern:undefined,type:undefined})
        return deliverRows(source,async payload=>{
          for await (const answer of results.evaluate(project,{payload},branch)) {
            branch.signal.throwIfAborted()
            if (await emit(answer)===false) return false
          }
        },options,control)
      }
      return deliverRows(results.evaluate(program,input,options),emit,options)
    },
    async call(name,input,options) {
      options?.signal?.throwIfAborted()
      const program = await lookup(await context(options),name)
      return firstOf(results.evaluate(program,input,options,true))
    }
  }
  const query = (name,input,emit,options)=>results.query(name,input,answer=>emit(answer.cid),options)
  const invoke = (...args)=>callId(results,...args)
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
  let wholeKey = custom ? undefined : library.wholeKey
  if (!wholeKey) {
    for await (const [,program] of scan(stdlib,await symbol('lookup'))) {
      if (wholeKey !== undefined) throw new Error('Ambiguous stdlib binding')
      wholeKey = program
    }
    if (!wholeKey) throw new Error('Missing stdlib binding')
    if (!custom) library.wholeKey = wholeKey
  }
  const empty = await index(0)
  const capability = async (key,plan = empty) => store.make([[await record(plan),handle(key)]])
  async function runtimeGrants() {
    return new Map([
      [await symbol('url.form'),async input=>form(await octets(input))],
      [await symbol('clock.unixMs'),()=>symbol(String(Date.now()))],
      [await symbol('random.bytes32'),()=>byteRecord(crypto.getRandomValues(new Uint8Array(32)))],
      [await symbol('crypto.sha256'),async input=>
        byteRecord(new Uint8Array(await crypto.subtle.digest('SHA-256',await octets(input))))],
    ])
  }
  // A grant observes one raw head and can publish against that observation once.
  // Create a fresh grant per invocation so concurrent snapshots stay independent.
  async function headGrant(branch,{write=false}={}) {
    let observed
    const handlers = new Map([[await symbol('head.read'),async ()=>{
      const prior = await store.head(branch)
      observed = {prior}
      return named({current:prior ?? empty})
    }]])
    if (write) handlers.set(await symbol('head.compareExchange'),async next=>{
      if (!observed) throw Error('Unobserved head')
      const {prior} = observed
      observed = undefined
      if (!await store.publish(branch,prior,next)) throw Error('Head changed')
      return next
    })
    return handlers
  }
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
  // Keep a path, never a cached CID. Only the root reference is mutable.
  function aliases(branch,path=[]) {
    function locate(name) {
      const names = [...path,name]
      async function snapshot(version) {
        const root = version === undefined ? empty : await invoke('state',version)
        if (root === undefined) throw Error('Expected a versioned root for '+branch)
        const parents = []
        let cid = root
        for (const key of names) {
          if (cid === undefined) break
          parents.push(cid)
          cid = await bindingIn(cid,key)
        }
        return {version,root,cid,parents}
      }
      function required({cid,parents}) {
        if (cid === undefined) throw Error('Missing binding '+names[parents.length-1])
        return cid
      }
      async function edit(transform,{author,message}={},initial) {
        const publication = await reference(branch)
        for (;;) {
          const current = await snapshot(await store.head(branch))
          const {version,root,parents} = current
          if (parents.length !== names.length) required(current)
          const cid = transform ? await transform(required(current)) : handle(initial)
          if (cid === current.cid) return cid
          let state = cid
          for (let i=names.length-1; i>=0; i--) {
            const node = parents[i], key = names[i]
            if (i===names.length-1 && !transform) state = await bind(node,key,state)
            else {
              const prior = i===names.length-1 ? current.cid : parents[i+1]
              state = await invoke('change',{node,before:await named({[key]:prior}),after:await named({[key]:state})})
            }
          }
          if (state===root || await invoke('publish',{previous:version,state,author,message},publication)) return cid
        }
      }
      const ref = {
        ...aliases(branch,names),
        cid:async ()=>required(await snapshot(await store.head(branch))),
        addRow:(left,right,meta)=>edit(async node=>invoke('add',{node,after:await pair(left,right)}),meta),
        removeRow:(left,right,meta)=>edit(async node=>invoke('remove',{node,before:await pair(left,right)}),meta),
        changeRow:(left,right,nextLeft,nextRight,meta)=>edit(async node=>invoke('change',{
          node,before:await pair(left,right),after:await pair(nextLeft,nextRight)}),meta),
        async *history() {
          const scope = await lookup(stdlib,'reference')
          let current = await snapshot(await store.head(branch))
          while (current.version !== undefined) {
            const {version,root,cid} = current
            current = await snapshot(await invoke('previous',version,{scope}))
            if (current.cid!==cid) yield {version,root,cid}
          }
        }
      }
      return {ref,edit}
    }
    return {
      fromAlias:name=>locate(name).ref,
      async intern(name,initial=empty,meta) {
        const {ref,edit} = locate(name)
        await edit(undefined,meta,initial)
        return ref
      }
    }
  }
  const fromAlias = (name,{branch='main'}={})=>aliases(branch).fromAlias(name)
  const intern = (name,initial=empty,{branch='main',...meta}={})=>aliases(branch).intern(name,initial,meta)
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
  // The public session is minted by the server. The ticket is never graph data.
  function sessionIdentity(identity,id) {
    if (!identity) return '-'
    const parts = [identity.user,identity.client,id]
    if (identity.app !== undefined) parts.push(identity.app)
    if (parts.some(v=>typeof v !== 'string' || !v || v.includes('\0'))) throw Error('Invalid principal')
    return parts.map(encodeURIComponent).join('/')
  }
  async function principalFor(ch,side,{user,client,app,visitor,workspace}) {
    const session = ch.sid
    const ids = {user:await text(user),client:await text(client),session:await text(session)}
    if (app) ids.app = await text(app)
    const fields = {...ids,side:await symbol(side)}
    const device = await invoke('member',ids,{scope:await lookup(stdlib,'home')})
    return {device,identity:Object.freeze({user,client,session,...(ch.sessionNode ? {sessionNode:ch.sessionNode} : {}),...(visitor ? {visitor:true} : {}),...(workspace ? {workspace} : {}),...(app ? {app} : {})}),actor:await named(ids),fields,principal:await frame(fields)}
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
  const contextHead = 'graphlang.rewrites'
  const observations = async options=>options?.observations ?? lookup(stdlib,'observations')
  // Import a pre-journal context once as the genesis state.
  let initialized
  async function contextTip() {
    const head = await store.head(contextHead)
    if (head || initialized) return head
    const state = await store.head('graphlang.context')
    if (state) await store.publish(contextHead,undefined,await invoke('commit',{state}))
    initialized = true
    return store.head(contextHead)
  }
  let latest
  async function stateOf(version) {
    if (!version) return empty
    const block = storage.get(store)?.staged.get(version)
    if (block && latest?.block===block) return latest.state
    const state = await invoke('state',version)
    if (block && state) latest = {block,state}
    return state
  }
  // Offers are capabilities of this connection. Disconnect drops their
  // entire scope, including on process termination.
  let offers
  const references = new Map()
  const offered = async term => {
    if (offers && term) for await (const _ of scan(offers,term)) return offers
  }
  const contextScope = async term => await offered(term) ?? stateOf(await contextTip())
  async function announce(term,root,contexts) {
    contexts ??= [{session:await text(access.sid)}]
    const after = await store.make(await Promise.all(contexts.map(async fields=>[await clause(fields,root),term])))
    return updateScope(async node=>{
      const prior = []
      for await (const [,value] of scan(node,term)) prior.push([value,term])
      return {before:await store.make(prior),after}
    },'session',transient)
  }
  const transient = {
    head:()=>offers,
    publish:(_,prior,next)=>{
      if (prior!==offers) return false
      offers = next
      return true
    }
  }
  const local = {demands:new Map(), sinks:new Map()}
  const denied = () => { throw Object.assign(Error('Object unavailable in this modality'),{denied:true}) }
  async function runIn(scope,term,context,emit) {
    return query('instantiate',{scope,term,context},async proof=>emit(await invoke('value',proof),proof))
  }
  // Resolve session bindings against the same scope as the demand or write.
  async function contextFor(scope,ch,term,base=ch.principal ?? empty,sub) {
    if (!ch.actor) return base
    const result = await invoke('context',{scope,term,base,actor:ch.actor,fields:await named(ch.fields)},
      {scope:await lookup(stdlib,'session')})
    if (!result) return denied()
    // The context program describes which additional terms can invalidate
    // this subscription. Keep the same continuation across rebindings.
    if (sub?.token) {
      const dependencies = await lookup(result,'dependencies')
      if (dependencies !== (sub.dependencies ?? empty)) {
        const links = [[sub.token,term],[sub.token,ch.actor]]
        for await (const [,key] of store.rows(dependencies)) links.push([sub.token,key])
        const after = await store.make(links)
        if (!sub.active) return base
        const before = sub.row
        sub.row = after
        sub.dependencies = dependencies
        await editListener({before,after})
      }
    }
    return lookup(result,'context')
  }
  // A subscription belongs to the authenticated channel. Only transport
  // continuations are ephemeral. Definitions survive reopening the store.
  // Replay an earlier answer only while the same context still has a
  // derivation for the term. Revocation also interrupts outstanding pulls.
  async function authorized(sub) {
    if (!sub.active) return false
    const scope = await contextScope(sub.term)
    if (sub.eventContext) return sub.active && sub.eventContext===await contextFor(scope,sub.ch,sub.term,sub.context)
    if (scope===sub.scope) return sub.active
    // A delivery can span many nodes while another version is queued.
    // Check the current head every time, share its proof only for this
    // subscription and its original bound context.
    const bound = sub.bound
    if (sub.replay?.scope===scope && sub.replay.bound===bound) return sub.active
    const context = await contextFor(scope,sub.ch,sub.term,sub.context)
    const proof = await invoke('replay',{scope,term:sub.term,context,bound})
    if (!proof || !sub.active || sub.bound!==bound) return false
    sub.replay = {scope,bound,proof}
    return true
  }
  // A cursor is an immutable graph node. Its answer relation is keyed by
  // derivation, so the same value may have independently retractable proofs.
  // When coalescing across multiple versions, carry (StateDiff, EventLog) as
  // a single (Type, Proof) pair: left = net diff Δ, right = causal log L.
  async function observe(sub,scope,version,baseline=false,transient=false,proofVersions=undefined) {
    if (!sub.active) return
    const {eventContext} = sub
    const context = eventContext ?? await contextFor(scope,sub.ch,sub.term,sub.context,sub)
    if (!eventContext) {
      sub.scope = scope
      sub.bound = context
    }
    const {plan,options} = sub
    const retained = !eventContext && (sub.live || sub.history)
    const before = retained && sub.cursor ? await lookup(sub.cursor,'answers') : empty
    const priorVersion = retained && sub.cursor ? await lookup(sub.cursor,'version') : (options.since ?? empty)
    const input = {plan,scope,context,before:retained ? before : undefined,
      baseline:baseline ? empty : undefined,effects:options.handlers ? empty : undefined}
    const stream = await lookup(plan,'subscription')
    let answers
    const deltas = []
    const deliver = async (value,old,meta)=>{
      const att = sub.eventAttachment
      const fullMeta = att ? {...meta,payload:att.payload,keyframe:att.keyframe} : meta
      const tx = options.transducer
      if (!tx || !value) return sub.emit(value,old,fullMeta)
      if (typeof tx === 'function') {
        const out = await tx(value,fullMeta)
        if (out === undefined || out === null) return true
        const list = Array.isArray(out) ? out : [out]
        for (const item of list) {
          const nextVal = typeof item==='string' ? handle(item) : handle(item.node)
          const nextMeta = typeof item==='string' ? fullMeta : {...fullMeta,...(item.payload !== undefined ? {payload:item.payload} : {}),...(item.keyframe !== undefined ? {keyframe:item.keyframe} : {})}
          if (await sub.emit(nextVal,old,nextMeta)===false) return false
        }
        return true
      }
      // On-graph transducer: evaluate an ordinary Graphlang callable node
      // (0 answers = filter/drop, 1 = map, N = fan-out).
      for await (const mapped of evaluate(handle(tx),value,{signal:options.signal})) {
        if (await sub.emit(mapped,old,fullMeta)===false) return false
      }
      return true
    }
    for await (const event of evaluate(stream,input,baseline ? {signal:options.signal} : options)) {
      if (!sub.active) return
      answers = await bindingIn(event,'answers')
      if (answers || baseline) continue
      const value = await bindingIn(event,'after')
      if (value && sub.ch!==local && !await authorized(sub)) return
      const old = value ? undefined : await lookup(event,'before')
      const witness = await lookup(event,'witness')
      if (proofVersions) deltas.push({value,old,witness})
      else if (await deliver(value,old,{witness,version})===false) {
        sub.active = false
        return
      }
    }
    if (proofVersions && !baseline) {
      const added = [], removed = [], addedRows = [], removedRows = []
      for (const {value,old,witness} of deltas) {
        if (value) { added.push({value,witness}); addedRows.push(await pair(value,witness)) }
        else if (old) { removed.push({value:old,witness}); removedRows.push(await pair(old,witness)) }
      }
      const diff = await named({
        before:priorVersion,
        after:version ?? empty,
        added:await record(...addedRows),
        removed:await record(...removedRows),
        answers:answers ?? empty
      })
      const proof = await record(...proofVersions)
      const observation = await pair(diff,proof)
      options.onObservation?.({row:observation,diff,proof,added,removed,versions:proofVersions,before:priorVersion,after:version ?? empty})
      for (const {value,old,witness} of deltas) {
        if (await deliver(value,old,{witness,version,diff,proof,observation})===false) {
          sub.active = false
          return
        }
      }
    }
    if (!sub.active || !retained || !answers) return
    const cursor = await invoke('cursor',{plan,version:version ?? empty,answers},{scope:sub.policy})
    if (!cursor) return
    if (sub.branch && !transient && cursor!==sub.saved) {
      if (!await store.publish(sub.branch,sub.saved,cursor)) throw Error('Subscription checkpoint moved')
      sub.saved = cursor
    }
    sub.cursor = cursor
  }
  // Single-shot (StateDiff, EventLog) = (Δ, L) query routed directly through
  // `depend(..., {live:false, coalesce:true})` so there is only one observation path.
  async function observeDelta(term,options={}) {
    let summary
    await depend(term,()=>{},{...options,live:false,since:options.since ?? empty,coalesce:true,onObservation:obs=>{summary=obs}})
    return summary
  }
  // Seed built-in FIFO overflow policies as ordinary Graphlang callable nodes
  // so enqueue evaluates the graph policy directly with zero host policy branches.
  let builtInBufferPolicies
  async function bufferPolicies() {
    if (builtInBufferPolicies) return builtInBufferPolicies
    const tmpl = await lookup(stdlib,'template')
    const lit = async value=>invoke('literal',{value},{scope:tmpl})
    const symEvict = await symbol('evict'), symDropNewest = await symbol('dropNewest'), symBackpressure = await symbol('backpressure')
    const i0 = await index(0), i1 = await index(1), i3 = await index(3)
    const rLookup = await lookup(stdlib,'lookup'), rVal = await lookup(stdlib,'value')
    const [[cfg,cap]] = await Array.fromAsync(store.rows(rLookup))
    const cfgRows = await Array.fromAsync(store.rows(cfg))
    const dropNonKeyframe = await store.make([[await store.make([...cfgRows.filter(([,k])=>k!==i3),[rVal,i3]]),cap]])
    builtInBufferPolicies = {
      symEvict,symDropNewest,symBackpressure,i0,i1,
      dropOldest:await lit(await named({action:symEvict,index:i0})),
      dropNewest:await lit(await named({action:symDropNewest})),
      backpressure:await lit(await named({action:symBackpressure})),
      dropNonKeyframe
    }
    return builtInBufferPolicies
  }
  // Fixed-length FIFO continuation attached directly to a `depend` subscription,
  // with an @ephemeral zero-copy payload pool strictly bounded by `capacity`.
  function makeSubBuffer(sub,cfg) {
    const {capacity=16,overflow='dropOldest',policy:customPolicy,durable=false,branch='graphlang.fifo',paused=false} = cfg
    if (!Number.isInteger(capacity) || capacity < 1) throw Error('Expected positive buffer capacity')
    if (!customPolicy && !['dropOldest','dropNewest','dropNonKeyframe','backpressure'].includes(overflow))
      throw Error('Unknown buffer overflow policy: '+overflow)
    const policyNode = async ()=>{
      const p = await bufferPolicies()
      return customPolicy ? handle(customPolicy) : p[overflow]
    }
    const queue = []
    const payloadPool = new Map()
    let seq = 0, dropped = 0, handleSeq = 0, isPaused = Boolean(paused), draining = null, pendingDrain = false
    let persisting = Promise.resolve()
    const encodeStateNode = async ()=>named({
      capacity:await index(capacity),
      len:await index(queue.length),
      dropped:await index(dropped),
      policy:await policyNode(),
      items:await record(...queue.map(e=>e.event))
    })
    async function persist() {
      if (!durable) return
      const node = await encodeStateNode()
      for (;;) {
        const prior = await store.head(branch)
        if (prior === node || await store.publish(branch,prior,node)) return node
      }
    }
    function schedulePersist() {
      if (!durable) return persisting
      persisting = persisting.then(persist,persist)
      return persisting
    }
    async function hydrate() {
      if (!durable || queue.length) return
      const tip = await store.head(branch)
      if (!tip) return
      const itemsNode = await bindingIn(tip,'items')
      if (!itemsNode || itemsNode === empty) return
      for (let i = 0; ; i++) {
        const ev = await at(itemsNode,i)
        if (!ev) break
        queue.push({event:ev,handleId:undefined,keyframe:false,seq:++seq})
      }
      if (queue.length && !isPaused) scheduleDrain()
    }
    function release(entry) { if (entry?.handleId) payloadPool.delete(entry.handleId) }
    async function enqueue(event,attachment) {
      if (!sub.active) return {accepted:false,dropped:false,backpressure:false}
      const keyframe = Boolean(attachment?.keyframe)
      if (queue.length >= capacity) {
        const p = await bufferPolicies()
        const idxMap = new Map()
        const slotRows = []
        for (let i = 0; i < queue.length; i++) {
          const iNode = await index(i)
          idxMap.set(iNode,i)
          slotRows.push([await named({action:p.symEvict,index:iNode}),queue[i].keyframe ? p.i1 : p.i0])
        }
        const input = await named({
          scope:await store.make(slotRows),
          term:p.i0,
          capacity:await index(capacity),
          len:await index(queue.length)
        })
        let decision, evictIdx
        for await (const ans of evaluate(await policyNode(),input,{signal:sub.options.signal})) {
          const act = await bindingIn(ans,'action')
          if (act === p.symBackpressure) { decision = 'backpressure'; break }
          if (act === p.symDropNewest) { decision = 'dropNewest'; break }
          if (act === p.symEvict) {
            const idxNode = await bindingIn(ans,'index')
            const idx = idxNode ? (idxMap.get(idxNode) ?? 0) : 0
            if (evictIdx === undefined || idx < evictIdx) evictIdx = idx
            decision = 'evict'
          }
        }
        if (decision === 'backpressure') return {accepted:false,backpressure:true,dropped:false}
        if (decision === 'dropNewest') { dropped++; return {accepted:false,dropped:true,backpressure:false} }
        const target = (evictIdx !== undefined && evictIdx >= 0 && evictIdx < queue.length) ? evictIdx : 0
        release(queue.splice(target,1)[0])
        dropped++
      }
      let handleId
      if (attachment && attachment.payload !== undefined) {
        handleId = 'eph_'+(++handleSeq)
        payloadPool.set(handleId,attachment.payload)
      }
      queue.push({event,handleId,keyframe,seq:++seq})
      if (durable) schedulePersist().catch(()=>{})
      if (!isPaused) scheduleDrain()
      return {accepted:true,dropped:false,backpressure:false}
    }
    function scheduleDrain() {
      if (isPaused || !sub.active) return
      pendingDrain = true
      if (draining) return
      draining = (async()=>{
        await Promise.resolve()
        try {
          while (pendingDrain && !isPaused && sub.active) {
            pendingDrain = false
            while (queue.length && !isPaused && sub.active) {
              const entry = queue.shift()
              const payload = entry.handleId ? payloadPool.get(entry.handleId) : undefined
              release(entry)
              if (durable) await schedulePersist()
              const att = payload !== undefined || entry.keyframe ? {payload,keyframe:entry.keyframe} : undefined
              await refresh(sub,entry.event,att)
              if (!sub.active) break
            }
          }
        } finally {
          draining = null
          if (pendingDrain && queue.length && !isPaused && sub.active) scheduleDrain()
        }
      })()
    }
    async function pop() {
      const entry = queue.shift()
      if (!entry) return undefined
      const payload = entry.handleId ? payloadPool.get(entry.handleId) : undefined
      release(entry)
      if (durable) await schedulePersist()
      let clauseNode
      for await (const [val] of store.rows(entry.event)) { clauseNode = val; break }
      return {event:entry.event,clause:clauseNode,payload,keyframe:entry.keyframe,seq:entry.seq}
    }
    async function flush() {
      while (draining || (pendingDrain && queue.length && !isPaused && sub.active)) {
        if (draining) await draining
        else await Promise.resolve()
      }
      await persisting
      await sub.pending
    }
    function resume() { isPaused = false; if (queue.length) scheduleDrain() }
    function pause() { isPaused = true }
    async function snapshot() {
      await persisting
      const node = await encodeStateNode()
      return {node,capacity,len:queue.length,dropped,overflow,poolSize:payloadPool.size,
        items:queue.map(e=>({event:e.event,keyframe:e.keyframe,seq:e.seq,hasPayload:Boolean(e.handleId)}))}
    }
    function clear() {
      for (const e of queue.splice(0)) release(e)
      payloadPool.clear()
    }
    return {enqueue,pop,flush,resume,pause,snapshot,hydrate,persist,clear,
      get length(){return queue.length},get dropped(){return dropped},get poolSize(){return payloadPool.size}}
  }
  function refresh(sub,event,attachment) {
    const transientScope = offers
    sub.pending = sub.pending.then(async()=>{
      if (!sub.active) return
      if (event) {
        sub.eventContext = await contextFor(await contextScope(sub.term),sub.ch,sub.term,sub.context)
        sub.eventAttachment = attachment
        try { return await observe(sub,event) }
        finally { delete sub.eventContext; delete sub.eventAttachment }
      }
      const tip = await contextTip()
      if (transientScope) for await (const _ of scan(transientScope,sub.term)) {
        if (sub.history) throw Error('Session offers have no durable history')
        if (sub.scope!==transientScope) await observe(sub,transientScope,tip,false,true)
        return
      }
      const start = sub.cursor ? await lookup(sub.cursor,'version') : sub.options.since
      if (start===undefined) return observe(sub,await stateOf(tip),tip)
      if (!sub.cursor) await observe(sub,start===empty ? empty : await stateOf(start),start,true)
      if (start===(tip ?? empty)) {
        if (sub.options.onObservation) await observe(sub,await stateOf(tip),tip,false,false,[])
        else if (sub.scope && sub.scope!==await stateOf(tip)) await observe(sub,await stateOf(tip),tip)
        return
      }
      if (sub.options.coalesce) {
        const versions = []
        await query('history',{tip:tip ?? empty,base:start},v=>{ versions.push(v); return true },
          {scope:sub.policy,signal:sub.options.signal})
        await observe(sub,await stateOf(tip),tip,false,false,versions)
        return
      }
      await query('history',{tip:tip ?? empty,base:start},async version=>{
        if (!sub.active) return false
        await observe(sub,await stateOf(version),version)
        return sub.active
      },{scope:sub.policy,signal:sub.options.signal})
    })
    return sub.pending
  }
  // The graph maps demands to continuation identities. JS retains only
  // the live endpoints and outstanding deliveries for each identity.
  let listeners = Promise.resolve(empty)
  const endpoints = new Map()
  let watching
  function wake() {
    for (const {ch,id,sub} of endpoints.values()) {
      if (sub.queued) continue
      sub.queued = true
      sub.pending = sub.pending.then(()=>{sub.queued=false})
      refresh(sub).then(()=>{if (!sub.active) stop(ch,id)},()=>stop(ch,id))
    }
  }
  function editListener(edit) {
    const pending = listeners.then(node=>invoke('change',{node,...edit}))
    const prior = listeners
    listeners = pending.catch(()=>prior)
    return pending
  }
  async function listen(ch,id,term,context,emit,live,options={}) {
    if (ch.demands.has(id)) return denied()
    const history = options.since!==undefined || options.checkpoint!==undefined
    const sub = {ch,term,context,emit,live,history,options,active:true,pending:Promise.resolve()}
    if (options.buffer) sub.buffer = makeSubBuffer(sub,options.buffer)
    ch.demands.set(id,sub)
    try {
      const policy = sub.policy = await observations(options)
      const program = await lookup(policy,'instantiate')
      const next = await continuation(await lookup(policy,'value'),options.continuation)
      sub.plan = await named({term,context,policy,program,continuation:next,pattern:options.pattern,type:options.type,
        stream:await lookup(policy,'stream'),subscription:await lookup(policy,'subscription')})
      if (options.checkpoint!==undefined) {
        await symbol(options.checkpoint)
        sub.branch = 'graphlang.subscription.'+options.checkpoint
        sub.saved = sub.cursor = await store.head(sub.branch)
        if (sub.cursor && await lookup(sub.cursor,'plan')!==sub.plan) throw Error('Subscription plan changed')
      }
      if (live) {
        const token = await pair(sub.plan,await text(id))
        const row = await store.make(ch.actor ? [[token,term],[token,ch.actor]] : [[token,term]])
        if (!sub.active) return
        await editListener({after:row})
        if (!sub.active) { await editListener({before:row}); return }
        sub.token = token
        sub.row = row
        endpoints.set(token,{ch,id,sub})
        if (store.watch) {
          watching ??= symbol(contextHead).then(key=>store.watch(key,wake))
          sub.pending = watching
        }
      }
      if (sub.buffer?.hydrate) await sub.buffer.hydrate()
      await refresh(sub)
    } catch (e) { sub.active = false; throw e }
    finally { if ((!live || !sub.active) && ch.demands.get(id) === sub) stop(ch,id) }
  }
  function stop(ch,id) {
    const sub = ch.demands.get(id)
    if (sub?.delivery) ch.copies.delete(sub.delivery)
    if (sub?.buffer) sub.buffer.clear()
    if (sub) sub.active = false
    if (sub?.row) {
      endpoints.delete(sub.token)
      if (!endpoints.size && watching) {
        watching.then(stop=>stop(),()=>{})
        watching = undefined
      }
      editListener({before:sub.row})
    }
    ch.demands.delete(id)
  }
  function release(ch) {
    ch.lifetime?.abort()
    if (ch.copies) for (const [token,copy] of ch.copies)
      if (copy.observation) closeCopy(ch,token,copy).catch(()=>{})
    ch.copies?.clear()
    for (const id of ch.demands.keys()) stop(ch,id)
    ch.sinks.clear()
  }
  async function rewrite(term,before,after) {
    if (!before && !after) throw Error('Expected a rewrite')
    const prior = before && await pair(before,term), next = after && await pair(after,term)
    return (await updateScope(()=>({before:prior,after:next}))).scope
  }
  async function updateScope(edit,branch=contextHead,refs=store) {
    for (;;) {
      const journal = branch===contextHead && refs===store
      const head = journal ? await contextTip() : await refs.head(branch)
      const node = journal ? await stateOf(head) : head ?? empty
      const effect = await edit(node)
      const {before,after} = effect
      if (!before && !after) return denied()
      const scope = await invoke('change',{node,before,after})
      if (scope === node) return {...effect,scope}
      const next = journal ? await invoke('commit',{state:scope,previous:head}) : scope
      if (!await refs.publish(branch,head,next,effect.incoming)) continue
      if (branch !== contextHead && refs !== transient) return {...effect,scope}
      await dispatch([before,after])
      return {...effect,scope}
    }
  }
  // Route a changed relation or a single unjournalled premise through
  // the same listener rows. Only retained relations have a prior cursor.
  async function dispatch(deltas,event,attachment) {
    const stats = {delivered:0,backpressure:false,dropped:0}
    const keys = new Set()
    for (const delta of deltas) if (delta)
      for await (const [,k] of store.rows(delta)) keys.add(k)
    if (!endpoints.size) return stats
    const scope = await listeners, policy = await observations()
    for (const key of keys) await query('route',{scope,term:key},async token=>{
      const target = endpoints.get(token)
      if (!target) return
      const {ch,id,sub} = target
      const retire = () => { if (ch.demands.get(id)===sub) stop(ch,id) }
      if (event && sub.buffer) {
        const res = await sub.buffer.enqueue(event,attachment)
        if (res.accepted) stats.delivered++
        if (res.backpressure) stats.backpressure = true
        if (res.dropped) stats.dropped++
        return
      }
      stats.delivered++
      // A handler can emit to its own input. Acknowledge enqueueing,
      // leaving the existing serial cursor to await each continuation.
      refresh(sub,event,attachment).then(()=>{if (!sub.active) retire()},retire)
    },{scope:policy})
    return stats
  }
  async function emit(term,clause,options={}) {
    const event = await pair(handle(clause),handle(term))
    const attachment = (options && (options.payload !== undefined || options.keyframe !== undefined))
      ? {payload:options.payload,keyframe:Boolean(options.keyframe)} : undefined
    return dispatch([event],event,attachment)
  }
  async function depend(term,onResult,options={}) {
    const {peer,live=true,context,signal} = options
    term = handle(term)
    signal?.throwIfAborted()
    const id = crypto.randomUUID()
    const ch = peer === undefined ? local : channels.get(peer)
    if (!ch) throw Error('Peer is not connected')
    if (ch !== local && context !== undefined) throw Error('Peer supplies the context')
    if (ch!==local && (options.since!==undefined || options.checkpoint!==undefined || options.continuation || options.observations || options.stream || options.buffer || options.transducer))
      throw Error('History and custom continuations require a local rewrite journal')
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
        await listen(ch,id,term,env,(root,old,meta)=>onResult(root && {store,root,lookup,...results},old,meta),live,options)
        const sub = ch.demands.get(id)
        if (sub?.buffer) {
          cancel.snapshot = ()=>sub.buffer.snapshot()
          cancel.pop = ()=>sub.buffer.pop()
          cancel.flush = ()=>sub.buffer.flush()
          cancel.pause = ()=>sub.buffer.pause()
          cancel.resume = ()=>sub.buffer.resume()
          Object.defineProperty(cancel,'length',{get:()=>sub.buffer.length})
          Object.defineProperty(cancel,'dropped',{get:()=>sub.buffer.dropped})
          Object.defineProperty(cancel,'poolSize',{get:()=>sub.buffer.poolSize})
        } else if (sub) {
          cancel.flush = ()=>sub.pending
        }
      } else {
        ch.sinks.set(id,async (root,old,token,witness)=>{
          if (!root) return onResult(undefined,old,{witness})
          // During delivery read the pinned answer. A retained view must
          // subsequently derive the exact root again from the live term.
          let delivering = true
          const incoming = await view(ch.send,token,root,undefined,term,()=>delivering,ch)
          try { return await onResult(incoming,old,{witness}) }
          finally { delivering = false }
        })
        handler(term)
        await checkTransfer(term)
        await ch.send([live?'listen':'query',id,term].join(' '))
      }
      signal?.throwIfAborted()
      if (!live) await cancel()
      return cancel
    } catch (e) { await cancel(); throw e }
  }
  // A sub-peer names an exact path. No prefix or ancestor confers authority.
  const subpeer = (parent,role) => invoke('subpeer',{parent,role})
  const receivers = new Map()
  function accept(term,receive,{grant=term,relay=false,reply=false}={}) {
    if (receivers.has(term)) throw Error('Handler already in scope')
    const entry = {grant,receive,relay,reply}
    receivers.set(term,entry)
    return () => { if (receivers.get(term) === entry) receivers.delete(term) }
  }
  // Only this delivery authorizes pulling the submitted graph. Neither the
  // destination program nor an arbitrary store operation comes from the wire.
  async function openCopy(ch,root,sub,from,observation) {
    await transferChecks.get(from)?.(root)
    if (!senders.has(ch.send)) senders.set(ch.send,new WeakMap())
    const stores = senders.get(ch.send)
    if (!stores.has(from)) stores.set(from,crypto.randomUUID())
    const token = crypto.randomUUID()+(upstream.has(from) ? '' : '.'+stores.get(from))
    const copy = {from,root,sub,observation,streams:new Map(),reached:new Set([root])}
    if (sub) sub.delivery = token
    ch.copies ??= new Map()
    ch.copies.set(token,copy)
    return token
  }
  async function closeCopy(ch,token,copy) {
    ch.copies.delete(token)
    for (const stream of copy.streams.values()) await stream.return()
  }
  async function offer(ch,root,send,sub,from=store) {
    const token = await openCopy(ch,root,sub,from)
    const copy = ch.copies.get(token)
    try { return await send(token) }
    finally {
      if (sub) delete sub.delivery
      await closeCopy(ch,token,copy)
    }
  }
  async function permitsCopy(ch,copy) {
    if (!copy || ch.lifetime.signal.aborted) return false
    if (copy.from) await transferChecks.get(copy.from)?.(copy.root,undefined,copy)
    const observation = copy.observation
    if (!observation) return !copy.sub || authorized(copy.sub)
    const pinned = ch.copies?.get(observation.delivery)
    if (pinned?.sub?.term===observation.term && pinned.root===copy.root && await authorized(pinned.sub))
      return true
    return visible(ch,observation.term,copy.root,observation)
  }
  async function submit(peer,term,root,from=store) {
    root = handle(root)
    const ch = channels.get(peer)
    if (!ch) throw Error('Peer is not connected')
    address(root)
    handler(term)
    await checkTransfer(term)
    const basis = upstream.get(from)?.basis(ch.send,root) ?? []
    return offer(ch,root,token=>ch.send(['submit',term,root,token,...basis].join(' ')),undefined,from)
  }
  // A server mounts only its own library. A routed port has to resolve a
  // grant in the current context on every attempt, including after a race.
  async function lookupPort(program,term) {
    for await (const [,fn] of scan(await lookup(program,'ports'),term)) return fn
  }
  async function service(ch,term) {
    if (!ch.res || !ch.actor || ch.identity.app || ch.identity.visitor || ch.identity.workspace) return denied()
    const program = await lookup(stdlib,'services')
    let fn=await lookupPort(program,term),authority,grant=term
    if (fn) authority = await invoke('grants',empty,{scope:program})
    else {
      grant = await subpeer(await lookup(program,'namespace'),term)
      fn = await lookup(program,'forward')
    }
    return {grant,authority,receive:async ({root:input},_,source)=>{
      const fresh = await text(crypto.randomUUID())
      const edit = await updateScope(async scope=>effectOf(fn,{scope,term,input,actor:source.actor,
        snapshot:await source.permit(scope),program,directory:await directoryRoot(),fresh},source.signal,undefined,source.view))
      return edit.receipt
    }}
  }
  // A live call uses the same one-use copy tickets in both directions.
  // The return sink is private to this channel and this invocation.
  async function exchangeCall(ch,op,destination,term,input,receive,from=store) {
    const id = crypto.randomUUID()
    if (typeof receive!=='function') throw TypeError('Expected a remote result callback')
    await checkTransfer(term)
    let answer, received = false
    ch.sinks.set(id,async (root,_,token)=>{
      if (!root || received) return denied()
      received = true
      const value = await view(ch.send,token,root)
      try { answer = await receive(value) }
      finally { value.close() }
      return false
    })
    try {
      const status = await offer(ch,input,token=>ch.send([op,destination,term,input,token,id].join(' ')),undefined,from)
      if (status==='none' && !received) return
      if (status!=='ok' || !received) return denied()
      return answer
    } finally { ch.sinks.delete(id) }
  }
  async function deviceChannel(device,scope) {
    const rows = []
    for (const peer of channels.values()) {
      if (!peer.res || !peer.actor || peer.identity.app || peer.identity.visitor || peer.identity.workspace) continue
      rows.push([peer.key,peer.device])
    }
    let target
    await query('destination',{device,connections:await store.make(rows)},key=>{
      if (target) return denied()
      target=channels.get(key)
    },{scope})
    if (!target) return denied()
    return target
  }
  async function callPeer(peer,term,input,receive) {
    const ch = channels.get(peer)
    if (access || source || !ch?.device) return denied()
    address(term)
    address(input)
    return exchangeCall(ch,'direct',ch.device,term,input,receive)
  }
  function remoteHandler(device,term,{direct=!endpoint,receive}={}) {
    address(device)
    address(term)
    return async input=>{
      if (access || source) return denied()
      if (direct) {
        const target = await deviceChannel(device,await lookup(stdlib,'services'))
        return callPeer(target.key,term,input,receive)
      }
      const ch = channels.get(await connected())
      if (!ch?.actor) return denied()
      return exchangeCall(ch,'relay',device,term,input,receive)
    }
  }
  async function transfer(ch,op,device,term,input,token,id) {
    if (access || source || !ch.actor || ch.identity.app || ch.identity.visitor || ch.identity.workspace ||
        !/^[0-9a-f-]{36}$/.test(id)) return denied()
    address(device)
    address(term)
    address(input)
    let result
    if (op==='relay') {
      if (!ch.res) return denied()
      const scope = await lookup(stdlib,'services')
      const target = await deviceChannel(device,scope)
      // Construct the envelope in the incoming view. The relay can serve
      // the actor locally and forward only demanded edges of the argument.
      const data = await view(ch.send,token,input)
      try {
        const actor = await data.adopt(graph,ch.actor)
        const body = await callId(data,'delivery',{actor,input},{scope})
        return await exchangeCall(target,'invoke',device,term,body,async answer=>{
          await offer(ch,answer.root,key=>ch.send(['answer',id,answer.root,key].join(' ')),undefined,answer.store)
          return 'ok'
        },data.store) ?? 'none'
      } finally { data.close() }
    } else {
      // Only our authenticated outward connection can attest an origin.
      // Inbound clients cannot supply an actor or invoke an unexported port.
      const entry = receivers.get(term)
      if (device!==ch.device) return denied()
      // Returning a full result to an inbound caller requires explicit export.
      // Neither a submission port nor a relay grant alone allows that read.
      if (ch.res) {
        if (op!=='direct' || !entry?.reply) return denied()
      } else if (ch!==session || !entry?.relay) return denied()
      // A direct request retains this connection's server context.
      // Only a relayed envelope supplies a distinct client principal.
      result = await deliver(ch,term,input,token,op==='invoke')
      if (result==='ok') return 'none'
    }
    if (result===undefined) return 'none'
    await offer(ch,result,key=>ch.send(['answer',id,result,key].join(' ')))
    return 'ok'
  }
  async function deliver(ch,term,root,token,relayed=false,basis=[]) {
    address(term)
    const mounted = receivers.get(term)
    const entry = mounted ?? await service(ch,term)
    const permit = async scope => {
      if (entry.authority) scope = entry.authority
      else if (scope===undefined || references.has(entry.grant)) scope = await contextScope(entry.grant)
      let grant
      await runIn(scope,entry.grant,await contextFor(scope,ch,term),value=>{
        if (grant !== undefined) return denied()
        grant = value
      })
      if (!grant || ch.lifetime.signal.aborted || receivers.get(term) !== mounted) return denied()
      return grant
    }
    await references.get(entry.grant)?.()
    if (!relayed) await permit(await contextScope(entry.grant))
    const reuse = basis.length ? await justify(ch,basis) : undefined
    const incoming = await view(ch.send,token,root,reuse)
    try {
      if (relayed) {
        const actor = await incoming.lookup(root,'actor')
        await adopt(store,incoming,actor)
        const fields = {side:await symbol('client')}
        for (const key of ['user','client','session']) fields[key] = await lookup(actor,key)
        ch = {...ch,actor,fields,principal:await frame(fields),identity:undefined}
        incoming.root = await incoming.lookup(root,'input')
      }
      const grant = await permit(await contextScope(entry.grant))
      const receipt = await entry.receive(incoming,grant,{view:incoming,peer:ch.key,identity:ch.identity,actor:ch.actor,signal:ch.lifetime.signal,permit})
      if (receipt === undefined || receipt === 'ok') return 'ok'
      address(receipt)
      return receipt
    } finally { incoming.close() }
  }
  // A signature authenticates the complete versioned address. Only the
  // caller that owns the device key receives a signing capability.
  async function signatures(keys) {
    const scope = await lookup(await lookup(stdlib,'group'),'replica')
    const algorithm = 'Ed25519'
    const bytes = message=>encoder.encode('graphlang signed node\0'+message)
    const verify = new Map([[await lookup(scope,'verify'),async (request,_,incoming)=>{
      const read = h=>upstream.get(incoming?.store)?.routes.has(h) ? incoming : graph
      const field = name=>read(request).lookup(request,name)
      const raw = h=>read(h).octets(h)
      const message = await field('message')
      const signature = await raw(await field('signature'))
      const key = await crypto.subtle.importKey('raw',await raw(await field('author')),algorithm,false,['verify'])
      if (await crypto.subtle.verify(algorithm,key,signature,bytes(message))) return message
    }]])
    if (!keys) return {verify}
    const author = await byteRecord(new Uint8Array(await crypto.subtle.exportKey('raw',keys.publicKey)))
    const sign = new Map([[await lookup(scope,'sign'),async message=>
      byteRecord(new Uint8Array(await crypto.subtle.sign(algorithm,keys.privateKey,bytes(message))))]])
    return {author,sign,verify}
  }
  // A signing key belongs to a device, never to a replicated graph. Browser
  // keys stay non-exportable. Node keeps the key outside project checkouts.
  const groupScope = async ()=>lookup(await lookup(stdlib,'group'),'replica')
  async function enrollment() {
    if (access || source) return denied()
    if (endpoint) await connected()
    const member = endpoint ? session?.device :
      await invoke('member',(await localPrincipal()).actor,{scope:await lookup(stdlib,'home')})
    if (!member || session?.identity?.visitor || session?.identity?.app) return denied()
    return member
  }
  async function storedKey(member,create) {
    const algorithm = 'Ed25519'
    const generate = extractable=>crypto.subtle.generateKey(algorithm,extractable,['sign','verify'])
    const namespace = endpoint ? new URL(endpoint,globalThis.location?.href).href : ''
    if (indexedDB) {
      const id = await digestText(JSON.stringify([name,namespace,member]))
      const opening = indexedDB.open('graphlang.device.keys',1)
      opening.onupgradeneeded = ()=>opening.result.createObjectStore('keys')
      const db = await new Promise((resolve,reject)=>{
        opening.onsuccess = ()=>resolve(opening.result)
        opening.onerror = ()=>reject(opening.error)
      })
      try {
        const fresh = create && await generate(false)
        return await new Promise((resolve,reject)=>{
          const tx = db.transaction('keys',create?'readwrite':'readonly')
          const keys = tx.objectStore('keys'), prior = keys.get(id)
          prior.onsuccess = ()=>{ if (fresh && !prior.result) keys.add(fresh,id) }
          tx.oncomplete = ()=>resolve(prior.result ?? (fresh || undefined))
          tx.onabort = ()=>reject(tx.error)
        })
      } finally { db.close() }
    }
    if (!globalThis.process?.versions?.node) return denied()
    const fs = await import('node:fs/promises')
    const {join,resolve} = await import('node:path')
    const dir = join((await import('node:os')).homedir(),'.graphlang','devices')
    const file = join(dir,await digestText(JSON.stringify([resolve(name),namespace,member])))
    let encoded
    try { encoded = await fs.readFile(file) }
    catch (error) {
      if (error.code!=='ENOENT') throw error
      if (!create) return
      await fs.mkdir(dir,{recursive:true,mode:0o700})
      const temp = join(dir,crypto.randomUUID())
      const fresh = await generate(true)
      try {
        await fs.writeFile(temp,new Uint8Array(await crypto.subtle.exportKey('pkcs8',fresh.privateKey)),{mode:0o600,flag:'wx'})
        try { await fs.link(temp,file) } catch (e) { if (e.code!=='EEXIST') throw e }
      } finally { await fs.rm(temp,{force:true}) }
      encoded = await fs.readFile(file)
    }
    const {createPublicKey,createPrivateKey} = await import('node:crypto')
    const publicKey = createPublicKey(createPrivateKey({key:encoded,format:'der',type:'pkcs8'}))
    return {privateKey:await crypto.subtle.importKey('pkcs8',encoded,algorithm,false,['sign']),
      publicKey:await crypto.subtle.importKey('spki',publicKey.export({format:'der',type:'spki'}),algorithm,true,['verify'])}
  }
  async function groupMember() {
    const member = await enrollment()
    const {author} = await signatures(signingKey ?? await storedKey(member,true))
    return {member,author}
  }
  async function createGroup({state=empty,endpoint:address,id}={}) {
    const here = address && await text(new URL(address,globalThis.location?.href).href)
    const input = await named({...await groupMember(),state,here})
    return group(id ?? await text(crypto.randomUUID()),{},['create',input])
  }
  // The invitation pins the approved root. A transport may supply its
  // contents but cannot substitute a different roster or decision program.
  async function joinGroup(id,{root,via}={}) {
    address(root)
    const peer = await connected()
    const {member,author} = await groupMember()
    let snapshot
    const pin = async view=>{
      if (!view || snapshot) return denied()
      const offered = await view.lookup(view.root,'root')
      if (offered!==root || await view.lookup(view.root,'group')!==id) return denied()
      await adopt(store,view,id)
      snapshot = await named({root:await adopt(store,view,offered)})
    }
    if (via) await remoteHandler(via,id,{receive:pin})(empty)
    else await depend(id,pin,{peer,live:false})
    if (!snapshot) return denied()
    return group(id,{},['join',await named({snapshot,member,author,root})])
  }
  // Private to the instance that performed the IO. Journal transitions
  // can be retried by updateScope. External calls must stay outside it.
  const journals = new Map()
  function effects(group) {
    if (!journals.has(group)) journals.set(group,openJournal(group))
    return journals.get(group)
  }
  async function openJournal(group) {
    const scope = await lookup(stdlib,'effects')
    const key = await invoke('key',{group},{scope})
    const context = await frame({local:empty})
    const current = async term=>localResult(term,await contextScope(term),context)
    const handlers = new Map()
    let closed = false
    const transition = async (op,args)=>{
      const fn = await lookup(scope,op), input = await named(args)
      return (await updateScope(scope=>effectOf(fn,{group,scope,input}))).receipt
    }
    const completeUndo = (id,witness)=>transition('complete',{id,witness})
    async function undo(id,extraHandlers) {
      if (closed) return denied()
      // The durable claim also leaves a manual task if the inverse
      // fails, gives no witness, or the device exits during the call.
      const entry = await transition('claim',{id})
      const table = []
      const all = extraHandlers ? new Map([...handlers,...extraHandlers]) : handlers
      for (const cap of all.keys()) table.push([await capability(cap),cap])
      const witness = await invoke('reverse',{entry,handlers:await store.make(table)},{scope,handlers:all})
      return witness ? completeUndo(id,witness) : entry
    }
    async function recordEffect({id,snapshot,capability:cap,input,title,reverse,result}) {
      if (closed) return denied()
      await transition('begin',{id,snapshot,capability:cap,input,title,reverse})
      return transition('finish',{id,result})
    }
    async function reconcile(snapshot,book) {
      if (!snapshot || !book) return
      for await (const [entry,id] of await store.rows(book)) {
        await query('due',{entry,snapshot},async ()=>{
          try { await undo(id) }
          catch (error) {
            // A concurrent claim or a failed inverse leaves the journal
            // authoritative. Never repeat an uncertain external action.
            if (error.event===undefined) console.warn('Effect reversal failed. Check the local undo task.',id)
          }
        },{scope})
      }
    }
    async function register(cap,perform,{reverse,title='Undo effect',snapshot}={}) {
      if (closed) return denied()
      if (typeof perform!=='function' || (reverse!==undefined && typeof reverse!=='function'))
        throw TypeError('Expected effect handlers')
      const inverse = reverse && await subpeer(group,cap)
      if (inverse) {
        if (handlers.has(inverse) && handlers.get(inverse)!==reverse) throw Error('Reversal already registered')
        handlers.set(inverse,reverse)
      }
      const label = await text(title)
      let active = true
      const handler = async (input,config)=>{
        if (!active || closed) return denied()
        const id = await text(crypto.randomUUID())
        const source = snapshot ?? await current(group) ?? denied()
        await transition('begin',{id,snapshot:source,capability:cap,input,title:label,reverse:inverse})
        const result = await perform(input,config,id)
        if (result===undefined) return
        const entry = await transition('finish',{id,result})
        await reconcile(await current(group),await pair(entry,id))
        return result
      }
      handler.close = ()=>{
        active = false
        if (inverse && handlers.get(inverse)===reverse) handlers.delete(inverse)
      }
      return handler
    }
    async function entries(book) {
      const result = []
      if (book) for await (const [entry,id] of await store.rows(book)) {
        const item = {id,entry}
        for (const field of ['started','record','task','proof','witness'])
          item[field] = await bindingIn(entry,field)
        result.push(item)
      }
      return result
    }
    return {close:()=>{closed=true;handlers.clear();journals.delete(group)},register,recordEffect,undo,completeUndo,read:async ()=>entries(await current(key)),
      watch:(receive,{signal}={})=>depend(key,async v=>{if(v) return receive(await entries(v.root))},{live:true,signal}),
      follow:()=>depend(group,async v=>{if(v) await reconcile(v.root,await current(key))},{live:true})}
  }
  async function effect(group,cap,perform,options) {
    return (await effects(group)).register(cap,perform,options)
  }
  // The UI operates on a particular observed version. Keep the head in
  // the signed proposal even if a newer version arrives during editing.
  async function group(id,{initial,key=signingKey}={},initialize) {
    const scope = await groupScope()
    const device = endpoint && await enrollment()
    const {author,sign,verify} = await signatures(key ?? await storedKey(device || await enrollment(),false))
    const sdk = await lookup(scope,'sdk'), actions = await lookup(sdk,'actions')
    const handlers = new Map([...verify,...(sign ?? [])])
    let closed = false
    async function execute(name,input) {
      const command = await lookup(actions,name)
      const value = typeof input==='string' ? input : await named(input)
      const result = await updateScope(async context=>{
        if (closed || (device && device!==session?.device)) return denied()
        const scratch = storage.get(store)?.frame()
        const request = 'group '+[command,id,context,author,value].map(handle).join(' ')
        let effect
        for await (const h of exchange(request,{handlers,scratch})) {
          if (effect) return denied()
          scratch?.retain(h)
          effect = h
        }
        if (!effect || closed || (device && device!==session?.device)) return denied()
        return {before:await bindingIn(effect,'before'),after:await bindingIn(effect,'after'),
          receipt:await lookup(effect,'receipt')}
      })
      return result.receipt
    }
    if (initialize) await execute(...initialize)
    const board = await mount(id,scope,initial,{handlers:verify,relay:!!device})
    const current = async ()=>await invoke('read',{term:id,scope:await contextScope(id)},{scope:sdk}) ?? denied()
    async function required(name,args,handlers) {
      const answer = await invoke(name,args,{scope,handlers})
      if (!answer) throw Error('Group request unavailable: '+name)
      return answer
    }
    async function vote(change,operation,branch) {
      const currentView = await current()
      const snapshot = branch ? await required('branch',{snapshot:currentView,root:branch}) : currentView
      return execute(operation,{root:await lookup(snapshot,'root'),head:await lookup(snapshot,'head'),change})
    }
    async function describeRoot(root) {
      const members = []
      for await (const [member,author] of await store.rows(await lookup(root,'keys')))
        members.push({member,author,user:await lookup(member,'user'),client:await lookup(member,'client')})
      return {members,decision:await lookup(root,'decision'),writes:await lookup(root,'writes')}
    }
    async function describe(snapshot,history=snapshot) {
      const root = await lookup(snapshot,'root'), head = await lookup(snapshot,'head')
      const config = await describeRoot(root), proposals = []
      for await (const [,change] of await store.rows(await lookup(snapshot,'requests'))) {
        const review = await required('review',{snapshot,change})
        const votes = []
        for await (const [choice,member] of await store.rows(await lookup(review,'votes')))
          votes.push({member,choice:await readText(choice)})
        const revision = await bindingIn(change,'revision')
        proposals.push({id:change,votes,approved:!!await bindingIn(review,'approved'),
          ...(revision && {...await describeRoot(revision),state:await lookup(revision,'state'),revision,
            choice:await bindingIn(revision,'choice'),discarded:await bindingIn(revision,'discarded')}),
          key:await bindingIn(change,'key'),value:await bindingIn(change,'value')})
      }
      const node = await bindingIn(root,'merge')
      let merge
      if (node) {
        const options = []
        for await (const [,option] of await store.rows(await lookup(node,'options'))) {
          const tip = await required('branch',{snapshot:history,root:option})
          options.push({option,root:await lookup(tip,'root'),state:await invoke('state',await lookup(tip,'head'))})
        }
        merge = {node,base:await lookup(node,'base'),options}
      }
      const propose = (name,args)=>execute(name,{root,head,...args})
      return {root,head,state:await invoke('state',head),...config,proposals,merge,
        choose:option=>propose('choose',{option}),
        propose:state=>propose('propose',{state}),
        invite:async ({member,author,endpoint,via})=>propose('invite',{member,author,
          endpoint:via ?? (endpoint && await text(new URL(endpoint,globalThis.location?.href).href))}),
        kick:author=>propose('kick',{author}),
        consensus:async decision=>{
          if (typeof decision==='number') {
            if (!Number.isSafeInteger(decision) || decision<1 || decision>config.members.length)
              throw RangeError('Invalid group threshold')
            decision = await required('quorum',{threshold:await index(decision)})
          }
          return propose('consensus',{decision})
        },
        add:(key,value)=>propose('add',{key,value})}
    }
    const transaction = await lookup(stdlib,'transaction')
    const txCall = (name,args)=>invoke(name,args,{scope:transaction})
    const queueKey = destination=>txCall('queue',{group:id,destination:destination?.id ?? destination})
    async function requirements(tx,missing) {
      const types = await lookup(tx,'types'), result = []
      for await (const [,key] of await store.rows(missing ?? empty)) {
        const name = await readText(key)
        result.push({name,type:await lookup(types,name)})
      }
      return result
    }
    async function commit(tx,destination,prior) {
      destination = destination?.id ?? destination
      let receipt
      try {
        receipt = await execute('commit',{tx,destination,prior})
      } catch (error) {
        if (destination===undefined && error.message.startsWith('unresolved group')) {
          const plan = await txCall('plan',{tx})
          const missing = await requirements(tx,await bindingIn(plan,'missing'))
          if (missing.length) throw Object.assign(Error('Unresolved transaction inputs: '+missing.map(x=>x.name).join(', '),
            {cause:error}),{missing})
        }
        throw error
      }
      const task = await bindingIn(receipt,'task')
      return {id:await lookup(receipt,'id'),head:await bindingIn(receipt,'head'),
        change:await bindingIn(receipt,'change'),task:task && await describeTask(task,destination)}
    }
    async function describeTask(node,destination) {
      const tx = await lookup(node,'tx')
      const holes = await bindingIn(node,'missing') ?? empty
      const missing = await requirements(tx,holes)
      return {node,id:await lookup(tx,'id'),request:await lookup(node,'request'),
        change:await bindingIn(node,'change'),missing,
        async provide(alias,value) {
          await lookup(holes,alias)
          const name = await symbol(alias)
          if (typeof value==='function') {
            // Avoid prompting for an already satisfied or superseded task.
            // The conditional write checks the same row again after the IO.
            let live = false
            await depend(await queueKey(destination),v=>{ if (v.root===node) live=true },{live:false})
            if (!live || !sign || (device && device!==session?.device)) return denied()
            await required('prepare',{snapshot:await current(),root:await lookup(tx,'root'),head:await lookup(tx,'head')})
            const prompt = await txCall('prompt',{tx,name})
            const result = await lookup(prompt,'result')
            const handlers = new Map([[await lookup(prompt,'handler'),value]])
            value = await invoke('run',{operation:name,result,request:node},{scope:await lookup(stdlib,'io'),handlers})
            if (value===undefined) throw Error('No valid IO witness')
          }
          const next = await txCall('supply',{tx,name,value})
          return commit(next,destination,node)
        }}
    }
    async function tasks(destination) {
      const list = []
      await depend(await queueKey(destination),async v=>{list.push(await describeTask(v.root,destination))},{live:false})
      return list
    }
    async function watchTasks(destination,receive,{signal}={}) {
      return depend(await queueKey(destination),async (view,old)=>
        receive(view && await describeTask(view.root,destination),old),{live:true,signal})
    }
    // Each queue has one live set of ports. The graph joins open requirements
    // to those ports. Only the callbacks and their lifetimes are local.
    const subscriptions = new Map()
    async function handleTasks(destination,handlers,{signal,onError=console.error}={}) {
      const key = await queueKey(destination)
      const io = await lookup(stdlib,'io'), ports = new Map()
      for (const {name,result,run} of handlers) {
        const port = await invoke('handler',{operation:await symbol(name),result},{scope:io})
        if (!port || ports.has(port) || typeof run!=='function') throw Error('Invalid or duplicate IO handler')
        ports.set(port,{name,run})
      }
      const bindings = await store.make([...ports.keys()].map(port=>[port,port]))
      signal?.throwIfAborted()
      if (subscriptions.has(key)) throw Error('Task handlers already registered for this scope')
      const controller = new AbortController()
      const stop = ()=>{
        if (controller.signal.aborted) return
        signal?.removeEventListener('abort',stop)
        subscriptions.delete(key)
        controller.abort()
      }
      subscriptions.set(key,stop)
      signal?.addEventListener('abort',stop,{once:true})
      try {
        await depend(key,async view=>{
          if (!view) return
          const entry = view.root
          const fail = error=>{
            if (!controller.signal.aborted) onError(error,entry)
          }
          try {
            const port = await txCall('route',{entry,bindings})
            if (!port || controller.signal.aborted) return
            const {name,run} = ports.get(port)
            const task = await describeTask(entry,destination)
            // A suspended prompt must not block other deliveries or teardown.
            void task.provide(name,async request=>{
              controller.signal.throwIfAborted()
              const value = await run(request,controller.signal)
              controller.signal.throwIfAborted()
              return value
            }).catch(fail)
          } catch (error) { fail(error) }
        },{live:true,signal:controller.signal})
      } catch (error) { stop(); throw error }
      return stop
    }
    async function prepare() {
      const snapshot = await current()
      const root = await lookup(snapshot,'root'),head = await lookup(snapshot,'head')
      const token = await text(crypto.randomUUID()), slots = new Map()
      const templates = {scope:await lookup(stdlib,'template')}
      let program = lookup(transaction,'identity'), busy = false, finished = false
      const edit = ()=>{
        if (busy || finished) throw Error('Transaction is already committing or committed')
      }
      return {
        addVar(name) {
          edit()
          if (typeof name!=='string' || !name || name.includes('\0') || slots.has(name))
            throw Error('Expected a unique variable name')
          const slot = {type:empty}
          const variable = {
            setType(type) { edit(); slot.type=type; return variable },
            setVal(value) { edit(); slot.value=value; return variable }
          }
          slots.set(name,{slot,variable})
          return variable
        },
        setProgram(fn) { edit(); program=fn },
        setResult(value) {
          edit()
          for (const [name,{variable}] of slots) if (value===variable) {
            program=symbol(name).then(key=>invoke('input',{key},templates))
            return
          }
          program=invoke('literal',{value},templates)
        },
        async commit(destination) {
          edit()
          busy=true
          try {
            const types = [], values = []
            for (const [name,{slot}] of slots) {
              const key = await symbol(name)
              types.push([handle(await slot.type),key])
              if (slot.value!==undefined) values.push([handle(await slot.value),key])
            }
            const tx = await named({group:id,id:token,root,head,types:await store.make(types),
              values:await store.make(values),result:await program})
            const result = await commit(tx,destination)
            finished = true
            return result
          } finally { busy=false }
        }
      }
    }
    // Both endpoints may dial out. The directory attests the caller and
    // forwards live observations. The group grants the snapshot and record port.
    const stops = [board.close]
    async function connectRelay() {
      const port = await subpeer(id,await symbol('record'))
      stops.push(accept(id,(_,snapshot)=>snapshot,{relay:true}))
      const pending = new Map()
      async function exchangeEvidence(target,snapshot) {
        const log = await lookup(snapshot,'evidence')
        const send = remoteHandler(target,port,{receive:()=>true})
        const missing = await remoteHandler(target,id,{receive:async view=>{
          const other = await view.lookup(view.root,'evidence')
          const outgoing = []
          if (log===other) return outgoing
          const rows = []
          for await (const row of await view.store.rows(other)) rows.push(row)
          await query('diff',{remote:await store.make(rows),local:log},async delta=>{
            const h = await lookup(delta,'key')
            if (await bindingIn(delta,'after')) outgoing.push(h)
            else if (!closed && session?.device===device) {
              await adopt(store,view,h)
              try { await board.local('record',h) }
              catch (e) { if (!e.denied && e.event===undefined) throw e }
            }
          },{scope:sdk})
          return outgoing
        }})(empty)
        for (const h of missing ?? []) {
          if (closed || session?.device!==device || await current()!==snapshot) return
          try { await send(h) } catch (e) { if (!e.denied) throw e }
        }
      }
      async function refreshRelay() {
        if (closed || session?.device!==device) return
        const snapshot = await current()
        await query('relay',{device,snapshot},async targets=>{
          for await (const [,target] of await store.rows(targets)) {
            const prior = pending.get(target)
            if (prior?.snapshot===snapshot) continue
            const run = (prior?.run ?? Promise.resolve()).then(async()=>{
              if (!closed && session?.device===device && await current()===snapshot)
                await exchangeEvidence(target,snapshot)
            }).catch(error=>{
              if (!closed && !error.denied && session?.device===device) console.error(error)
            }).finally(()=>{if (pending.get(target)?.run===run) pending.delete(target)})
            pending.set(target,{snapshot,run})
          }
        },{scope:sdk})
      }
      stops.push(await depend(id,v=>v && refreshRelay(),{live:true}))
      stops.push(onPeer(peer=>peer===session?.key && refreshRelay()))
    }
    const journal = await effects(id)
    try {
      stops.push(await journal.follow())
      if (device) await connectRelay()
    } catch (error) { closed=true; for (const stop of stops) stop(); journal.close(); throw error }
    return {id,prepare,tasks,watchTasks,handleTasks,close:()=>{
      closed = true
      for (const cancel of subscriptions.values()) cancel()
      for (const stop of stops) stop()
      journal.close()
    },effect:journal.register,effects:journal.read,
      watchEffects:journal.watch,undo:journal.undo,completeUndo:journal.completeUndo,read:async branch=>{
      const snapshot = await current()
      return branch ? describe(await required('branch',{snapshot,root:branch}),snapshot) : describe(snapshot)
    },
      watch:(receive,{signal}={})=>depend(id,async view=>{
        if (view) return receive(await describe(view.root))
      },{live:true,signal}),
      approve:(change,branch)=>vote(change,'approve',branch),refuse:(change,branch)=>vote(change,'refuse',branch),
      revoke:(change,branch)=>vote(change,'revoke',branch)}
  }
  async function effectOf(fn,args,signal,handlers,incoming) {
    let effect
    for await (const answer of evaluate(fn,args,{signal,handlers,incoming})) {
      if (effect !== undefined) return denied()
      effect = answer
    }
    if (!effect || signal?.aborted) return denied()
    const fields = {incoming}
    for (const name of ['before','after','receipt','spawn']) {
      for await (const [,value] of scan(effect,await symbol(name))) {
        if (fields[name] !== undefined) return denied()
        fields[name] = value
      }
    }
    return fields
  }
  // A mounted graph maps roles to callables. Each invocation describes a
  // conditional rewrite. Re-evaluate against the winning scope after a race.
  let filesystem
  // A private store owns one structural member identity. Its clients cannot
  // supply that identity as a username, a vote field or a session claim.
  function localPrincipal() {
    return filesystem ??= (async()=>{
      if (access || source || !store.publish) return denied()
      const key = 'graphlang.filesystem'
      let user = await store.head(key)
      if (!user) {
        const fresh = await named({filesystem:await text(crypto.randomUUID())})
        user = await store.publish(key,undefined,fresh) ? fresh : await store.head(key)
      }
      const actor = await named({user,client:await symbol('local'),session:await text(crypto.randomUUID())})
      return Object.freeze({user,actor})
    })()
  }
  async function localResult(term,scope,context) {
    let answer
    await runIn(scope,term,context,root=>{
      if (answer!==undefined) return denied()
      answer = root
    })
    return answer
  }
  async function mount(term,program,initial,{grant=term,read,relay=false,handlers}={}) {
    const stops = []
    let active = true
    const close = () => { active=false; stops.splice(0).forEach(stop=>stop()) }
    async function run(fn,input,source) {
      const actor = source?.actor
      const edit = await updateScope(async scope=>{
        const snapshot = await source?.permit(scope)
        const effect = await effectOf(fn,{term,scope,input,actor,snapshot,program},source?.signal,handlers,source?.view)
        if (!active) return denied()
        return effect
      })
      if (edit.spawn) {
        const child = await mount(edit.spawn,program)
        if (active) stops.push(child.close)
        else child.close()
      }
      return edit.receipt
    }
    try {
      if (await bindingIn(program,'grant')) {
        grant = await invoke('grant',{term},{scope:program})
        if (!grant) return denied()
      }
      for await (const [fn,role] of await store.rows(await lookup(program,'ports'))) {
        const key = await subpeer(term,role)
        stops.push(accept(key,({root},_,source)=>run(fn,root,source),{grant,relay}))
      }
      if (initial !== undefined)
        await run(await lookup(program,'start'),typeof initial === 'string' ? initial : await named(initial))
      const context = await frame({local:empty})
      const permit = read ?? (async scope=>await localResult(term,scope,context) ?? denied())
      const dispatch = async (role,input,actor)=>{
        const fn = await lookup(await lookup(program,'ports'),role)
        return run(fn,typeof input==='string' ? input : await named(input),{actor,permit})
      }
      // A source reports an authenticated device and its transport address.
      // The mounted graph selects which ports (if any) to replicate there.
      const follow = await bindingIn(program,'follow')
      if (follow) {
        const lifetime = new AbortController()
        const attach = async ({peer,upstream,signal,identity,location})=>{
          if (!identity || signal.aborted || !active) return
          const live = {live:true,signal:AbortSignal.any([signal,lifetime.signal])}
          const device = await named({user:await text(identity.user),client:await text(identity.client)})
          const path = await named({device,endpoint:await text(location)})
          const snapshot = await permit(await contextScope(term))
          for await (const plan of evaluate(follow,{term,snapshot,peer:path},live)) {
            // Subscriptions enumerate a set, so a dependent delivery may
            // precede its prerequisite. Pin queued inputs before the
            // delivery ticket expires. An immediate result needs no queue.
            // Retry blocked deliveries after progress, never in a busy loop.
            const seen = new Map()
            const forward = (role,deliver)=>{
              if (!seen.has(role)) seen.set(role,new Set())
              const sent = seen.get(role), blocked = new Set()
              const attempt = async input=>{
                if (live.signal.aborted) return false
                try { await deliver(input); return true }
                catch (error) {
                  if (!live.signal.aborted && !error.denied && error.event===undefined) throw error
                  return false
                }
              }
              return async view=>{
                if (!view || sent.has(view.root)) return
                sent.add(view.root)
                if (!await attempt(view)) {
                  if (live.signal.aborted) return
                  const root = view.store===store ? view.root : await adopt(store,view,view.root)
                  blocked.add({root,store})
                  return
                }
                let progress
                do {
                  progress = false
                  for (const pending of blocked) if (await attempt(pending)) {
                    blocked.delete(pending)
                    progress = true
                  }
                } while (progress && blocked.size)
              }
            }
            for await (const [,role] of scan(plan,await symbol('pull'))) {
              const fn = await lookupPort(program,role)
              if (!fn) return denied()
              await upstream.depend(await subpeer(term,role),
                forward(role,view=>run(fn,view.root,{permit,signal:live.signal,view})),{...live,peer})
            }
            for await (const [,role] of scan(plan,await symbol('push'))) {
              const key = await subpeer(term,role)
              await depend(key,forward(role,view=>upstream.submit(peer,key,view.root,store)),live)
            }
          }
        }
        const start = link=>attach(link).catch(error=>{
          if (lifetime.signal.aborted && error===lifetime.signal.reason) return
          if (link.signal.aborted && error===link.signal.reason) return
          throw error
        })
        observersOfSources.add(start)
        stops.push(()=>{ observersOfSources.delete(start); lifetime.abort() })
        await Promise.all([...sources.values()].map(start))
      }
      return {term,close,local:async (role,input)=>dispatch(role,input,(await localPrincipal()).actor),
        [hosting]:dispatch}
    } catch (error) { close(); throw error }
  }
  async function descend(from,copy,root,path) {
    if (path.length%3) return denied()
    let h = root
    for (let i=0;i<path.length;i+=3) {
      const [v,k,side] = path.slice(i,i+3)
      address(v); address(k)
      if (side!=='v' && side!=='k') return denied()
      const edge = h+' '+v+' '+k
      if (!copy?.edges?.has(edge)) {
        let found = false
        for await (const [,value] of from.seek(h,k)) if (v === value) { found = true; break }
        if (!found) return denied()
        if (copy) (copy.edges ??= new Set()).add(edge)
      }
      h = side === 'v' ? v : k
    }
    return h
  }
  async function visible(ch,term,root,observation) {
    const scope = await contextScope(term)
    if (observation && observation.scope===scope && observation.proof)
      return !ch.lifetime.signal.aborted && observation.proof
    let found
    await runIn(scope,term,await contextFor(scope,ch,term),(value,proof)=>{
      if (value===root) { found=proof; return false }
    })
    if (found && observation) Object.assign(observation,{scope,proof:found})
    return !ch.lifetime.signal.aborted && found
  }
  // Reconstruct evidence from a live derivation and authenticated paths.
  // No history of which answers this connection saw is authoritative.
  async function justify(ch,[term,root,...paths]) {
    if (!ch.actor || !root) return denied()
    address(term); address(root)
    const proof = await visible(ch,term,root)
    if (!proof) return
    await checkTransfer(root)
    const scratch = storage.get(store).frame()
    const edges = [[proof,root]]
    for (const route of paths.join(' ').split(',')) {
      const [start,...path] = route.split(' ')
      if (start!=='root') return denied()
      const parent = await descend(store,undefined,root,path)
      const evidence = await scratch.make([[proof,parent]])
      for await (const [v,k] of store.rows(parent)) edges.push([evidence,v],[evidence,k])
    }
    const scope = await scratch.make(edges)
    return {
      async witness(term) {
        const request = await apply(wholeKey,{scope,term},scratch)
        return firstOf(answers(request,scratch,undefined,true))
      },
      valid:()=>visible(ch,term,root)
    }
  }
  async function supply(message,ch) {
    if (message.startsWith('account ') && !access && !source) {
      const privateGraph = await accountFor(ch)
      return connections.get(privateGraph).supply(message.slice(8))
    }
    const [op,alias,root,offset,...path] = message.split(' ')
    const context = ch.principal ?? empty
    if (op==='relay' || op==='invoke' || op==='direct') return transfer(ch,op,alias,root,offset,...path)
    if (op === 'submit') return deliver(ch,alias,root,offset,false,path)
    if (op === 'cancel') { stop(ch,alias); return 'ok' }
    // Transfer state tracks authenticated edges, never a lasting read grant.
    if (op === 'acquire') {
      address(root); address(offset)
      const observation = {term:offset,delivery:alias}
      if (!await permitsCopy(ch,{root,observation})) return denied()
      return openCopy(ch,root,undefined,store,observation)
    }
    if (op === 'drop') {
      const copy = ch.copies?.get(alias)
      if (!copy?.observation) return denied()
      try { return await permitsCopy(ch,copy) ? 'ok' : denied() }
      finally { await closeCopy(ch,alias,copy) }
    }
    if (op === 'pull') {
      const copy = ch.copies?.get(alias)
      const nonce = root, mode = offset
      if (!copy || !/^[0-9a-f-]{36}$/.test(nonce) || !await permitsCopy(ch,copy)) return denied()
      const forward = upstream.get(copy.from)
      let value
      if (forward && copy.root===forward.root) {
        value = await forward.pull(message.slice(('pull '+alias).length))
      } else {
        const h = path.shift()
        if (mode) {
          address(h)
          if (copy.streams.has(nonce)) return denied()
          if (path.length) {
            if (h!==await descend(copy.from,copy,copy.root,path)) return denied()
          } else if (!copy.reached.has(h) ||
            (forward && h===copy.root && !storage.get(copy.from).staged.has(h))) return denied()
          if (mode==='!') value = '='
          else if (mode==='#') value = '='+await evidence(copy.from,h,nonce,copy.reached)
          else if (mode==='?') copy.streams.set(nonce,pages(copy,h))
          else return denied()
        }
        if (!value) {
          const stream = copy.streams.get(nonce)
          if (!stream) return denied()
          value = (await stream.next()).value
          if (value?.startsWith('=')) copy.streams.delete(nonce)
        }
      }
      if (!value || !ch.copies.has(alias) || !await permitsCopy(ch,copy)) return denied()
      return value
    }
    if (op === 'answer' || op === 'retract') {
      const sink = ch.sinks.get(alias)
      if (!sink) return 'stop'
      handler(root)
      const more = op === 'answer' ? await sink(root,undefined,offset,path[0]) : await sink(undefined,root,undefined,offset)
      if (more === false) ch.sinks.delete(alias)
      return more === false ? 'stop' : 'ok'
    }
    if (op === 'listen' || op === 'query') {
      if (!/^[0-9a-f-]{36}$/.test(alias)) return denied()
      address(root)
      await references.get(root)?.()
      // Correlate retractions only within this demand. Never send a
      // private proof, its premises, or the journal head to the peer.
      const salt = await text(crypto.randomUUID())
      await listen(ch,alias,root,context,async (value,old,meta)=>{
        const witness = await pair(salt,meta.witness)
        if (!value) return await ch.send(['retract',alias,old,witness].join(' ')) === 'ok'
        const sub = ch.demands.get(alias)
        if (!sub?.active) return false
        return offer(ch,value,async token=>await ch.send(['answer',alias,value,token,witness].join(' ')) === 'ok',sub)
      },op==='listen')
      return 'ok'
    }
    if (op !== 'read') return denied()
    address(root)
    const [delivery,term] = alias.split(':')
    const copy = ch.copies?.get(delivery)
    const from = copy?.from ?? store
    if (copy) {
      if (copy.root!==root || !await permitsCopy(ch,copy)) return denied()
    } else {
      if (!term) return denied()
      address(term)
      if (!await visible(ch,term,root)) return denied()
      await checkTransfer(root)
    }
    // One authenticated root per batch. Each positional read still
    // proves its own path. A failed sibling has a separate status.
    const jobs = [offset,...path].join(' ').split(',')
    const bytes = new Uint8Array(jobs.length*136)
    const sizes = new DataView(bytes.buffer)
    await Promise.all(jobs.map(async (job,n)=>{
      const [offset,...path] = job.split(' ')
      const base = n*136
      try {
        const h = await descend(from,copy,root,path)
        const file = await storage.get(from).open(h)
        try {
          const i = offset==='root' ? Math.floor(file.size/256) : Number(offset)
          if (file.size || offset!=='root') {
            if (!Number.isSafeInteger(i) || i<0 || i*128>=file.size) return denied()
            const row = await file.read(i)
            if (row.length!==128) return denied()
            bytes.set(row,base+8)
          }
          sizes.setFloat64(base,file.size)
        } finally { await file.close?.() }
      } catch { bytes.fill(0,base,base+136); sizes.setFloat64(base,-1) }
    }))
    return bytes
  }
  // Keep the result cursor isolated. Each read must still follow a live
  // derivation and exact edges from its answer.
  async function view(send,token,root,reuse,term,delivering,channel) {
    const routes = new Map([[root,'']])
    // Coalesce concurrent reads only within this delivery. Never reuse
    // an in-flight authorization after the pinned ticket changes.
    const batches = new Map()
    function rpc(position) {
      const key = term ? (delivering() ? token : '')+':'+term : token
      if (!batches.has(key)) {
        const jobs = new Map()
        batches.set(key,jobs)
        queueMicrotask(async ()=>{
          batches.delete(key)
          try {
            const bytes = await send('read '+key+' '+root+' '+[...jobs.keys()].join(','))
            if (!(bytes instanceof Uint8Array) || bytes.length!==136*jobs.size) return denied()
            const sizes = new DataView(bytes.buffer,bytes.byteOffset)
            let p = 0
            for (const {resolve,reject} of jobs.values()) {
              const size = sizes.getFloat64(p)
              if (Number.isSafeInteger(size) && size>=0 && !(size%128))
                resolve({size,row:bytes.subarray(p+8,p+136)})
              else reject(Error('Object unavailable in this modality'))
              p += 136
            }
          } catch (error) { for (const job of jobs.values()) job.reject(error) }
        })
      }
      const jobs = batches.get(key)
      if (!jobs.has(position)) jobs.set(position,Promise.withResolvers())
      return jobs.get(position).promise
    }
    const reading = new Map(), received = new Set()
    const io = {
      // A level is one authenticated block in the view's own store.
      // Exact seeks keep using the positional cursor. Once delivery ends,
      // unobserved links must go through the live authorization path.
      async level(h) {
        if (!delivering?.() || !routes.has(h)) return
        if (!reading.has(h)) reading.set(h,schedule(()=>collect(h,undefined,true)).finally(()=>reading.delete(h)))
        await reading.get(h)
        return storage.get(result.store).staged.get(h)
      },
      observed(h,v,k) {
        if (!routes.has(h)) return
        const path = routes.get(h)+' '+v+' '+k
        if (!routes.has(v)) routes.set(v,path+' v')
        if (!routes.has(k)) routes.set(k,path+' k')
      },
      async open(h) {
        const path = routes.get(h)
        if (path === undefined) return denied()
        const {size,row} = await rpc('root'+path)
        return {size,read:async i=>i===Math.floor(size/256) ? row : (await rpc(i+path)).row}
      },
      head:denied,write:denied,
      close() { routes.clear(); received.clear() }
    }
    const width = root.length
    const decoder = reactors.get(handler(root))
    if (!decoder) throw Error('Missing remote reader for '+versionOf(root))
    const result = {...await openGraph(decoder,{[provider]:io}),root}
    const pull = suffix=>send('pull '+token+suffix)
    const verified = new WeakMap()
    // Send only routes to the parents of reused edges. Never send a
    // branch name or evidence to a different connection.
    function basis(channel,head) {
      if (!term || channel!==send) return []
      const paths = new Set(), seen = new Set(), todo = [head]
      while (todo.length) {
        const h = todo.pop()
        if (seen.has(h)) continue
        seen.add(h)
        const path = routes.get(h)
        if (path!==undefined) {
          paths.add('root'+path.split(' ').slice(0,-3).join(' '))
        } else {
          const block = storage.get(result.store).staged.get(h)
          if (block) for (const child of block.children) todo.push(child)
        }
      }
      return paths.size ? [term,root,[...paths].join(',')] : []
    }
    // A partial graph is a relation of quoted addresses, never a dangling
    // durable edge. Only local blocks and paths to the remote boundary are
    // needed. Reopening restores no grant, ticket or possession evidence.
    async function draft(branch,edit) {
      channel.lifetime.signal.throwIfAborted()
      const ids = new Map()
      const quote = h=>{
        if (!ids.has(h)) ids.set(h,text(h))
        return ids.get(h)
      }
      const source = await quote(root), demand = await quote(term)
      const key = await named({draft:await quote(branch),root:source,term:demand,
        actor:channel.actor,origin:endpoint && await quote(await digestText(new URL(endpoint,globalThis.location?.href).href))})
      const ref = {key}, previous = await store.head(ref)
      const head = previous && await readText(await lookup(previous,'head'))
      const staged = storage.get(result.store).staged
      if (!edit) {
        if (!previous || staged.has(head) || routes.has(head)) return head
        const paths = await lookup(previous,'paths'), blocks = await lookup(previous,'blocks')
        const todo = [root], visited = new Set()
        while (todo.length) {
          const parent = todo.pop()
          if (visited.has(parent)) continue
          visited.add(parent)
          for await (const [,edge] of scan(paths,await quote(parent))) {
            for await (const [left,right] of store.rows(edge)) {
              const v = await readText(left), k = await readText(right)
              address(v); address(k)
              io.observed(parent,v,k)
              todo.push(v,k)
            }
          }
        }
        for await (const [block,id] of store.rows(blocks)) {
          const rows = []
          for await (const [v,k] of store.rows(block)) rows.push([await readText(v),await readText(k)])
          if (await result.store.make(rows)!==await readText(id)) throw Error('Invalid draft block')
        }
        if (!staged.has(head) && !routes.has(head)) throw Error('Missing draft head')
        return head
      }
      if (head!==edit.expected) return false
      const todo = [edit.next], visited = new Set(), blocks = [], paths = []
      while (todo.length) {
        const h = todo.pop()
        if (visited.has(h)) continue
        visited.add(h)
        const path = routes.get(h)
        if (path!==undefined) {
          let parent = root
          const edges = path.split(' ')
          for (let i=1;i<edges.length;i+=3) {
            const v = edges[i], k = edges[i+1]
            paths.push([await pair(await quote(v),await quote(k)),await quote(parent)])
            parent = edges[i+2]==='v' ? v : k
          }
          continue
        }
        if (h!==edit.next && library.blocks.has(h)) continue
        const block = staged.get(h)
        if (!block) throw Error('Unknown draft node')
        const rows = []
        for (let i=0;i<block.children.length;i+=2) {
          const v = block.children[i], k = block.children[i+1]
          rows.push([await quote(v),await quote(k)])
          todo.push(v,k)
        }
        blocks.push([await store.make(rows),await quote(h)])
      }
      const checkpoint = await invoke('draft',{head:await quote(edit.next),root:source,term:demand,
        paths:await store.make(paths),blocks:await store.make(blocks)},{scope:await observations()})
      channel.lifetime.signal.throwIfAborted()
      return store.publish(ref,previous,checkpoint)
    }
    upstream.set(result.store,{root,pull,routes,collect,basis,received,draft:channel && draft,verified(target) {
      if (!verified.has(target)) verified.set(target,new Set())
      return verified.get(target)
    }})
    const schedule = transferPool(send,transferConcurrency)
    async function collect(requested,target,level=false,options) {
      if (!term) return walk(pull,requested,target,level,options)
      const lease = await send(['acquire',token,root,term].join(' '))
      try { return await walk(suffix=>send('pull '+lease+suffix),requested,target,level,options) }
      finally { if (await send('drop '+lease)!=='ok') denied() }
    }
    async function walk(pull,requested,target,level,options={}) {
      const {onLevel} = options
      const known = receipts(send,target,token.split('.')[1])
      // Hold references until installation, even if the view evicts a
      // completed level while the next one is waiting on the network.
      const staged = storage.get(result.store).staged
      const keys = new Set([requested]), blocks = new Map()
      const candidates = new Set()
      let reused = false
      async function observeNode(h) {
        if (reuse && target===store && await reuse.witness(h)!==undefined && await present(target,h)) {
          reused = true
          return
        }
        const nonce = crypto.randomUUID()
        const cached = received.has(h) && staged.get(h)
        const mode = known?.has(h) ? '!' : cached || (target && await present(target,h)) ? '#' : '?'
        const path = h===requested ? routes.get(h) : ''
        let page = await pull(' '+nonce+' '+mode+' '+h+path)
        if (mode==='!') {
          if (page!=='=') return denied()
          return
        }
        const children = new Set()
        if (mode==='#') {
          if (page!=='='+await evidence(cached ? result.store : target,h,nonce,children)) return denied()
          if (cached) blocks.set(h,cached)
        } else {
          const rows = [], ids = []
          for (;;) {
            if (!/^[+=]/.test(page)) return denied()
            let i = 1
            const readKey = ()=>{
              if (page[i]==='@') {
                const last = page.indexOf(';',++i)
                if (last<=i) return denied()
                const key = ids[Number(page.slice(i,last))]
                i = last+1
                return key ?? denied()
              }
              const key = page.slice(i,i+width)
              i += width
              if (versionOf(key)!==result.dataVersion) return denied()
              children.add(key)
              ids.push(key)
              return key
            }
            while (i<page.length) rows.push([readKey(),readKey()])
            if (page.startsWith('=')) break
            page = await pull(' '+nonce)
          }
          if (await result.store.make(rows)!==h) throw Error('Invalid answer address')
          received.add(h)
          blocks.set(h,staged.get(h))
        }
        // Publish work to the pool only after authenticating the parent.
        if (!level) for (const child of children) candidates.add(child)
      }
      if (level) return observeNode(requested)
      // For sets, merging (base = covered, local = empty, incoming = links)
      // gives the unobserved links. The graph may choose a subset instead.
      // A partial result stays in the view, never in the durable store.
      const plan = await lookup(await observations(options),'frontier')
      const pending = keys.values()
      let started = 0, depth = 0, failure, partial = false
      while (started<keys.size) {
        const end = keys.size
        candidates.clear()
        const worker = async ()=>{
          while (!failure && started<end) {
            const h = pending.next().value
            started++
            try { await schedule(()=>observeNode(h)) }
            catch (e) { failure=e }
          }
        }
        await Promise.all(Array.from({length:Math.min(end-started,transferConcurrency)},worker))
        if (failure) throw failure
        if (onLevel && await onLevel(depth++)===false) return
        if (!candidates.size) break
        const scratch = storage.get(store).frame()
        const links = Array.from(candidates,h=>[empty,h])
        const covered = links.filter(([,h])=>keys.has(h) || known?.has(h))
        const base = await scratch.make(covered), incoming = await scratch.make(links)
        const request = await apply(plan,{base,local:empty,incoming,root:requested},scratch)
        for await (const selection of answers(request,scratch,undefined,false,false)) {
          for await (const [,h] of scratch.rows(selection)) {
            if (!candidates.has(h)) return denied()
            if (!known?.has(h)) keys.add(h)
          }
        }
        if (links.some(([,h])=>!keys.has(h) && !known?.has(h))) partial = true
      }
      if (partial) return
      // Branch access does not prove the sender owns an offline copy.
      // Do not issue transferable possession receipts for such a derivation.
      if (reused && !await reuse.valid()) return denied()
      return {keys,blocks,known:reused ? undefined : known}
    }
    return result
  }
  // The stream ticket is private transport state, never the principal or
  // the public graph key. Reauthenticate on every request, including replies.
  const channels = new Map(), tickets = new Map()
  const observers = new Set()
  function notify(observer,ch) {
    const {signal} = ch.lifetime
    Promise.resolve().then(()=>{
      if (!signal.aborted && observers.has(observer)) return observer(ch.key,ch.identity,signal,ch.identity && !access && !source ? ()=>accountFor(ch) : undefined)
    }).catch(e=>{ if (!signal.aborted) console.error(e) })
  }
  function joined(ch) {
    ch.lifetime = new AbortController()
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
  // Only transport tickets belong to a socket. The graph stacks detached
  // continuations by authenticated principal, across store reopenings.
  const sessions = new Map(), closing = new Set()
  async function transition(ch,op) {
    const key = ch.stack
    const work = (sessions.get(key) ?? Promise.resolve()).then(async()=>{
      const scope = await lookup(stdlib,'session')
      if (op === 'close') {
        await updateScope(async node=>{
          const effect = await invoke('close',{scope:node,actor:ch.actor},{scope})
          return {before:await lookup(effect,'before'),after:await lookup(effect,'after')}
        })
      }
      for (;;) {
        const head = await store.head(key)
        const effect = await invoke(op==='close' ? 'retire' : op,{
          stack:head ?? empty,fresh:ch.key,session:ch.sid,waiting:ch.waiting ?? empty
        },{scope})
        const next = await lookup(effect,'after')
        if (next !== (head ?? empty) && !await store.publish(key,head,next)) continue
        if (op === 'attach') {
          const frame = ch.sessionNode = await lookup(effect,'receipt')
          ch.sid = await lookup(frame,'id')
          ch.waiting = await lookup(frame,'waiting')
        }
        return
      }
    })
    const done = work.catch(()=>{})
    sessions.set(key,done)
    try { await work } finally { if (sessions.get(key)===done) sessions.delete(key) }
  }
  function finish(ch,op) {
    if (!ch.stack) return
    return ch.ending ??= (async()=>{
      await ch.attaching
      if (!ch.sid) return
      await Promise.allSettled(ch.writes)
      await transition(ch,op)
    })()
  }
  const directoryHead = 'graphlang.directory'
  const directoryPrograms = async ()=>lookup(stdlib,'directory')
  const directoryRoot = async ()=>(await store.head(directoryHead)) ?? empty
  async function directoryEdit(fn,input,actor,signal) {
    return updateScope(scope=>effectOf(fn,{scope,input,actor},signal),directoryHead)
  }
  // Only the issuer can attest a directory identity to this transport.
  const attestation = Symbol()
  async function sso({issuer,jwks,cookieKeys,clients=[],adapter,throttle}) {
    issuerOrigin(issuer)
    const [{Provider},jose,{argon2}] = await Promise.all([optional('oidc-provider'),optional('jose'),optional('node:crypto')])
    const key = jwks?.keys?.find(k=>k.alg==='RS256' && k.d && k.kid && k.use==='sig')
    if (!key || !cookieKeys?.length || cookieKeys.some(k=>typeof k !== 'string' || k.length<32))
      throw Error('Supply an RS256 signing key and private cookie keys')
    for (const c of clients) if (c.grant_types?.includes('client_credentials') &&
      (!c.client_secret || c.token_endpoint_auth_method==='none')) throw Error('Provisioning requires a confidential client')
    const signing = await jose.importJWK(key)
    const verify = await jose.importJWK({kty:key.kty,n:key.n,e:key.e},key.alg)
    const scope = await directoryPrograms()
    const read = async (name,fields)=>invoke(name,{scope:await directoryRoot(),input:await named(fields)},{scope})
    const edit = async (name,fields)=>directoryEdit(await lookup(scope,name),await named(fields))
    async function membership(user,app) {
      if (!user || !app) return denied()
      return await read('membership',{user:await text(user),app:await text(app)}) || denied()
    }
    async function proof(password,salt) {
      if (typeof password!=='string' || !password || password.length>1024) return denied()
      const hash = await new Promise((resolve,reject)=>argon2('argon2id',{
        message:Buffer.from(password),nonce:Buffer.from(salt),parallelism:1,tagLength:32,memory:19456,passes:2
      },(error,value)=>error ? reject(error) : resolve(value)))
      return text(hex(hash))
    }
    function confirmed(form) {
      const password = form.get('password')
      if (!password || [...password].length<15 || password!==form.get('confirmPassword')) return denied()
      return password
    }
    async function passwordFlow(form,operation,app,guest) {
      const name = form.get('username')?.trim().toLowerCase()
      if (!name || !/^[a-z0-9][a-z0-9_.+@-]{0,253}$/.test(name)) return denied()
      const username = await text(name)
      const known = operation==='login' || (operation==='register' && form.get('activation'))
      const salt = guest ? await read('guestSeed',guest) :
        (known && await read('salt',{username})) || await text(crypto.randomUUID())
      if (!salt) return denied()
      const user = 'gl_'+await digestText(salt)
      const fields = {username,salt,user:await text(user)}
      if (operation==='provision') {
        const activation = hex(crypto.getRandomValues(new Uint8Array(32)))
        await edit(operation,{...fields,app:await text(app),epoch:await text(crypto.randomUUID()),
          activation:await text(await digestText(activation))})
        return {user,activation}
      }
      fields.verifier = await proof(operation==='login' ? form.get('password') : confirmed(form),salt)
      if (operation==='login') {
        const current = await read('login',fields)
        if (!current) return denied()
        return {user,current}
      } else if (guest) {
        await edit('promote',{...fields,client:guest.client,guestVerifier:guest.verifier})
      } else if (form.get('activation')) {
        await edit('activate',{...fields,activation:await text(await digestText(form.get('activation')))})
      } else await edit('register',fields)
      return {user}
    }
    const audience = issuer+'/graphlang'
    async function changeCredentials(req,form,path) {
      let subject,expected
      if (path==='/reset-password') {
        const {payload} = await jose.jwtVerify(bearer(req),verify,{issuer,audience:audience+'/reset',
          typ:'reset+jwt',algorithms:[key.alg],requiredClaims:['exp','sub','current']})
        subject = payload.sub
        expected = payload.current
      } else subject = (await authenticate(req)).user
      const user = await text(subject)
      const current = await read('account',{user})
      if (!current || (expected && current!==expected)) return denied()
      const username = await lookup(current,'username'), salt = await lookup(current,'salt')
      const verifier = await lookup(current,'verifier')
      if (!expected && verifier!==await proof(form.get('currentPassword'),salt)) return denied()
      const fields = {user,current,username,salt}
      if (path==='/delete-account') await edit('delete',fields)
      else await edit('rotate',{...fields,verifier:await proof(confirmed(form),salt),
        generation:await text(crypto.randomUUID())})
      return {user:subject}
    }
    async function issue(user,client,current) {
      if (!client || client.length>256 || /[\r\n]/.test(client)) return denied()
      sessionIdentity({user,client},'login')
      const token = await new jose.SignJWT({client}).setProtectedHeader({alg:key.alg,kid:key.kid,typ:'at+jwt'})
        .setIssuer(issuer).setAudience(audience).setSubject(user).setIssuedAt().setExpirationTime('15m')
        .setJti(crypto.randomUUID()).sign(signing)
      await directoryEdit(await lookup(scope,'issue'),await named({current,client:await text(client),
        verifier:await text(await digestText(token))}),await named({user:await text(user)}))
      return {user,client,token}
    }
    async function linkFields(link) {
      if (!/^[a-f0-9]{64}$/.test(link)) return denied()
      return {invite:await text(await digestText(link))}
    }
    async function workspaceFields(user,name) {
      if (!name || name.length>256 || name.includes('\0')) return denied()
      return {owner:await text(user),name:await text(name)}
    }
    async function visitorFields({user,client,token}) {
      return {user:await text(user),client:await text(client),verifier:await text(await digestText(token))}
    }
    async function grantFields(grant) {
      if (!grant) return denied()
      const workspace = await lookup(grant,'workspace')
      if (workspace===empty) return {}
      if (!await read('account',{user:await lookup(workspace,'owner')})) return denied()
      const expires = await bindingIn(grant,'expires')
      if (expires) {
        let deadline = 0
        for (let i=0;;i++) {
          const bit = await at(expires,i)
          if (!bit) break
          if (bit!==empty) deadline += 2**i
        }
        if (!(deadline>Date.now())) return denied()
      }
      return {workspace,ports:await lookup(grant,'ports')}
    }
    async function visit(client,link) {
      if (!client || client.length>256) return denied()
      const salt = await text(crypto.randomUUID())
      const login = await credential(client,'gl_'+await digestText(salt),undefined,visitorPrefix)
      if (link!==undefined) await grantFields(await read('invitation',await linkFields(link)))
      await edit(link===undefined ? 'guest' : 'redeem',{salt,...await visitorFields(login),
        ...(link===undefined ? {} : await linkFields(link))})
      return {...login,visitor:true}
    }
    const secure = issuer.startsWith('https:')
    if (secure && (!adapter || !throttle)) throw Error('HTTPS issuers require an OIDC adapter and login throttling')
    async function validGrant(id,user,app) {
      const grant = id && await oidc.Grant.find(id)
      if (grant && grant.accountId===user && grant.clientId===app &&
          grant.getResourceScope(audience)===await membership(user,app)) return grant
    }
    const oidc = new Provider(issuer,{
      clients,jwks,...(adapter ? {adapter} : {}),cookies:{keys:cookieKeys,short:{secure},long:{secure}},
      features:{devInteractions:{enabled:false},clientCredentials:{enabled:true}},
      responseTypes:['code'],pkce:{required:()=>true},scopes:['openid','accounts:create'],
      interactions:{url:(_,i)=>'/interaction/'+i.uid},
      async loadExistingGrant(ctx) {
        const {client,session,result} = ctx.oidc
        return validGrant(result?.consent?.grantId || session.grantIdFor(client.clientId),session.accountId,client.clientId)
      },
      async findAccount(ctx,sub,token) {
        const app = token?.clientId ?? ctx.oidc.client?.clientId
        try {
          await membership(sub,app)
          if (token?.grantId && !await validGrant(token.grantId,sub,app)) return
        } catch { return }
        return {accountId:sub,async claims(){return {sub}}}
      }
    })
    const callback = oidc.callback()
    const bearer = req=>req.headers.authorization?.match(/^Bearer ([^ ]+)$/)?.[1] || denied()
    async function authenticate(req,app,transport=false) {
      const token = bearer(req)
      if (token.startsWith(visitorPrefix)) {
        if (!transport || app) return denied()
        const {user,client} = decodeCredential(token)
        const fields = await visitorFields({user,client,token})
        const grant = await grantFields(await read('visitor',fields))
        return {user,client,visitor:true,...grant,retire:()=>edit('leave',fields)}
      }
      if (token.startsWith(nativePrefix)) {
        const identity = await authenticateToken(token)
        if (identity.app !== app) return denied()
        return identity
      }
      if (app) {
        const access = await oidc.AccessToken.find(token)
        if (!access || access.isSenderConstrained() || access.clientId!==app ||
            !await validGrant(access.grantId,access.accountId,app)) return denied()
        return {user:access.accountId,client:await digestText(token),app}
      }
      const {payload:{sub:user,client}} = await jose.jwtVerify(token,verify,{
        issuer,audience,typ:'at+jwt',algorithms:[key.alg],requiredClaims:['sub','exp','client']})
      if (!await read('authenticate',{user:await text(user),client:await text(client),
        verifier:await text(await digestText(token))})) return denied()
      return {user,client}
    }
    async function interaction(req,res,path,form) {
      const {uid,prompt,session,params} = await oidc.interactionDetails(req,res)
      if (path!=='/interaction/'+uid || params.scope!=='openid') return denied()
      const app = params.client_id
      if (!form) {
        const nonce = crypto.randomUUID()
        res.setHeader('Content-Security-Policy',`default-src 'none'; script-src 'nonce-${nonce}'; form-action 'self'; frame-ancestors 'none'`)
        res.setHeader('Content-Type','text/html; charset=utf-8')
        const label = String(app).replaceAll('&','&amp;').replaceAll('<','&lt;')
        const password = '<label>Password <input type=password name=password required minlength=15 maxlength=1024 '
        const username = '<label>Username <input name=username autocomplete=username required></label>'
        const login = `<form method=post>${username}${password}autocomplete=current-password></label><button name=action value=login>Sign in</button></form>
          <details><summary>Create or activate an account</summary><form id=signup method=post>
          ${username}${password}autocomplete=new-password></label>
          <label>Confirm password <input type=password name=confirmPassword required autocomplete=new-password></label>
          <label>Activation code (if provided) <input name=activation></label>
          <button name=action value=register>Register</button></form></details>
          <script nonce="${nonce}">const f=document.getElementById('signup')
          f.oninput=()=>f.confirmPassword.setCustomValidity(f.password.value===f.confirmPassword.value?'':'Passwords must match')</script>`
        const consent = '<form method=post><button name=action value=allow>Allow sign-in</button></form>'
        return res.end(`<!doctype html><title>Graphlang</title><h1>Graphlang</h1><p>App ${label}</p>
          ${prompt.name==='login'?login:consent}<form method=post><button name=action value=deny>Cancel</button></form>`)
      }
      const action = form.get('action')
      if (action==='deny') return oidc.interactionFinished(req,res,{error:'access_denied'})
      if (prompt.name==='login' && ['login','register'].includes(action)) {
        const {user} = await passwordFlow(form,action)
        try { await membership(user,app) } catch { return oidc.interactionFinished(req,res,{error:'access_denied'}) }
        return oidc.interactionFinished(req,res,{login:{accountId:user}},{mergeWithLastSubmission:false})
      }
      if (prompt.name!=='consent' || action!=='allow') return denied()
      const accountId = session.accountId
      const grant = new oidc.Grant({accountId,clientId:app})
      grant.addOIDCScope('openid')
      grant.addResourceScope(audience,await membership(accountId,app))
      return oidc.interactionFinished(req,res,{consent:{grantId:await grant.save()}})
    }
    async function handle(req,res) {
      const path = req.url.split('?')[0]
      const interactive = path.startsWith('/interaction/')
      if (!interactive && !['/login','/register','/accounts','/promote','/change-password','/reset-password','/delete-account','/guest','/links','/redeem','/revoke-link'].includes(path)) return callback(req,res)
      res.setHeader('Cache-Control','no-store')
      res.setHeader('Referrer-Policy','no-referrer')
      try {
        if (interactive && req.method==='GET') return await interaction(req,res,path)
        if (req.method!=='POST' || ((interactive || req.headers.origin) && req.headers.origin!==issuer) ||
            req.headers['content-type']?.split(';')[0]!=='application/x-www-form-urlencoded') return denied()
        if (throttle && !await throttle(req)) return denied()
        const chunks = []
        let size = 0
        for await (const chunk of req) {
          if ((size+=chunk.length)>16384) return denied()
          chunks.push(chunk)
        }
        const form = new URLSearchParams(Buffer.concat(chunks).toString())
        if (interactive) return await interaction(req,res,path,form)
        let result
        if (path==='/promote') {
          const identity = await authenticate(req,undefined,true)
          if (!identity.visitor) return denied()
          result = await passwordFlow(form,'promote',undefined,await visitorFields({...identity,token:bearer(req)}))
        } else if (['/change-password','/reset-password','/delete-account'].includes(path)) {
          result = await changeCredentials(req,form,path)
        } else if (path==='/guest' || path==='/redeem') {
          result = await visit(form.get('client'),path==='/redeem' ? form.get('link') : undefined)
        } else if (path==='/links' || path==='/revoke-link') {
          const {user} = await authenticate(req)
          const link = path==='/links' ? hex(crypto.getRandomValues(new Uint8Array(32))) : form.get('link')
          const fields = await linkFields(link)
          if (path==='/links') {
            const once = form.get('once')
            if (!['true','false'].includes(once)) return denied()
            const mode = form.get('readOnly')
            if (!['true','false'].includes(mode)) return denied()
            fields.ports = mode==='true' ? empty : await invoke('waiting',empty,{scope:await lookup(stdlib,'visitor')})
            if (form.has('expiresAt')) {
              const expiry = Number(form.get('expiresAt'))
              if (!Number.isSafeInteger(expiry) || expiry<=Date.now()) return denied()
              const one = await index(1)
              fields.expires = await record(...Array.from(expiry.toString(2),bit=>bit==='1'?one:empty).reverse())
            }
            await edit(once==='true' ? 'inviteOnce' : 'invite',{...fields,...await workspaceFields(user,form.get('name'))})
            result = {link}
          } else {
            await edit('revokeLink',{...fields,owner:await text(user)})
            result = {}
          }
        } else if (path==='/accounts') {
          const machine = await oidc.ClientCredentials.find(bearer(req))
          if (!machine || machine.isSenderConstrained() || !machine.scope?.split(' ').includes('accounts:create')) return denied()
          result = await passwordFlow(form,'provision',machine.clientId)
        } else {
          result = await passwordFlow(form,path.slice(1))
          if (path==='/login') result = await issue(result.user,form.get('client'),result.current)
        }
        res.setHeader('Content-Type','application/json')
        res.end(JSON.stringify(result))
      } catch { res.writeHead(403).end() }
    }
    return {
      handle,register:(req,res,opts)=>register(req,res,{...opts,[attestation]:async (req,app)=>{
        const principal = await authenticate(req,app,true)
        const link = req.headers['x-graphlang-link']
        if (link===undefined) return principal
        if (app || principal.workspace) return denied()
        return {...principal,...await grantFields(await read('public',await linkFields(link)))}
      }}),
      verify:(req,{app}={})=>authenticate(req,app),
      // Issuer authority only. Background jobs do not impersonate a live peer.
      async createPasswordReset(user,{expiresAt}={}) {
        if (!Number.isSafeInteger(expiresAt) || expiresAt<=Date.now()) return denied()
        const current = await read('account',{user:await text(user)})
        if (!current || !await bindingIn(current,'verifier')) return denied()
        return new jose.SignJWT({current}).setProtectedHeader({alg:key.alg,kid:key.kid,typ:'reset+jwt'})
          .setIssuer(issuer).setAudience(audience+'/reset').setSubject(user)
          .setExpirationTime(Math.floor(expiresAt/1000)).setJti(crypto.randomUUID()).sign(signing)
      },
      async linkWorkspace(user,name) {
        if (!await read('account',{user:await text(user)})) return denied()
        const workspace = await read('workspace',await workspaceFields(user,name))
        if (!workspace) return denied()
        return localWorkspace(await accountKey({user}),undefined,workspace)
      },
      async account(user,{app}={}) {
        if (!await read('account',{user:await text(user)})) return denied()
        if (app !== undefined) await membership(user,app)
        return localWorkspace(await accountKey({user,app}))
      }
    }
  }
  function decodeCredential(token) {
    const parts = token.split('.')
    if (parts.length !== 5 || !/^[a-f0-9]{64}$/.test(parts[4])) return denied()
    const [user,client,app] = parts.slice(1,4).map(s=>decoder.decode(unhex(s)))
    return {user,client,...(app ? {app} : {})}
  }
  async function authenticateToken(token) {
    const identity = decodeCredential(token)
    const {user,client,app} = identity
    const scope = await directoryPrograms()
    const input = await named({user:await symbol(user),client:await symbol(client),app:app ? await symbol(app) : undefined,
      verifier:await text(await digestText(token))})
    if (!await invoke(app ? 'authenticateApp' : 'authenticate',{scope:await directoryRoot(),input},{scope}))
      return denied()
    return identity
  }
  async function manage(ch,message) {
    if (!ch?.identity || ch.identity.visitor || ch.identity.app || ch.ending || ch.lifetime.signal.aborted) return denied()
    const [operation,...args] = message.split(' ')
    const fields = {epoch:await text(crypto.randomUUID())}
    for (const arg of args) {
      const [key,value] = arg.split('=')
      if (!['user','client','app','name','verifier'].includes(key) || !value || Object.hasOwn(fields,key)) return denied()
      fields[key] = await symbol(decodeURIComponent(value))
    }
    const ports = await lookup(await directoryPrograms(),'ports')
    await directoryEdit(await lookup(ports,operation),await named(fields),ch.actor,ch.lifetime.signal)
    return 'ok'
  }
  function accountMethods(ch,secret) {
    const command = async (operation,fields)=>{
      const message = [operation,...Object.entries(fields).map(([k,v])=>{
        if (typeof v !== 'string' || !v) throw Error('Missing '+k)
        return k+'='+encodeURIComponent(v)
      })].join(' ')
      ch.lifetime.signal.throwIfAborted()
      if ((await (ch.res ? manage(ch,message) : ch.send('directory '+message))) !== 'ok') return denied()
    }
    const issue = async (client,app)=>{
      const login = await credential(client,ch.identity.user,app)
      await command(app ? 'authorizeApp' : 'addClient',{client,verifier:await digestText(login.token),...(app ? {app} : {})})
      if (!app && !ch.res && indexedDB) await deviceKey(login,unhex(secret))
      return login
    }
    return {
      async createApp(name) {
        const app = crypto.randomUUID()
        await command('createApp',{app,name})
        return app
      },
      allowProvision:app=>command('allowProvision',{app}),
      denyProvision:app=>command('denyProvision',{app}),
      grantApp:(app,user)=>command('grantApp',{app,user}),
      revokeApp:(app,user)=>command('revokeApp',{app,user}),
      addClient:client=>issue(client),
      authorizeApp:(app,client)=>{
        if (!app) throw Error('Missing app')
        return issue(client,app)
      },
      async revokeCredential(token) {
        await command('revokeCredential',{verifier:await digestText(token)})
        if (!ch.res && indexedDB && token.startsWith(nativePrefix)) await forgetAccount({token})
      }
    }
  }
  async function register(req,res,{origin,authenticate,app,waiting,[attestation]:verify}={}) {
    if (app !== undefined && (typeof app !== 'string' || !app)) throw Error('Expected app identifier')
    const from = req.headers.origin
    if (from && from !== (origin ?? (req.socket.encrypted ? 'https://' : 'http://')+req.headers.host)) {
      res.writeHead(403).end()
      return
    }
    if (from) res.setHeader('Access-Control-Allow-Origin',from)
    res.setHeader('Cache-Control','no-store')
    if (req.method === 'OPTIONS') {
      res.writeHead(204,{'Access-Control-Allow-Methods':'POST, GET',
        'Access-Control-Allow-Headers':'Authorization, X-Graphlang-Session, X-Graphlang-Link'}).end()
      return
    }
    if (req.method === 'POST') {
      const ticket = req.headers['x-graphlang-session']
      const ch = tickets.get(ticket)
      if (!ch || app !== ch.app || (ch.origin && ch.origin !== from)) return res.writeHead(403).end()
      const revoke = () => {
        ch.res.end()
        res.writeHead(401).end()
      }
      let identity,identityKey
      try {
        const auth = req.headers.authorization
        if (verify) {
          identity = await verify(req,app,true)
        } else if (auth?.startsWith('Bearer '+nativePrefix)) {
          identity = await authenticateToken(auth.slice(7))
        } else {
          identity = await authenticate?.(req)
          if ((!identity && auth) || identity?.user?.startsWith('gl_') || identity?.app !== undefined) return revoke()
        }
        if (identity?.app !== app) return revoke()
        identityKey = sessionIdentity(identity,ch.id)
      } catch { return revoke() }
      try {
        const chunks = []
        for await (const chunk of req) chunks.push(Buffer.from(chunk))
        const body = Buffer.concat(chunks)
        const message = body.toString('utf8')
        if (!tickets.has(ticket)) return denied()
        if (message === 'join') {
          if (ch.joining) return denied()
          ch.joining = true
          if (identity) {
            const subject = await text(identity.user)
            const appKey = app && await text(app)
            if (!verify && !req.headers.authorization?.startsWith('Bearer '+nativePrefix)) {
              const scope = await directoryPrograms()
              const actor = await named({user:subject})
              if (!await invoke('account',{scope:await directoryRoot(),input:actor},{scope}))
                await directoryEdit(await lookup(scope,'external'),undefined,actor)
            }
            ch.stack = 'graphlang.sessions.'+await named({user:subject,client:await text(identity.client),app:appKey})
            if (!tickets.has(ticket)) return denied()
            if (verify && identity.workspace) {
              ch.stack += '.'+identity.workspace+'.'+identity.ports
              ch.waiting = identity.ports
              ch.ports = identity.ports
            } else ch.waiting = identity.visitor ? empty : waiting
            ch.attaching = transition(ch,'attach')
            await ch.attaching
            Object.assign(ch,await principalFor(ch,'client',identity))
          }
          if (!tickets.has(ticket)) return denied()
          // A disconnect during authentication has no presence row to remove.
          ch.announcing = true
          await presence(ch.id,ch.library,ch.principal)
          if (!tickets.has(ticket)) return denied()
          joined(ch)
          return res.end(identityKey+' '+(ch.sid ?? '-'))
        }
        if (!ch.lifetime || identity?.workspace !== ch.identity?.workspace || identity?.ports!==ch.ports || identityKey !== sessionIdentity(ch.identity,ch.id)) return revoke()
        if (ch.ending && !/^(receive|reply) /.test(message)) return denied()
        if (message === 'detach' || message === 'close') {
          if (!ch.stack) return denied()
          await finish(ch,message)
          if (message==='close') await identity?.retire?.()
          res.end('ok')
          ch.res.end()
          return
        }
        if (message === 'account' && ch.identity && !access && !source) {
          const key = await accountKey(ch.identity)
          if (ch.lifetime.signal.aborted) return denied()
          return res.end(key)
        }
        if (message.startsWith('receive ')) {
          const request = ch.pending.get(message.slice(8))
          if (!request) return denied()
          return res.end(request.message)
        }
        if (message.startsWith('reply ')) {
          const [,id] = message.split(' ')
          const start = ('reply '+id+' ').length
          const pending = ch.pending.get(id)
          if (!pending) return denied()
          ch.pending.delete(id)
          const result = isRead(pending.message) && body.length>start+1 ? body.subarray(start) : message.slice(start)
          if (!result || result === '-') pending.reject(Error('Object unavailable in this modality'))
          else pending.resolve(result)
          return res.end('ok')
        }
        if ((app || identity?.visitor) && !message.startsWith('account ')) return denied()
        const management = message.startsWith('directory ')
        const job = management ? manage(ch,message.slice(10)) : supply(message,ch)
        const writing = management || message.startsWith('relay ') || message.startsWith('submit ') || message.startsWith('account submit ')
        if (writing) ch.writes.add(job)
        let answer
        try { answer = await job } finally { if (writing) ch.writes.delete(job) }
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
    const ch = {id,key,library,app,writes:new Set(),demands:new Map(),sinks:new Map(),pending,origin:from,res,send:message=>new Promise((resolve,reject)=>{
      if (res.destroyed || !tickets.has(ticket)) return reject(Error('Disconnected'))
      const seq = crypto.randomUUID()
      pending.set(seq,{resolve,reject,message})
      res.write(`data: ask ${seq}\n\n`)
    })}
    tickets.set(ticket,ch)
    res.once('close',()=>{
      const pendingClose = finish(ch,'detach')
      if (pendingClose) {
        closing.add(pendingClose)
        pendingClose.catch(error=>console.error(error)).finally(()=>closing.delete(pendingClose))
      }
      release(ch)
      tickets.delete(ticket)
      channels.delete(key)
      for (const item of pending.values()) item.reject(Error('Disconnected'))
      if (ch.announcing) presence(id).catch(e=>console.error(e))
    })
    res.writeHead(200,{'Content-Type':'text/event-stream','X-Accel-Buffering':'no'})
    res.write(`data: hello ${id} ${ticket} ${stdlib}\n\n`)
  }
  let events, session, detach, connect
  const waiting = new Set()
  function connected() {
    // Presence publication can suspend. Only joined() installs the channel.
    if (session?.lifetime) return Promise.resolve(session.key)
    if (!events) return Promise.reject(Error('Peer is not connected'))
    return new Promise((resolve,reject)=>waiting.add({resolve,reject}))
  }
  function disconnect() {
    if (!session) return
    const {id,key,announcing} = session
    release(session)
    session = undefined
    channels.delete(key)
    channels.delete(undefined)
    if (announcing) presence(id).catch(e=>console.error(e))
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
    const Events = globalThis.EventSource ?? (await optional('eventsource')).EventSource
    connect = () => {
      if (events) return
      const source = new Events(url)
      events = source
      source.onerror = () => {
        if (events !== source) return
        if (session?.leaving) { session.interrupt?.(); return }
        if (waiting.size || source.readyState === 2) suspend()
        else disconnect()
      }
      source.onmessage = async ({data}) => {
        if (events !== source) return
        const [op,id,...args] = data.split(' ')
        if (op === 'ask' && session) {
          const current = session
          if (!current.lifetime) {
            try { await connected() } catch { return }
            if (session !== current) return
          }
          const {send} = session
          let result = '-'
          try {
            result = await supply(await send('receive '+id),current)
          } catch {}
          const prefix = 'reply '+id+' '
          await send(result instanceof Uint8Array ? await new Blob([prefix,result]).arrayBuffer() : prefix+result).catch(()=>{ if (session === current) disconnect() })
          return
        }
        const [ticket,library] = args
        try { versionOf(library) } catch { return suspend() }
        if (op !== 'hello' || session || !/^[0-9a-f-]{36}$/.test(id) ||
            !/^[0-9a-f-]{36}$/.test(ticket)) return
        const ch = session = {id,demands:new Map(),sinks:new Map()}
        try {
          const identityKey = sessionIdentity(await credentials?.(),id)
          const send = async (body,current)=>{
            current ??= await credentials?.()
            if (session !== ch || sessionIdentity(current,id) !== identityKey) return denied()
            const headers = {'X-Graphlang-Session':ticket}
            if (current) {
              if (!current.token || (url.protocol !== 'https:' &&
                  !['localhost','127.0.0.1','[::1]'].includes(url.hostname))) return denied()
              headers.Authorization = 'Bearer '+current.token
              if (current.link!==undefined) headers['X-Graphlang-Link'] = current.link
            }
            const response = await fetch(url,{method:'POST',headers,body,credentials:'omit',redirect:'error'})
            if (response.status === 401 && session === ch) suspend()
            if (!response.ok || session !== ch) return denied()
            return isRead(body) ? new Uint8Array(await response.arrayBuffer()) : response.text()
          }
          const [confirmed,sid] = (await send('join')).split(' ')
          if (confirmed !== identityKey) return denied()
          if (sid !== '-') { address(sid); ch.sid = sid }
          const key = ch.key = await symbol(id)
          const identity = await credentials?.()
          if (sessionIdentity(identity,id) !== identityKey) return denied()
          if (!!identity !== !!ch.sid) return denied()
          if (identity) Object.assign(ch,await principalFor(ch,'server',identity))
          if (session !== ch) return
          Object.assign(ch,{send,announcing:true})
          await presence(id,library,ch.principal)
          if (session === ch) {
            joined(ch)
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
  async function leave(op) {
    const ch = session
    if (!ch?.identity) return denied()
    ch.leaving = true
    let login
    try {
      const interrupted = new Promise((_,reject)=>{ch.interrupt=()=>reject(Error('Peer is not connected'))})
      login = await Promise.race([credentials?.(),interrupted])
      if (await Promise.race([ch.send(op,login),interrupted]) !== 'ok') return denied()
    } finally {
      if (ch === session) suspend()
      if (op==='close' && indexedDB && deviceCredential(login) &&
          sessionIdentity(login,ch.id)===sessionIdentity(ch.identity,ch.id)) await forgetAccount(login)
    }
  }
  async function reconnect({signal}={}) {
    if (!connect) throw Error('Missing endpoint')
    signal?.throwIfAborted()
    const abort = ()=>{session?.interrupt?.(); suspend()}
    signal?.addEventListener('abort',abort,{once:true})
    try {
      if (session?.identity) await leave('detach')
      else suspend()
      signal?.throwIfAborted()
      connect()
      return await connected()
    } finally { signal?.removeEventListener('abort',abort) }
  }
  function close() {
    if (ownsRuntime) runtime.close()
    for (const controller of routes.values()) controller.abort()
    for (const controller of workspaces.keys()) controller.abort()
    observers.clear()
    release(local)
    for (const ch of tickets.values()) {
      const job = finish(ch,'detach')
      if (job) closing.add(job)
      ch.res.end()
    }
    detach?.()
    connect = undefined
    suspend()
    if (closing.size) return Promise.all(closing).finally(()=>store.close?.())
    return store.close?.()
  }
  // Only the authenticated server chooses the durable principal. Session
  // and client identify the caller, while ownership spans that user's devices.
  async function accountKey({user,app},owner) {
    owner ??= await text(user)
    const ref = 'graphlang.account.'+(app ? await named({user:owner,app:await text(app)}) : owner)
    let secret = await store.head(ref)
    if (!secret) {
      const seed = await text(hex(crypto.getRandomValues(new Uint8Array(32))))
      secret = await store.publish(ref,undefined,seed) ? seed : await store.head(ref)
    }
    if (!secret) return denied()
    return digestText(secret)
  }
  const workspaces = new Map(), changes = new Set()
  async function openWorkspace(secret,connection) {
    if (!/^[0-9a-f]{64}$/.test(secret)) return denied()
    const owner = await text(await digestTextBytes(unhex(secret)))
    const key = indexedDB && await browserKeys(unhex(secret),name)
    connection.signal.throwIfAborted()
    const account = await load({bytes,postgres,indexedDB,transferConcurrency,parallelism,name:name+'/accounts/'+owner,[workspace]:{...connection,owner,key,changes}})
    if (connection.shared) await account.adopt(graph,connection.shared)
    return account
  }
  async function localWorkspace(secret,device,shared) {
    const controller = new AbortController()
    workspaces.set(controller,device)
    try {
      const workspace = await openWorkspace(secret,{signal:controller.signal,shared})
      const close = workspace.close
      if (controller.signal.aborted) { await close(); return denied() }
      controller.signal.addEventListener('abort',()=>{ workspaces.delete(controller); close() },{once:true})
      workspace.close = ()=>controller.abort()
      return workspace
    } catch (error) { workspaces.delete(controller); throw error }
  }
  // Keep only a wrapped workspace key in IndexedDB. The device credential
  // and authenticated principal must both match to reopen it after reload.
  async function deviceKey(login,value) {
    if (!indexedDB || !endpoint || !deviceCredential(login)) return denied()
    const principal = value===null ? '' : sessionIdentity(login,'offline')
    const origin = new URL(endpoint,globalThis.location?.href).href
    const keys = await browserKeys(encoder.encode(login.token),JSON.stringify([name,origin,'device']))
    const vault = await indexed(name,indexedDB,keys)
    try { return await vault.device(principal,value) }
    finally { vault.close() }
  }
  async function offlineAccount(login) {
    const secret = await deviceKey(login)
    if (!secret) return denied()
    return localWorkspace(hex(secret),await digestText(login.token))
  }
  async function forgetAccount(login) {
    const id = await digestText(login.token)
    for (const [controller,device] of workspaces) if (id===device) controller.abort()
    await deviceKey(login,null)
  }
  async function accountFor(ch) {
    if (!ch?.identity || !ch.lifetime || ch.lifetime.signal.aborted || ch.ending) return denied()
    return ch.workspace ??= (async()=>{
      const {id,sid,identity,lifetime:{signal}} = ch
      const login = !ch.res && {...await credentials?.()}
      const secret = ch.res ? await accountKey(identity) : await ch.send('account',login)
      let host
      if (ch.res && identity.workspace) {
        const owner = await lookup(identity.workspace,'owner')
        host = await openWorkspace(await accountKey({},owner),{signal,shared:identity.workspace})
        signal.addEventListener('abort',()=>host.close(),{once:true})
      }
      if (indexedDB && deviceCredential(login)) await deviceKey(login,unhex(secret))
      const account = await openWorkspace(secret,{id,sid,identity,signal,host,ownerSession:!identity.app && !identity.visitor && !identity.workspace && !login.link,
        waiting:ch.waiting,issuer:graph,side:ch.res ? 'client' : 'server',
        send:async message=>{ signal.throwIfAborted(); return ch.send('account '+message) }
      })
      if (!identity.app && !identity.visitor) Object.assign(account,accountMethods(ch,secret))
      if (login && (identity.visitor || login.link)) {
        const peer = await account.symbol(id)
        const term = await account.symbol('submission')
        const receipt = await account.symbol('receipt')
        const observe = (key,receive,options)=>account.depend(key,async answer=>{
          if (answer) return receive(await account.adopt(answer,answer.root))
        },{...options,peer})
        async function read(key) {
          let node
          await observe(key,value=>{ node=value },{live:false})
          return node
        }
        account.poll = async ()=>await read(term) ?? denied()
        account.receipt = ()=>read(receipt)
        account.watch = (receive,{signal}={})=>observe(term,receive,{live:true,signal})
        account.watchReceipt = (receive,{signal}={})=>observe(receipt,receive,{live:true,signal})
        account.propose = candidate=>account.submit(peer,term,candidate)
      }
      return account
    })()
  }
  async function imported(location,options) {
    const source = await importStore(location,{transferConcurrency,...options,bytes,versions,[hosting]:addSource})
    return {...source,async bind(scope,name,alias=name,{head=false}={}) {
      const key = await named({store:await text(String(location)),[head?'head':'term']:await symbol(alias)})
      const read = async ()=>{
        let answer
        await source.depend(alias,async view=>{
          if (answer !== undefined) throw Error('Ambiguous import')
          answer = view
        },{head,live:false})
        if (answer === undefined) throw Error('Missing import')
        return answer
      }
      return {scope:await bind(scope,name,await capability(key)),handlers:new Map([[key,read]])}
    }}
  }
  const routes = new Map()
  async function createProject({group}={}) {
    const peer = await connected()
    const id = await submit(peer,await serviceKey(graph,await symbol(group ? 'createGroup':'create')),
      group ? await named({group}) : empty)
    let origin
    await depend(await serviceKey(graph,await named({created:id})),async v=>{
      if (v) origin = await adopt(store,v,v.root)
    },{peer,live:false})
    if (!origin || await lookup(origin,'id')!==id) return denied()
    return {id,owner:await lookup(origin,'owner')}
  }
  // Each connected store supplies a live set of answers. Only the kernel
  // selects a path. The channel map resolves the selected peer to its wire.
  const sources = new Map(), observersOfSources = new Set()
  function addSource(upstream,lifetime,location=endpoint) {
    const off = upstream.onPeer((peer,identity,signal)=>{
      if (upstream===graph && peer!==session?.key) return
      const link = {peer,upstream,identity,location:new URL(location,globalThis.location?.href).href,signal:lifetime ? AbortSignal.any([signal,lifetime]) : signal}
      if (link.signal.aborted) return
      sources.set(peer,link)
      link.signal.addEventListener('abort',()=>sources.delete(peer),{once:true})
      return Promise.all([...observersOfSources].map(start=>start(link)))
    })
    lifetime?.addEventListener('abort',off,{once:true})
  }
  async function observePaths(id,terms,receive,signal,persist) {
    const program = await lookup(stdlib,'services')
    const self = (await localPrincipal()).user
    const offers = new Map()
    let serial = Promise.resolve(), starting = true
    const refresh = ()=>{
      if (starting || signal.aborted) return
      const next = serial.then(async()=>{
        const selected = {}
        for (const name of Object.keys(terms)) {
          let prior = empty
          for (const values of offers.values()) if (values[name])
            prior = await invoke('choose',{self,prior,candidate:values[name].node},{scope:program})
          if (prior!==empty) {
            const peer = await lookup(prior,'peer')
            const link = sources.get(peer)
            if (link) selected[name] = {...link,node:prior,view:offers.get(peer)[name].view}
          }
        }
        if (!signal.aborted) await receive(selected)
      })
      serial = next.catch(()=>{})
      return next
    }
    async function start({peer,upstream,signal:connection}) {
      if (offers.has(peer) || connection.aborted || signal.aborted) return
      const values = {}
      offers.set(peer,values)
      const live = AbortSignal.any([signal,connection])
      live.addEventListener('abort',()=>{
        offers.delete(peer)
        if (!signal.aborted) refresh()?.catch(console.error)
      },{once:true})
      for (const [name,term] of Object.entries(terms)) {
        await upstream.depend(term,async (view,old)=>{
          if (live.aborted) return
          if (!view) {
            if (values[name]?.root!==old) return
            delete values[name]
          } else {
            await persist?.(view)
            const node = await invoke(name,{id,peer,data:view.root},{scope:program,incoming:view})
            if (!node) return denied()
            values[name] = {root:view.root,node,view}
          }
          await refresh()
        },{peer,signal:live,live:true})
      }
    }
    if (endpoint && !sources.size && !session?.lifetime) await connected()
    signal.throwIfAborted()
    observersOfSources.add(start)
    signal.addEventListener('abort',()=>observersOfSources.delete(start),{once:true})
    await Promise.all([...sources.values()].map(start))
    starting=false
    await refresh()
  }
  async function paths(id) {
    const terms = await invoke('paths',{id},{scope:await lookup(stdlib,'services')})
    return {incoming:await lookup(terms,'incoming'),outgoing:await lookup(terms,'outgoing')}
  }
  async function routeProject(id,options) {
    const writes = await writeEdges(graph,options)
    const {actor,user} = await localPrincipal()
    const program = await lookup(stdlib,'services')
    const route = await lookup(program,'route')
    const reply = await lookupPort(program,await serviceKey(graph,await symbol('complete')))
    const transition = (fn,input)=>updateScope(scope=>effectOf(fn,{scope,input,actor}))
    const via = await subpeer(id,await symbol('forward'))
    const context = await frame({user,side:await symbol('client')})
    const control = new AbortController()
    if (routes.has(id)) throw Error('Already imported')
    routes.set(id,control)
    let delivery, active, last, pending = Promise.resolve()
    const apply = async ({incoming,outgoing})=>{
      const input = await named({id,writes,incoming:incoming?.node,outgoing:outgoing?.node})
      if (input===last) return
      if (active!==incoming?.peer) delivery?.abort()
      await transition(route,input)
      last=input
      if (active===incoming?.peer || control.signal.aborted) return
      active = incoming?.peer
      if (!incoming) return
      const {peer,upstream} = incoming
      delivery = new AbortController()
      const signal = AbortSignal.any([control.signal,delivery.signal,incoming.signal])
      await watchQueue(graph,id,{context,signal},async (item,respond)=>{
        const receipt = await upstream.submit(peer,via,item,store)
        return upstream.depend(receipt,async result=>{
          if (!result) return
          const status = await adopt(store,result,result.root)
          const answer = await invoke('ready',{receipt,status},{scope:await lookup(stdlib,'project')})
          if (answer) await respond(await named({receipt:item,answer}))
        },{peer,signal,live:true})
      },value=>transition(reply,value))
    }
    const stop = async ()=>{
      if (routes.get(id)!==control) return
      control.abort()
      try { await pending.catch(()=>{}); if (last) await apply({}) } finally { routes.delete(id) }
    }
    try {
      await observePaths(id,await paths(id),selection=>pending=apply(selection),control.signal,
        view=>adopt(store,view,view.root))
      return stop
    } catch (error) { await stop(); throw error }
  }
  function remoteProject(projectId,{peer,submit:write=false}={}) {
    async function select(terms,deliver,{live=false,signal}={}) {
      const controller = new AbortController()
      const cancel = ()=>controller.abort()
      const lifetime = signal ? AbortSignal.any([signal,controller.signal]) : controller.signal
      try {
        await observePaths(projectId,terms,async selected=>{
          if (await deliver(selected)===false) cancel()
        },lifetime)
        if (!live) cancel()
        return cancel
      } catch (error) { cancel(); throw error }
    }
    async function read(key,receive,options) {
      if (peer) return depend(key===projectId ?
        await serviceKey(graph,await named({view:projectId})) : key,async (view,old)=>{
        if (view && key===projectId && await view.lookup(view.root,'id')!==projectId) return denied()
        return receive(view,old)
      },{...options,peer})
      let previous
      const terms = key===projectId ? {outgoing:(await paths(projectId)).outgoing} : {receipt:key}
      return select(terms,async ({outgoing,receipt})=>{
        const selected = outgoing ?? receipt
        const root = selected && await lookup(selected.node,'snapshot')
        if (root===previous) return
        const old = previous
        previous = root
        return receive(root && {...selected.view,root},old)
      },options)
    }
    async function submitProject(input,from=store) {
      const term = await subpeer(projectId,await symbol('submit'))
      if (peer) return submit(peer,term,input,from)
      let link
      await select({incoming:(await paths(projectId)).incoming},({incoming})=>{link=incoming})
      if (!link) return denied()
      return link.upstream.submit(link.peer,term,input,from)
    }
    return {
      projectId,depend:(_,receive,options)=>read(projectId,receive,{live:true,...options}),
      async project(receive=v=>v.root) {
        let answer, found = false
        await read(projectId,async view=>{
          if (view) { found=true; answer=await receive(view) }
        },{live:false})
        if (!found) return denied()
        return answer
      },
      async receipt(key,receive=v=>v.root) {
        let answer
        await read(key,async view=>{ if (view) answer=await receive(view) },{live:false})
        return answer
      },
      watchReceipt:(key,receive,options)=>read(key,view=>{
        if (view) return receive(view.root,view)
      },{...options,live:true}),
      ...(write ? {submitProject} : {})
    }
  }
  // Unified durable execution frontier: backed directly by Graphlang's
  // `cron.log` commit format (`stdlib.commit` / `stdlib.state`), `stdlib.inventory`
  // (linear stock, one-shot clock claims, linear in-flight delivery claims),
  // `stdlib.effects` (`openJournal` for reversible effects & durable undo tasks),
  // `stdlib.session` (durable session stacks), and shared `{revoked: grant}` refs
  // interoperable with native Lean `cron`.
  function frontier(branch='cron.log') {
    const services = new Map()
    const attached = new Map()
    const encodeStr = v => typeof v==='string' && !/^[A-Z0-9]+-\d{78}$/.test(v) ? text(v) : Promise.resolve(handle(v))
    const invScope = ()=>lookup(stdlib,'inventory')
    const sessScope = ()=>lookup(stdlib,'session')
    const emptyState = async ()=>named({
      pending:empty,stock:empty,cron:await symbol('init'),unixMs:await symbol('0'),
      uncertain:empty,txErrors:empty
    })
    async function loadState() {
      const head = await store.head(branch)
      if (!head) return {head:undefined,state:await emptyState()}
      const st = await invoke('state',head)
      return {head,state:st ?? await emptyState()}
    }
    async function mutate(fn,event='step') {
      for (;;) {
        const {head,state} = await loadState()
        const out = await fn(state)
        if (!out) return
        const {next,value} = out
        if (next === state) return value
        const stamped = await named({
          pending:await bindingIn(next,'pending') ?? empty,
          stock:await bindingIn(next,'stock') ?? empty,
          cron:await symbol(event),
          unixMs:await symbol(String(Date.now())),
          uncertain:await bindingIn(next,'uncertain') ?? empty,
          txErrors:await bindingIn(next,'txErrors') ?? empty
        })
        const version = await invoke('commit',{state:stamped,...(head ? {previous:head} : {})})
        if (await store.publish(branch,head,version)) return value
      }
    }
    async function mapGet(mapNode,key) {
      if (!mapNode || mapNode===empty) return undefined
      for await (const [,val] of scan(mapNode,key)) return val
      return undefined
    }
    async function mapPut(mapNode,key,val) {
      const prior = await mapGet(mapNode,key)
      const before = prior ? await pair(prior,key) : undefined
      const after = val ? await pair(val,key) : undefined
      if (!before && !after) return mapNode
      return invoke('change',{node:mapNode,before,after})
    }
    async function listItems(rec) {
      if (!rec || rec===empty) return []
      const out = []
      for (let idx = 0; ; idx++) {
        const v = await at(rec,idx)
        if (v === undefined) break
        out.push(v)
      }
      return out
    }
    async function mapEntries(mapNode) {
      const out = []
      if (!mapNode || mapNode===empty) return out
      for await (const [val,key] of store.rows(mapNode)) out.push([key,val])
      return out
    }
    async function updateFields(state,patch) {
      const fields = {}
      for (const name of ['pending','stock','cron','unixMs','uncertain','txErrors']) {
        fields[name] = patch[name] ?? await bindingIn(state,name) ?? empty
      }
      return named(fields)
    }
    async function withStatus(fnode,statusStr,extra={}) {
      const entries = Object.fromEntries(await Promise.all((await mapEntries(fnode)).map(async ([k,v])=>[await readText(k),v])))
      return named({...entries,status:await text(statusStr),...extra})
    }
    async function makeRevokedError(grantId,revNode,frameId) {
      return named({
        kind:await text('grant_revoked'),
        grant:grantId,
        revokedAt:await bindingIn(revNode,'revokedAt') ?? empty,
        revokedBy:await bindingIn(revNode,'revokedBy') ?? empty,
        revocationProof:await bindingIn(revNode,'revocationProof') ?? empty,
        frame:frameId
      })
    }
    // Check shared `{revoked: grantId}` refs (the exact same graph-keyed refs
    // checked by native Lean `cron` in formal/Native.lean).
    async function findRevocation(grantsRec) {
      for (const gid of await listItems(grantsRec)) {
        const rev = await store.head({key:await named({revoked:gid})})
        if (rev) return {grantId:gid,revNode:rev}
      }
      return undefined
    }
    async function unwindTxInState(state,txId,errorNode) {
      let pending = await bindingIn(state,'pending') ?? empty
      let txErrors = await bindingIn(state,'txErrors') ?? empty
      txErrors = await mapPut(txErrors,txId,errorNode)
      for (const [fid,fnode] of await mapEntries(pending)) {
        const ftx = await bindingIn(fnode,'tx')
        const st = await readText(await lookup(fnode,'status'))
        if (ftx===txId && st==='pending') {
          pending = await mapPut(pending,fid,await withStatus(fnode,'cancelled',{error:errorNode}))
        }
      }
      return updateFields(state,{pending,txErrors})
    }
    // Run due reversals for an unwound transaction through Graphlang's shared
    // on-graph `stdlib.effects` journal (`openJournal`: claim -> reverse -> complete).
    async function pumpReversions() {
      const {state} = await loadState()
      let ran = 0
      for (const [txId] of await mapEntries(await bindingIn(state,'txErrors'))) {
        const journal = await effects(txId)
        const rows = (await journal.read()).reverse()
        for (const row of rows) {
          if (!row.record || row.proof) continue
          const eff = await bindingIn(row.record,'effect')
          const revCap = eff && await bindingIn(eff,'reverse')
          if (!revCap || !services.has(revCap)) continue
          const revHandlers = new Map([[revCap,async arg=>{
            const e = await lookup(arg,'effect')
            const out = await services.get(revCap)(await lookup(e,'input'),{effect:e,result:await bindingIn(arg,'result')})
            return out === undefined ? empty : encodeStr(out)
          }]])
          await journal.undo(row.id,revHandlers)
          ran++
        }
      }
      return ran
    }
    async function buildFrame(spec,inherited={}) {
      const id = await encodeStr(spec.id ?? crypto.randomUUID())
      const grantList = []
      const seen = new Set()
      for (const g of [...(inherited.grants ?? []), ...(spec.grants ?? [])]) {
        const cid = await encodeStr(g)
        if (!seen.has(cid)) { seen.add(cid); grantList.push(cid) }
      }
      const tx = spec.tx !== undefined ? await encodeStr(spec.tx) : inherited.tx
      const kind = spec.kind ?? (spec.after !== undefined ? 'clock' : spec.program ? 'pure' : spec.session ? 'session' : 'capability')
      const fields = {
        id,kind:await text(kind),grants:await record(...grantList),
        durability:await text(spec.durability ?? 'durable'),status:await text('pending')
      }
      if (tx) fields.tx = tx
      if (spec.program) { fields.program = handle(spec.program); fields.input = spec.input !== undefined ? handle(spec.input) : empty }
      if (spec.capability !== undefined) fields.capability = await encodeStr(spec.capability)
      if (spec.payload !== undefined) fields.payload = await encodeStr(spec.payload)
      if (spec.session !== undefined) fields.session = await encodeStr(spec.session)
      if (spec.after !== undefined) {
        fields.after = await text(String(spec.after))
        fields.slot = await encodeStr(spec.slot ?? ('clock:'+await readText(id)))
      }
      if (spec.take !== undefined) fields.take = handle(spec.take)
      if (spec.reverse) {
        fields.reverseCapability = await encodeStr(spec.reverse.capability)
        if (spec.reverse.payload !== undefined) fields.reversePayload = await encodeStr(spec.reverse.payload)
        if (spec.reverse.session !== undefined) fields.reverseSession = await encodeStr(spec.reverse.session)
      }
      if (spec.next?.length) {
        const children = []
        for (const child of spec.next) children.push(await buildFrame(child,{grants:grantList,tx}))
        fields.next = await record(...children)
      }
      return named(fields)
    }
    const inFlightKey = fid=>named({inFlight:fid})
    async function depositStock(slot,token) {
      const debit = await pair(handle(token),handle(slot))
      const inv = await invScope()
      return mutate(async state=>{
        const stock = await bindingIn(state,'stock') ?? empty
        const nextStock = await invoke('deposit',{stock,add:debit},{scope:inv})
        return {next:await updateFields(state,{stock:nextStock}),value:nextStock}
      },'fund')
    }
    async function enqueue(spec) {
      const frameNode = await buildFrame(spec)
      const fid = await lookup(frameNode,'id')
      return mutate(async state=>{
        let pending = await bindingIn(state,'pending') ?? empty
        if (await mapGet(pending,fid)) return {next:state,value:{id:fid,frame:frameNode}}
        pending = await mapPut(pending,fid,frameNode)
        return {next:await updateFields(state,{pending}),value:{id:fid,frame:frameNode}}
      },'enqueue')
    }
    async function revokeGrant(grantId,{by='system',at:revokedAt=Date.now(),proof=empty}={}) {
      const gid = await encodeStr(grantId)
      const revNode = await named({
        grant:gid,revokedAt:await text(String(revokedAt)),
        revokedBy:await encodeStr(by),revocationProof:handle(proof)
      })
      // Publish to the shared `{revoked: grantId}` ref used by both JS frontier and native Lean `cron`.
      const revRef = {key:await named({revoked:gid})}
      for (;;) {
        const prior = await store.head(revRef)
        if (prior === revNode || await store.publish(revRef,prior,revNode)) break
      }
      const triggered = await mutate(async state=>{
        let cur = state
        const errs = []
        for (const [fid,fnode] of await mapEntries(await bindingIn(cur,'pending'))) {
          if (await readText(await lookup(fnode,'status'))!=='pending') continue
          const hit = await findRevocation(await bindingIn(fnode,'grants'))
          if (!hit) continue
          const errNode = await makeRevokedError(hit.grantId,hit.revNode,fid)
          errs.push({frameId:fid,error:errNode})
          let pending = await bindingIn(cur,'pending') ?? empty
          pending = await mapPut(pending,fid,await withStatus(fnode,'failed',{error:errNode}))
          cur = await updateFields(cur,{pending})
          const tx = await bindingIn(fnode,'tx')
          if (tx) cur = await unwindTxInState(cur,tx,errNode)
        }
        return {next:cur,value:errs}
      },'error')
      await pumpReversions()
      return {revocation:revNode,errors:triggered}
    }
    async function completeFrame(fid,fnode,result) {
      const resultNode = result === undefined ? empty : await encodeStr(result)
      const inv = await invScope(), ck = await inFlightKey(fid)
      const recorded = await mutate(async state=>{
        let pending = await bindingIn(state,'pending') ?? empty
        let stock = await bindingIn(state,'stock') ?? empty
        let uncertain = await bindingIn(state,'uncertain') ?? empty
        const latest = await mapGet(pending,fid)
        if (!latest) return {next:state,value:false}
        const st = await readText(await lookup(latest,'status'))
        if (st==='done' || st==='cancelled' || st==='failed') return {next:state,value:false}
        const debit = await bindingIn(latest,'take')
        if (debit) {
          const nextStock = await invoke('withdraw',{stock,take:debit},{scope:inv})
          if (!nextStock) {
            pending = await mapPut(pending,fid,await withStatus(latest,'failed',{
              error:await named({kind:await text('unfunded'),take:debit,frame:fid})
            }))
            return {next:await updateFields(state,{pending}),value:false}
          }
          stock = nextStock
        }
        const activeClaim = await mapGet(stock,ck)
        if (activeClaim) stock = (await invoke('withdraw',{stock,take:await pair(activeClaim,ck)},{scope:inv})) ?? stock
        pending = await mapPut(pending,fid,await withStatus(latest,'done',{result:resultNode}))
        uncertain = await mapPut(uncertain,fid,undefined)
        for (const child of await listItems(await bindingIn(latest,'next'))) {
          const cid = await lookup(child,'id')
          if (await mapGet(pending,cid)) continue
          const entries = Object.fromEntries(await Promise.all((await mapEntries(child)).map(async ([k,v])=>[await readText(k),v])))
          if (entries.payload === undefined && entries.program === undefined) entries.payload = resultNode
          if (entries.program !== undefined && entries.input === empty) entries.input = resultNode
          pending = await mapPut(pending,cid,await named(entries))
        }
        return {next:await updateFields(state,{pending,stock,uncertain}),value:latest}
      },'done')
      if (!recorded) return false
      // Record reversible transaction effects in Graphlang's shared `stdlib.effects` journal.
      const tx = await bindingIn(recorded,'tx')
      const revCap = await bindingIn(recorded,'reverseCapability')
      if (tx && revCap) {
        const journal = await effects(tx)
        await journal.recordEffect({
          id:fid,snapshot:tx,
          capability:await bindingIn(recorded,'capability') ?? empty,
          input:await bindingIn(recorded,'reversePayload') ?? await bindingIn(recorded,'payload') ?? resultNode,
          title:await text('Undo '+await readText(fid)),
          reverse:revCap,result:resultNode
        })
      }
      return true
    }
    async function claimInFlight(fid,sessionCid) {
      const claim = await named({frame:fid,session:sessionCid,claimId:await text(crypto.randomUUID())})
      const inv = await invScope(), ck = await inFlightKey(fid)
      return mutate(async state=>{
        const pending = await bindingIn(state,'pending') ?? empty
        let stock = await bindingIn(state,'stock') ?? empty
        const uncertain = await bindingIn(state,'uncertain') ?? empty
        const fnode = await mapGet(pending,fid)
        if (!fnode || await readText(await lookup(fnode,'status'))!=='pending') return {next:state,value:undefined}
        if (await mapGet(uncertain,fid)) return {next:state,value:undefined}
        const nextStock = await invoke('deposit',{stock,add:await pair(claim,ck)},{scope:inv}).catch(()=>undefined)
        if (!nextStock) return {next:state,value:undefined}
        return {next:await updateFields(state,{stock:nextStock}),value:claim}
      },'claim')
    }
    async function markUncertain(fid) {
      const inv = await invScope(), ck = await inFlightKey(fid)
      return mutate(async state=>{
        let stock = await bindingIn(state,'stock') ?? empty
        let uncertain = await bindingIn(state,'uncertain') ?? empty
        const claim = await mapGet(stock,ck)
        if (!claim) return {next:state,value:false}
        stock = (await invoke('withdraw',{stock,take:await pair(claim,ck)},{scope:inv})) ?? stock
        uncertain = await mapPut(uncertain,fid,claim)
        return {next:await updateFields(state,{stock,uncertain}),value:true}
      },'uncertain')
    }
    async function registerService(capability,fn) {
      const cid = await encodeStr(capability)
      services.set(cid,fn)
      return ()=>{ if (services.get(cid)===fn) services.delete(cid) }
    }
    async function attachSession(sessionId,handlers,{onUncertain}={}) {
      const sid = await encodeStr(sessionId)
      const bound = new Map()
      for (const [k,fn] of Object.entries(handlers)) bound.set(await encodeStr(k),fn)
      // Record session lifecycle through Graphlang's on-graph `stdlib.session` stack.
      const sessBranch = 'graphlang.session.'+await readText(sid)
      const sScope = await sessScope(), freshKey = await symbol(crypto.randomUUID())
      let sessId, sessWaiting
      for (;;) {
        const head = await store.head(sessBranch)
        const eff = await invoke('attach',{stack:head ?? empty,fresh:freshKey,waiting:empty},{scope:sScope})
        const next = await lookup(eff,'after')
        if (next === (head ?? empty) || await store.publish(sessBranch,head,next)) {
          const rec = await lookup(eff,'receipt')
          sessId = await lookup(rec,'id')
          sessWaiting = await lookup(rec,'waiting')
          break
        }
      }
      const inv = await invScope()
      const promoteStale = async state=>{
        let stock = await bindingIn(state,'stock') ?? empty
        let uncertain = await bindingIn(state,'uncertain') ?? empty
        const found = []
        for (const [ck,val] of await mapEntries(stock)) {
          const fid = await bindingIn(ck,'inFlight')
          if (!fid || await bindingIn(val,'session') !== sid) continue
          stock = (await invoke('withdraw',{stock,take:await pair(val,ck)},{scope:inv})) ?? stock
          uncertain = await mapPut(uncertain,fid,val)
          found.push({frameId:fid,claim:val})
        }
        return {stock,uncertain,found}
      }
      const stale = await mutate(async state=>{
        const {stock,uncertain,found} = await promoteStale(state)
        return {next:await updateFields(state,{stock,uncertain}),value:found}
      },'attach')
      const {state:nowState} = await loadState()
      const uncertainList = []
      const pendingMap = await bindingIn(nowState,'pending') ?? empty
      for (const [fid,claim] of await mapEntries(await bindingIn(nowState,'uncertain'))) {
        if (await lookup(claim,'session') === sid) {
          uncertainList.push({frameId:fid,claim,frame:await mapGet(pendingMap,fid)})
        }
      }
      if (onUncertain && uncertainList.length) {
        for (const item of uncertainList) await onUncertain(item)
      }
      const entry = {sid,handlers:bound,active:true}
      attached.set(sid,entry)
      async function detach() {
        entry.active = false
        if (attached.get(sid)===entry) attached.delete(sid)
        for (;;) {
          const head = await store.head(sessBranch)
          const eff = await invoke('detach',{stack:head ?? empty,session:sessId,waiting:sessWaiting},{scope:sScope})
          const next = await lookup(eff,'after')
          if (next === (head ?? empty) || await store.publish(sessBranch,head,next)) break
        }
        await mutate(async state=>{
          const {stock,uncertain} = await promoteStale(state)
          let pending = await bindingIn(state,'pending') ?? empty
          for (const [fid,fnode] of await mapEntries(pending)) {
            const fsid = await bindingIn(fnode,'session')
            const dur = await readText(await lookup(fnode,'durability'))
            const st = await readText(await lookup(fnode,'status'))
            if (fsid===sid && dur==='ephemeral' && st==='pending') pending = await mapPut(pending,fid,undefined)
          }
          return {next:await updateFields(state,{pending,stock,uncertain}),value:true}
        },'detach')
      }
      return {sid,uncertain:uncertainList,stale,detach,drain:(opts)=>pump(opts)}
    }
    async function reconcile(frameId,{action='ack',result}={}) {
      const fid = await encodeStr(frameId)
      if (action === 'ack') {
        const {state} = await loadState()
        const fnode = await mapGet(await bindingIn(state,'pending'),fid)
        return fnode ? completeFrame(fid,fnode,result) : false
      }
      if (action === 'retry') {
        return mutate(async state=>{
          let uncertain = await bindingIn(state,'uncertain') ?? empty
          if (!await mapGet(uncertain,fid)) return {next:state,value:false}
          uncertain = await mapPut(uncertain,fid,undefined)
          return {next:await updateFields(state,{uncertain}),value:true}
        },'reconcile')
      }
      if (action === 'revert') {
        const ok = await mutate(async state=>{
          let uncertain = await bindingIn(state,'uncertain') ?? empty
          let pending = await bindingIn(state,'pending') ?? empty
          const fnode = await mapGet(pending,fid)
          if (!fnode) return {next:state,value:false}
          uncertain = await mapPut(uncertain,fid,undefined)
          const errNode = await named({kind:await text('uncertain_reverted'),frame:fid})
          pending = await mapPut(pending,fid,await withStatus(fnode,'failed',{error:errNode}))
          let cur = await updateFields(state,{pending,uncertain})
          const tx = await bindingIn(fnode,'tx')
          if (tx) cur = await unwindTxInState(cur,tx,errNode)
          return {next:cur,value:true}
        },'error')
        await pumpReversions()
        return ok
      }
      throw Error('Unknown reconcile action: '+action)
    }
    async function pump({now=Date.now()}={}) {
      const inv = await invScope()
      let steps = 0
      for (;;) {
        let progressed = (await pumpReversions()) > 0
        if (progressed) steps++
        const {state} = await loadState()
        const pendingMap = await bindingIn(state,'pending') ?? empty
        const stockMap = await bindingIn(state,'stock') ?? empty
        const uncertainMap = await bindingIn(state,'uncertain') ?? empty
        for (const [fid,fnode] of await mapEntries(pendingMap)) {
          if (await readText(await lookup(fnode,'status')) !== 'pending') continue
          if (await mapGet(stockMap,await inFlightKey(fid)) || await mapGet(uncertainMap,fid)) continue
          // 1. Check shared `{revoked: grantId}` refs (early call-stack check).
          const hit = await findRevocation(await bindingIn(fnode,'grants'))
          if (hit) {
            const errNode = await makeRevokedError(hit.grantId,hit.revNode,fid)
            await mutate(async cur=>{
              let p = await bindingIn(cur,'pending') ?? empty
              p = await mapPut(p,fid,await withStatus(fnode,'failed',{error:errNode}))
              let next = await updateFields(cur,{pending:p})
              const tx = await bindingIn(fnode,'tx')
              if (tx) next = await unwindTxInState(next,tx,errNode)
              return {next,value:true}
            },'error')
            progressed = true; steps++; continue
          }
          // 2. Clock gate: park until now >= after, then claim slot once via `stdlib.inventory`.
          const afterNode = await bindingIn(fnode,'after')
          if (afterNode) {
            if (now < Number(await readText(afterNode))) continue
            const slotKey = await lookup(fnode,'slot')
            const owner = await mapGet(stockMap,slotKey)
            if (owner && owner !== fid) continue
            if (!owner) {
              const claimed = await mutate(async cur=>{
                const st = await bindingIn(cur,'stock') ?? empty
                const nextStock = await invoke('deposit',{stock:st,add:await pair(fid,slotKey)},{scope:inv}).catch(()=>undefined)
                if (!nextStock) return {next:cur,value:false}
                return {next:await updateFields(cur,{stock:nextStock}),value:true}
              },'clock')
              if (!claimed) continue
            }
          }
          // 3. Pure graph evaluation.
          const prog = await bindingIn(fnode,'program')
          if (prog) {
            const out = await firstOf(evaluate(prog,await bindingIn(fnode,'input') ?? empty,{},false,true))
            await completeFrame(fid,fnode,out ?? empty)
            progressed = true; steps++; continue
          }
          // 4. Session-bound capability: linear claim (`stdlib.inventory`) -> ack.
          const sid = await bindingIn(fnode,'session')
          const cap = await bindingIn(fnode,'capability')
          if (sid) {
            const live = attached.get(sid)
            const fn = live?.active && cap && live.handlers.get(cap)
            if (!fn) continue
            const claim = await claimInFlight(fid,sid)
            if (!claim) continue
            let acked = false
            const ack = async res=>{ if (acked) return; acked = true; await completeFrame(fid,fnode,res) }
            try {
              const res = await fn(await bindingIn(fnode,'payload') ?? empty,{ack,frame:fnode,frameId:fid,claim,
                tx:await bindingIn(fnode,'tx'),grants:await listItems(await bindingIn(fnode,'grants'))})
              if (!live.active && !acked) await markUncertain(fid)
              else if (!acked) await ack(res)
            } catch { if (!acked) await markUncertain(fid) }
            progressed = true; steps++; continue
          }
          // 5. Delegated / online service capability (keeps churning while session is offline).
          if (cap && services.has(cap)) {
            const res = await services.get(cap)(await bindingIn(fnode,'payload') ?? empty,{frame:fnode,frameId:fid,
              tx:await bindingIn(fnode,'tx'),grants:await listItems(await bindingIn(fnode,'grants'))})
            await completeFrame(fid,fnode,res)
            progressed = true; steps++; continue
          }
        }
        if (!progressed) break
      }
      return steps
    }
    async function status() {
      const {head,state} = await loadState()
      const frames = await mapEntries(await bindingIn(state,'pending'))
      const pending = [], done = [], cancelled = [], failed = [], reversions = []
      for (const [fid,fnode] of frames) {
        const st = await readText(await lookup(fnode,'status'))
        const fk = await readText(await lookup(fnode,'kind'))
        const item = {id:fid,name:await readText(fid),kind:fk,status:st,frame:fnode}
        if (st==='pending') pending.push(item)
        else if (st==='done') done.push(item)
        else if (st==='cancelled') cancelled.push(item)
        else if (st==='failed') failed.push(item)
      }
      const inFlight = []
      for (const [ck,val] of await mapEntries(await bindingIn(state,'stock'))) {
        const fid = await bindingIn(ck,'inFlight')
        if (fid) inFlight.push({id:fid,claim:val})
      }
      const uncertain = (await mapEntries(await bindingIn(state,'uncertain'))).map(([id,claim])=>({id,claim}))
      const txErrors = new Map(await mapEntries(await bindingIn(state,'txErrors')))
      for (const [txId] of txErrors) {
        for (const row of await (await effects(txId)).read()) {
          if (!row.record) continue
          reversions.push({
            id:row.id,name:await readText(row.id),kind:'revert',
            status:row.proof ? 'done' : 'pending',proof:row.proof,task:row.task,witness:row.witness
          })
        }
      }
      return {pending,done,cancelled,failed,reversions,inFlight,uncertain,txErrors,state,version:head}
    }
    async function mailbox(sessionId) {
      const sid = await encodeStr(sessionId)
      const s = await status()
      const parked = []
      for (const item of s.pending) {
        if (await bindingIn(item.frame,'session') === sid) parked.push(item)
      }
      const uncertain = []
      for (const u of s.uncertain) {
        if (await lookup(u.claim,'session') === sid) uncertain.push(u)
      }
      return {parked,uncertain}
    }
    async function txError(txId) {
      const {state} = await loadState()
      return mapGet(await bindingIn(state,'txErrors'),await encodeStr(txId))
    }
    return {enqueue,registerService,attachSession,revokeGrant,pump,reconcile,depositStock,status,mailbox,txError}
  }
  // Zero-float Haar / Walsh-Hadamard structural DAG embeddings computed by
  // Lean (formal/GraphlangWasm.lean), lazily cached by CID in an ordinary graph scope.
  function decodePackedEmbed(packedHex) {
    const raw = unhex(packedHex)
    const sig = packedHex.slice(0,16)
    const vec = new Int16Array(64)
    for (let i = 0; i < 64; i++) {
      const u = (raw[8 + 2 * i] << 8) | raw[9 + 2 * i]
      vec[i] = u >= 32768 ? u - 65536 : u
    }
    return {sig,vec:Array.from(vec),hex:packedHex}
  }
  async function embed(node,options={}) {
    const cid = handle(node)
    const {cacheBranch='graphlang.embeddings',maxDepth=32,persist=true} = options
    const cacheScope = cacheBranch ? await durable.head(cacheBranch) : undefined
    if (cacheScope) {
      let cachedNode
      for await (const [,val] of scan(cacheScope,cid)) { cachedNode = val; break }
      if (cachedNode) {
        const packedHex = hex(await octets(cachedNode))
        return {cid,...decodePackedEmbed(packedHex),cacheHit:true,computedCount:0,cacheScope}
      }
    }
    const req = 'store embed '+cid+' '+maxDepth+(cacheScope ? ' '+cacheScope : '')
    const computed = []
    let rootSig, rootHex
    for await (const parts of exchange(req)) {
      if (parts[0] === 'cache') computed.push([parts[1],parts[2]])
      else if (parts[0] === 'embed') { rootSig = parts[1]; rootHex = parts[2] }
    }
    if (!rootHex) throw Error('Failed to compute structural embedding')
    let nextScope = cacheScope
    if (persist && cacheBranch && computed.length) {
      const additions = await Promise.all(computed.map(async ([c,h])=>[await byteRecord(unhex(h)),c]))
      for (;;) {
        const prior = await durable.head(cacheBranch)
        const baseRows = prior ? await Array.fromAsync(store.rows(prior)) : []
        const seen = new Set(baseRows.map(([,k])=>k))
        const fresh = additions.filter(([,k])=>!seen.has(k))
        if (!fresh.length) { nextScope = prior; break }
        const merged = await store.make([...baseRows,...fresh])
        if (await durable.publish(cacheBranch,prior,merged)) { nextScope = merged; break }
      }
    }
    return {cid,...decodePackedEmbed(rootHex),sig:rootSig,cacheHit:false,computedCount:computed.length,cacheScope:nextScope}
  }
  async function near(query,candidates,options={}) {
    const {k=5,cacheBranch='graphlang.embeddings',maxDepth=32,persist=true,minLcp=0,maxHamming=64} = options
    const qEmb = await embed(query,{cacheBranch,maxDepth,persist})
    const items = []
    if (Array.isArray(candidates)) {
      for (const c of candidates) items.push({cid:handle(c),key:undefined})
    } else {
      for await (const [val,key] of await store.rows(handle(candidates))) items.push({cid:val,key})
    }
    const ranked = []
    for (const item of items) {
      const cEmb = await embed(item.cid,{cacheBranch,maxDepth,persist})
      const [scoreStr,hamStr,lcpStr] = await firstOf(exchange('store embedScore '+qEmb.hex+' '+cEmb.hex))
      const score = Number(scoreStr), hamming = Number(hamStr), lcp = Number(lcpStr)
      if (lcp < minLcp || hamming > maxHamming) continue
      ranked.push({cid:item.cid,key:item.key,score,hamming,lcp,sig:cEmb.sig,vec:cEmb.vec,hex:cEmb.hex,cacheHit:cEmb.cacheHit})
    }
    ranked.sort((a,b)=>(b.score - a.score) || (a.hamming - b.hamming) || (b.lcp - a.lcp))
    return ranked.slice(0,k)
  }
  const graph = {store,stdlib,confine,udp,remoteProject,callPeer,bytes:byteRecord,octets,form,readText,decodeValue,dataVersion,versionOf,handler,authClient,...(!access && !source && !endpoint ? {sso} : {}),
    migrate:(root,from=handler(root))=>adopt(store,from,root,true),
    identity:peer=>channels.get(peer)?.identity,detachSession:()=>leave('detach'),closeSession:()=>leave('close'),
    adopt:(from,root,options)=>adopt(store,from,handle(root),false,options),
    empty,subpeer,accept,submit,remoteHandler,mount,group,effect,signatures,reference,headGrant,runtimeGrants,fromAlias,intern,register,onPeer,connected,reconnect,frame,clause,rewrite,emit,depend,observeDelta,frontier,embed,near,close,peers:async()=>{await updates;return peers},text,symbol,lookup,bind,named,...results,capability,
    index,record,at,apply,stream,first,resolve}
  if (access && !access.shared && (!access.send || (access.ownerSession && access.side==='client'))) {
    graph.review = async (fn,input)=>{
      const effect = await updateScope(scope=>effectOf(fn,{scope,input},access.signal),proposals)
      return effect.receipt
    }
  }
  async function destination(shared) {
    const route = 'graphlang.follow.'+shared
    const binding = await durable.head(route)
    if (!binding) return {key:await symbol('graphlang.share.'+shared+'.main'),
      lens:await lookup(await lookup(stdlib,'lens'),'identity')}
    return {key:await lookup(binding,'branch'),lens:await lookup(binding,'lens')}
  }
  async function applyReceipt(shared,receipt) {
    const {key,lens} = await destination(shared)
    const root = await durable.head({key})
    if (!root) return denied()
    const scope = await durable.head(proposals) ?? empty
    const next = await invoke('publish',{root,lens,term:shared,receipt,scope},
      {scope:await lookup(stdlib,'visitor')})
    if (!next || !await durable.publish({key},root,next)) return denied()
    return next
  }
  if (access?.shared) {
    graph.workspace = access.shared
    const route = 'graphlang.follow.'+access.shared
    const direct = store.head
    graph.follow = async (branch,lens)=>{
      const target = await named({branch:await symbol(branch),lens})
      const previous = await durable.head(route)
      if (previous && previous!==target) throw Error('Workspace already bound')
      return previous===target || durable.publish(route,undefined,target)
    }
    store.head = async name=>{
      if (name!=='main') return direct(name)
      const {key,lens} = await destination(access.shared)
      const source = await durable.head({key})
      return source && invoke('get',{source},{scope:lens})
    }
    const publish = store.publish
    store.publish = async (name,...args)=>{
      if (name==='main' && await durable.head(route)) return denied()
      return publish(name,...args)
    }
    graph.applyReceipt = receipt=>applyReceipt(access.shared,receipt)
    connections.set(graph,{async watch(receive) {
      const inbox = await symbol(proposals), binding = await symbol(route)
      const notify = (owner,key)=>{
        if (owner!==access.owner || access.signal.aborted) return
        if (key===inbox) receive(true)
        else destination(access.shared).then(target=>{
          if (key===binding || key===target.key) receive(false)
        }).catch(e=>{if (!access.signal.aborted) console.error(e)})
      }
      access.changes.add(notify)
      access.signal.addEventListener('abort',()=>access.changes.delete(notify),{once:true})
    },status:async actor=>{
      const scope = await durable.head(proposals) ?? empty
      return invoke('mine',{actor,term:access.shared,scope},{scope:await lookup(stdlib,'visitor')})
    },commit:async (fn,args,signal)=>{
      const effect = await updateScope(scope=>effectOf(fn,{...args,scope},signal),proposals,durable)
      return effect.receipt
    }})
  }
  if (access) {
    // Local storage grants carry no transport, principal or directory authority.
    if (access.send) {
      const ch = {id:access.id,key:await symbol(access.id),sid:access.sid,
        send:access.send,demands:new Map(),sinks:new Map()}
      Object.assign(ch,await principalFor(ch,access.side,access.identity))
      joined(ch)
      graph.offer = announce
      let updates = Promise.resolve()
      const refresh = (key,read)=>references.set(key,()=>{
        const next = updates.then(async ()=>{
          const value = await read()
          if (value && !access.signal.aborted) await announce(key,value)
        })
        updates = next.catch(()=>{})
        return next
      })
      const changed = target=>{
        if (Array.from(ch.demands.values()).some(d=>d.live && d.active && d.term===target))
          references.get(target)().catch(e=>{if (!access.signal.aborted) console.error(e)})
      }
      if (access.ownerSession) {
        const inbox = await symbol(proposals)
        const policy = await lookup(stdlib,'visitor')
        const publish = await lookup(policy,'publish')
        if (access.side==='client') {
          // Only the account's own authenticated connection sees this relation.
          // Its rows already reside here. Never import a caller's replacement.
          refresh(inbox,async ()=>await durable.head(proposals) ?? empty)
          const notify = (owner,key)=>{
            if (owner===access.owner && key===inbox) changed(inbox)
          }
          access.changes.add(notify)
          access.signal.addEventListener('abort',()=>access.changes.delete(notify),{once:true})
          const options = {grant:inbox}
          for await (const [fn,role] of store.rows(await lookup(policy,'reviews')))
            accept(await subpeer(inbox,role),({root})=>graph.review(fn,root),options)
          accept(await subpeer(inbox,publish),async ({root:receipt})=>{
            const shared = await lookup(await lookup(receipt,'source'),'workspace')
            return applyReceipt(shared,receipt)
          },options)
        } else {
          graph.proposals = (receive,options)=>depend(inbox,v=>v && receive(v),{...options,peer:ch.key})
          graph.review = async (role,input)=>submit(ch.key,await subpeer(inbox,role),input)
          graph.applyReceipt = receipt=>graph.review(publish,receipt)
        }
      }
      const host = access.host
      if (host) {
        const term = await adopt(store,host,host.workspace)
        const scope = await lookup(stdlib,'visitor')
        const actor = await host.adopt(graph,ch.actor)
        const key = await symbol('submission'), receipt = await symbol('receipt')
        const binding = connections.get(host)
        refresh(receipt,async ()=>{
          const mine = await binding.status(actor)
          return mine && adopt(store,host,mine)
        })
        refresh(key,async ()=>{
          const seed = await host.store.head('main')
          return invoke('offer',{term,seed:seed && await adopt(store,host,seed)},{scope})
        })
        await binding.watch(inbox=>changed(inbox ? receipt : key))
      }
      if (access.waiting && access.waiting!==empty) {
        const waiting = await adopt(store,access.issuer,access.waiting)
        for await (const [fn,key] of store.rows(waiting)) {
          accept(key,async (view,snapshot,{actor,signal})=>{
            const term = host?.workspace ?? key
            const input = view.root
            const args = {term,input,actor,snapshot}
            const effect = await updateScope(scope=>effectOf(fn,{...args,scope},signal,undefined,view),
              host ? 'graphlang.submissions' : contextHead)
            if (host) {
              for (const node of [fn,input,actor,snapshot]) await host.adopt(graph,node)
              return connections.get(host).commit(fn,args,signal)
            }
            return effect.receipt
          })
        }
      }
      connections.set(graph,{supply:message=>supply(message,ch)})
      const shutdown = ()=>{ release(ch); channels.clear(); close() }
      access.signal.addEventListener('abort',shutdown,{once:true})
      if (access.signal.aborted) { shutdown(); check() }
    }
    // A storage capability cannot open another provider or mint identities.
    for (const key of ['register','reconnect','detachSession','closeSession']) delete graph[key]
  } else if (!source) {
    Object.assign(graph,{createGroup,groupMember})
    graph.importStore = imported
    graph.routeProject = routeProject
    if (endpoint) { Object.assign(graph,{createProject,joinGroup}); addSource(graph) }
    const permission = async (name,user)=>directoryEdit(await lookup(await directoryPrograms(),name),await named({user:await text(user)}))
    graph.grantProjectCreation = user=>permission('grantProjectCreation',user)
    graph.revokeProjectCreation = user=>permission('revokeProjectCreation',user)
    if (!endpoint || checkout) Object.assign(graph,{localPrincipal,[hosting]:{references,bindingIn,
      async expose(input) {
        const fn = await lookup(await lookup(stdlib,'services'),'expose')
        const {actor} = await localPrincipal()
        return updateScope(scope=>effectOf(fn,{input,scope,actor}),'session',transient)
      },outbound:()=>session?.key,
      localResult:async (key,context)=>localResult(key,await contextScope(key),context),
      async reply(fn,term,input,args,source) {
        return (await updateScope(async scope=>{
          await source?.permit(scope)
          return effectOf(fn,{term,input,scope,...args},source?.signal,undefined,source?.view)
        })).receipt
      }
    }})
    graph.account = ()=>accountFor(session)
    if (endpoint && indexedDB) Object.assign(graph,{offlineAccount,forgetAccount})
  }
  reactors.set(graph,runtime)
  return graph
}

// Bound imports lend the active evaluation a cursor. Retaining the
// imported closure requires explicit adoption during delivery.
export async function importStore(location,{credentials,signal,bytes,versions,transferConcurrency,parallelism,[hosting]:route}={}) {
  signal?.throwIfAborted()
  const path = String(location)
  const remote = /^https?:\/\//i.test(path)
  if (remote) {
    const url = new URL(path)
    if (url.username || url.password || url.search || url.hash)
      throw Error('Use an endpoint without credentials, query or fragment and supply credentials separately')
  }
  const deny = ()=>{ throw Error('Read-only import') }
  if (!remote && (!globalThis.process?.versions?.node || !path || /^(?!file:)[a-z]+:\/\//i.test(path)))
    throw Error('Expected a store directory or HTTP endpoint')
  const source = async exchange=>{
    if (remote) return {head:async()=>undefined,open:deny,write:deny}
    const name = path.startsWith('file:') ? (await import('node:url')).fileURLToPath(path) : path
    const {head,open,close,watch} = await directory(name,exchange)
    return {head,open,close,watch,write:deny}
  }
  const g = await load({bytes,versions,transferConcurrency,parallelism,endpoint:remote ? path : undefined,credentials,[provider]:source})
  const lifetime = new AbortController()
  const close = ()=>{
    lifetime.abort()
    signal?.removeEventListener('abort',close)
    return g.close()
  }
  signal?.addEventListener('abort',close,{once:true})
  if (signal?.aborted) { close(); signal.throwIfAborted() }
  async function depend(alias,receive,{head=false,live=!head,signal}={}) {
    if (lifetime.signal.aborted) throw Error('Import closed')
    signal?.throwIfAborted()
    if (head) {
      if (remote || live) throw Error('Only local snapshots expose file heads')
      const root = await g.store.head(alias)
      if (root) {
        await transferChecks.get(g.store)(root)
        await receive({...g,root})
      }
      return ()=>{}
    }
    const peer = remote ? await g.connected() : undefined
    return g.depend(await g.symbol(alias),async (view,...args)=>{
      if (view) await transferChecks.get(view.store)?.(view.root)
      return receive(view,...args)
    },{peer,live,signal})
  }
  if (remote) route?.(g,lifetime.signal,path)
  return {depend,close}
}

async function serviceKey(g,role) {
  return g.subpeer(await g.lookup(await g.lookup(g.stdlib,'services'),'namespace'),role)
}
async function writeEdges(g,{writes}={}) {
  if (!Array.isArray(writes)) throw Error('Expected writes as [source,destination] pairs')
  return g.store.make(writes)
}
async function watchQueue(g,id,options,accept,complete) {
  const pending = new Map()
  return g.depend(await serviceKey(g,await g.named({queue:id})),async (view,old)=>{
    if (!view) {
      await pending.get(old)?.()
      pending.delete(old)
      return
    }
    const key = options.peer ? await g.adopt(view,view.root) : view.root
    if (await g.lookup(key,'target')!==id) throw Error('Wrong delivery target')
    options.signal.throwIfAborted()
    pending.set(key,await accept(key,receipt=>options.signal.aborted ? undefined : complete(receipt)))
  },{...options,live:true})
}

// A checkout wakes its own store. Only the closure of the explicitly
// selected public root goes into Git. A clone needs no private store.
export async function openProject(path,{bytes,create,identity,endpoint,credentials,transferConcurrency,parallelism}={}) {
  const {join,resolve} = await import('node:path')
  const fs = await import('node:fs/promises')
  const {execFile} = await import('node:child_process')
  const {promisify} = await import('node:util')
  const root = resolve(path), name = join(root,'.graphlang')
  if (!create) await fs.access(join(root,'graphlang.rows'))
  await fs.mkdir(name,{recursive:true})
  if ((await fs.lstat(name)).isSymbolicLink()) throw Error('Expected a private store directory')
  try { await fs.writeFile(join(name,'.gitignore'),'*\n',{flag:'wx'}) }
  catch (e) { if (e.code!=='EEXIST') throw e }
  const exe = await executable()
  const snapshot = async (...args)=>(await promisify(execFile)(exe,['--snapshot',root,...args])).stdout.trim()
  const g = await load({bytes,name,endpoint,credentials,transferConcurrency,parallelism,[hosting]:true})
  const program = await g.lookup(g.stdlib,'project')
  const publish = async (previous,next)=>{
    await transferChecks.get(g.store)(next)
    await g.store.save(next)
    return await snapshot(previous ?? '-',next)==='+'
  }
  // Git may replace the snapshot independently of the process. Cache only
  // stable reads. Publication still compares the actual root under lock.
  let verified
  async function stamp() {
    const {dev,ino,size,mtimeNs,ctimeNs} = await fs.stat(join(root,'graphlang.rows'),{bigint:true})
    return [dev,ino,size,mtimeNs,ctimeNs].join('/')
  }
  async function read() {
    const before = await stamp()
    if (verified?.stamp===before) return verified.root
    const h = await snapshot()
    if (h==='-') throw Error('Missing project')
    if (identity && await g.lookup(h,'id')!==identity) throw Error('Project identity changed')
    if (before===await stamp()) verified={stamp:before,root:h}
    return h
  }
  try {
    if (create) {
      if (await snapshot()!=='-') throw Error('Project already exists')
      if (create.group!==undefined && !endpoint) throw Error('Group creation requires the owning store connection')
      const group = create.group===undefined ? undefined : await g.symbol(create.group)
      const {id,owner} = endpoint ? await g.createProject({group}) : {
        id:await g.text(crypto.randomUUID()),owner:await g.named({user:(await g.localPrincipal()).user})
      }
      const source = await callId(g,'branch',{repository:id,ref:await g.symbol(create.ref)},
        {scope:await g.lookup(g.stdlib,'git')})
      const deps = []
      for (const [alias,key] of Object.entries(create.dependencies ?? {}))
        deps.push([await g.text(key),await g.symbol(alias)])
      const node = await callId(g,'create',{id,owner,source,dependencies:await g.store.make(deps)},{scope:program})
      if (!await publish(undefined,node)) throw Error('Project already exists')
    }
    const project = await read()
    identity ??= await g.lookup(project,'id')
    const inbox = await callId(g,'submissions',{term:identity},{scope:program})
    const service = role=>serviceKey(g,role)
    const viewKey = await service(await g.named({view:identity}))
    const terms = await callId(g,'paths',{id:identity},{scope:await g.lookup(g.stdlib,'services')})
    const direct = await g.subpeer(identity,await g.symbol('submit'))
    const via = await g.subpeer(identity,await g.symbol('forward'))
    const keys = [viewKey,await g.lookup(terms,'outgoing'),await g.lookup(terms,'incoming'),await service(direct)]
    const {references,expose,localResult,reply,outbound,bindingIn} = g[hosting]
    const owner = await bindingIn(project,'owner')
    const publication = await g.subpeer(identity,await g.symbol('publication'))
    const group = await g.lookup(g.stdlib,'group')
    const local = await g.frame({local:g.empty})
    const board = ()=>localResult(publication,local)
    let votes = await board() && await g.mount(publication,group)
    let exposing, published, pending = Promise.resolve()
    function refresh() {
      const update = pending.then(async ()=>{
        const current = exposing
        const input = await descriptor(current)
        if (current===exposing && input!==published) { await expose(input); published=input }
      })
      pending = update.catch(()=>{})
      return update
    }
    async function status(key,principal) {
      return localResult(key,await g.frame({user:principal}))
    }
    const transition = async (name,input)=>reply(await g.lookup(program,name),identity,input)
    const subscriptions = new Set()
    const close = g.close
    const projectStatus = key=>localResult(key,local)
    const submit = await g.lookup(await g.lookup(program,'ports'),'submit')
    async function receiveItem(key,source) {
      if (await projectStatus(key)) return key
      const input = await g.lookup(key,'input')
      const actor = await g.lookup(key,'actor'), snapshot = await g.lookup(key,'snapshot')
      try { return await reply(submit,identity,input,{actor,snapshot},source) }
      catch (e) { if (!await projectStatus(key)) throw e; return key }
    }
    const localSubmit = async (actor,input)=>reply(submit,identity,input,{actor,snapshot:await read()})
    for (const term of [direct,via]) {
      g.accept(term,async ({root:input},snapshot,source)=>{
        const effect = await callId(g,'forward',{term,scope:g.empty,actor:source.actor,input,snapshot},
          {scope:await g.lookup(g.stdlib,'services'),incoming:source.view})
        return receiveItem(await g.lookup(effect,'receipt'),source)
      },{grant:await service(term)})
    }
    // The outbound account is independent of the optional loopback audience.
    // Pending rows stay on the relay until a final answer consumes them.
    let audience, link, serial = Promise.resolve()
    const descriptor = async (current,next)=>g.named({id:identity,snapshot:current ? next ?? await read() : g.empty,
      writes:current?.writes ?? g.empty})
    function sendSnapshot(peer,current) {
      const send = serial.then(async ()=>{
        if (current!==audience) return
        await g.submit(peer,await service(await g.symbol('offer')),await descriptor(current))
      })
      serial = send.catch(()=>{})
      return send
    }
    async function attach(peer) {
      if (!audience || peer!==outbound()) return
      if (link?.peer===peer) return link.ready
      link?.controller.abort()
      const controller = new AbortController(), {signal} = controller
      const active = {peer,controller}
      link = active
      const opts = {live:true,signal}
      active.ready = (async()=>{
        await sendSnapshot(peer,audience)
        const complete = await service(await g.symbol('complete'))
        await watchQueue(g,identity,{...opts,peer},async (key,respond)=>{
          signal.throwIfAborted()
          await receiveItem(key)
          return g.depend(key,async status=>{
            if (!status) return
            const answer = await callId(g,'ready',{receipt:key,status:status.root},{scope:program})
            if (answer) await respond(status.root)
          },opts)
        },receipt=>g.submit(peer,complete,receipt))
      })().catch(error=>{
        controller.abort()
        if (link===active) link=undefined
        throw error
      })
      return active.ready
    }
    const off = endpoint && g.onPeer((peer,_,signal)=>{
      if (peer!==outbound()) return
      signal.addEventListener('abort',()=>{ if (link?.peer===peer) link.controller.abort() },{once:true})
      return attach(peer)
    })
    const reconnect = g.reconnect
    async function registerProject() {
      const peer = await g.connected()
      const key = await service(await g.symbol('register'))
      return g.submit(peer,key,await g.named({id:identity,owner}))
    }
    async function claimProject(receipt) {
      const worker = await g.named({worker:await g.text(crypto.randomUUID())})
      const claim = await transition('claim',await g.named({receipt,worker}))
      const input = await g.lookup(receipt,'input')
      return {
        claim,worker,
        depend:async (_,receive)=>{
          if (await projectStatus(receipt)!==claim) throw Error('Inactive claim')
          return receive({root:input,lookup:g.lookup,query:g.query,readText:g.readText})
        },
        submitProject:async result=>transition('finish',await g.named({receipt,worker,result}))
      }
    }
    return Object.assign(g,{project:read,projectId:identity,registerProject,inbox,publication,projectStatus,claimProject,
      async reconnect(options) {
        const peer = await reconnect(options)
        await attach(peer)
        return peer
      },
      async close() {
        off?.()
        link?.controller.abort()
        await Promise.all(Array.from(subscriptions,stop=>stop()))
        await close()
      },
      releaseProject:current=>transition('release',current),
      async protectProject(members) {
        if (votes || await board()) throw Error('Already governed')
        const head = await callId(g,'commit',{state:await read()})
        votes = await g.mount(publication,group,{members:await g.record(...members),head})
        return votes
      },
      getGroup:()=>votes,
      groupState:board,
      async publishProject(previous,next) {
        if (await g.lookup(next,'id')!==identity || await bindingIn(next,'owner')!==owner) throw Error('Project identity changed')
        const state = await board()
        if (state) {
          const head = await g.lookup(state,'head')
          const authorized = await callId(g,'authorized',{head,previous,next},{scope:program}).catch(cause=>{
            if (!cause.event) throw cause
            throw Error('Project change requires group approval',{cause})
          })
          if (authorized!==next) throw Error('Project change requires group approval')
        }
        const moved = await publish(previous,next)
        if (moved && exposing) await refresh()
        if (moved && audience && link && !link.controller.signal.aborted)
          await sendSnapshot(link.peer,audience)
        return moved
      },
      projectOffer:async (rights,next)=>descriptor(rights===null ? undefined : {writes:await writeEdges(g,rights)},next),
      async exposeProject({writes,local=!endpoint}) {
        const current = {writes:await writeEdges(g,{writes})}
        if (!local) {
          const peer = await g.connected()
          const previous = audience
          audience = current
          try {
            if (link?.peer===peer) await sendSnapshot(peer,current)
            else await attach(peer)
          } catch (error) { if (audience===current) audience=previous; throw error }
          return async ()=>{
            if (audience!==current) return
            const connected = await g.connected()
            if (audience!==current) return
            audience = undefined
            try { await sendSnapshot(connected,undefined) }
            catch (error) { audience ??= current; throw error }
            if (!audience) { link?.controller.abort(); link=undefined }
          }
        }
        const stop = async ()=>{
          if (current!==exposing) return
          exposing = undefined
          for (const key of keys) references.delete(key)
          await refresh()
        }
        exposing = current
        for (const key of keys) references.set(key,refresh)
        try { await refresh() } catch (error) { await stop(); throw error }
        return stop
      },
      submitProject:async input=>localSubmit((await g.localPrincipal()).actor,input),
      receipt:async key=>status(key,(await g.localPrincipal()).user),
      replyProject:async (receipt,answer)=>transition('reply',await g.named({receipt,answer,current:await projectStatus(receipt)})),
      [hosting]:{async receive(sender,input) {
        const {actor} = await sender.localPrincipal()
        return localSubmit(await g.adopt(sender,actor),await g.adopt(sender,input))
      },status},
      // An alias selects the expected identity. Only the host supplies a path.
      peerProject(alias,checkout,{submit=false}={}) {
        async function resolveProject() {
          const dependencies = await g.lookup(await read(),'dependencies')
          return g.lookup(dependencies,alias)
        }
        if (!checkout) {
          const remote = async ()=>g.remoteProject(await resolveProject(),{submit})
          return {
            depend:async (...args)=>(await remote()).depend(...args),
            receipt:async (...args)=>(await remote()).receipt(...args),
            watchReceipt:async (...args)=>(await remote()).watchReceipt(...args),
            ...(submit ? {submitProject:async input=>(await remote()).submitProject(input)} : {})
          }
        }
        async function open() {
          return openProject(checkout,{bytes,identity:await resolveProject()})
        }
        async function visit(fn) {
          const target = await open()
          try { return await fn(target) } finally { await target.close() }
        }
        return {
          depend:(_,receive)=>visit(async target=>receive({...target,root:await target.project()})),
          async watchReceipt(key,receive,{signal}={}) {
            const target = await open()
            let cancel,closed
            const stop = async ()=>{
              if (closed) return
              closed = true
              subscriptions.delete(stop)
              signal?.removeEventListener('abort',stop)
              await cancel?.()
              await target.close()
            }
            try {
              const {user} = await g.localPrincipal()
              const context = await target.frame({user:await target.adopt(g,user)})
              cancel = await target.depend(key,async v=>v && receive(v.root,{...target,root:v.root}),{context,live:true,signal})
              signal?.throwIfAborted()
              subscriptions.add(stop)
              signal?.addEventListener('abort',stop,{once:true})
              return stop
            } catch (e) { await stop(); throw e }
          },
          receipt:(key,receive=v=>v.root)=>visit(async target=>{
            const {user} = await g.localPrincipal()
            const value = await target[hosting].status(key,await target.adopt(g,user))
            if (value) return receive({...target,root:value})
          }),
          ...(submit ? {submitProject:input=>visit(target=>target[hosting].receive(g,input))} : {})
        }
      }
    })
  } catch (e) { await g.close(); throw e }
}

// Prepare a local grant for the exact immutable command shown to the user.
// Never pass these handlers to the template that produced the command.
export async function subprocess(g,command,{cwd,reverse}={}) {
  if (!globalThis.process?.versions?.node) throw Error('No subprocess handler in this runtime')
  const {resolve} = await import('node:path')
  const {spawn} = await import('node:child_process')
  const scope = await g.lookup(g.stdlib,'subprocess')
  const key = await g.lookup(scope,'handler')
  const program = await g.readText(await g.lookup(command,'program'))
  const args = []
  await g.query('each',await g.lookup(command,'args'),async arg=>{
    args.push(await arg.asString())
  },{scope:await g.lookup(g.stdlib,'list')})
  if (!program || [program,...args].some(s=>s.includes('\0'))) throw Error('Invalid subprocess command')
  cwd = resolve(cwd ?? process.cwd())
  Object.freeze(args)
  let child
  const action = await callId(g,'action',{command,cwd:await g.text(cwd)},{scope})
  const offers = new Set()
  const handlers = new Map([[key,async input=>{
    if (input!==command || child) throw Error('Subprocess outside grant')
    await transferChecks.get(g.store)?.(command)
    child = spawn(program,args,{cwd,shell:false,stdio:'inherit'})
    for (const revoke of offers) revoke()
    await new Promise((resolve,reject)=>{
      child.once('error',reject)
      child.once('spawn',resolve)
    })
    return g.text(String(child.pid))
  }]])
  // The peer supplies only the command address. The home group's program
  // receives the authenticated actor and has no process handler during review.
  async function expose(home,{handlers:review,relay=false}={}) {
    const policy = await g.lookup(g.stdlib,'home')
    const port = await g.subpeer(home,action)
    if (child) throw Error('Subprocess outside grant')
    const stop = g.accept(port,async ({root:input},snapshot,source)=>{
      const {actor,signal} = source
      const permit = await callId(g,'authorize',{home,snapshot,actor,action,input},
        {scope:policy,handlers:review,signal})
      if (!permit) throw Error('No launch authorization')
      const latest = await source.permit()
      const run = await g.effect(home,action,handlers.get(key),{
        snapshot:latest,reverse,title:'Undo launch of '+program})
      const pid = await callId(g,'launch',{permit,snapshot:latest},{scope,handlers:new Map([[key,run]]),signal})
      if (!pid) throw Error('No launch receipt')
      return pid
    },{grant:home,relay})
    const revoke = ()=>{ offers.delete(revoke); stop() }
    offers.add(revoke)
    return {port,revoke}
  }
  return Object.freeze({scope,handlers,program,args,cwd,action,expose,get child(){ return child }})
}

// Host authority is a specific checkout and branch, never a path from a query.
export async function gitRepository(g,path,{repository,ref,publishGroup}={}) {
  const {spawn} = await import('node:child_process')
  const env = {...process.env,GIT_NO_LAZY_FETCH:'1',GIT_TERMINAL_PROMPT:'0'}
  for (const key of ['GIT_DIR','GIT_WORK_TREE','GIT_COMMON_DIR','GIT_OBJECT_DIRECTORY','GIT_ALTERNATE_OBJECT_DIRECTORIES'])
    delete env[key]
  async function git(...args) {
    const child = spawn('git',['--no-replace-objects','--literal-pathspecs',...args],
      {cwd:path,env,stdio:['ignore','pipe','ignore']})
    const chunks = []
    child.stdout.on('data',chunk=>chunks.push(chunk))
    await new Promise((resolve,reject)=>{
      child.once('error',reject)
      child.once('close',code=>code===0 ? resolve() : reject(Error('Git operation failed: '+args[0])))
    })
    return Buffer.concat(chunks)
  }
  const name = 'refs/heads/'+ref
  if (!ref || typeof ref!=='string') throw Error('Expected branch name')
  await git('check-ref-format',name)
  const scope = await g.lookup(g.stdlib,'git')
  const branch = await callId(g,'branch',{repository,ref:await g.symbol(ref)},{scope})
  const caps = await g.lookup(scope,'capabilities')
  const cap = key=>g.lookup(caps,key)
  const check = h=>{if (h!==branch) throw Error('Branch outside grant')}
  const field = async (node,key)=>g.readText(await g.lookup(node,key))
  const oid = async (node,key)=>{
    const value = await field(node,key)
    if (!/^(?:[0-9a-f]{40}|[0-9a-f]{64})$/.test(value)) throw Error('Expected full Git object ID')
    return value
  }
  const tip = async ()=> (await git('rev-parse','--verify',name+'^{commit}')).toString().trim()
  async function revision(input) {
    check(await g.lookup(input,'branch'))
    const id = await oid(input,'revision')
    const head = await tip()
    if (id!==head) await git('merge-base','--is-ancestor',id,head)
    return id
  }
  async function object(input) {
    const id = await revision(input)
    const file = await field(input,'path')
    if (file && file.split('/').some(s=>!s || s==='.' || s==='..')) throw Error('Expected repository path')
    return id+':'+file
  }
  const handlers = new Map([
    [await cap('readRef'),async input=>{check(input);return g.text(await tip())}],
    [await cap('readFile'),async input=>g.bytes(await git('cat-file','blob',await object(input)))],
    [await cap('readTree'),async input=>{
      const data = await git('ls-tree','-z',await object(input))
      const rows = []
      for (let start=0;start<data.length;) {
        const tab = data.indexOf(9,start), end = data.indexOf(0,start)
        if (tab<start || end<tab) throw Error('Invalid Git tree')
        const [mode,type,id] = data.toString('ascii',start,tab).split(' ')
        rows.push([await g.named({mode:await g.text(mode),type:await g.text(type),id:await g.text(id)}),
          await g.bytes(data.subarray(tab+1,end))])
        start=end+1
      }
      return g.store.make(rows)
    }],
    [await cap('readParents'),async input=>{
      const ids = (await git('show','--no-patch','--format=%P',await revision(input))).toString().trim()
      return g.record(...await Promise.all(ids.split(' ').filter(Boolean).map(g.text)))
    }]
  ])
  const grant = {branch,scope,handlers}
  if (publishGroup!==undefined) {
    if ((await git('rev-parse','--is-bare-repository')).toString().trim()!=='true')
      throw Error('Git publication requires a bare repository')
    // Never expose the write handler to the caller's program or its inputs.
    const writes = new Map([[await cap('compareExchange'),async request=>{
      check(await g.lookup(request,'branch'))
      const expected = await oid(request,'expected'), next = await oid(request,'next')
      if ((await git('cat-file','-t',next)).toString().trim()!=='commit') throw Error('Expected a commit')
      await git('update-ref','--no-deref',name,next,expected)
      return request
    }]])
    grant.publish = async ()=>{
      let head
      await g.depend(publishGroup,async view=>{
        if (head) throw Error('Ambiguous group')
        head = await view.lookup(view.root,'head')
      },{live:false})
      if (!head) throw Error('Missing group')
      return callId(g,'publish',{branch,head},{scope,handlers:writes})
    }
  }
  return grant
}

// MCP is a transport boundary. The host chooses the one visible root.
const mcp = part => optional('@modelcontextprotocol/sdk/'+part+'.js')
const mcpInfo = {name:'graphlang',version:'1.0.0'}
export async function connectMcp(target,options) {
  const {Client} = await mcp('client/index')
  const client = new Client(mcpInfo)
  const transport = typeof target === 'string' || target instanceof URL
    ? new (await mcp('client/streamableHttp')).StreamableHTTPClientTransport(new URL(target),options)
    : new (await mcp('client/stdio')).StdioClientTransport(target)
  try { await client.connect(transport); return client }
  catch (error) { await client.close(); throw error }
}

export async function serveMcp(source,alias,{head=false,transport,edit,submit,group}={}) {
  if (head && edit!==undefined) throw Error('Choose a snapshot or a writable alias')
  const root = edit===undefined ? undefined : source.fromAlias(alias,{branch:edit})
  const {McpServer} = await mcp('server/mcp')
  const {z} = await optional('zod')
  const server = new McpServer(mcpInfo)
  const path = z.array(z.string().min(1)).default([]).describe('Named fields below the configured root')
  function tool(name,description,inputs,run) {
    server.registerTool(name,{description,inputSchema:{path,...inputs},annotations:{readOnlyHint:true}},
      async (args,{signal})=>{
        const content = []
        const read = async view=>{
          let node = view.root
          await transferChecks.get(view.store ?? source.store)?.(node)
          for (const key of args.path) node = await view.lookup(node,key)
          const result = await run(view,node,args,signal)
          content.push({type:'text',text:JSON.stringify(result)})
        }
        if (root) await read({root:await root.cid(),lookup:source.lookup,query:source.query})
        else await source.depend(alias,read,{signal,head,live:false})
        return {content}
      })
  }
  // An MCP host delegates a specific local replica. Merely being able to
  // read a project alias never confers the device's signature.
  if (group) {
    const {team,allow=[],invitations=new Map()} = group
    const enabled = new Set(allow)
    const expose = (name,inputSchema,run)=>{
      const readOnlyHint = name==='read'
      if (!readOnlyHint && !enabled.delete(name)) return
      server.registerTool('graphlang_group_'+name,{inputSchema,annotations:{readOnlyHint}},
        async (args,{signal})=>{
          signal.throwIfAborted()
          const result = await run(args)
          return {content:[{type:'text',text:JSON.stringify(result)}]}
        })
    }
    const key = z.string().min(1)
    const version = {root:key,head:key}
    const observed = async ({root,head})=>{
      const v = await team.read()
      if (v.root!==root || v.head!==head) throw Error('Refresh the group before submitting')
      return v
    }
    expose('read',{branch:key.optional()},({branch})=>team.read(branch))
    expose('invite',{...version,card:key},async args=>{
      const card = invitations.get(args.card)
      if (!card) throw Error('No enrollment card in scope')
      return (await observed(args)).invite(card)
    })
    expose('commit',{...version,text:z.string()},async args=>{
      const tx = await team.prepare()
      await observed(args)
      tx.setResult(await source.text(args.text))
      return tx.commit()
    })
    for (const op of ['approve','refuse','revoke'])
      expose(op,{change:key},({change})=>team[op](change))
    expose('propose',{...version,text:z.string()},async args=>
      (await observed(args)).propose(await source.text(args.text)))
    expose('consensus',{...version,threshold:z.number().int().positive()},async args=>
      (await observed(args)).consensus(args.threshold))
    expose('kick',{...version,author:key},async args=>(await observed(args)).kick(args.author))
    expose('choose',{...version,option:key},async args=>(await observed(args)).choose(args.option))
    if (enabled.size) throw Error('Unknown group tool '+[...enabled].join(', '))
  }
  tool('graphlang_lookup','Resolve a named path and return its content address.',{},async (_,node)=>({node}))
  tool('graphlang_rows','Read one level with its keys, values and proof addresses.',
    {offset:z.number().int().nonnegative().default(0),count:z.number().int().positive()},
    async (view,node,{offset,count},signal)=>{
      let i = 0
      const rows = []
      await view.query('rows',node,async answer=>{
        if (i++ < offset) return
        const {key,value,witness} = await answer.asObject()
        rows.push({key:key.cid,value:value.cid,witness:witness.cid})
        return rows.length < count
      },{signal})
      return {node,rows}
    })
  if (root) {
    const key = z.string().min(1), value = z.string()
    function write(name,description,inputs,update) {
      server.registerTool(name,{description,inputSchema:{path,key,value,...inputs},annotations:{readOnlyHint:false}},
        async (args,{signal})=>{
          const ref = args.path.reduce((r,k)=>r.fromAlias(k),root)
          const left = await source.text(args.value), right = await source.symbol(args.key)
          signal.throwIfAborted()
          const node = await update(ref,left,right,args)
          return {content:[{type:'text',text:JSON.stringify({node})}]}
        })
    }
    write('graphlang_add','Add a text row under the configured alias.',{},(r,l,k)=>r.addRow(l,k))
    write('graphlang_remove','Remove an exact text row.',{},(r,l,k)=>r.removeRow(l,k))
    write('graphlang_change','Replace an exact text row.',{replacement:value},
      async (r,l,k,args)=>r.changeRow(l,k,await source.text(args.replacement),k))
  }
  if (source.projectView) tool('graphlang_text','Read a UTF-8 field in the granted project view.',{},
    async (view,node)=>({text:await view.readText(node)}))
  if (submit) server.registerTool('graphlang_submit',{
    description:'Submit named text fields to the configured project. Returns the receipt address.',
    inputSchema:{fields:z.record(z.string().min(1),z.string())},annotations:{readOnlyHint:false}
  },async ({fields},{signal})=>{
    signal.throwIfAborted()
    const receipt = await submit(fields,signal)
    return {content:[{type:'text',text:JSON.stringify({receipt})}]}
  })
  await server.connect(transport ?? new (await mcp('server/stdio')).StdioServerTransport())
  return server
}

if (import.meta.main && globalThis.process?.argv[2] === '--init-project') {
  const [, , ,path,ref,...links] = process.argv
  if (!path || !ref) throw Error('Expected --init-project DIRECTORY BRANCH [NAME=CHECKOUT ...]')
  const dependencies = Object.create(null)
  for (const spec of links) {
    const i = spec.indexOf('=')
    if (i<1 || !spec.slice(i+1)) throw Error('Expected NAME=CHECKOUT')
    const other = await openProject(spec.slice(i+1))
    try { dependencies[spec.slice(0,i)] = await other.readText(other.projectId) }
    finally { await other.close() }
  }
  const g = await openProject(path,{create:{ref,dependencies}})
  try { console.log(await g.readText(g.projectId)) } finally { await g.close() }
} else if (import.meta.main && globalThis.process?.argv[2] === '--mcp' && process.argv[4]==='--project') {
  const [, , ,path,,...options] = process.argv
  const work = options[0]==='--work' && options.length===2
  const writable = work || options[0]==='--submit'
  if (writable) options.shift()
  if (!work && options.length && (options.length!==3 || options[0]!=='--peer'))
    throw Error('Expected --mcp DIRECTORY --project [--work RECEIPT | [--submit] [--peer ALIAS CHECKOUT]]')
  const g = await openProject(path)
  const target = work ? await g.claimProject(options[0]) : options.length ? g.peerProject(options[1],options[2],{submit:writable}) : {
    depend:async (_,read)=>read({...g,root:await g.project()}),submitProject:g.submitProject
  }
  const source = {projectView:true,depend:target.depend}
  const submit = writable && (async fields=>{
    const rows = []
    for (const [k,v] of Object.entries(fields)) rows.push([await g.text(v),await g.symbol(k)])
    return target.submitProject(await g.store.make(rows))
  })
  const server = await serveMcp(source,undefined,{submit})
  process.stdin.once('end',async()=>{ await server.close(); await g.close() })
} else if (import.meta.main && globalThis.process?.argv[2] === '--mcp') {
  const [, , ,location,alias,flag,edit] = process.argv
  if (!location || !alias || (flag==='--edit' ? !edit || process.argv.length!==7 :
      (flag && flag!=='--head') || edit!==undefined))
    throw Error('Expected --mcp STORE ALIAS [--head | --edit BRANCH]')
  const source = edit ? await load({name:location}) : await importStore(location)
  const server = await serveMcp(source,alias,{head:flag === '--head',edit})
  process.stdin.once('end',async()=>{ await server.close(); await source.close() })
}
