import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {load,graphSocket,webPage,connectMcp,serveMcp,openProject,gitRepository,subprocess} from '../dist/graphlang-wasm.mjs'

if (process.argv[2] === '--http') {
  // The same handlers run directly in WASM without a listener or native routes.
  const {mkdtempSync,rmSync,statSync} = await import('node:fs')
  const {tmpdir} = await import('node:os')
  const storeDir = mkdtempSync(tmpdir()+'/graphlang-registry-')
  const g = await load({bytes:readFileSync(new URL('../dist/graphlang.wasm',import.meta.url)),name:storeDir})
  try {
    const body = await g.symbol('test')
    await assert.rejects(g.lookup(await g.lookup(g.stdlib,'webQueries'),'demo'),/Missing binding/)
    const echo = await g.call('webEcho',{method:await g.symbol('POST'),path:await g.symbol('/'),body})
    assert.equal(await g.lookup(echo,'body'),body)
    const upgrade = await g.call('index',{method:await g.symbol('UPGRADE'),path:await g.symbol('/ws')})
    assert.equal(await g.lookup(upgrade,'status'),await g.symbol('101'))
    // Dispatch with no listener. Rebinding the host changes the invoked continuation.
    const domain = await g.symbol('site.test')
    const input = {domain,method:await g.symbol('POST'),path:await g.symbol('/'),body,
      stack:await g.named({active:g.empty,pending:g.empty}),ticket:g.empty}
    const dispatch = async domains=>g.lookup(await g.call('http',{...input,domains}),'reply')
    const registry = await g.lookup(g.stdlib,'domainRegistry')
    const branch = await g.readText(await g.lookup(registry,'branch'))
    const edit = async (op,fields)=>callId(g,op,fields,{scope:registry,
      handlers:await g.headGrant(branch,{write:true})})
    const handler = await g.lookup(g.stdlib,'webEcho')
    const site = {domain,handler,scope:g.empty}
    const secondHost = await g.symbol('second.test')
    assert.equal(await g.lookup(await dispatch(g.empty),'status'),await g.symbol('421'))
    const firstRoot = await edit('set',site)
    assert.equal(await g.store.head(branch),firstRoot)
    assert.equal(await g.lookup(await dispatch(firstRoot),'body'),body)
    await edit('set',{...site,domain:secondHost})
    const replacement = {...site,handler:await g.lookup(g.stdlib,'index'),scope:body}
    const updated = await edit('set',replacement)
    const listed = []
    await g.query('list',{},async ({cid:row})=>{
      listed.push([await g.at(row,0),await g.at(row,1),await g.at(row,2)])
      return true
    },{scope:registry,handlers:await g.headGrant(branch)})
    assert.deepEqual(listed.sort(),[[domain,replacement.handler,body],[secondHost,handler,g.empty]].sort())
    assert.equal(await edit('set',{...site,handler:g.empty}),undefined)
    assert.equal(await edit('set',{...site,handler:body}),undefined)
    assert.equal(await g.store.head(branch),updated)
    await edit('remove',{domain})
    assert.equal(await edit('remove',{domain:secondHost}),g.empty)
    assert.equal(await g.store.head(branch),g.empty)
    const runtime = await g.lookup(g.stdlib,'runtime')
    const grants = {scope:runtime,handlers:await g.runtimeGrants()}
    const raw=new TextEncoder().encode('list=a&list=b&list=b&text=a+b%3D%26')
    const parsed=await g.form(raw)
    assert.equal(await callId(g,'form',await g.bytes(raw),grants),parsed)
    assert.equal(await g.readText(await g.at(await g.lookup(parsed,'text'),0)),'a b=&')
    await assert.rejects(g.form(new TextEncoder().encode('bad=%ff')))
    const scopeByValue=await g.store.make([[body,g.empty]])
    for (const term of [g.empty,body])
      assert.equal(await callId(g,'choose',{scope:scopeByValue,term,fallback:g.empty},grants),term===g.empty ? body : g.empty)
    const forms=await g.lookup(g.stdlib,'forms')
    const textType=await g.lookup(await g.lookup(g.stdlib,'string'),'type')
    const topics=await g.lookup(forms,'strings')
    const required=await g.named({email:textType})
    const query=await g.named({name:await g.symbol('signup'),requires:required,
      fields:await g.named({email:textType,topic:topics}),views:await g.named({
        email:await g.lookup(await g.lookup(forms,'views'),'email')})})
    const formCall=(op,args)=>callId(g,op,args,{scope:forms})
    const inputs=async values=>g.decodeValue(await formCall('controls',{query,values}))
    assert.equal((await inputs(g.empty)).length,2)
    const partial=await formCall('supply',{query,prior:g.empty,fields:await g.form(new TextEncoder().encode('topic=a&topic=b'))})
    const prior=await g.lookup(partial,'values')
    assert.deepEqual(await g.decodeValue(await g.lookup(prior,'topic')),['a','b'])
    const [control]=await inputs(prior)
    assert.equal(control.fields.children[0].fields.value,'email')
    assert.equal(control.fields.children[1].fields.attributes.find(a=>a.fields.name==='type').fields.value.fields.val,'email')
    const templates=await g.lookup(g.stdlib,'template')
    const build=(op,args)=>callId(g,op,args,{scope:templates})
    const constant=value=>build('literal',{value})
    const extra=await g.named({email:textType,topic:topics,detail:textType})
    const next=await g.named({fields:extra,requires:extra})
    const table=await g.store.make([[next,prior]])
    const program=await build('call',{fn:await g.lookup(await g.lookup(g.stdlib,'lens'),'select'),
      args:await build('field',{key:await g.symbol('term'),value:await build('input',{key:await g.symbol('values')}),
        base:await build('field',{key:await g.symbol('scope'),value:await constant(table),base:await g.lookup(templates,'empty')})})})
    const answersFor=async raw=>g.form(new TextEncoder().encode(raw))
    const resumed=await formCall('resume',{query,fields:await answersFor('topic=a&topic=b'),prior:g.empty,program})
    assert.equal(await g.lookup(resumed,'query'),next)
    assert.equal((await g.decodeValue(await g.lookup(resumed,'controls'))).length,2)
    const finish={query,prior,complete:await constant(next),incomplete:await constant(query)}
    assert.equal(await formCall('run',{...finish,fields:await answersFor('email=')}),query)
    assert.equal(await formCall('run',{...finish,fields:await answersFor('email=a%40example.org')}),next)
    // A dependent pair inside a list. Its second child changes shape
    // according to the first answer and contains a tagged alternative.
    {
      const io=await g.lookup(g.stdlib,'io')
      const make=(op,args)=>callId(g,op,args,{scope:io})
      const product=await make('product',{first:textType,second:textType})
      const sum=await make('sum',{left:textType,right:product})
      const mode=await callId(g,'string',{value:await g.symbol('work')},{scope:await g.lookup(g.stdlib,'data')})
      const sigma=await make('sigma',{first:textType,cases:await g.store.make([[sum,mode]])})
      const result=await make('list',{element:sigma})
      const fields=await g.named({contacts:result})
      const query=await g.named({fields,requires:fields})
      const raw='contacts.0.first=work&contacts.0.second.side=right'
      const answers=await answersFor(raw)
      const changed=await formCall('resume',{query,fields:answers,prior:g.empty,program:await constant(query)})
      const nodes=await g.decodeValue(await g.lookup(changed,'controls'))
      assert.deepEqual(nodes.map(n=>n.fields.children[0].fields.value).sort(),[
        'contacts.0.first','contacts.0.second.side','contacts.0.second.value.first','contacts.0.second.value.second'])
      const check=async input=>formCall('supply',{query,fields:await answersFor(input),prior:g.empty})
      const full=raw+'&contacts.0.second.value.first=A&contacts.0.second.value.second=B'
      const report=await check(full)
      assert.equal(await g.lookup(report,'invalid'),g.empty)
      assert.equal(await g.lookup(report,'missing'),g.empty)
      const value=await g.lookup(await g.lookup(report,'values'),'contacts')
      assert.equal(await make('check',{result,value}),value)
      for (const bad of [raw,full.replace('work','home'),full.replace('right','left'),full+'&contacts.0.first=work'])
        assert.notEqual(await g.lookup(await check(bad),'invalid'),g.empty)

      // An unanswered entry does not block its independent neighbour.
      const flag=await g.lookup(await g.lookup(g.stdlib,'bool'),'type')
      const item=await make('product',{first:textType,second:flag})
      const both=await g.named({note:textType,rows:await make('list',{element:item})})
      const slots=await g.record(await g.symbol('home'),await g.symbol('work'))
      const table=await g.named({fields:both,requires:both,items:await g.named({rows:slots})})
      const partial=await formCall('supply',{query:table,prior:g.empty,fields:await answersFor('note=ready')})
      const priorValues=await g.lookup(partial,'values')
      assert.equal(await g.decodeValue(await g.lookup(priorValues,'note')),'ready')
      assert.equal((await g.decodeValue(await formCall('controls',{query:table,values:priorValues}))).length,4)
      const filled=await formCall('supply',{query:table,prior:priorValues,
        fields:await answersFor('rows.work.second=true&rows.home.second=false&rows.home.first=A&rows.work.first=B')})
      assert.equal(await g.lookup(filled,'missing'),g.empty)
      assert.equal(await g.lookup(filled,'invalid'),g.empty)
    }
    const bodyField=await g.bytes(new TextEncoder().encode('email=a%40example.org'))
    await assert.rejects(g.call('submit',{query,body:bodyField},grants),/No handler/)
    const now = Number(await g.readText(await callId(g,'clock',{},grants)))
    assert.ok(now>0 && now<=Date.now())
    assert.equal((await g.octets(await callId(g,'random',{},grants))).length,32)
    assert.deepEqual(await g.octets(await callId(g,'sha256',body,grants)),
      new Uint8Array(await crypto.subtle.digest('SHA-256',await g.octets(body))))
    assert.equal(await callId(g,'receive',input,grants),body)
    assert.equal(await g.lookup(await g.call('send',input,grants),'body'),body)
    assert.equal(await g.lookup(await g.call('observe',input,grants),'domain'),domain)
    const stale = {scope:runtime,handlers:await g.headGrant(branch,{write:true})}
    await g.call('head.read',{},stale)
    await edit('set',site)
    await assert.rejects(g.call('head.compareExchange',g.empty,stale),/Head changed/)
    assert.equal(await g.store.head(branch),firstRoot)
    await assert.rejects(g.call('head.compareExchange',g.empty,
      {scope:runtime,handlers:await g.headGrant(branch)}),/No handler/)
    const schedule = await g.lookup(g.stdlib,'webTicks')
    const cron = await g.readText(await g.lookup(runtime,'branch'))
    assert.equal(await callId(g,'install',{schedule},{scope:runtime,
      handlers:await g.headGrant(cron,{write:true})}),schedule)
    assert.equal(await g.store.head(cron),schedule)
    const scope = await g.lookup(g.stdlib,'session')
    const revision = await g.symbol('revision-1'), fresh = await g.symbol('session-1')
    const waiting = await g.named({created:await g.symbol('1000'),revision,domain,user:body})
    const attached = await g.call('attach',{stack:g.empty,fresh,waiting,session:g.empty},{scope})
    const stack = await g.lookup(attached,'after')
    const clock = await g.symbol('clock.within')
    const live = (accepted,version=revision)=>callId(g,'httpLive',{stack,revision:version},{
      handlers:new Map([[clock,async (args,config)=>{
        assert.equal(await g.readText(await g.lookup(args,'created')),'1000')
        assert.equal(await g.readText(await g.at(config,2)),'3600')
        return accepted ? await g.index(1) : undefined
      }]])
    })
    assert.equal(await live(true),stack)
    assert.equal(await live(false),input.stack)
    assert.equal(await live(true,g.empty),input.stack)
    const other=await load({bytes:readFileSync(new URL('../dist/graphlang.wasm',import.meta.url)),name:storeDir+'/other'})
    try {
      const local=await g.symbol('session-local'), pinned=await g.symbol('instance-local')
      const mixed=await g.named({nested:await g.named({local}),body})
      const modality=await g.lookup(g.stdlib,'modality')
      const privateMode=await g.lookup(modality,'private')
      const annotated=await callId(g,'annotate',{value:mixed,mode:privateMode},{scope:modality})
      assert.equal(await g.lookup(annotated,'modality'),privateMode)
      assert.equal(await g.lookup(annotated,'body'),body)
      await assert.rejects(other.adopt(g,await g.named({page:annotated})),/modality/)
      await g.store.save(annotated)
      const transient=await g.named({modality:await g.lookup(modality,'session'),body})
      await assert.rejects(g.store.save(transient),/modality/)
      const permitted=await g.named({modality:await g.named({transfer:await g.index(1)}),body})
      assert.equal(await other.adopt(g,permitted),permitted)
      const child=await g.named({local,modality:await g.lookup(modality,'public')})
      const parent=await g.named({inner:await g.named({child})})
      const roots=await g.confine(parent,{session:true})
      const [[left,original]]=await Array.fromAsync(g.store.rows(roots))
      assert.equal(original,parent)
      assert.equal(await g.lookup(left,'modality'),await g.lookup(modality,'session'))
      assert.equal(await g.lookup(left,'inner'),await g.lookup(parent,'inner'))
      await assert.rejects(other.adopt(g,local),/modality/)
      await assert.rejects(other.adopt(g,child),/modality/)
      await assert.rejects(other.adopt(g,await g.named({alias:local})),/modality/)
      const sibling=await g.named({inner:body})
      assert.equal(await other.adopt(g,sibling),sibling)
      assert.equal(await g.store.head('graphlang.private'),undefined)
      assert.equal(await g.lookup(await g.lookup(mixed,'nested'),'local'),local)
      await assert.rejects(other.adopt(g,mixed),/modality/)
      await assert.rejects(g.store.save(mixed),/modality/)
      await assert.rejects(g.store.publish('escape',undefined,mixed),/modality/)
      assert.equal(await g.store.head('escape'),undefined)
      await g.confine(await g.named({record:await g.named({pinned})}))
      assert.ok(await g.store.head('graphlang.private'))
      await assert.rejects(other.adopt(g,pinned),/modality/)
      await assert.rejects(other.adopt(g,await g.store.make([[body,pinned]])),/modality/)
      await assert.rejects(other.adopt(g,mixed),/modality/)
      assert.equal(await other.adopt(g,body),body)
    } finally { await other.close() }
  } finally {
    await g.close()
    rmSync(storeDir,{recursive:true,force:true})
  }
  const {execFileSync,spawn} = await import('node:child_process')
  const {fileURLToPath} = await import('node:url')
  const {once} = await import('node:events')
  const {createSocket} = await import('node:dgram')
  const {request} = await import('node:http')
  const {createInterface} = await import('node:readline')
  const exe = fileURLToPath(new URL('../../formal/.lake/build/bin/graphlang',import.meta.url))
  const cwd = mkdtempSync(tmpdir()+'/graphlang-http-')
  const cli = (...lines)=>execFileSync(exe,['--batch','.graphlang'],{
    input:lines.join('\n')+'\n',cwd,encoding:'utf8'
  }).split('\n.\n').slice(0,-1)
  const udp = createSocket('udp4')
  let server,ws
  const timeout = setTimeout(()=>{server?.kill(); throw Error('HTTP test timed out')},240000)
  try {
    const [key,val,hidden,secret,perm,query,z] = cli('symbol greeting','symbol <A&B>',
      'symbol hidden','symbol PRIVATE','symbol permissions','symbol query','make')
    const [deny,target] = cli('make '+z+' '+query,'make '+secret+' '+perm)
    const [scope] = cli(`make ${val} ${key} ${secret} ${hidden} ${deny} ${target}`)
    const [bob] = cli('auth register bob another-long-password')
    const bootstrap = ()=>execFileSync(exe,['--create-superuser'],{
      cwd,encoding:'utf8',stdio:['ignore','pipe','pipe']
    })
    const log = bootstrap()
    const credentials = ()=>readFileSync(cwd+'/.env','utf8')
    assert.equal(statSync(cwd+'/.env').mode & 0o777,0o600)
    const env = Object.fromEntries(credentials().trim().split('\n').map(line=>line.split('=')))
    assert.deepEqual(Object.keys(env).sort(),['GRAPHLANG_ADMIN_PASSWORD','GRAPHLANG_ADMIN_USER'])
    cli('domain set 127.0.0.1 index '+scope,'domain set OTHER.test webEcho','cron install webTicks')
    const alice = {username:env.GRAPHLANG_ADMIN_USER,password:env.GRAPHLANG_ADMIN_PASSWORD}
    assert.ok(alice.password.length>=32 && !log.includes(alice.password))
    assert.throws(bootstrap)
    assert.ok(credentials().includes(alice.password))
    assert.match(cli('domain list')[0],/other\.test /)
    let signupHandler
    const {writeFileSync,mkdirSync,symlinkSync}=await import('node:fs')
    {
      const bytes=readFileSync(new URL('../dist/graphlang.wasm',import.meta.url))
      const siteGraph=await load({bytes,name:cwd+'/site'})
      const {store,stdlib,symbol,lookup,named,record}=siteGraph
      const data=await lookup(stdlib,'data')
      const str=await lookup(await lookup(stdlib,'string'),'type')
      const seq=await lookup(await lookup(stdlib,'list'),'type')
      const family=await lookup(data,'namedType')
      const typed=(kind,value)=>store.make([[kind,value]])
      const string=async value=>typed(str,await symbol(value))
      const list=async (...items)=>typed(seq,await record(...items))
      const ctor=async (name,fields)=>typed(await typed(family,await symbol(name)),await named(fields))
      const attr=async (name,value)=>ctor('Attribute.mk',{name:await string(name),
        value:value===undefined ? await ctor('Option.none',{}) : await ctor('Option.some',{val:await string(value)})})
      const element=async (name,attrs,...children)=>ctor('Html.Node.element',{
        name:await string(name),attributes:await list(...attrs),children:await list(...children)})
      const textNode=await ctor('Html.Node.text',{value:await string('Hello <reader> & λ')})
      const title=await element('h1',[await attr('title','"Hello"')],textNode)
      const link=await element('link',[await attr('rel','stylesheet'),await attr('href','/style.css')])
      const doc=await list(await ctor('Html.Node.doctype',{value:await string(' html')}),
        await element('html',[],await element('head',[],link),
          await element('body',[],title,await element('input',[await attr('disabled')]),title)))
      const decoded=await siteGraph.decodeValue(doc)
      const children=decoded[1].fields.children[1].fields.children
      assert.equal(children[0],children[2])
      assert.equal(children[0].fields.children[0].fields.value,'Hello <reader> & λ')
      const scopeTemplate=await lookup(stdlib,'template')
      const template=async (op,args)=>(await siteGraph.call(op,args,{scope:scopeTemplate})).cid
      const paragraph=await list(...Array(50).fill(textNode))
      const large=await list(...Array(20).fill(paragraph))
      const decl=async (property,value)=>ctor('CSS.declaration',{property:await string(property),value:await string(value)})
      const style=await list(await decl('color','tomato'),await ctor('CSS.rule',{
        selector:await string('&:hover'),children:await list(await decl('color','navy'))}),
        await ctor('CSS.media',{query:await string('(max-width: 600px)'),children:await list(await decl('display','block'))}))
      const on=async (name,handler)=>ctor('DOM.prevent',{name:await string(name),handler:await string(handler)})
      const ui=async (name,ref,event,label)=>ctor('Html.Node.element',{
        name:await string(name),attributes:await list(await attr('class','base')),ref:await string(ref),
        style,events:await list(event),children:await list(await ctor('Html.Node.text',{value:await string(label)}))})
      const controls=await list(await element('html',[],await element('head',[]),await element('body',[],
        await ui('button','first',await on('click','select'),'Select'),
        await ui('button','second',await on('click','reset'),'Reset'),
        await ui('output','result',await on('state','paint'),'Ready'))))
      const field=async (key,value)=>template('field',{base:await lookup(scopeTemplate,'empty'),key:await symbol(key),value})
      const input=async key=>template('input',{key:await symbol(key)})
      const select=await field('state',await input('target'))
      const reset=await template('literal',{value:await named({state:await symbol('Ready')})})
      const paint=await field('patch',await field('result',await field('text',await input('state'))))
      const client=await named({select,reset,paint,unreferenced:await symbol('SECRET')})
      const styled=await list(await ctor('Html.Node.element',{name:await string('p'),style,attributes:await list(),children:await list(textNode)}))
      const routes=await named({
        '/interactive/':await named({body:controls,client}),
        '/swapped/':await named({body:controls,client:await named({select:reset,reset:select,paint})}),
        '/styled/':await named({body:styled}),
        '/graphlang-wasm.mjs':await named({asset:await symbol('/graphlang-wasm.mjs'),type:await symbol('text/javascript')}),
        '/graphlang.wasm':await named({asset:await symbol('/graphlang.wasm'),type:await symbol('application/wasm')}),
        '/':await named({body:doc}),
        '/news':await named({body:large}),
        '/invalid':await named({body:await list(await element('img onload',[]))}),
        '/style.css':await named({asset:await symbol('/style.css'),type:await symbol('text/css')}),
        '/font.woff2':await named({asset:await symbol('/font.woff2'),type:await symbol('font/woff2')}),
        '/image.png':await named({asset:await symbol('/image.png'),type:await symbol('image/png')}),
        '/bad':await named({asset:await symbol('/../private')}),
        '/outside':await named({asset:await symbol('/outside')}),
        '/plain':await named({type:await symbol('text/plain'),body:await list(await string('a'),await string('&b'))})
      })
      let args=await lookup(scopeTemplate,'empty')
      for (const [key,value] of [
        ['scope',await template('literal',{value:routes})],
        ['term',await template('input',{key:await symbol('path')})]
      ]) args=await template('field',{base:args,key:await symbol(key),value})
      const handler=await template('call',{fn:await lookup(await lookup(stdlib,'lens'),'select'),args})
      const install=async handler=>{
        const ids=new Map(), lines=[]
        async function visit(h) {
          if (ids.has(h)) return ids.get(h)
          const rows=[]
          for await (const [v,k] of store.rows(h)) rows.push(await visit(v)+':'+await visit(k))
          ids.set(h,lines.length)
          lines.push(rows.join(' ') || '-')
          return ids.get(h)
        }
        await visit(handler)
        const [id]=cli('put '+lines.join(';'))
        assert.equal(id,handler)
      }
      const register=async (host,handler)=>{
        await install(handler)
        cli('domain set '+host+' '+handler)
      }
      // The native worker join must retain the result, including shared
      // children, after its private staging stores have disappeared.
      {
        const literal=value=>template('literal',{value})
        const part=await literal(title)
        const [[,collector]]=await Array.fromAsync(store.rows(part))
        const slots=[part,await literal(link),part,await literal(textNode),part]
        const plan=await store.make(await Promise.all(slots.map(async (v,i)=>[v,await literal(await siteGraph.index(i))])))
        const fn=await store.make([[await record(plan),collector]])
        const request=await store.make([[siteGraph.empty,fn]])
        await install(request)
        const expected=await record(title,link,title,textNode,title)
        const [event]=cli('first '+request)
        assert.deepEqual(cli('lookup '+event+' '+siteGraph.empty),[expected])
        assert.deepEqual(cli('lookup '+expected+' '+await siteGraph.index(4)),[title])
      }
      await register('page.test',handler)
      // Only the typed source and a program are installed. The standalone
      // exporter evaluates the lens after this WASM instance closes.
      const htmlLens=await lookup(await lookup(stdlib,'formats'),'html')
      const source=await string("<p title='{{name}}'>Hello λ</p>")
      const body=await template('call',{fn:await lookup(htmlLens,'get'),
        args:await template('literal',{value:await named({source})})})
      await register('source.test',await field('body',body))
      {
        const runtime=await lookup(stdlib,'runtime')
        const using=async (scope,op,args)=>template('call',{fn:await lookup(scope,op),args})
        const literal=value=>template('literal',{value})
        const input=async key=>template('input',{key:await symbol(key)})
        const fields=async obj=>{
          let base=await lookup(scopeTemplate,'empty')
          for(const [key,value] of Object.entries(obj)) base=await template('field',{key:await symbol(key),value,base})
          return base
        }
        const byKey=async (scope,term)=>using(await lookup(stdlib,'lens'),'select',await fields({scope:await literal(scope),term}))
        const query=await named({name:await symbol('signup'),requires:await named({email:str}),
          fields:await named({email:str,blank:str,topic:await lookup(await lookup(stdlib,'forms'),'strings')})})
        const status=await using(runtime,'submit',await fields({query:await literal(query),body:await input('body')}))
        const statuses=await named({'200':(await siteGraph.call('redirect',{location:await symbol('/thanks')},{scope:runtime})).cid,
          '422':await named({status:await symbol('422')}),'413':await named({status:await symbol('413')}),'429':await named({status:await symbol('429')})})
        const post=await byKey(statuses,status)
        const packet=await fields({packet:status})
        const upgrade=await literal(await named({status:await symbol('101'),format:await symbol('graph')}))
        const publicRead=await using(runtime,'head.read',await lookup(scopeTemplate,'empty'))
        const publicPage=await fields({cache:await literal(await symbol('public')),body:await using(await lookup(stdlib,'lens'),'select',await fields({
          scope:publicRead,term:await literal(await symbol('current'))}))})
        const methods=await named({GET:publicPage,POST:post,BINARY:packet,UPGRADE:upgrade})
        const handler=await template('apply',{fn:await byKey(methods,await input('method')),
          args:await fields({body:await input('body')})})
        await register('signup.test',handler)
        signupHandler=handler
      }
      await siteGraph.close()
    }
    const publicDir=cwd+'/public'
    const files=publicDir+'/page.test'
    mkdirSync(files,{recursive:true})
    const stylesheet='h1 { color: green }'
    writeFileSync(files+'/style.css',stylesheet)
    writeFileSync(files+'/font.woff2',Buffer.from([0,1,2,255]))
    writeFileSync(files+'/image.png',Buffer.from([137,80,78,71]))
    writeFileSync(publicDir+'/private','PRIVATE')
    symlinkSync(publicDir+'/private',files+'/outside')
    const envSite={...process.env,GRAPHLANG_PUBLIC:publicDir}
    const build=()=>execFileSync(exe,['--export-site','page.test','built','/','/news','/style.css','/font.woff2','/image.png','/plain'],
      {cwd,env:envSite,stdio:'pipe'})
    build()
    execFileSync(exe,['--export-site','source.test','parsed','/'],{cwd})
    assert.match(readFileSync(cwd+'/parsed/index.html','utf8'),/<p title="{{name}}">Hello λ<\/p>/)
    assert.throws(build)
    const html=readFileSync(cwd+'/built/index.html','utf8')
    assert.match(html,/^<!DOCTYPE html><html>/)
    assert.match(html,/<h1 title="&quot;Hello&quot;">Hello &lt;reader&gt; &amp; λ<\/h1><input disabled>/)
    assert.equal(readFileSync(cwd+'/built/plain','utf8'),'a&b')
    assert.equal(readFileSync(cwd+'/built/style.css','utf8'),stylesheet)
    const {mountDOM}=await import('../dist/graphlang-wasm.mjs')
    execFileSync(exe,['--export-site','page.test','ui','/interactive/','/swapped/','/styled/'],{cwd})
    const readExport=path=>readFileSync(cwd+'/ui/'+path+'/index.html','utf8')
    for (const path of ['interactive','swapped']) {
      const html=readExport(path)
      const pack=Buffer.from(html.match(/data-gl-dom="([^"]+)"/)[1],'base64')
      const nodes=['first','second','result'].map(glRef=>Object.assign(new EventTarget(),{
        localName:'button',dataset:{glRef},attributes:[],childElementCount:0,textContent:'Ready'
      }))
      const errors=[]
      const dom=await mountDOM({querySelectorAll:()=>nodes,contains:n=>nodes.includes(n)},pack,{bytes:readFileSync(new URL('../dist/graphlang.wasm',import.meta.url)),onError:e=>errors.push(e)})
      try {
        const {graph,dom:module,catalog,imports,handlers}=dom
        const node=await graph.lookup(module,'result')
        const read=async()=>graph.call('resolve',{scope:catalog,imports,node},{scope:imports,handlers})
        assert.equal(await graph.readText(await graph.lookup(await read(),'text')),'Ready')
        for(const node of nodes.slice(0,2)) {
          assert.equal(node.dispatchEvent(new Event('click',{cancelable:true})),false)
          await dom.flush()
          if (errors.length) throw errors[0]
          const expected=(path==='interactive')===(node===nodes[0]) ? node.dataset.glRef : 'Ready'
          assert.equal(nodes[2].textContent,expected)
          assert.equal(await graph.readText(await graph.lookup(await read(),'text')),expected)
        }
      } finally { await dom.close() }
    }
    assert.doesNotMatch(readExport('styled'),/script|graphlang-wasm/)
    const exported=readExport('interactive')
    const cssFile=exported.match(/href="\/(gl-[a-f0-9]+\.css)"/)[1]
    const css=readFileSync(cwd+'/ui/'+cssFile,'utf8')
    assert.equal(exported.match(/class="base gl-/g).length,3)
    assert.equal(css.match(/color:tomato/g).length,1)
    assert.match(css,/:hover\{color:navy;/)
    assert.match(css,/@media \(max-width: 600px\)/)
    assert.deepEqual(readFileSync(cwd+'/ui/graphlang.wasm'),readFileSync(new URL('../dist/graphlang.wasm',import.meta.url)))
    server = spawn(exe,['--http','127.0.0.1','0','--udp','127.0.0.1','0','stun'],
      {cwd,env:envSite,stdio:['ignore','pipe','inherit']})
    let host,port
    for await (const line of createInterface({input:server.stdout})) {
      if (line.startsWith('HTTP ')) host = line.slice(5)
      else port = Number(line.split(':')[1])
      if (host && port) break
    }
    assert.ok(host && port)
    const base = 'http://'+host
    const post = (path,fields,cookie='',origin=base)=>fetch(base+path,{
      method:'POST',body:new URLSearchParams(fields),headers:{cookie,origin},redirect:'manual'
    })
    ws = new WebSocket('ws://'+host+'/ws')
    ws.binaryType = 'arraybuffer'
    await once(ws,'open')
    const stun = once(udp,'message')
    udp.send(Buffer.from('000100002112a442b7e7a701bc34d686fa87dfae','hex'),port,'127.0.0.1')
    const page = fetch(base+'/')
    ws.send('hello λ')
    assert.equal((await once(ws,'message'))[0].data,'hello λ')
    ws.send(Uint8Array.of(0,1,2,255))
    assert.equal(Buffer.from((await once(ws,'message'))[0].data).toString('hex'),'000102ff')
    const shell = await (await page).text()
    assert.match(shell,/graphlang-wasm.mjs/)
    assert.doesNotMatch(shell,/Your site is online|greeting/)
    assert.equal((await stun)[0].toString('hex').slice(0,40),'0101000c2112a442b7e7a701bc34d686fa87dfae')
    ws.close()
    assert.equal((await once(ws,'close'))[0].code,1000)
    assert.equal((await fetch(base+'/missing')).status,404)
    const siteGet=async (path,method='GET',headers={})=>{
      const req=request(base+path,{method,headers:{host:'page.test',...headers}})
      const waiting=once(req,'response')
      req.end()
      const [res]=await waiting
      return {status:res.statusCode,headers:res.headers,body:Buffer.concat(await Array.fromAsync(res))}
    }
    const parsed=await siteGet('/','GET',{host:'source.test'})
    assert.equal(parsed.status,200)
    assert.equal(parsed.body.toString(),readFileSync(cwd+'/parsed/index.html','utf8'))
    const interactive=await siteGet('/interactive/')
    const {createHash}=await import('node:crypto')
    const hash=createHash('sha256').update(css).digest('base64')
    assert.ok(interactive.headers['content-security-policy'].includes("'sha256-"+hash+"'"))
    assert.ok(interactive.body.toString().includes('<style>'+css+'</style>'))
    assert.ok(interactive.body.toString().includes('data-gl-dom='))
    const pageReply=await siteGet('/')
    assert.equal(pageReply.status,200)
    assert.equal(pageReply.body.toString(),html)
    const news=await siteGet('/news')
    assert.equal(news.body.toString(),'Hello &lt;reader&gt; &amp; λ'.repeat(1000))
    assert.deepEqual(news.body,readFileSync(cwd+'/built/news/index.html'))
    assert.equal((await siteGet('/invalid')).status,500)
    assert.equal(pageReply.headers['transfer-encoding'],'chunked')
    assert.equal(pageReply.headers['cache-control'],'no-store')
    for (const directive of ['style','img','font','script'])
      assert.ok(pageReply.headers['content-security-policy'].includes(directive+"-src 'self'"))
    assert.equal((await siteGet('/','HEAD')).body.length,0)
    for (const [path,type] of [['style.css','text/css'],['font.woff2','font/woff2'],['image.png','image/png']]) {
      const asset=await siteGet('/'+path)
      assert.equal(asset.headers['content-type'],type)
      assert.equal(asset.headers['accept-ranges'],'bytes')
      assert.deepEqual(asset.body,readFileSync(cwd+'/built/'+path))
      assert.equal((await siteGet('/'+path,'GET',{'if-none-match':asset.headers.etag})).status,304)
    }
    // Cached asset HTTP Range support (RFC 9110: prefix, suffix, open-ended, 416, If-Range).
    {
      const fullCss=readFileSync(cwd+'/built/style.css')
      const r1=await siteGet('/style.css','GET',{range:'bytes=0-5'})
      assert.equal(r1.status,206)
      assert.equal(r1.headers['content-range'],`bytes 0-5/${fullCss.length}`)
      assert.deepEqual(r1.body,fullCss.subarray(0,6))
      const r2=await siteGet('/style.css','GET',{range:'bytes=-6'})
      assert.equal(r2.status,206)
      assert.deepEqual(r2.body,fullCss.subarray(fullCss.length-6))
      const r3=await siteGet('/style.css','GET',{range:'bytes=5-'})
      assert.equal(r3.status,206)
      assert.deepEqual(r3.body,fullCss.subarray(5))
      const r4=await siteGet('/style.css','GET',{range:'bytes=99999-'})
      assert.equal(r4.status,416)
      assert.equal(r4.headers['content-range'],`bytes */${fullCss.length}`)
      assert.equal(r4.body.length,0)
      const r5=await siteGet('/style.css','GET',{range:'bytes=0-5','if-range':'"stale-etag"'})
      assert.equal(r5.status,200)
      assert.deepEqual(r5.body,fullCss)
    }
    for (const path of ['/bad','/outside','/missing']) assert.equal((await siteGet(path)).status,404)
    const wasm=await fetch(base+'/graphlang.wasm')
    const bytes=await wasm.arrayBuffer()
    assert.equal(wasm.headers.get('cache-control'),'private, no-cache')
    assert.equal(wasm.headers.get('accept-ranges'),'bytes')
    const unchanged=await fetch(base+'/graphlang.wasm',{headers:{'if-none-match':wasm.headers.get('etag')}})
    assert.equal(unchanged.status,304)
    assert.equal((await unchanged.arrayBuffer()).byteLength,0)
    const diskWasm=readFileSync(new URL('../dist/graphlang.wasm',import.meta.url))
    assert.deepEqual(Buffer.from(bytes),diskWasm)
    // Large (>4 MiB) uncached file streaming via preadSlice + HTTP Range.
    {
      const off=Math.min(4500000,diskWasm.length-64)
      const partial=await fetch(base+'/graphlang.wasm',{headers:{range:`bytes=${off}-${off+63}`}})
      assert.equal(partial.status,206)
      assert.equal(partial.headers.get('content-range'),`bytes ${off}-${off+63}/${diskWasm.length}`)
      assert.deepEqual(Buffer.from(await partial.arrayBuffer()),diskWasm.subarray(off,off+64))
      const tail=await fetch(base+'/graphlang.wasm',{headers:{range:'bytes=-32'}})
      assert.equal(tail.status,206)
      assert.deepEqual(Buffer.from(await tail.arrayBuffer()),diskWasm.subarray(diskWasm.length-32))
      const oob=await fetch(base+'/graphlang.wasm',{headers:{range:`bytes=${diskWasm.length}-`}})
      assert.equal(oob.status,416)
    }
    assert.match(await (await fetch(base+'/graphlang-wasm.mjs')).text(),/export async function webPage/)
    assert.match(await webPage(new URL(base+'/'),{bytes}),/Your site is online/)
    assert.equal((await fetch(base+'/demo')).status,404)
    const client=await load({bytes,name:cwd+'/client'})
    const sent=[], replies=[], blocked=Promise.withResolvers(), release=Promise.withResolvers()
    const errors=[]
    const mux=graphSocket(client,new URL(base+'/_admin'),()=>{blocked.resolve(); return release.promise},{
      onError:error=>errors.push(error),
      Socket:class extends WebSocket {
        constructor(url) {
          super(url)
          this.addEventListener('message',e=>replies.push(new Uint8Array(e.data)))
        }
        send(data) {
          sent.push(data)
          // Try to reuse the other stream's root 0 without a definition.
          super.send(data[0]===3 && data[1]===1 ? Uint8Array.of(3,1,2,0,0) : data)
        }
      }
    })
    try {
      const root=await client.call('webRequest',{q:await client.symbol('greeting')})
      const slow=assert.rejects(mux.send(root),/cancelled/)
      await blocked.promise
      const models=[]
      const fast=mux.open(model=>models.push(model))
      await fast.send(root)
      await fast.send(root)
      assert.ok(models.length>=2)
      const requests=sent.filter(f=>f[0]===2 && f[1]===1)
      assert.equal(requests.length,2)
      assert.ok(requests[1].length<requests[0].length)
      assert.equal(requests[1][3],0)
      const responses=replies.filter(f=>f[0]===2 && f[1]===2)
      assert.ok(responses[1].length<responses[0].length)
      assert.ok(!sent.some(f=>f[0]===1 && f[1]===4))
      mux.cancel()
      await slow
      release.resolve()
      const symbols=await Promise.all(Array.from({length:190},(_,i)=>client.symbol('pad'+i)))
      const pad=await client.store.make(symbols.flatMap(v=>symbols.map(k=>[v,k])))
      const rows=await Array.fromAsync(client.store.rows(root.cid ?? root))
      await fast.send(await client.store.make([...rows,[pad,await client.symbol('padding')]]))
      assert.ok(sent.filter(f=>f[1]===9).length>=4)
      const invalid=mux.open(()=>assert.fail('accepted a foreign stream reference'))
      await assert.rejects(invalid.send(root),/stream rejected/)
      assert.equal(errors.length,1)
      await fast.send(root)
      fast.cancel()
    } finally { release.resolve(); mux.close(); await client.close() }
    const other = request(base+'/',{method:'POST',headers:{host:'Other.Test','content-length':4}})
    const response = once(other,'response')
    other.end('echo')
    const [reply] = await response
    assert.equal(reply.statusCode,200)
    assert.equal(Buffer.concat(await Array.fromAsync(reply)).toString(),'echo')
    const login = '/_admin/login'
    const loginPage = await fetch(base+'/_admin')
    assert.equal(loginPage.headers.get('referrer-policy'),'same-origin')
    await loginPage.text()
    assert.equal((await post(login,alice,'','null')).status,403)
    assert.equal((await post(login,alice,'','http://other.test')).status,403)
    assert.equal((await post(login,{...alice,password:'wrong'})).status,403)
    assert.equal((await post(login,{username:'bob',password:'another-long-password'})).status,403)
    // A domain registered after bootstrap has no directory app or memberships.
    cli('domain set second.test index')
    const body = new URLSearchParams(alice).toString()
    const alternate = request(base+login,{method:'POST',headers:{
      host:'second.test',origin:'http://second.test','content-length':Buffer.byteLength(body),
      'content-type':'application/x-www-form-urlencoded'
    }})
    const alternateResponse = once(alternate,'response')
    alternate.end(body)
    const [otherLogin] = await alternateResponse
    assert.equal(otherLogin.statusCode,303)
    otherLogin.resume()
    const signed = await post(login,alice)
    assert.equal(signed.status,303)
    const cookie = signed.headers.get('set-cookie').split(';')[0]
    let wire
    const admin = (q,ticket=cookie)=>webPage(new URL(base+'/_admin?q='+q),{bytes,
      Socket:class extends WebSocket {
        constructor(url) {
          super(url,{headers:{cookie:ticket,origin:base}})
          this.addEventListener('message',e=>{wire=new Uint8Array(e.data)})
        }
      }
    })
    const dashboard = await admin('')
    assert.match(dashboard,/href="\/_admin\/graph"/)
    const editorPath='/_admin/graph'
    assert.equal((await fetch(base+editorPath)).status,403)
    {
      let version=''
      const workspace=async fields=>{
        const response=fields?await post(editorPath,{version,...fields},cookie):
          await fetch(base+editorPath,{headers:{cookie}})
        assert.equal(response.status,200)
        const html=await response.text()
        version=html.match(/name="version" value="([^"]+)"/)?.[1] ?? version
        return html
      }
      await workspace()
      const first=version
      const create=(kind,key,args)=>workspace({op:'create',kind,key,...args})
      const directory=(html,name)=>html.split('<strong>'+name+'</strong>')[1].match(/name="dir" value="([^"]+)"><button>Open/)[1]
      await create('Data','42',{type:'Text',source:'A <b>'})
      assert.match(await workspace({op:'save',key:'42',kind:'Data',type:'Text',source:'bad',version:first}),/workspace changed/)
      await create('Data','Other',{type:'Integer',source:'42'})
      const match=await workspace({q:'42'})
      assert.match(match,/A &lt;b&gt;/)
      assert.doesNotMatch(match,/<strong>Other<\/strong>/)
      assert.match(await workspace({op:'settings',type:'Integer'}),/line muted/)
      await workspace({op:'settings',type:''})
      await create('Function','Shout',{operation:'Uppercase'})
      assert.match(await workspace({op:'run',function:'Shout'}),/A &lt;B&gt;/)
      await create('Type','Title',{base:'Text'})
      await create('Data','Label',{type:'Title',source:'First'})
      assert.match(await workspace({op:'save',kind:'Data',key:'Label',type:'Title',source:'Edited'}),/Edited/)
      const configured=await create('Variable','IDs',{type:'Integer',capability:'clock.unixMs'})
      assert.match(configured,/▶ Play/)
      assert.doesNotMatch(configured,/>Attach<|id="pairing"/)
      assert.match(await workspace({op:'attach',key:'IDs'}),/Select WebSocket/)
      const dir=directory(configured,'IDs')
      await workspace({op:'play'})
      const materialized=await workspace({dir})
      assert.match(materialized,/<strong>42<\/strong>/)
      assert.match(materialized,/<small>\d{13}<\/small>/)
      assert.doesNotMatch(materialized,/<strong>Other<\/strong>/)
      const prior=version
      await workspace({op:'play'})
      assert.equal(version,prior)
      const socketVar=await create('Variable','Inbox',{type:'Text',source:'Lab',capability:'WebSocket'})
      const target=directory(socketVar,'Inbox')
      assert.match(await workspace({op:'play'}),/No reply from a listener/)
      const attach=()=>workspace({op:'attach',key:'Inbox'})
      const granted=await attach()
      await workspace()
      assert.doesNotMatch(granted,/id="jwt"|name="publicKey"/)
      const code=granted.match(/id="pairing">([^<]+)<\/textarea>/)[1]
      const connect=token=>new WebSocket(base.replace('http:','ws:')+editorPath,{headers:{authorization:'Bearer '+token}})
      await once(connect(code+'x'),'error')
      const socket=connect(code)
      const [welcome]=await once(socket,'message')
      const {token:jwt,publicKey:pk}=JSON.parse(welcome.data)
      const {createPublicKey,verify}=await import('node:crypto')
      const publicKey=createPublicKey({key:{kty:'OKP',crv:'Ed25519',x:pk},format:'jwk'})
      const unpack=token=>{
        const [header,payload,signature]=token.split('.')
        assert.equal(verify(null,Buffer.from(header+'.'+payload),publicKey,Buffer.from(signature,'base64url')),true)
        return [header,payload].map(s=>JSON.parse(Buffer.from(s,'base64url')))
      }
      const [header,claims]=unpack(jwt)
      assert.equal(header.typ,'graph-listener+jwt')
      assert.equal(claims.aud,editorPath)
      socket.close()
      await once(socket,'close')
      await once(connect(code),'error')
      await once(connect(jwt+'x'),'error')
      const listener=connect(jwt)
      await once(listener,'open')
      try {
        const arriving=once(listener,'message')
        let finished=false
        const playing=workspace({op:'play'}).then(page=>{finished=true;return page})
        const [message]=await arriving
        const [kind,call]=unpack(message.data)
        assert.equal(kind.typ,'graph-message+jwt')
        assert.equal(call.sub,claims.sub)
        assert.equal(call.right,'Label')
        assert.equal(call.value,'Edited')
        assert.equal(call.type,'Title')
        assert.equal(finished,false)
        listener.send(JSON.stringify({id:call.id,value:'Accepted <response>'}))
        assert.match(await playing,/Saved/)
        const created=await workspace({dir:target})
        assert.match(created,/Accepted &lt;response&gt;/)
        const beforeReplay=version
        await workspace({op:'play'})
        assert.equal(version,beforeReplay)
      } finally {listener.close();await once(listener,'close')}
      await attach()
      await once(connect(jwt),'error')
      const browser=await workspace({op:'new',kind:'Variable'})
      assert.match(browser,/list="handlers"/)
      for (const name of ['clock.unixMs','random.bytes32','crypto.sha256','WebSocket','Function / Shout'])
        assert.ok(browser.includes('<option value="'+name+'">'),name)
      assert.match(browser,/Text → Text/)
      const capability='Function / Shout'
      assert.match(await create('Variable','Bad',{capability:'head.compareExchange'}),/Unknown handler/)
      await workspace({op:'settings',type:'Integer'})
      assert.match(await create('Variable','Bad',{capability}),/does not match the directory type/)
      await workspace({op:'settings',type:''})
      const output=directory(await create('Variable','Output',{capability}),'Output')
      assert.match(await workspace({op:'edit',key:'Output'}),/value="Function \/ Shout"/)
      const hashDir=directory(await create('Variable','Hash',{capability:'crypto.sha256',source:'Label'}),'Hash')
      const randomDir=directory(await create('Variable','Nonce',{capability:'random.bytes32',source:'Label'}),'Nonce')
      assert.match(await workspace({op:'play'}),/Saved/)
      const results=await workspace({dir:output})
      assert.match(results,/<small>EDITED<\/small>/)
      assert.doesNotMatch(results,/<strong>Other<\/strong>/)
      assert.ok((await workspace({dir:hashDir})).includes(createHash('sha256').update('Edited').digest('hex')))
      assert.match(await workspace({dir:randomDir}),/<small>[0-9a-f]{64}<\/small>/)
      await workspace({op:'save',kind:'Function',key:'Shout',operation:'Prefix',source:'New: '})
      await create('Data','Later',{type:'Text',source:'hello'})
      await workspace({op:'play'})
      const later=await workspace({dir:output})
      assert.match(later,/<small>EDITED<\/small>/)
      assert.match(later,/<small>New: hello<\/small>/)
      await workspace({op:'save',kind:'Data',key:'Shout',type:'Text',source:'removed'})
      const unchanged=version
      assert.match(await workspace({op:'play'}),/handler is missing/)
      assert.equal(version,unchanged)
    }
    assert.match(dashboard,/This session/)
    assert.match(dashboard,/<form method="post" action="\/_admin\/users\/add">/)
    assert.match(dashboard,/<label>Username<input name="username"/)
    assert.match(dashboard,/<label>Password<input [^>]*autocomplete="new-password"/)
    assert.match(dashboard,/formaction="\/_admin\/users\/revoke"/)
    assert.match(dashboard,/Visible terms<\/h2><pre[^>]*>greeting<\/pre>/)
    assert.doesNotMatch(dashboard,/hidden|PRIVATE/)
    const id = createHash('sha256').update(cookie.split('=')[1]).digest('hex')
    for (const label of ['Instance activity','Directory users','bob','directory.reset','other.test','Open WebSockets'])
      assert.ok(dashboard.includes(label),label)
    assert.ok(!dashboard.includes(alice.password))
    const otherTicket = otherLogin.headers['set-cookie'][0].split(';')[0]
    assert.ok(dashboard.includes(createHash('sha256').update(otherTicket.split('=')[1]).digest('hex')))
    assert.match(await admin('',otherTicket),/Sign in/)
    const refreshed=Promise.withResolvers()
    let matches=0
    const live=await webPage(new URL(base+'/_admin'),{bytes,
      Socket:class extends WebSocket {
        constructor(url) {super(url,{headers:{cookie,origin:base}})}
      },
      onError:refreshed.reject,
      render(html) {
        if (html.includes('&lt;A&amp;B&gt;') && ++matches===2) refreshed.resolve()
      }
    })
    const timer=setTimeout(()=>refreshed.reject(Error('Admin refresh timed out')),30000)
    try {
      await live.request(new URLSearchParams({q:'greeting'}))
      await refreshed.promise
    } finally {clearTimeout(timer); await live.close()}
    assert.doesNotMatch(await admin('hidden'),/PRIVATE/)
    const second = (await post(login,alice)).headers.get('set-cookie').split(';')[0]
    const secondId = createHash('sha256').update(second.split('=')[1]).digest('hex')
    assert.ok((await admin('')).includes(secondId))
    assert.equal((await post('/_admin/logout',{},cookie)).status,303)
    assert.match(await admin(''),/Sign in/)
    const remaining = await admin('',second)
    assert.ok(remaining.includes(secondId) && !remaining.includes(id))
    const manage = (op,fields,ticket)=>post('/_admin/users/'+op,fields,ticket)
    const [branch] = cli('symbol graphlang.directory')
    const before = cli('head '+branch)
    assert.ok((await manage('grant',{username:'missing'},second)).status>=400)
    assert.deepEqual(cli('head '+branch),before)
    assert.equal((await manage('grant',{username:'bob'},second)).status,303)
    const member = await post(login,{username:'bob',password:'another-long-password'})
    assert.equal(member.status,303)
    const headers = {cookie:member.headers.get('set-cookie').split(';')[0]}
    const personal = await admin('',headers.cookie)
    assert.equal((await post(editorPath,{op:'play'},headers.cookie)).status,403)
    assert.match(personal,/This session/)
    assert.doesNotMatch(personal,/Instance activity|Directory users|directory.reset/)
    assert.ok([403,404].includes((await manage('grant',{username:'bob'},headers.cookie)).status))
    // Inspect the actual transferred closure, independently of the rendered HTML.
    let offset=0
    const integer=()=>{
      let n=0, scale=1
      while (offset<wire.length) {
        const b=wire[offset++]
        n+=scale*(b%128)
        if (b<128) return n
        scale*=128
      }
      assert.fail('truncated frame')
    }
    assert.equal(integer(),1)
    assert.equal(integer(),2)
    assert.equal(integer(),wire.length-offset)
    const count=integer()
    const received=Array.from({length:count},()=>
      Array.from({length:integer()},()=>integer()+':'+integer()).join(' ') || '-').join('\n')
    assert.equal(integer(),count-1)
    assert.equal(offset,wire.length)
    const [model] = cli('put '+received.replaceAll('\n',';'))
    const fields = cli('rows '+model)[0].split('\n').map(row=>row.split(' ')[1])
    const allowed = cli(...['user','current','sessions','terms','domain','path','term','status'].map(k=>'symbol '+k))
    assert.deepEqual(fields.sort(),allowed.toSorted())
    assert.equal(cli('resolve '+model+' terms')[0],key)
    const memberId = createHash('sha256').update(headers.cookie.split('=')[1]).digest('hex')
    const [account,sid,hostName,path,status] = cli(...[bob,memberId,'127.0.0.1','/_admin','200'].map(v=>'symbol '+v))
    const values = [account,sid,sid,key,hostName,path,z,status]
    const [expected] = cli('make '+values.map((v,i)=>v+' '+allowed[i]).join(' '))
    assert.equal(model,expected)
    assert.equal(received,cli('get '+expected)[0].replaceAll(';','\n'))
    const aliceAgain = (await post(login,alice)).headers.get('set-cookie').split(';')[0]
    const aliceId = createHash('sha256').update(aliceAgain.split('=')[1]).digest('hex')
    assert.ok(!(await admin('',headers.cookie)).includes(aliceId))
    assert.ok((await admin('',aliceAgain)).includes(memberId))
    const memberGraph=await load({bytes,name:cwd+'/member'})
    let currentModel
    const session=graphSocket(memberGraph,new URL(base+'/_admin'),root=>{currentModel=root},{
      Socket:class extends WebSocket {
        constructor(url) { super(url,{headers:{...headers,origin:base}}) }
      }
    })
    try {
      const query=await memberGraph.call('webRequest',{})
      await session.send(query)
      assert.equal(await memberGraph.lookup(currentModel,'user'),await memberGraph.symbol(bob))
      assert.equal((await manage('revoke',{username:'bob'},aliceAgain)).status,303)
      await session.send(query)
      await assert.rejects(memberGraph.lookup(currentModel,'user'),/Missing binding/)
    } finally { session.close(); await memberGraph.close() }
    assert.match(await admin('',headers.cookie),/Sign in/)
    const signIn = async ()=>(await post(login,alice)).headers.get('set-cookie').split(';')[0]
    const carol = {username:'carol',password:'carol-password-1'}
    assert.equal((await manage('add',carol,await signIn())).status,303)
    carol.password = 'new-carol-password'
    assert.equal((await manage('reset',carol,await signIn())).status,303)
    assert.equal((await post(login,carol)).status,303)
    cli('domain set 127.0.0.1 '+signupHandler)
    {
      const [inbox,pathKey,addr,url,pub,old,newer,lib]=cli(...['web.data','path','127.0.0.1','/signup','web.public','Hello','Updated'].map(k=>'symbol '+k),'stdlib')
      const [log,head]=cli('make '+addr+' '+inbox+' '+url+' '+pathKey,'make '+addr+' '+pub)
      assert.equal(cli('publish '+head+' - '+old)[0],'+')
      const endpoint=base+'/signup'
      const first=await fetch(endpoint)
      assert.equal(await first.text(),'Hello')
      assert.equal(first.headers.get('cache-control'),'public, no-cache')
      const validate={headers:{'if-none-match':first.headers.get('etag')}}
      assert.equal((await fetch(endpoint,validate)).status,304)
      assert.equal((await fetch(endpoint,{headers:{cookie:'x=y'}})).headers.get('cache-control'),'no-store')
      assert.equal(cli('publish '+head+' '+old+' '+newer)[0],'+')
      assert.equal(await (await fetch(endpoint,validate)).text(),'Updated')
      const send=async data=>fetch(endpoint,{method:'POST',headers:{Origin:base,'Content-Type':'application/x-www-form-urlencoded'},body:data,redirect:'manual'})
      const raw='email=a%2Bb%40example.org&topic=art&topic=%CE%BB+%26+music&topic=art&blank='
      assert.equal((await send('x=%GG')).status,400)
      assert.equal((await send('x='+'x'.repeat(4095))).status,413)
      assert.equal((await fetch(endpoint,{method:'POST',body:'x=test'})).status,415)
      for(const invalid of ['topic=art','email=','email=a&email=b','email=a&unknown=b'])
        assert.equal((await send(invalid)).status,422)
      assert.equal(cli('head '+log)[0],undefined)
      const result=await send(raw)
      assert.equal(result.status,303)
      assert.equal(result.headers.get('location'),'/thanks')
      const [before]=cli('head '+log)
      const graph=await load({bytes,name:cwd+'/form-check'})
      const answers=[]
      const socket=graphSocket(graph,new URL(endpoint),async root=>answers.push(await graph.readText(root)))
      try {
        const form=await graph.form(new TextEncoder().encode(raw))
        const db=await load({bytes,name:cwd+'/.graphlang'})
        try {
          const [state]=cli('query '+lib+' state '+before)
          const entry=await db.lookup(state,'signup'),fields=await db.lookup(entry,'fields')
          assert.deepEqual(await db.decodeValue(await db.lookup(fields,'topic')),['art','λ & music','art'])
          assert.equal(await db.decodeValue(await db.lookup(fields,'email')),'a+b@example.org')
          assert.match(cli('get '+entry)[0],/error private graph/)
        } finally {await db.close()}
        const topics=await graph.lookup(form,'topic')
        const values=await Promise.all([0,1,2].map(async i=>graph.readText(await graph.at(topics,i))))
        assert.deepEqual(values,['art','λ & music','art'])
        assert.equal(await graph.at(await graph.lookup(form,'blank'),0),graph.empty)
        const second=await graph.text('email=second%40example.org')
        await socket.send(second)
        assert.deepEqual(answers,['200'])
        const [after]=cli('head '+log)
        assert.notEqual(after,before)
        assert.equal(cli('query '+lib+' previous '+after)[0],before)
        const [state,signup]=cli('query '+lib+' state '+after,'symbol signup')
        assert.equal(cli('lookup '+state+' '+signup)[0].split('\n').length,2)
        // Even dictionary entries must be checked again after a restriction.
        await graph.confine(second,{session:true})
        await assert.rejects(socket.send(second),/modality/)
        assert.equal(cli('head '+log)[0],after)
        assert.equal(await (await fetch(endpoint)).text(),'Updated')
      } finally {socket.close();await graph.close()}
      let limited=false
      for(let i=0;i<21;i++) {
        const res=await send('email=another%40example.org')
        if (res.status===429) {limited=true;break}
        assert.equal(res.status,303)
      }
      assert.ok(limited)
      const cached=await fetch(endpoint)
      assert.equal(await cached.text(),'Updated')
      const [parent]=cli('make '+newer+' '+pathKey)
      const [grandparent]=cli('make '+parent+' '+pathKey)
      cli('modality mark '+grandparent)
      assert.equal((await fetch(endpoint,{headers:{'if-none-match':cached.headers.get('etag')}})).status,403)
      assert.match(cli('get '+parent)[0],/error private graph/)
      assert.equal(cli('lookup '+parent+' '+pathKey)[0],newer)
      assert.equal(cli('publish '+head+' '+newer+' '+old)[0],'+')
      assert.equal(await (await fetch(endpoint)).text(),'Hello')
    }
    cli('domain set 127.0.0.1 webEcho')
    assert.match(await (await fetch(base+'/')).text(),/Graphlang echo/)
    // Large HTTP body (>65,535 bytes) routed zero-copy via @ephemeral slice.
    {
      const bigPayload=Buffer.alloc(131072)
      for (let i=0;i<bigPayload.length;i++) bigPayload[i]=(i*31+7)&255
      const echoed=await fetch(base+'/',{method:'POST',body:bigPayload,headers:{'content-type':'application/octet-stream'}})
      assert.equal(echoed.status,200)
      assert.equal(echoed.headers.get('accept-ranges'),'bytes')
      assert.deepEqual(Buffer.from(await echoed.arrayBuffer()),bigPayload)
    }
    // Trusted loopback reverse proxy (GRAPHLANG_TRUST_PROXY=1):
    // X-Forwarded-Proto: https enforces HTTPS Origin & Secure cookies;
    // X-Forwarded-For isolates per-client rate limits using the rightmost hop.
    {
      cli('domain set 127.0.0.1 index')
      const proxySrv=spawn(exe,['--http','127.0.0.1','0'],
        {cwd,env:{...envSite,GRAPHLANG_TRUST_PROXY:'1'},stdio:['ignore','pipe','inherit']})
      try {
        let pHost
        for await (const line of createInterface({input:proxySrv.stdout})) {
          if (line.startsWith('HTTP ')) { pHost=line.slice(5); break }
        }
        assert.ok(pHost)
        const pBase='http://'+pHost
        const pPost=(fields,origin,extra={})=>fetch(pBase+'/_admin/login',{
          method:'POST',body:new URLSearchParams(fields),
          headers:{origin,'x-forwarded-proto':'https',...extra},redirect:'manual'
        })
        // Behind HTTPS proxy, plain-http Origin is rejected.
        assert.equal((await pPost(alice,'http://'+pHost,{'x-forwarded-for':'198.51.100.10'})).status,403)
        // Matching https:// Origin succeeds and emits a Secure cookie.
        const okLogin=await pPost(alice,'https://'+pHost,{'x-forwarded-for':'203.0.113.1, 198.51.100.10'})
        assert.equal(okLogin.status,303)
        assert.match(okLogin.headers.get('set-cookie'),/;\s*Secure\b/)
        // Exhaust 10 login attempts for 198.51.100.11 (spoofed left IP ignored).
        for (let i=0;i<10;i++) {
          const r=await pPost({...alice,password:'wrong'},'https://'+pHost,{'x-forwarded-for':`10.0.0.${i}, 198.51.100.11`})
          assert.equal(r.status,403)
        }
        // 198.51.100.11 is now rate-limited even with valid credentials...
        assert.equal((await pPost(alice,'https://'+pHost,{'x-forwarded-for':'10.0.0.99, 198.51.100.11'})).status,403)
        // ...while a distinct client IP (198.51.100.12) is unaffected.
        assert.equal((await pPost(alice,'https://'+pHost,{'x-forwarded-for':'10.0.0.99, 198.51.100.12'})).status,303)
      } finally {
        if (proxySrv.kill()) await once(proxySrv,'exit')
      }
    }
    // Native UDP @ephemeral zero-copy handler (bypasses full byteRecord DAG on 4 KiB frame).
    {
      const gEph=await load({bytes,name:cwd+'/.graphlang'})
      let ephSpec
      try {
        const tmpl=await gEph.lookup(gEph.stdlib,'template')
        const echoField0=await callId(gEph,'input',{key:await gEph.index(0)},{scope:tmpl})
        ephSpec=await gEph.named({handler:echoField0,ephemeral:await gEph.index(1),peek:await gEph.symbol('16')})
        await gEph.store.save(ephSpec)
      } finally { await gEph.close() }
      const udpSrv=spawn(exe,['--udp','127.0.0.1','0',ephSpec],{cwd,stdio:['ignore','pipe','inherit']})
      const sock=createSocket('udp4')
      try {
        let uPort
        for await (const line of createInterface({input:udpSrv.stdout})) {
          uPort=Number(line.split(':')[1])
          if (uPort) break
        }
        assert.ok(uPort)
        const frame=Buffer.alloc(4096)
        for (let i=0;i<frame.length;i++) frame[i]=(i*17+3)&255
        const replyWait=once(sock,'message')
        sock.send(frame,uPort,'127.0.0.1')
        const [got]=await replyWait
        assert.deepEqual(got,frame)
      } finally {
        sock.close()
        if (udpSrv.kill()) await once(udpSrv,'exit')
      }
    }
    cli('domain remove 127.0.0.1')
    assert.equal((await fetch(base+'/')).status,421)
    console.log('Concurrent HTTP, WebSocket, STUN, Range, @ephemeral, proxy and admin access passed')
  } finally {
    clearTimeout(timeout)
    ws?.close()
    udp.close()
    if (server?.kill()) await once(server,'exit')
    rmSync(cwd,{recursive:true,force:true})
  }
  process.exit(0)
}

// These tests compare graph identities, including distinct proof CIDs.
async function callId(g,...args) { return (await g.call(...args))?.cid }
async function policyWith(g,name,program) {
  const node=await g.lookup(g.stdlib,'observations')
  const key=await g.symbol(name)
  const before=await g.store.make([[await g.lookup(node,name),key]])
  const after=await g.store.make([[program,key]])
  return callId(g,'change',{node,before,after})
}
async function* ids(g,...args) { for await (const answer of g.evaluate(...args)) yield answer.cid }
const binary = readFileSync(new URL('../dist/graphlang.wasm',import.meta.url))
assert.deepEqual(WebAssembly.Module.imports(new WebAssembly.Module(binary)),[])
async function parallelReads(g) {
  const scope = await g.index(1), input = {scope,term:g.empty}
  const collect = async ()=>{
    const proofs = []
    await g.query('eval',input,p=>{proofs.push(p.cid)})
    return proofs
  }
  const options = {view:'taskOutline',pattern:{key:'key',display:['value','describe']}}
  const task = await g.named({title:await g.text('Test')})
  const root = await g.named({children:await g.named({first:task})})
  const {key,display} = await g.call('rows',root,options)
  if (await key.asString()!=='first' || await (await display.asObject()).label.asString()!=='Test')
    throw Error('Incorrect outline projection')
  const expected = await collect()
  if (expected.length!==2 || expected[0]===expected[1]) throw Error('Expected two independent proofs')
  const paused = Promise.withResolvers(), resume = Promise.withResolvers()
  const controller = new AbortController()
  const slow = g.query('rows',scope,async ()=>{
    paused.resolve()
    await resume.promise
  },{signal:controller.signal})
  await Promise.race([paused.promise,slow])
  try {
    const results = await Promise.all([collect(),collect()])
    if (results.some(xs=>xs.join()!==expected.join())) throw Error('Parallel query lost a witness')
  } finally {
    controller.abort()
    resume.resolve()
    await slow.then(()=>{throw Error('Expected cancellation')},e=>{if(e.name!=='AbortError') throw e})
  }
}

async function relayDatagrams(g) {
  const {createHash,createHmac} = await import('node:crypto')
  const material = createHash('md5').update('user:turn:test-credential').digest()
  const key = await crypto.subtle.importKey('raw',material,{name:'HMAC',hash:'SHA-1'},false,['sign','verify'])
  const outputs = [], peer = []
  function socket(packets) {
    const input = new TransformStream()
    return {readable:input.readable,inject:input.writable.getWriter(),
      writable:new WritableStream({write:m=>packets.push(m)})}
  }
  const front=socket(outputs)
  const link={...socket(peer),key,localAddress:'192.0.2.1',localPort:32853,
    remoteAddress:'192.0.2.2',remotePort:32854}
  const run=g.udp(await g.lookup(g.stdlib,'turn'),front,link)
  const tx='2112a442b7e7a701bc34d686fa87dfae'
  const attrs='000d0004000002580019000411000000'
  const sign=hex=>hex+'00080014'+createHmac('sha1',material).update(Buffer.from(hex,'hex')).digest('hex')
  const request=async (hex,port=12345)=>{
    await front.inject.write({remoteAddress:'192.0.2.3',remotePort:port,data:Uint8Array.fromHex(hex)})
  }
  const next=async (packets=outputs)=>{
    const end=Date.now()+10000
    while (!packets.length) {
      if (Date.now()>end) throw Error('Missing graph UDP response')
      await Promise.race([run,new Promise(r=>setTimeout(r,5))])
    }
    return packets.shift()
  }
  const response=async ()=> (await next()).data.toHex()
  try {
    await request('00030010'+tx+attrs)
    const challenge=await response()
    assert.equal(challenge.slice(0,80),'0113003c'+tx+'0009000400000401001400047475726e00150028')
    assert.equal(challenge.length,160)
    const auth='000600047573657200150028'+challenge.slice(80)+'001400047475726e'
    const allocate=sign('00030064'+tx+attrs+auth)
    await request(allocate.slice(0,-40)+'00'.repeat(20))
    await request(allocate)
    const ok=sign('01030038'+tx+'001600080001a147e112a643002000080001112be112a641000d000400000258')
    assert.equal(await response(),ok)
    await request(allocate)
    assert.equal(await response(),ok)
    const bind='00090068'+tx+'000c000440010000001200080001'
    await request(sign(bind+'a147e112a643'+auth))
    await request('40010003616263')
    await request(sign(bind+'a144e112a640'+auth))
    assert.equal(await response(),sign('01090018'+tx))
    await request('40010003616263',12346)
    await request('4001')
    await request('400100')
    await request('40010004616263')
    await request('40010003010203')
    assert.deepEqual(await next(peer),{remoteAddress:link.remoteAddress,remotePort:link.remotePort,
      data:Uint8Array.of(1,2,3)})
    // Byte position 140 used to shadow the graph's packet binding.
    for (const n of [136,137,1200]) {
      const body = Uint8Array.from({length:n},(_,i)=>i)
      await request('4001'+n.toString(16).padStart(4,'0')+body.toHex())
      assert.deepEqual((await next(peer)).data,body)
    }
    await link.inject.write({remoteAddress:link.remoteAddress,remotePort:link.remotePort,data:Uint8Array.of(4,5)})
    assert.deepEqual(await next(),{remoteAddress:'192.0.2.3',remotePort:12345,data:Uint8Array.fromHex('400100020405')})
    for (const seconds of ['0258','0000']) {
      const lifetime='000d00040000'+seconds
      await request(sign('0004005c'+tx+lifetime+auth))
      assert.equal(await response(),sign('01040020'+tx+lifetime))
    }
    await request('40010003616263')
    await request(allocate)
    await request('00030010'+tx+attrs)
    const later=await response()
    assert.equal(later.slice(0,80),challenge.slice(0,80))
    assert.notEqual(later,challenge)
    assert.equal(peer.length,0)
    assert.equal(outputs.length,0)
  } finally {
    await Promise.allSettled([front.inject.close(),link.inject.close()])
    await run
  }
}

async function boundRows(g) {
  // A byte-for-byte graph response over the web UDPMessage binding.
  const replies = []
  const remoteAddress = '192.0.2.1', remotePort = 32853
  const packet = '000100002112a442b7e7a701bc34d686fa87dfae'
  await g.udp(await g.lookup(g.stdlib,'stun'),{
    readable:ReadableStream.from([packet.slice(0,-2),packet+'00','0003'+packet.slice(4),
      packet.replace('2112','0012'),packet].map(hex=>({
        data:Uint8Array.fromHex(hex),remoteAddress,remotePort}))),
    writable:new WritableStream({write:message=>replies.push(message)})})
  assert.deepEqual(replies,[{remoteAddress,remotePort,
    data:Uint8Array.fromHex('0101000c2112a442b7e7a701bc34d686fa87dfae002000080001a147e112a643')}])
  const zero=g.empty, one=await g.index(1)
  const scope=await g.lookup(g.stdlib,'taskOutline')
  const data=await g.lookup(g.stdlib,'data')
  const nat=await g.lookup(await g.lookup(g.stdlib,'nat'),'type')
  const bits=await g.record(one,one)
  const three=await g.call('nat',{value:bits},{scope:data,type:nat})
  assert.equal(await three.asNat(),3n)
  assert.ok(await three.equals('nat',3))
  assert.ok(!await three.gte('nat',4))
  const signed=await g.record(await g.record(zero),one)
  const minus=await g.call('int',{value:signed},{scope:data})
  assert.equal(await minus.asInt(),-2n)
  assert.equal(await g.decodeValue(minus),-2n)
  assert.ok(await minus.gte('int',-2))
  assert.ok(!await minus.gte('int',-1))
  assert.ok(await minus.equals(minus.cid))
  await assert.rejects(g.call('int',{value:signed},{scope:data,type:nat}),/Unexpected result type/)
  const wide=await g.record(...Array(80).fill(one))
  assert.equal(await g.row(wide).asNat(),(1n<<80n)-1n)
  await assert.rejects(g.row(await g.record(zero)).asNat(),/invalid bit record/)
  const title=await g.text('Δ task')
  const string=await g.call('string',{value:title},{scope:data})
  assert.equal(await string.asString(),'Δ task')
  const [length]=await g.octets(await g.record(await g.at(await g.lookup(data,'layout'),2)))
  const pages=await g.record(await g.text('x'.repeat(length)),title)
  const paged=await g.call('string',{value:await g.named({pages,height:one})},{scope:data})
  assert.equal(await paged.asString(),'x'.repeat(length)+'Δ task')
  assert.equal(await g.decodeValue(paged),'x'.repeat(length)+'Δ task')
  const leaf=await g.named({title,children:zero})
  const {children}=await g.row(leaf).bind({children:'children'})
  assert.ok(await children.exists())
  assert.ok(await children.isEmpty())
  const root=await g.named({children:await g.named({first:leaf,second:leaf})})
  const pattern=await g.pattern({key:'key',value:'value',witness:'witness',
    display:['value','describe'],completed:['value','completed']},{view:'taskOutline'})
  const display=await g.pattern({title:'label'})
  const keys=[], proofs=new Set(), both=Promise.withResolvers()
  let active=0
  await g.query('rows',root,async fields=>{
    if (++active===2) both.resolve()
    await both.promise
    const [key,value,description,proof]=await Promise.all([
      fields.key.asString(),fields.value.first(),fields.display.bind(display),fields.completed.exists()
    ])
    keys.push(key)
    assert.equal(proof,false)
    assert.ok(await value.has('children'))
    assert.ok(!await value.has('unknown'))
    assert.equal(await value.field('unknown'),undefined)
    assert.equal(await value.size(),2)
    const obj=await value.asObject()
    assert.ok(await obj.children.isEmpty())
    assert.equal(await obj.title.asString(),'Δ task')
    assert.equal(await description.title.asString(),'Δ task')
    await fields.witness.query(w=>{proofs.add(w.cid)})
    await fields.value.query('rows',assert.fail,{view:'taskOutline',pattern})
    active--
  },{scope,pattern,concurrency:2})
  const {id}=await g.call('rows',root,{view:'taskOutline',pattern:{id:'key'}})
  assert.ok(keys.includes(await id.asString()))
  assert.deepEqual(keys.sort(),['first','second'])
  const missing=await g.pattern({task:'after',display:['after','describe']},{scope})
  const removed={before:root,after:zero}
  await g.query('delta',removed,assert.fail,{scope,pattern:missing})
  assert.equal(await g.call('delta',removed,{scope,pattern:missing}),undefined)
  const change=await g.call('delta',removed,{scope})
  assert.equal(await change.bind(missing),undefined)
  // Fos projects two lazy calls from the same optional field.
  const changed={display:['after','describe'],completion:['after','completed']}
  assert.equal(await change.bind(changed,{scope}),undefined)
  await g.query('delta',removed,assert.fail,{scope,pattern:changed,concurrency:4})
  await g.query('changes',{base:await g.named({item:leaf}),local:zero,incoming:zero},
    assert.fail,{pattern:{missing:'after'}})
  const selector=await g.lookup(missing,'match')
  assert.deepEqual(await Array.fromAsync(g.evaluate(selector,change.cid)),[])
  const supplied=await g.call('literal',{value:await g.named({after:leaf})},
    {scope:await g.lookup(g.stdlib,'template')})
  const replacement=await g.named({match:supplied,fields:await g.lookup(missing,'fields')})
  assert.equal((await (await change.bind(replacement)).task.first()).cid,leaf)
  const add=await g.named({children:await g.named({third:leaf})})
  const labels=[]
  await g.query('delta',{before:root,after:add},async ({display,completion})=>{
    labels.push(await (await display.asObject()).label.asString())
    assert.equal(await completion.exists(),false)
  },{scope,pattern:changed,concurrency:4})
  assert.deepEqual(labels,['Δ task'])
  const matched=[]
  await g.query('delta',{before:root,after:add},async ({task,display})=>{
    matched.push((await task.first()).cid)
    assert.equal(await (await display.asObject()).label.asString(),'Δ task')
  },{scope,pattern:missing})
  assert.deepEqual(matched,[leaf])
  assert.equal((await (await g.call('delta',{before:root,after:add},{scope,pattern:missing})).task.first()).cid,leaf)
  assert.equal(proofs.size,2)
  // A different parent changes the witness, not the description of the
  // unchanged task. Both a positive result and exhaustion are reusable.
  const describe = await g.lookup(scope,'describe'), completed = await g.lookup(scope,'completed')
  const read = g.store.rows
  let applications = 0
  g.store.rows = h=>{
    if (h===describe || h===completed) applications++
    return read(h)
  }
  try {
    const inspect = async (key,task)=>{
      const children = await g.named({[key]:task})
      const result = await g.call('rows',{children},{scope,pattern})
      assert.equal(await result.completed.exists(),false)
      const {label} = await result.display.asObject()
      return [await label.asString(),(await result.witness.first()).cid]
    }
    const [before,a] = await inspect('before',leaf)
    const n = applications
    const [after,b] = await inspect('after',leaf)
    assert.equal(before,after)
    assert.notEqual(a,b)
    assert.equal(applications,n)
    const changed = await g.named({title:await g.text('revised'),children:zero})
    assert.equal((await inspect('after',changed))[0],'revised')
    assert.ok(applications>n)
  } finally { g.store.rows=read }
  const duplicateKey = await g.store.make([[one,title],[zero,title],[one,title]])
  const indexed = await Array.fromAsync(g.store.seek(duplicateKey,title))
  assert.deepEqual(indexed, [zero,one].sort().map((v,i)=>[i,v,title]))
  assert.deepEqual(await Array.fromAsync(g.store.seek(duplicateKey,one)),[])
  const duplicate=await g.store.make([[zero,title],[one,title]])
  await assert.rejects(g.row(duplicate).asObject(),/Ambiguous/)
  const error=Error('delivery failed')
  await assert.rejects(g.query('rows',root,async()=>{throw error},{scope,concurrency:2}),e=>e===error)
}

if (process.argv[2]==='--parallel') {
  const {IDBFactory} = await import('fake-indexeddb')
  {
    const [a,b,c]=await Promise.all(['source','holder','recipient'].map(name=>
      load({bytes:binary,indexedDB:new IDBFactory(),name})))
    try {
      const device=async g=>g.signatures(await crypto.subtle.generateKey('Ed25519',false,['sign','verify']))
      const B=await device(b),C=await device(c)
      const modes=await a.lookup(a.stdlib,'modality')
      const linear=await a.lookup(modes,'linear'),shared=await a.lookup(modes,'shared')
      const run=async(g,op,args,handlers)=>callId(g,op,args,{scope:await g.lookup(g.stdlib,'delegation'),handlers})
      const verify=(await a.signatures()).verify
      const source=async(branch,op,args)=>run(a,op,args,new Map([
        ...await a.headGrant(branch,{write:true}),...await a.runtimeGrants(),...verify]))
      const issue=async(branch,modality)=>source(branch,'issue',{modality,resource:await a.symbol(branch),
        holder:await a.adopt(b,B.author),value:await a.symbol('original')})
      const get=(state,name)=>a.lookup(state,name)
      const revision=state=>get(state,'revision')
      const delegate=async(state,modality)=>run(b,'delegate',{
        grant:await b.adopt(a,await get(state,'root')),holder:await b.adopt(c,C.author),
        revision:await b.adopt(a,await revision(state)),...modality && {modality}},B.sign)
      const sign=async(g,device,grant,state,text)=>run(g,'authorize',{
        grant,revision:await g.adopt(a,await revision(state)),value:await g.symbol(text)},device.sign)
      const submit=async(branch,g,request,proof)=>source(branch,'redeem',await a.adopt(g,
        proof ? await g.bind(request,'proof',proof) : request))
      const initial=await issue('exclusive',linear)
      assert.equal(await issue('exclusive',shared),a.empty)
      const cert=await c.adopt(b,await delegate(initial))
      const child=await c.lookup(cert,'grant')
      assert.equal(await c.lookup(child,'modality'),linear)
      const payment=await sign(c,C,child,initial,'from C')
      assert.equal(await submit('exclusive',c,payment),a.empty)
      const forged=await c.named({grant:child,signature:await c.lookup(payment,'signature')})
      await assert.rejects(submit('exclusive',c,payment,forged))
      const parent=await get(initial,'root')
      const stolen=await sign(c,C,parent,initial,'forged')
      await assert.rejects(submit('exclusive',c,stolen))
      assert.equal(await a.store.head('exclusive'),initial)
      const widened=await delegate(initial,shared)
      assert.equal(await source('exclusive','register',await a.adopt(b,widened)),a.empty)
      const accepted=await submit('exclusive',c,payment,cert)
      assert.equal(await get(accepted,'active'),a.empty)
      assert.equal(await a.readText(await get(accepted,'value')),'from C')
      assert.equal(await submit('exclusive',c,payment,cert),a.empty)
      assert.equal(await submit('exclusive',b,await sign(b,B,parent,accepted,'late')),a.empty)
      assert.equal(await a.store.head('exclusive'),accepted)

      const before=await issue('transfer',linear)
      const handoff=await delegate(before)
      const after=await source('transfer','register',await a.adopt(b,handoff))
      const invalidated=await sign(b,B,await get(before,'root'),after,'parent')
      assert.equal(await submit('transfer',b,invalidated),a.empty)
      const transferred=await c.adopt(b,await b.lookup(handoff,'grant'))
      const direct=await submit('transfer',c,await sign(c,C,transferred,after,'child'))
      assert.equal(await a.readText(await get(direct,'value')),'child')

      const split=await issue('shared',shared)
      const narrowed=await delegate(split,linear)
      const registered=await source('shared','register',await a.adopt(b,narrowed))
      const single=await c.adopt(b,await b.lookup(narrowed,'grant'))
      const reply=await sign(c,C,single,registered,'relayed')
      const spent=await submit('shared',b,await b.adopt(c,reply))
      assert.equal(await a.readText(await get(spent,'value')),'relayed')
      assert.equal(await submit('shared',c,await sign(c,C,single,spent,'again')),a.empty)
      const stillActive=await submit('shared',b,await sign(b,B,await get(split,'root'),spent,'parent'))
      const revoked=await source('shared','revoke',{revision:await revision(stillActive)})
      assert.equal(await get(revoked,'active'),a.empty)
      const stale=await sign(b,B,await get(split,'root'),revoked,'post-revocation')
      assert.equal(await submit('shared',b,stale),a.empty)

      const race=await issue('race',linear)
      const raceParent=await b.adopt(a,await get(race,'root'))
      const transfer=await a.adopt(b,await delegate(race))
      const local=await a.adopt(b,await sign(b,B,raceParent,race,'direct'))
      const attempts=await Promise.allSettled([source('race','register',transfer),source('race','redeem',local)])
      const winners=attempts.filter(x=>x.status==='fulfilled' && x.value!==a.empty)
      assert.equal(winners.length,1)
      assert.equal(await a.store.head('race'),winners[0].value)
      console.log('Passed delegated direct and relayed redemption, narrowing, revocation and competing spends')
    } finally {await Promise.all([a,b,c].map(g=>g.close()))}
  }
  {
    const opts = {bytes:binary,indexedDB:new IDBFactory(),name:'journal'}
    const g = await load(opts)
    const term = await g.symbol('feed'), value = await g.named({title:await g.text('same')})
    const a = await g.clause({},value), b = await g.clause({local:g.empty},value)
    await g.rewrite(term,undefined,a)
    const first = await g.store.head('graphlang.rewrites')
    await g.rewrite(term,undefined,b)
    await g.rewrite(await g.symbol('other'),undefined,a)
    await g.rewrite(term,a)
    const events = []
    const receive = (v,old,{witness})=>{events.push([v?.root,old,witness])}
    await g.depend(term,receive,{live:false,since:g.empty,checkpoint:'feed'})
    assert.equal(events.length,3)
    const left=events[0][2], right=events[1][2]
    assert.notEqual(left,right)
    assert.deepEqual(events,[[value,undefined,left],[value,undefined,right],[undefined,value,left]])
    events.length=0
    await g.depend(term,receive,{live:false,since:first})
    assert.deepEqual(events,[[value,undefined,right],[undefined,value,left]])
    await g.close()
    const h = await load(opts)
    events.length=0
    await h.rewrite(term,b)
    await assert.rejects(h.depend(term,()=>{throw Error('interrupted')},{checkpoint:'feed'}),/interrupted/)
    await h.depend(term,receive,{live:false,checkpoint:'feed'})
    assert.deepEqual(events,[[undefined,value,right]])
    await h.depend(term,assert.fail,{live:false,checkpoint:'feed'})
    const pick=await h.call('input',{key:await h.symbol('title')},{scope:await h.lookup(h.stdlib,'template')})
    const continuation=await h.continuation(pick)
    await assert.rejects(h.depend(term,assert.fail,{checkpoint:'feed',continuation}),/plan changed/)
    const cap=await h.symbol('test-once')
    const handlers=new Map([[cap,()=>{calls++; return value}]])
    let calls=0
    await h.rewrite(term,undefined,a)
    await h.rewrite(await h.symbol('other'),a)
    const effect=await h.continuation(await h.capability(cap))
    await h.depend(term,()=>{},{live:false,since:h.empty,continuation:effect,handlers})
    assert.equal(calls,3,'one invocation per new premise, including re-entry after withdrawal')
    calls=0
    await h.depend(term,()=>{},{live:false,since:first,continuation:effect,handlers})
    assert.equal(calls,2,'no effect at the exclusive start version')
    await h.rewrite(term,a)
    // Replace only the routing program. The very same suspended
    // application now emits a different result through the kernel.
    const stream=await h.lookup(h.stdlib,'stream')
    const [[config,capability]]=await Array.fromAsync(h.store.rows(stream))
    const plan=await h.at(config,0)
    assert.equal(await h.at(plan,0),await h.lookup(h.stdlib,'resume'))
    const literal=async value=>(await h.call('literal',{value},{scope:await h.lookup(h.stdlib,'template')})).cid
    const pair=(v,k)=>h.store.make([[v,k]])
    const redirect=await literal(await pair(h.empty,await pair(h.empty,await literal(term))))
    const replacement=await h.record(redirect,await h.at(plan,1),await h.at(plan,2))
    const alternate=await pair(await h.record(replacement),capability)
    const actual=[]
    await h.depend(term,v=>{if(v) actual.push(v.root)},{live:false,since:h.empty,continuation,observations:await policyWith(h,'stream',alternate)})
    assert.deepEqual(actual,[term,term,term])
    // An empty saved relation is positive evidence. Supplying it for
    // every premise suppresses all invocations, even on a fresh replay.
    const cached=await h.record(await h.at(plan,0),await literal(h.empty),await h.at(plan,2))
    const reuseAll=await pair(await h.record(cached),capability)
    await h.depend(term,assert.fail,{live:false,since:h.empty,continuation:effect,handlers,observations:await policyWith(h,'stream',reuseAll)})
    assert.equal(calls,2)
    const identity=await literal(value)
    assert.deepEqual((await Array.fromAsync(h.evaluate(identity,h.empty,{continuation}))).map(v=>v.cid),[await h.lookup(value,'title')])
    await assert.rejects(h.depend(term,assert.fail,{since:term}),/Disconnected context history/)
    const arrived=Promise.withResolvers(), seen=[]
    const stop=await h.depend(term,v=>{
      seen.push(v.root)
      arrived.resolve()
    },{continuation})
    await h.rewrite(term,undefined,a)
    await arrived.promise
    await stop()
    assert.deepEqual(seen,[await h.lookup(value,'title')])
    const children=await h.named({children:await h.named({item:value})})
    const tree=await h.symbol('outline'), clause=await h.clause({},children)
    await h.rewrite(tree,undefined,clause)
    const answers=[]
    const options={view:'taskOutline',pattern:{name:'key'}}
    const read=async (v,old)=>{answers.push([!!v,await (v??old).name.asString()])}
    await h.query('rows',children,read,options)
    await h.query('rows',tree,()=>{},{live:false,...options,checkpoint:'rows'})
    await assert.rejects(h.query('rows',tree,assert.fail,
      {...options,pattern:{value:'value'},checkpoint:'rows'}),/plan changed/)
    const removed=Promise.withResolvers()
    const cancel=await h.query('rows',tree,async (v,old)=>{
      await read(v,old)
      if (old) removed.resolve()
    },{...options,live:true,since:h.empty})
    await h.rewrite(tree,clause)
    await removed.promise
    await cancel()
    assert.deepEqual(answers,[[true,'item'],[true,'item'],[false,'item']])
    const eventsOnly = await h.symbol('events')
    const heads = ()=>h.store.head('graphlang.rewrites')
    const tip = await heads()
    await h.emit(eventsOnly,clause)
    const pulses=[], pulse=Promise.withResolvers()
    const off=await h.query('rows',h.rewrites(eventsOnly),async ({name})=>{
      pulses.push(await name.asString())
      pulse.resolve()
      return false
    },options)
    assert.deepEqual(pulses,[])
    await h.emit(eventsOnly,clause)
    await h.emit(eventsOnly,clause)
    await pulse.promise
    await off()
    assert.deepEqual(pulses,['item'])
    assert.equal(await heads(),tip)
    await h.depend(eventsOnly,assert.fail,{live:false,since:h.empty})
    // Only the continuation that chooses to rewrite retains its input.
    const saved=await h.symbol('saved')
    const write = await h.capability(saved)
    const written=Promise.withResolvers()
    const record=await h.depend(eventsOnly,()=>written.resolve(),{
      continuation:await h.continuation(write),
      handlers:new Map([[saved,async input=>{
        await h.rewrite(saved,undefined,await h.clause({},input))
        return input
      }]])
    })
    await h.emit(eventsOnly,clause)
    await written.promise
    await record()
    const mixed=[], received=Promise.withResolvers()
    const end=await h.depend(saved,(v,old)=>{mixed.push([v?.root,old]); if (v?.root===value) received.resolve()})
    await h.emit(saved,a)
    await received.promise
    await end()
    assert.deepEqual(mixed,[[children,undefined],[value,undefined]])
    const replay=[]
    await h.depend(saved,v=>{replay.push(v.root); return false})
    assert.deepEqual(replay,[children])
    const entered=Promise.withResolvers(), release=Promise.withResolvers()
    const ordered=[], drained=Promise.withResolvers()
    const joining=h.depend(saved,async v=>{
      ordered.push(v.root)
      if (v.root===children) { entered.resolve(); await release.promise }
      else drained.resolve()
    })
    await entered.promise
    await h.emit(saved,a)
    release.resolve()
    const leave=await joining
    await drained.promise
    await leave()
    assert.deepEqual(ordered,[children,value])
    const recursive=[], complete=Promise.withResolvers()
    const stopLoop=await h.depend(eventsOnly,async v=>{
      recursive.push(v.root)
      if (v.root===children) await h.emit(eventsOnly,a)
      else complete.resolve()
    })
    await h.emit(eventsOnly,clause)
    await complete.promise
    await stopLoop()
    assert.deepEqual(recursive,[children,value])
    // A different subscription program changes the answer itself.
    const policy=await literal(await h.named({after:value,witness:term}))
    const selected=[]
    await h.depend(saved,v=>{selected.push(v.root); return false},{observations:await policyWith(h,'subscription',policy)})
    assert.deepEqual(selected,[value])
    await h.close()
    console.log('Passed graph continuation replay, proof withdrawals, checkpoint recovery and live patterns')
  }
  {
    // Unified durable execution frontier, (StateDiff, EventLog) = (Δ, L),
    // disconnected session mailboxes with linear claim->ack, clock callbacks,
    // and required-arg grant revocation -> grant_revoked node -> tx unwind.
    const opts = {bytes:binary,indexedDB:new IDBFactory()}
    const g = await load(opts)

    // 1. (StateDiff, EventLog) = (Δ, L): churn (+a, +b, -a) cancels in Δ while L keeps all 3 versions
    const topic = await g.symbol('mailbox_topic')
    const valA = await g.named({item:await g.text('alpha')})
    const valB = await g.named({item:await g.text('beta')})
    const clauseA = await g.clause({local:g.empty},valA)
    const clauseB = await g.clause({local:g.empty},valB)
    const baseTip = (await g.store.head('graphlang.rewrites')) ?? g.empty
    await g.rewrite(topic,undefined,clauseA)
    await g.rewrite(topic,undefined,clauseB)
    await g.rewrite(topic,clauseA,undefined)
    const obs = await g.observeDelta(topic,{since:baseTip})
    assert.equal(obs.added.length,1)
    assert.equal(obs.added[0].value,valB)
    assert.equal(obs.removed.length,0)
    assert.equal(obs.versions.length,3,'causal proof log L retains all 3 intermediate versions')
    const [[obsLeft,obsRight]] = await Array.fromAsync(g.store.rows(obs.row))
    assert.equal(obsLeft,obs.diff,'left side of (Δ, L) is the net StateDiff type')
    assert.equal(obsRight,obs.proof,'right side of (Δ, L) is the EventLog proof')
    // Coalesced depend delivers only the net diff Δ while attaching proof L in meta
    const coalesced = []
    await g.depend(topic,(v,old,meta)=>{
      coalesced.push({root:v?.root,old,diff:meta.diff,proof:meta.proof,observation:meta.observation})
    },{live:false,since:baseTip,coalesce:true})
    assert.equal(coalesced.length,1)
    assert.equal(coalesced[0].root,valB)
    assert.equal(coalesced[0].diff,obs.diff)
    assert.equal(coalesced[0].proof,obs.proof)

    // 2. Disconnected session + online delegated service + clock callback + linear claim/ack
    const f = g.frontier('graphlang.frontier.test')
    const serviceHits = [], uiHits = [], ephemeralHits = []
    await f.registerService('svc.summarize',async payload=>{
      const s = await g.readText(payload)
      serviceHits.push(s)
      return 'summary:'+s
    })
    // Attach session, enqueue durable workflow (delegated svc -> session UI) + ephemeral UI + clock callback
    let sess = await f.attachSession('sess-alice',{
      'ui.notify':async payload=>{ uiHits.push(await g.readText(payload)); return 'shown' },
      'ui.ephemeral':async payload=>{ ephemeralHits.push(await g.readText(payload)); return 'ephem' }
    })
    // Disconnect session BEFORE pumping!
    await sess.detach()
    await f.enqueue({
      id:'step-delegated',
      capability:'svc.summarize',
      payload:'doc-42',
      next:[{id:'step-ui',session:'sess-alice',capability:'ui.notify'}]
    })
    await f.enqueue({
      id:'step-ephem',
      session:'sess-alice',
      capability:'ui.ephemeral',
      payload:'drop-me',
      durability:'ephemeral'
    })
    await f.enqueue({
      id:'step-cron',
      after:5000,
      slot:'cron-5000',
      session:'sess-alice',
      capability:'ui.notify',
      payload:'scheduled-wakeup'
    })
    // Pump at t=4000 while session is offline: delegated service runs immediately,
    // downstream step-ui parks in mailbox, clock waits for t=5000.
    await f.pump({now:4000})
    assert.deepEqual(serviceHits,['doc-42'],'delegated online service churned while session was offline')
    assert.deepEqual(uiHits,[])
    let mb = await f.mailbox('sess-alice')
    assert.ok(mb.parked.some(x=>x.name==='step-ui'),'session callback parked in durable mailbox')
    // Pump at t=5000 while still offline: clock slot claimed, still parked for session reconnect
    await f.pump({now:5000})
    assert.deepEqual(uiHits,[])
    // Reopen store from disk (simulating full restart!), reattach session, drain mailbox
    await g.close()
    const g2 = await load(opts)
    const f2 = g2.frontier('graphlang.frontier.test')
    const uiHits2 = []
    const sess2 = await f2.attachSession('sess-alice',{
      'ui.notify':async payload=>{ uiHits2.push(await g2.readText(payload)); return 'shown-after-reconnect' },
      'ui.ephemeral':async payload=>{ ephemeralHits.push(await g2.readText(payload)); return 'ephem' }
    })
    await sess2.drain({now:5001})
    assert.deepEqual(uiHits2.sort(),['scheduled-wakeup','summary:doc-42'],'parked + scheduled callbacks drained on reconnect')
    // Pumping again at t=6000 must NOT re-fire the cron slot
    await sess2.drain({now:6000})
    assert.equal(uiHits2.length,2,'clock slot fired exactly once')
    await sess2.detach()

    // 3. Linear claim -> ack: disconnect/failure mid-callback surfaces `uncertain` (no silent double-exec),
    // while opt-in ack-first discharges immediately before local effect.
    let riskyRuns = 0, ackFirstRuns = 0
    const sess3 = await f2.attachSession('sess-bob',{
      'ui.risky':async ()=>{ riskyRuns++; throw Error('socket dropped before ack') },
      'ui.ackFirst':async (_p,{ack})=>{
        await ack('acked-before-local-io')
        ackFirstRuns++
        throw Error('local crash after ack')
      }
    })
    await f2.enqueue({id:'bob-risky',session:'sess-bob',capability:'ui.risky',payload:'pay-1'})
    await f2.enqueue({id:'bob-ackfirst',session:'sess-bob',capability:'ui.ackFirst',payload:'fire-1'})
    await f2.pump()
    assert.equal(riskyRuns,1)
    assert.equal(ackFirstRuns,1)
    await sess3.detach()
    // Reconnect Bob: risky callback is in `uncertain` and is NOT silently re-run!
    const surfaced = []
    const sess3b = await f2.attachSession('sess-bob',{
      'ui.risky':async ()=>{ riskyRuns++; return 'should-not-auto-run' }
    },{onUncertain:item=>surfaced.push(item)})
    await sess3b.drain()
    assert.equal(riskyRuns,1,'uncertain callback was NOT silently double-executed')
    assert.equal(surfaced.length,1)
    assert.equal(await g2.readText(surfaced[0].frameId),'bob-risky')
    await f2.reconcile('bob-risky',{action:'ack',result:'confirmed-by-user'})
    assert.equal((await f2.mailbox('sess-bob')).uncertain.length,0)
    await sess3b.detach()

    // 4. Required-arg grant revocation -> proof-carrying `grant_revoked` graph node
    // -> early stack failure -> automatic tx cancellation + durable reversion tasks!
    const reversed = []
    let chargeRan = false
    await f2.registerService('svc.reserve',async payload=>'held:'+await g2.readText(payload))
    await f2.registerService('svc.charge',async ()=>{ chargeRan = true; return 'charged' })
    const revProof = await g2.named({signature:await g2.text('sig-revoke-001')})
    // Step 1 (reversible) runs now; Step 2 requires grant 'grant-pay' and waits on session/later step
    await f2.enqueue({
      id:'tx1-reserve',
      tx:'tx-1',
      grants:['grant-pay'],
      capability:'svc.reserve',
      payload:'seat-7',
      reverse:{capability:'svc.release',payload:'seat-7'},
      next:[{
        id:'tx1-charge',
        capability:'svc.charge',
        payload:'$50',
        after:9999999999999,
        next:[{id:'tx1-notify',session:'sess-alice',capability:'ui.notify'}]
      }]
    })
    await f2.pump({now:1000})
    assert.equal(chargeRan,false)
    // Revoke grant-pay BEFORE tx1-charge fires -> early stack failure + tx unwind!
    const revOut = await f2.revokeGrant('grant-pay',{by:'alice',at:1700000123,proof:revProof})
    assert.equal(revOut.errors.length,1)
    const txErr = await f2.txError('tx-1')
    assert.ok(txErr,'first-class grant_revoked error node stored for tx-1')
    assert.equal(await g2.readText(await g2.lookup(txErr,'kind')),'grant_revoked')
    assert.equal(await g2.readText(await g2.lookup(txErr,'revokedAt')),'1700000123')
    assert.equal(await g2.readText(await g2.lookup(txErr,'revokedBy')),'alice')
    assert.equal(await g2.lookup(txErr,'revocationProof'),revProof)
    // Reversion task for svc.reserve is queued durably (svc.release is offline right now)
    let st = await f2.status()
    assert.equal(st.reversions.length,1)
    assert.equal(st.reversions[0].status,'pending')
    // Pump even past the original charge clock -> charge MUST NOT run!
    await f2.pump({now:99999999999999})
    assert.equal(chargeRan,false,'revoked grant prevented downstream charge from running')
    // Reopen store, bring svc.release online, pump -> durable reversion executes!
    await g2.close()
    const g3 = await load(opts)
    const f3 = g3.frontier('graphlang.frontier.test')
    await f3.registerService('svc.release',async payload=>{
      const v = await g3.readText(payload)
      reversed.push(v)
      return 'released:'+v
    })
    await f3.pump()
    assert.deepEqual(reversed,['seat-7'],'durable reversion task executed once undo capability came online')
    st = await f3.status()
    assert.equal(st.reversions[0].status,'done')
    assert.ok(st.reversions[0].proof,'reversion completed via shared stdlib.effects journal proof')
    // Verify cron.log commit format (stdlib.commit/state), shared {revoked: grant} ref, and stdlib.inventory stock
    assert.ok(st.version,'frontier tip is a stdlib.commit version')
    const decodedState = (await g3.call('state',st.version)).cid
    assert.equal(decodedState,st.state,'frontier version decodes cleanly via stdlib.state (native cron.log compatible)')
    const sharedRev = await g3.store.head({key:await g3.named({revoked:await g3.text('grant-pay')})})
    assert.ok(sharedRev,'revocation stored at shared {revoked: grant} ref readable by native Lean cron')
    const slotSym = await g3.symbol('budget-slot'), tokSym = await g3.symbol('budget-tok')
    await f3.depositStock(slotSym,tokSym)
    await f3.registerService('svc.funded',async p=>p)
    await f3.enqueue({id:'funded-ok',capability:'svc.funded',payload:'paid',take:await g3.store.make([[tokSym,slotSym]])})
    await f3.pump()
    assert.ok((await f3.status()).done.some(x=>x.name==='funded-ok'),'stdlib.inventory stock deposit+withdraw succeeded')
    await g3.close()
    console.log('Passed durable frontier, (Δ, L) diff/proof, disconnected session mailboxes, clock, linear ack, and grant_revoked tx unwind')

    // 6. Zero-float Haar / Walsh-Hadamard structural DAG embeddings, CID caching & k-NN proximity
    const eOpts = {bytes:binary,indexedDB:new IDBFactory()}
    let eg = await load(eOpts)
    try {
      const aSym = await eg.symbol('alpha'), bSym = await eg.symbol('beta')
      const rowAB = await eg.store.make([[aSym,bSym]])
      const rowBA = await eg.store.make([[bSym,aSym]])
      const eAB = await eg.embed(rowAB), eBA = await eg.embed(rowBA)
      assert.equal(eAB.vec.length,64)
      assert.equal(eAB.hex.length,272) // 136 bytes * 2 hex chars
      assert.equal(eAB.cacheHit,false)
      assert.notEqual(eAB.hex,eBA.hex,'polarity asymmetry: (A, B) != (B, A)')
      // Second embed hits the ordinary graph cache scope with zero recomputation
      const eAB2 = await eg.embed(rowAB)
      assert.equal(eAB2.cacheHit,true)
      assert.equal(eAB2.computedCount,0)
      assert.equal(eAB2.hex,eAB.hex)
      // Key-value binding sensitivity: {x: alpha, y: beta} != {x: beta, y: alpha}
      const kv1 = await eg.named({x:aSym,y:bSym})
      const kv2 = await eg.named({x:bSym,y:aSym})
      const ekv1 = await eg.embed(kv1), ekv2 = await eg.embed(kv2)
      assert.notEqual(ekv1.hex,ekv2.hex,'swapped key-value bindings must produce distinct embeddings')
      // Structural locality & k-NN proximity over both arrays and ordinary graph scopes
      const recOpen = await eg.named({title:await eg.text('Fix auth'),status:await eg.text('open'),owner:await eg.text('alice')})
      const recDone = await eg.named({title:await eg.text('Fix auth'),status:await eg.text('done'),owner:await eg.text('alice')})
      const recNear = await eg.named({title:await eg.text('Fix auth'),status:await eg.text('review'),owner:await eg.text('bob')})
      const recUnrelated = await eg.named({count:await eg.symbol('42'),mode:await eg.symbol('batch'),flag:eg.empty})
      const rankedArr = await eg.near(recOpen,[recUnrelated,recNear,recDone,recOpen],{k:4})
      assert.equal(rankedArr.length,4)
      assert.equal(rankedArr[0].cid,recOpen)
      assert.equal(rankedArr[0].score,10000)
      assert.equal(rankedArr[0].hamming,0)
      assert.equal(rankedArr[0].lcp,64)
      assert.equal(rankedArr[1].cid,recDone,'record sharing 2/3 exact fields ranks ahead of 1/3 and 0/3')
      assert.ok(rankedArr[1].score > rankedArr[3].score)
      // Querying candidates stored in an ordinary graph scope returns their keys too
      const catalog = await eg.named({open:recOpen,done:recDone,near:recNear,other:recUnrelated})
      const rankedScope = await eg.near(recOpen,catalog,{k:2})
      assert.equal(rankedScope.length,2)
      assert.equal(rankedScope[0].cid,recOpen)
      assert.equal(rankedScope[1].cid,recDone)
      // Adding a wrapper around an already-cached subtree reuses cached child CIDs
      const wrapped = await eg.named({parent:recOpen,tag:await eg.symbol('v2')})
      const eWrap = await eg.embed(wrapped)
      assert.equal(eWrap.cacheHit,false)
      assert.ok(eWrap.computedCount < 10,'should reuse cached recOpen subtree instead of re-traversing it')
      // Cache persists across store close/reopen
      await eg.close()
      eg = await load(eOpts)
      const eWrapReopen = await eg.embed(wrapped)
      assert.equal(eWrapReopen.cacheHit,true)
      assert.equal(eWrapReopen.computedCount,0)
      assert.equal(eWrapReopen.hex,eWrap.hex)
      // Matryoshka progressive minLcp filtering narrows from family -> closest cluster
      const sameFamily = await eg.near(recOpen,[recUnrelated,recNear,recDone,recOpen],{k:4,minLcp:16})
      assert.deepEqual(sameFamily.map(r=>r.cid),[recOpen,recDone,recNear])
      const tightCluster = await eg.near(recOpen,[recUnrelated,recNear,recDone,recOpen],{k:4,minLcp:32})
      assert.deepEqual(tightCluster.map(r=>r.cid),[recOpen,recDone])
    } finally { await eg.close() }
    console.log('Passed zero-float Haar structural DAG embeddings, CID scope caching and k-NN proximity')

    // 7. Unified emit/depend pipes with bounded FIFO continuations, async on-graph
    // transducers, and zero-copy @ephemeral WebRTC payloads (no separate ingestion API)
    const wOpts = {bytes:binary,indexedDB:new IDBFactory()}
    let wg = await load(wOpts)
    try {
      const emitFrame = async (topic,frame)=>{
        const keyframe = frame.type === 'key'
        const desc = await wg.named({
          kind:await wg.symbol('media'),
          pts:await wg.text(String(frame.timestamp)),
          keyframe:keyframe ? await wg.index(1) : wg.empty,
          bytes:await wg.text(String(frame.data.byteLength))
        })
        return wg.emit(topic,await wg.clause({local:wg.empty},desc),{payload:frame,keyframe})
      }

      // 7a. dropNonKeyframe FIFO directly on g.depend: preserves keyframes under congestion,
      // keeps raw ArrayBuffers in @ephemeral pool strictly bounded by capacity (never in graph.pack)
      const camTopic = await wg.symbol('webrtc.cam0')
      const receivedFrames = []
      const stopCam = await wg.depend(camTopic,(view,_prev,meta)=>{
        if (view) receivedFrames.push({root:view.root,frame:meta.payload,keyframe:meta.keyframe})
      },{buffer:{capacity:3,overflow:'dropNonKeyframe',paused:true}})
      const kf1 = new ArrayBuffer(65536), df1 = new ArrayBuffer(16384), df2 = new ArrayBuffer(16384), kf2 = new ArrayBuffer(65536)
      await emitFrame(camTopic,{type:'key',timestamp:1000,data:kf1})
      await emitFrame(camTopic,{type:'delta',timestamp:1033,data:df1})
      await emitFrame(camTopic,{type:'delta',timestamp:1066,data:df2})
      // Full (3/3): emitting kf2 evicts oldest delta (df1), preserving kf1
      await emitFrame(camTopic,{type:'key',timestamp:1100,data:kf2})
      const snap = await stopCam.snapshot()
      assert.equal(snap.len,3)
      assert.equal(snap.dropped,1)
      assert.equal(snap.poolSize,3,'@ephemeral pool bounded strictly by capacity')
      assert.ok(await wg.lookup(snap.node,'policy'),'FIFO snapshot records its on-graph policy node CID')
      stopCam.resume()
      await stopCam.flush()
      assert.equal(receivedFrames.length,3)
      assert.equal(receivedFrames[0].frame.data,kf1,'zero-copy ArrayBuffer preserved for keyframe 1')
      assert.equal(receivedFrames[1].frame.data,df2,'delta 1 evicted, delta 2 survived')
      assert.equal(receivedFrames[2].frame.data,kf2,'zero-copy ArrayBuffer preserved for keyframe 2')
      assert.equal(stopCam.poolSize,0,'@ephemeral pool freed after delivery')
      await stopCam()

      // 7a2. Custom on-graph buffer policy node changes eviction semantics without editing host code
      const tmplScope = await wg.lookup(wg.stdlib,'template')
      const evictMiddlePolicy = (await wg.call('literal',{
        value:await wg.named({action:await wg.symbol('evict'),index:await wg.index(1)})
      },{scope:tmplScope})).cid
      const polTopic = await wg.symbol('webrtc.custom.policy')
      const polSeen = []
      const stopPol = await wg.depend(polTopic,async view=>{
        if (view) polSeen.push(await wg.readText(view.root))
      },{buffer:{capacity:2,policy:evictMiddlePolicy,paused:true}})
      for (const s of ['p0','p1','p2']) await wg.emit(polTopic,await wg.clause({local:wg.empty},await wg.text(s)))
      stopPol.resume()
      await stopPol.flush()
      assert.deepEqual(polSeen,['p0','p2'],'custom graph policy evicted slot 1 instead of slot 0')
      await stopPol()

      // 7b. Backpressure flows natively through g.emit return status
      const bpTopic = await wg.symbol('webrtc.bp')
      const stopBp = await wg.depend(bpTopic,()=>{},{buffer:{capacity:1,overflow:'backpressure',paused:true}})
      const c1 = await wg.clause({local:wg.empty},await wg.symbol('evt1'))
      const c2 = await wg.clause({local:wg.empty},await wg.symbol('evt2'))
      assert.equal((await wg.emit(bpTopic,c1)).delivered,1)
      const blocked = await wg.emit(bpTopic,c2)
      assert.equal(blocked.delivered,0)
      assert.equal(blocked.backpressure,true)
      const popped = await stopBp.pop()
      assert.ok(popped)
      assert.equal((await wg.emit(bpTopic,c2)).delivered,1)
      await stopBp()

      // 7c. Async ON-GRAPH transducer directly on g.depend (real Graphlang stdlib.lens program!)
      const lensScope = await wg.lookup(wg.stdlib,'lens')
      const ptsLens = (await wg.call('field',{key:await wg.symbol('pts')},{scope:lensScope})).cid
      const getPtsProgram = await wg.lookup(ptsLens,'get')
      const txTopic = await wg.symbol('webrtc.tx')
      // Require emit to finish while delivery is blocked. A fast worker
      // may otherwise finish the first item before the second enqueue.
      const delivery=Promise.withResolvers()
      const deliveredPts = []
      const origBufs = [new ArrayBuffer(8192),new ArrayBuffer(8192)]
      const stopTx = await wg.depend(txTopic,async (view,_prev,meta)=>{
        await delivery.promise
        if (view) deliveredPts.push({pts:await wg.readText(view.root),sameBuf:meta.payload.data === origBufs[deliveredPts.length]})
      },{buffer:{capacity:4,overflow:'dropOldest'},transducer:getPtsProgram})
      const d1 = await wg.named({source:await wg.named({pts:await wg.text('2000')})})
      const d2 = await wg.named({source:await wg.named({pts:await wg.text('2033')})})
      await wg.emit(txTopic,await wg.clause({local:wg.empty},d1),{payload:{type:'key',timestamp:2000,data:origBufs[0]},keyframe:true})
      await wg.emit(txTopic,await wg.clause({local:wg.empty},d2),{payload:{type:'delta',timestamp:2033,data:origBufs[1]},keyframe:false})
      assert.equal(deliveredPts.length,0,'async on-graph transducer runs decoupled from emit')
      delivery.resolve()
      await stopTx.flush()
      assert.deepEqual(deliveredPts,[{pts:'2000',sameBuf:true},{pts:'2033',sameBuf:true}])
      await stopTx()

      // 7d. Same pipe for WebRTC DataChannel & Insertable Streams (ReadableStream -> emit -> depend -> WritableStream)
      const joyTopic = await wg.symbol('webrtc.joy')
      const sentPayloads = []
      const stopJoy = await wg.depend(joyTopic,(_view,_prev,meta)=>{
        if (meta.payload !== undefined) sentPayloads.push(meta.payload)
      },{
        buffer:{capacity:8,overflow:'dropOldest'},
        transducer:async (node)=> (await wg.readText(await wg.lookup(node,'bytes'))) === '4' ? node : null
      })
      const joy4 = new Uint8Array([1,2,3,4]).buffer
      const noise2 = new Uint8Array([9,9]).buffer
      for (const buf of [joy4,noise2]) {
        const desc = await wg.named({bytes:await wg.text(String(buf.byteLength))})
        await wg.emit(joyTopic,await wg.clause({local:wg.empty},desc),{payload:buf,keyframe:true})
      }
      await stopJoy.flush()
      assert.equal(sentPayloads.length,1,'transducer filtered 2-byte noise packet on the same emit/depend pipe')
      assert.equal(sentPayloads[0],joy4,'zero-copy ArrayBuffer forwarded directly')
      await stopJoy()

      // 7e. Durable FIFO buffer on g.depend survives store reopen & feeds g.frontier()
      const cmdTopic = await wg.symbol('webrtc.cmd')
      let stopDur = await wg.depend(cmdTopic,()=>{},{buffer:{capacity:4,overflow:'dropOldest',durable:true,branch:'test.durable.depend.fifo',paused:true}})
      const cmdNode = await wg.named({cmd:await wg.text('inspect-bay-3')})
      await wg.emit(cmdTopic,await wg.clause({local:wg.empty},cmdNode))
      await stopDur.snapshot()
      await wg.close()
      wg = await load(wOpts)
      const wf = wg.frontier('test.depend.fifo.frontier')
      const handled = []
      await wf.registerService('svc.inspect',async payload=>{
        const cmd = await wg.readText(await wg.lookup(payload,'cmd'))
        handled.push(cmd)
        return 'ok:'+cmd
      })
      stopDur = await wg.depend(cmdTopic,async view=>{
        if (!view) return
        await wf.enqueue({capability:'svc.inspect',payload:view.root})
        await wf.pump()
      },{buffer:{capacity:4,overflow:'dropOldest',durable:true,branch:'test.durable.depend.fifo'}})
      await stopDur.flush()
      assert.deepEqual(handled,['inspect-bay-3'])
      await stopDur()
    } finally { await wg.close() }
    console.log('Passed unified emit/depend bounded FIFO continuations, async on-graph transducers and @ephemeral WebRTC payloads')
  }
  for (const parallelism of [1,2]) {
    const g = await load({bytes:binary,indexedDB:new IDBFactory(),parallelism})
    let started = 0
    const count = ()=>started++
    process.on('worker',count)
    try {
      await parallelReads(g)
      assert.equal(started,parallelism-1)
      await boundRows(g)
      // Two independent graph continuations. The first one to enter
      // cannot return until the other has produced its final answer.
      {
        const operation=await g.symbol('hold-first')
        const input=await g.record(await g.symbol('a'),await g.symbol('b'))
        const held=Promise.withResolvers(), entered=[], completed=[]
        const handlers=new Map([[operation,async premise=>{
          entered.push(premise)
          if (entered.length===1) await held.promise
          return premise
        }]])
        const continuation=await g.continuation(await g.capability(operation))
        const options={continuation,handlers,concurrency:2,signal:AbortSignal.timeout(10000)}
        const timer=setTimeout(()=>held.resolve(),5000)
        try {
          assert.equal(await g.query('rows',input,v=>{
            completed.push(v.cid)
            held.resolve()
          },options),true)
        } finally {clearTimeout(timer)}
        assert.equal(entered.length,2)
        assert.deepEqual(completed,entered.slice().reverse())
        const rows=await Promise.all(completed.map(async proof=>[
          await g.lookup(proof,'value'),await g.lookup(proof,'key')]))
        assert.equal(await g.store.make(rows),input)
        assert.equal(await g.query('rows',input,()=>false,options),false)
        const error=Error('failed continuation')
        await assert.rejects(g.query('rows',input,()=>{throw error},options),e=>e===error)
        // The result constraint applies to the final answers only.
        const type=await g.lookup(await g.lookup(g.stdlib,'string'),'type')
        const typed=await callId(g,'string',{value:await g.symbol('same')},{scope:await g.lookup(g.stdlib,'data')})
        const answers=[]
        await g.query('rows',input,v=>answers.push(v.cid),{...options,type,
          handlers:new Map([[operation,()=>typed]])})
        assert.deepEqual(answers,[typed,typed])
      }
      await relayDatagrams(g)
      // Two simultaneous reads of the same application share a first
      // observation. Changing the input invalidates it. Handlers always run independently.
      const program = await g.lookup(g.stdlib,'eval')
      const input = await g.named({scope:await g.index(1),term:g.empty})
      let reads = 0
      const rows = g.store.rows
      g.store.rows = h=>{ if (h===program) reads++; return rows(h) }
      const first = ()=>callId(g,'eval',input)
      const [expected,duplicate] = await Promise.all([first(),first()])
      assert.equal(expected,duplicate)
      const single = reads
      assert.ok(single>0)
      assert.deepEqual(await Promise.all([first(),first()]),[expected,expected])
      assert.equal(reads,single)
      const proofs = []
      await g.query('eval',input,row=>{proofs.push(row.cid)})
      assert.equal(proofs.length,2)
      assert.equal(proofs[0],expected)
      assert.ok(reads>single)
      const completed=reads
      await g.named({unrelated:await g.text('another branch')})
      const replay=[]
      await g.query('eval',input,row=>{replay.push(row.cid)})
      assert.deepEqual(replay,proofs)
      assert.equal(reads,completed)
      // A new input shares the scope but gets no proof of exhaustion
      // from the previous request or a cancelled callback.
      const variant=await g.named({scope:await g.index(1),term:g.empty,other:g.empty})
      await g.query('eval',variant,()=>false)
      const interrupted=reads
      assert.ok(interrupted>completed)
      const resumed=[]
      await g.query('eval',variant,row=>{resumed.push(row.cid)})
      assert.deepEqual(resumed,proofs)
      assert.ok(reads>interrupted)
      // Evict an observed dependency while retaining the application.
      // Its prior first witness can no longer bypass the disk reader.
      const dep=await g.store.make([[await g.text('persisted premise'),g.empty]])
      const request=await g.named({scope:dep,term:g.empty})
      await g.store.save(dep)
      const answer=await callId(g,'eval',request)
      assert.ok(answer)
      const before=reads
      assert.equal(await callId(g,'eval',request),answer)
      assert.equal(reads,before)
      assert.ok(g.store.evict()>0)
      assert.equal(await callId(g,'eval',request),answer)
      assert.ok(reads>before)
      const changed = await g.named({scope:g.empty,term:g.empty})
      assert.equal(await g.call('eval',changed),undefined)
      const cap = await g.symbol('test')
      const scope = await g.bind(g.empty,'test',await g.capability(cap))
      const effect = v=>callId(g,'test',input,{scope,handlers:new Map([[cap,()=>v]])})
      assert.deepEqual(await Promise.all([effect(input),effect(expected)]),[input,expected])
    } finally {
      process.off('worker',count)
      await g.close()
    }
  }
  // An always-ready provider must let the event loop deliver another
  // query and cancel the infinite stream, even with a single core.
  for (const parallelism of [1,2]) {
    const store = memoryStore(), rows = store.rows, infinite = crypto.randomUUID()
    const g = await load({bytes:binary,store,parallelism})
    const controller = new AbortController(), started = Promise.withResolvers()
    let closed = false
    function* forever() {
      try { for (;;) yield [g.empty,g.empty] }
      finally { closed = true }
    }
    store.rows = h=>h===infinite ? forever() : rows(h)
    const pending = g.query('rows',infinite,()=>started.resolve(),{signal:controller.signal})
    try {
      await Promise.race([pending,started.promise])
      await new Promise(setImmediate)
      assert.ok(await callId(g,'rows',await g.index(1)))
    } finally {
      controller.abort()
      await assert.rejects(pending,{name:'AbortError'})
      await g.close()
    }
    assert.ok(closed)
  }
  {
    // One kernel collection, no callback concurrency. A pair of independent
    // program reads must overlap, and a repeated value retains both slots.
    const store=memoryStore()
    const g=await load({bytes:binary,store,parallelism:2})
    try {
      const scope=await g.lookup(g.stdlib,'template')
      const literal=value=>callId(g,'literal',{value},{scope})
      const x=await g.symbol('x'), y=await g.symbol('y')
      const left=await literal(x), right=await literal(y)
      const [[,collector]]=store.rows(left)
      const keys=await Promise.all([0,1,2].map(async i=>literal(await g.index(i))))
      const plan=store.make([[left,keys[0]],[right,keys[1]],[left,keys[2]]])
      const collect=async plan=>store.make([[await g.record(plan),collector]])
      const program=await collect(plan)
      const [[,first],[,second]]=store.rows(plan)
      const [[config]]=store.rows(program)
      const wrappers=new Set(store.rows(plan).map(row=>store.make([row])))
      const make=store.make
      let configReads=0, wrapped=0
      store.make=pairs=>{
        const h=make(pairs)
        if (wrappers.has(h)) wrapped++
        return h
      }
      const rows=store.rows, entered=new Set(), ready=Promise.withResolvers()
      let expired=false
      const timer=setTimeout(()=>{expired=true;ready.resolve()},5000)
      store.rows=h=>{
        if (h===config) configReads++
        if (h!==first && h!==second) return rows(h)
        entered.add(h)
        if (entered.size===2) ready.resolve()
        return ready.promise.then(()=>rows(h))
      }
      const result=await callId(g,'collect',g.empty,{scope:await g.named({collect:program})})
      clearTimeout(timer)
      store.rows=rows
      store.make=make
      assert.equal(expired,false)
      assert.equal(entered.size,2)
      assert.equal(configReads,1)
      assert.equal(wrapped,0)
      assert.equal(result,await g.record(x,y,x))
      // One graph call builds the same record program as repeated field
      // insertion. Keys are data, including the empty node at position zero.
      const fields=await g.record(left,right,left)
      const build=args=>callId(g,'record',args,{scope})
      let base=await g.lookup(scope,'empty')
      for (const [value,key] of rows(fields))
        base=await callId(g,'field',{base,key,value},{scope})
      assert.equal(await build({fields}),base)
      const closed=await build({fields,grants:g.empty})
      const run=async fn=>callId(g,'collect',g.empty,{scope:await g.named({collect:fn})})
      assert.equal(await run(closed),result)
      assert.equal(await run(await build({fields:g.empty})),g.empty)
      const formats=await g.lookup(g.stdlib,'formats')
      const data=await g.lookup(g.stdlib,'data')
      const sources={}, lenses={}, reads={}
      for (const [name,text] of Object.entries({
        markdown:'# Hello λ',html:"<p title='{{title}}'>Hello</p>",yaml:"title: 'Hello' # keep"
      })) {
        const source=await callId(g,'string',{value:await g.text(text)},{scope:data})
        const lens=await g.lookup(formats,name)
        sources[name]=source
        lenses[name]=lens
        reads[name]=await callId(g,'call',{
          fn:await g.lookup(lens,'get'),args:await literal(await g.named({source}))
        },{scope})
      }
      // Hold each typed source until another lens enters its parser.
      const batch=await build({fields:await g.named(reads),grants:g.empty})
      const pending=new Set(Object.values(sources)), gate=Promise.withResolvers()
      let timedOut=false
      const deadline=setTimeout(()=>{timedOut=true;gate.resolve()},10000)
      store.rows=h=>{
        if (!pending.delete(h)) return rows(h)
        if (pending.size<=1) gate.resolve()
        return gate.promise.then(()=>rows(h))
      }
      let trees
      try { trees=await run(batch) }
      finally { clearTimeout(deadline); store.rows=rows }
      assert.equal(timedOut,false)
      assert.equal(pending.size,0)
      const tree=async name=>g.decodeValue(await g.lookup(trees,name))
      assert.equal((await tree('markdown'))[0].name,'Pudding.Block.heading')
      assert.equal((await tree('html')).fields.children[0].fields.attributes[0].fields.value.fields.val,'{{title}}')
      assert.equal((await tree('yaml')).fields.title,'Hello')
      assert.equal(await callId(g,'put',{source:sources.html,value:await g.lookup(trees,'markdown')},
        {scope:lenses.html}),undefined)
      const raw=await callId(g,'string',{value:await g.text('<!-- unfinished')},{scope:data})
      const pair=await callId(g,'parse',raw,{scope:lenses.html})
      assert.equal((await g.decodeValue(await g.at(pair,0))).name,'Html.raw')
      assert.equal(await callId(g,'print',pair,{scope:lenses.html}),raw)
      for (const [name,source] of Object.entries(sources)) {
        const value=await g.lookup(trees,name)
        assert.equal(await callId(g,'put',{source,value},{scope:lenses[name]}),source)
      }
      console.log('Passed overlapping standalone format lenses and exact round trips')
      const badScope=await build({fields,grants:x})
      await assert.rejects(run(badScope),/empty grant scope/)
      // Beyond the short config scan, seek the full fibre, including
      // ambiguous fields that were outside the scanned prefix.
      const extra=await Promise.all(Array.from({length:12},async (_,i)=>[x,await g.index(i+20)]))
      const wide=store.make([[store.make([...rows(config),...extra]),collector]])
      assert.equal(await callId(g,'collect',g.empty,{scope:await g.named({collect:wide})}),result)
      const invalid=store.make([[store.make([...rows(config),...extra,[x,g.empty]]),collector]])
      await assert.rejects(callId(g,'collect',g.empty,{scope:await g.named({collect:invalid})}),/ambiguous plan/)
      const controller=new AbortController()
      const stopped=new Set(), waiting=new Set()
      store.rows=h=>{
        if (h!==first && h!==second) return rows(h)
        return (async function*(){
          waiting.add(h)
          try {
            if (waiting.size===2) controller.abort()
            if (!controller.signal.aborted)
              await new Promise(resolve=>controller.signal.addEventListener('abort',resolve,{once:true}))
            yield* rows(h)
          } finally {stopped.add(h)}
        })()
      }
      const cancelTimer=setTimeout(()=>controller.abort(),5000)
      await assert.rejects(callId(g,'collect',g.empty,{
        scope:await g.named({collect:closed}),handlers:new Map(),signal:controller.signal
      }),{name:'AbortError'})
      clearTimeout(cancelTimer)
      store.rows=rows
      assert.equal(stopped.size,2)
      // A failed batch reports the first missing field in plan order.
      const need=async key=>callId(g,'input',{key},{scope})
      const holes=store.make([[await need(x),keys[0]],[await need(y),keys[1]]])
      const missing=await collect(holes)
      const stub=await g.named({collect:missing})
      const getMissing=async handlers=>{
        const fields=[]
        await g.query('collect',g.empty,assert.fail,{scope:stub,handlers,onMissing:k=>fields.push(k)})
        return fields
      }
      const ordered=await getMissing(new Map())
      assert.equal(ordered.length,1)
      assert.deepEqual(await getMissing(),ordered)
      // No implicit reordering of granted operations.
      const cap=await g.symbol('operation')
      const side=await g.capability(cap)
      const actions=await collect(store.make([[side,keys[0]],[side,keys[1]]]))
      let count=0
      const handlers=new Map([[cap,async()=>++count===1 ? x : y]])
      const target=await g.named({collect:actions})
      const effect=await callId(g,'collect',g.empty,{scope:target,handlers})
      assert.equal(count,2)
      assert.deepEqual(new Set([await g.at(effect,0),await g.at(effect,1)]),new Set([x,y]))
      const isolated=await build({fields:await g.record(side,side),grants:g.empty})
      const restricted=await g.named({collect:isolated})
      await assert.rejects(callId(g,'collect',g.empty,{scope:restricted,handlers}),/No handler/)
      assert.equal(count,2)
    } finally {await g.close()}
  }
  // Both suspended tokens must still be able to close on their original
  // heaps when a graph is closed during delivery.
  {
    const g = await load({bytes:binary,store:memoryStore(),parallelism:2})
    const resume = Promise.withResolvers(), ready = Promise.withResolvers()
    const node = await g.index(1)
    let entered = 0
    const pause = ()=>g.query('rows',node,async ()=>{
      if (++entered===2) ready.resolve()
      await resume.promise
      return false
    })
    const both = Promise.all([pause(),pause()])
    await Promise.race([ready.promise,both])
    const closing = g.close()
    resume.resolve()
    assert.deepEqual(await both,[false,false])
    await closing
  }
  console.log('Passed bound outline patterns, typed casts, concurrent streams and independent cancellation')
  process.exit(0)
}
// Signed additions commute. Device keys are pinned by the founding root,
// and never come from the peer that happens to deliver a ballot.
if (process.argv[2]==='--replica') {
  const {createServer} = await import('node:http')
  const {once} = await import('node:events')
  const {mkdtemp,rm} = await import('node:fs/promises')
  const {tmpdir} = await import('node:os')
  const {join} = await import('node:path')
  const dir = await mkdtemp(join(tmpdir(),'graphlang-replicas-'))
  const host = await load({name:join(dir,'a')})
  const clients = ['a','b','c'].map(client=>({user:'owner',client,token:crypto.randomUUID()}))
  const authenticate = req=>clients.find(c=>req.headers.authorization==='Bearer '+c.token)
  const http = createServer((req,res)=>host.register(req,res,{authenticate}))
  const stores = [host]
  const boards = [], imports = []
  try {
    http.listen(0,'127.0.0.1')
    await once(http,'listening')
    const endpoint = 'http://127.0.0.1:'+http.address().port
    const deviceKeys = await Promise.all(clients.map(()=>crypto.subtle.generateKey('Ed25519',false,['sign','verify'])))
    const open = async i=>{
      // The same server and device on a different endpoint must not match.
      const g = await load({name:join(dir,clients[i].client),endpoint:endpoint+'/other',credentials:()=>clients[i],deviceKey:deviceKeys[i]})
      await g.connected()
      return g
    }
    stores.push(await open(1),await open(2))
    // Two outbound peers. The directory never mounts the group.
    {
      const [,a,b] = stores
      const team = await a.createGroup()
      boards.push(team)
      const {member:via} = await a.groupMember(), card = await b.groupMember()
      await (await team.read()).invite({member:await a.adopt(b,card.member),author:await a.adopt(b,card.author),via})
      const root = (await team.read()).root
      const joined = await b.joinGroup(team.id,{root,via})
      boards.push(joined)
      const move = async (sender,receiver,state)=>{
        const changed = Promise.withResolvers()
        const signal = AbortSignal.timeout(90000)
        signal.addEventListener('abort',()=>changed.reject(Error('No relayed state')),{once:true})
        const stop = await receiver.watch(v=>{if(v.state===state) changed.resolve()},{signal})
        try {
          await (await sender.read()).propose(state)
          await changed.promise
        } finally { await stop() }
      }
      await move(joined,team,await b.text('from b'))
      await move(team,joined,await a.text('from a'))
      await host.depend(team.id,assert.fail,{live:false})
      team.close()
      joined.close()
      boards.length = 0
      console.log('Passed bidirectional group replication between outbound clients without a directory replica')
    }
    const home = await host.lookup(host.stdlib,'home')
    const scope = await host.lookup(home,'replica')
    const group = await host.text('test group')
    const device = async i=>callId(host,'member',{user:await host.text(clients[i].user),client:await host.text(clients[i].client)},{scope:home})
    const creds = await Promise.all(stores.map((g,i)=>g.signatures(deviceKeys[i])))
    const keys = await host.store.make(await Promise.all(creds.map(async ({author},i)=>[await device(i),await host.adopt(stores[i],author)])))
    const here = await host.text(new URL(endpoint).href)
    const writes = await host.store.make([[here,await device(1)],[await device(1),here],
      [here,await device(2)],[await device(2),here]])
    const config = async k=>host.named({keys,writes,decision:await callId(host,'quorum',{threshold:await host.index(k)},{scope})})
    {
      const roles=await host.lookup(await host.lookup(host.stdlib,'group'),'roles')
      const roleCall=(op,args)=>callId(host,op,args,{scope:roles})
      const group=await host.text('roles test')
      const root=await host.named({keys,writes:host.empty,decision:await callId(host,'quorum',{threshold:await host.index(1)},{scope})})
      const board=await host.mount(group,scope,{root,here},{handlers:creds[0].verify})
      boards.push(board)
      const current=async()=>{
        let snapshot
        await host.depend(group,v=>{snapshot=v.root},{live:false})
        return snapshot
      }
      const approve=async change=>board.local('record',await callId(host,'endorse',
        {group,root,change,snapshot:await current(),author:creds[0].author},{scope,handlers:creds[0].sign}))
      const name=await host.symbol('editor'),author=creds[1].author
      const resource=await host.symbol('publish'),thread=await host.symbol('role-thread')
      const other=await host.symbol('other-thread')
      const modality=await host.lookup(await host.lookup(host.stdlib,'modality'),'linear')
      const key=await roleCall('key',{name,author})
      const value=await roleCall('template',{resource,modality,thread})
      const slot=await roleCall('term',{group,name,author})
      assert.equal(await roleCall('resolve',{slot,snapshot:await current()}),host.empty)
      await approve(await host.named({key,value}))
      const binding=await roleCall('resolve',{slot,snapshot:await current()})
      assert.equal(await host.lookup(binding,'member'),await device(1))
      const lease=await host.mount(slot,await host.lookup(roles,'lease'),{})
      boards.push(lease)
      const claim=await host.subpeer(slot,await host.symbol('assume'))
      const role=await roleCall('role',{group,name}),grant=await roleCall('grant',{group,name,resource})
      const clause=await host.clause({role,grant,member:await device(1)},resource)
      for (const term of [thread,other]) await host.rewrite(term,undefined,clause)
      const [,client,stranger]=stores
      const peer=await client.connected()
      const denied=async (g,term)=>g.depend(term,()=>assert.fail('role leaked'),{peer:await g.connected(),live:false})
      await denied(client,thread)
      await assert.rejects(stranger.submit(await stranger.connected(),claim,await stranger.adopt(host,binding)))
      assert.equal(await client.submit(peer,claim,client.empty),binding)
      await denied(stranger,thread)
      await denied(client,other)
      // A second group uses the same role name, device and resource.
      // Only complete bindings can match a clause, even on the same thread.
      const group2=await host.text('second group')
      const board2=await host.mount(group2,scope,{root,here},{handlers:creds[0].verify})
      boards.push(board2)
      const current2=async()=>{
        let snapshot
        await host.depend(group2,v=>{snapshot=v.root},{live:false})
        return snapshot
      }
      const mode2=await host.lookup(await host.lookup(host.stdlib,'modality'),'shared')
      const template2=await roleCall('template',{resource,modality:mode2})
      await board2.local('record',await callId(host,'endorse',{group:group2,root,snapshot:await current2(),
        change:await host.named({key,value:template2}),author:creds[0].author},{scope,handlers:creds[0].sign}))
      const slot2=await roleCall('term',{group:group2,name,author})
      const lease2=await host.mount(slot2,await host.lookup(roles,'lease'),{})
      boards.push(lease2)
      const claim2=await host.subpeer(slot2,await host.symbol('assume'))
      const role2=await roleCall('role',{group:group2,name})
      const grant2=await roleCall('grant',{group:group2,name,resource})
      const access=await host.symbol('second-group-access')
      await host.rewrite(access,undefined,await host.clause({role:role2,grant:grant2},resource))
      await host.rewrite(thread,undefined,await host.clause({role,grant:grant2},group2))
      const read=async term=>{
        const answers=[]
        await client.depend(term,v=>answers.push(v.root),{peer,live:false})
        return answers
      }
      await denied(client,access)
      assert.equal(await client.submit(peer,claim2,client.empty),
        await roleCall('resolve',{slot:slot2,snapshot:await current2()}))
      assert.deepEqual(await read(thread),[resource])
      assert.deepEqual(await read(access),[resource])
      await denied(client,other)
      const visible=Promise.withResolvers(),lost=Promise.withResolvers()
      const signal=AbortSignal.timeout(30000)
      const stop=await client.depend(thread,(v,old)=>v ? visible.resolve(v.root) : lost.resolve(old),{peer,signal})
      const wait=p=>Promise.race([p,new Promise((_,reject)=>signal.addEventListener('abort',()=>reject(signal.reason),{once:true}))])
      try {
        assert.equal(await wait(visible.promise),resource)
        const head=await host.lookup(await current(),'head')
        await approve(await callId(host,'propose',{root,head,state:host.empty},{scope}))
        await wait(lost.promise)
        await denied(client,thread)
        assert.deepEqual(await read(access),[resource])
      } finally {
        await stop()
        for (const mount of boards.splice(boards.indexOf(board))) mount.close()
      }
      console.log('Passed group role resolution, device and thread isolation, and live withdrawal')
    }
    {
      const term = await host.text('withdrawal')
      const root = await config(3)
      const board = await host.mount(term,scope,{root,here},{handlers:creds[0].verify})
      const current = async ()=>{
        let snapshot
        await host.depend(term,v=>{snapshot=v.root},{live:false})
        return snapshot
      }
      const head = await host.lookup(await current(),'head')
      const change = await callId(host,'propose',{root,head,state:await host.text('pending')},{scope})
      const cast = async (i,operation)=>{
        const {author,sign} = await host.signatures(deviceKeys[i])
        const envelope = await callId(host,operation,{group:term,root,author,change,snapshot:await current()},{scope,handlers:sign})
        await board.local('record',envelope)
        return envelope
      }
      const first = await cast(0,'endorse')
      await cast(1,'endorse')
      await cast(0,'revoke')
      const review = await callId(host,'review',{snapshot:await current(),change},{scope})
      assert.deepEqual(await Array.fromAsync(host.store.rows(await host.lookup(review,'votes'))),
        [[await host.symbol('approve'),await device(1)]])
      await cast(1,'revoke')
      await board.local('record',first)
      assert.equal(await host.lookup(await current(),'requests'),host.empty)
      assert.equal(await host.lookup(await current(),'head'),head)
      await cast(0,'endorse')
      assert.notEqual(await host.lookup(await current(),'requests'),host.empty)
      board.close()
    }
    const root = await config(2)
    for (const [i,g] of stores.entries()) {
      if (i) { await g.adopt(host,root); await g.adopt(host,group) }
      boards.push(await g.mount(group,scope,{root,here:i ? await device(i) : here},{handlers:creds[i].verify}))
    }
    const unlisted = await host.named({device:await device(1),endpoint:await host.text(endpoint+'/other')})
    const target = await host.named({device:await device(1),endpoint:here})
    const route = async (peer,edges)=>callId(host,'follow',{
      snapshot:await host.named({here:await device(1),root:await host.named({writes:edges})}),peer
    },{scope})
    assert.equal(await route(unlisted,writes),host.empty)
    const record = await host.symbol('record')
    assert.equal(await route(target,await host.store.make([[await device(1),here]])),await host.named({push:record}))
    assert.equal(await route(target,await host.store.make([[here,await device(1)]])),await host.named({pull:record}))
    const change = async (g,name)=>g.named({key:await g.text(name),value:await g.text('yes')})
    const snapshotOf = async (g,term)=>{
      let value
      await g.depend(term,v=>{value=v.root},{live:false})
      return value
    }
    const vote = async (i,name,authority=root,signer=creds[i])=>{
      const {author,sign} = signer
      return callId(stores[i],'endorse',{group,snapshot:await snapshotOf(stores[i],group),root:authority,author,change:await change(stores[i],name)},{scope,handlers:sign})
    }
    const state = async i=>{
      const g = stores[i]
      let snapshot
      await g.depend(group,v=>{snapshot=v.root},{live:false})
      return callId(g,'state',await g.lookup(snapshot,'head'))
    }
    const until = async (i,expected)=>{
      const g = stores[i], done = Promise.withResolvers()
      const signal = AbortSignal.timeout(90000)
      signal.addEventListener('abort',()=>done.reject(Error('Replica '+i+' did not converge')),{once:true})
      const stop = await g.depend(group,async v=>{
        if (v && await callId(g,'state',await g.lookup(v.root,'head'))===expected) done.resolve()
      },{live:true,signal})
      try { await done.promise } finally { await stop() }
    }
    const put = (i,ballot)=>boards[i].local('record',ballot)
    const first = await vote(0,'A')
    const message = await host.lookup(first,'message')
    const forged = await host.named({message:await host.lookup(await vote(0,'B'),'message'),signature:await host.lookup(first,'signature')})
    await assert.rejects(put(0,forged))
    await assert.rejects(put(0,await vote(0,'A',await config(1))))
    const outsider = await host.signatures(await crypto.subtle.generateKey('Ed25519',false,['sign','verify']))
    await assert.rejects(put(0,await vote(0,'A',root,outsider)))
    await assert.rejects(put(0,await vote(0,'A',root,{...outsider,author:await host.lookup(message,'author')})))
    await put(0,first)
    await put(0,first)
    await put(1,await vote(1,'B'))
    await put(2,await vote(2,'A'))
    for (const i of stores.keys()) assert.equal(await state(i),host.empty)
    const link = async i=>{
      const connection = await stores[i].importStore(endpoint,{credentials:()=>clients[i]})
      imports.push(connection)
      return connection.close
    }
    const detach = await link(1)
    await link(2)
    const grantA = await host.named({A:await host.text('yes')})
    await Promise.all(stores.map((_,i)=>until(i,grantA)))
    const proofs = async (i,name)=>{
      const g = stores[i]
      let snapshot
      await g.depend(group,v=>{snapshot=v.root},{live:false})
      return Array.fromAsync(ids(g,await g.lookup(scope,'evidence'),{snapshot,change:await change(g,name)}))
    }
    const evidence = await proofs(1,'A')
    assert.equal(evidence.length,2)
    assert.ok(evidence.includes(first))
    await detach()
    await put(2,await vote(2,'B'))
    const both = await host.named({A:await host.text('yes'),B:await host.text('yes')})
    await until(0,both)
    assert.equal(await state(1),grantA)
    boards[1].close()
    await stores[1].close()
    stores[1]=await open(1)
    boards[1]=await stores[1].mount(group,scope,undefined,{handlers:(await stores[1].signatures()).verify})
    assert.equal(await state(1),grantA)
    assert.deepEqual(await proofs(1,'A'),evidence)
    await link(1)
    await Promise.all(stores.map((_,i)=>until(i,both)))
    assert.deepEqual(await proofs(1,'B'),await proofs(0,'B'))
    // A single endorsement decides offline under a different root. Neither
    // replaying it in another group nor changing just the root is valid.
    const solo = await host.text('independent group')
    const authority = await host.named({keys,decision:await callId(host,'quorum',{threshold:await host.index(1)},{scope}),
      writes:await host.store.make([[await device(1),here],[here,await device(2)]])})
    const offline = await host.mount(solo,scope,{root:authority,here},{handlers:creds[0].verify})
    boards.push(offline)
    const cmd = await host.named({program:await host.text('example'),args:host.empty})
    const process = await host.lookup(host.stdlib,'subprocess')
    const action = await callId(host,'action',{command:cmd,cwd:await host.text('/example')},{scope:process})
    const allow = await host.lookup(home,'allow')
    const endorse = async (group,change)=>callId(host,'endorse',{group,snapshot:await snapshotOf(host,solo),root:authority,author:creds[0].author,change},
      {scope,handlers:creds[0].sign})
    const grant = await host.named({key:action,value:allow})
    await assert.rejects(offline.local('record',await endorse(group,grant)))
    const head = await offline.local('record',await endorse(solo,grant))
    let snapshot
    await host.depend(solo,v=>{snapshot=v.root},{live:false})
    const permit = await callId(host,'authorize',{home:solo,snapshot,action,actor:await device(0),input:cmd},{scope:home})
    assert.equal(await host.lookup(permit,'head'),head)
    const next = await offline.local('record',await endorse(solo,await change(host,'unrelated')))
    assert.notEqual(next,head)
    const handlers = new Map([[await host.lookup(process,'handler'),command=>command]])
    const launch = async head=>callId(host,'launch',{permit,snapshot:await host.named({head})},{scope:process,handlers})
    assert.equal(await launch(next),cmd)
    const conflict = await offline.local('record',await endorse(solo,await host.named({key:action,value:await host.lookup(home,'ask')})))
    await assert.rejects(launch(conflict),/Unresolved/)
    const log = await host.subpeer(solo,record)
    const extra = await endorse(solo,await change(host,'forwarded'))
    const [_,writer,reader] = stores
    await writer.submit(await writer.connected(),log,await writer.adopt(host,extra))
    await assert.rejects(reader.submit(await reader.connected(),log,await reader.adopt(host,extra)),/unavailable/)
    for (const alias of [solo,log]) await writer.depend(alias,()=>assert.fail('write-only device read evidence'),{live:false,peer:await writer.connected()})
    let received = false
    await reader.depend(log,v=>{ if (v?.root===extra) received=true },{live:false,peer:await reader.connected()})
    assert.equal(received,true)
    console.log('Passed graph-selected peer paths and directional write grants')
    console.log('Passed single-vote home authorization, unrelated changes and conflicting policy checks')
    console.log('Passed signed 2-of-3 replication, independent additions, tamper rejection, partition and restart')
    // A normal UI only observes the group and submits edits against a view.
    for (const board of boards.slice(0,3)) board.close()
    const openGroup = i=>stores[i].group(group,{key:deviceKeys[i]})
    const teams = await Promise.all(stores.map((_,i)=>openGroup(i)))
    boards.push(...teams)
    const [owner,second,third] = teams
    const waitView = async (team,predicate)=>{
      const ready = Promise.withResolvers(), signal = AbortSignal.timeout(90000)
      signal.addEventListener('abort',()=>ready.reject(Error('Missing group update on replica '+teams.indexOf(team)+' for '+predicate)),{once:true})
      const stop = await team.watch(view=>{if(predicate(view)) ready.resolve(view)},{signal})
      try { return await ready.promise } finally { await stop() }
    }
    const abandoned = await (await owner.read()).propose(await host.text('withdraw me'))
    await waitView(second,v=>v.proposals.some(p=>p.id===abandoned))
    await owner.revoke(abandoned)
    await waitView(second,v=>!v.proposals.some(p=>p.id===abandoned))
    const original = await owner.read()
    const replacement = await host.text('new shared state')
    const tx = await owner.prepare()
    tx.setResult(replacement)
    const queue = await host.symbol('review queue')
    await assert.rejects(tx.commit())
    assert.equal((await owner.read()).proposals.length,original.proposals.length)
    const submitted = await tx.commit(queue)
    const id = submitted.task.change
    assert.equal((await owner.tasks(queue))[0].change,id)
    const pending = await waitView(second,v=>v.proposals.some(p=>p.id===id))
    assert.equal(pending.state,both)
    assert.equal(pending.proposals.find(p=>p.id===id).votes[0].choice,'approve')
    await second.refuse(id)
    await waitView(owner,v=>v.proposals.some(p=>p.id===id && p.votes.some(x=>x.choice==='refuse')))
    await assert.rejects(second.approve(id))
    await waitView(third,v=>v.proposals.some(p=>p.id===id))
    await third.approve(id)
    await Promise.all(teams.map(team=>waitView(team,v=>v.state===replacement)))
    assert.deepEqual(await owner.tasks(queue),[])
    await assert.rejects(original.propose(host.empty))
    const changeRule = await (await owner.read()).consensus(1)
    await waitView(second,v=>v.proposals.some(p=>p.id===changeRule))
    await second.approve(changeRule)
    await Promise.all(teams.map(team=>waitView(team,v=>v.decision!==original.decision)))
    const guest = await callId(host,'member',{user:await host.text('visitor'),client:await host.text('device')},{scope:home})
    await (await owner.read()).invite({member:guest,author:outsider.author,endpoint})
    await Promise.all(teams.map(team=>waitView(team,v=>v.members.length===4)))
    const four = await owner.read()
    assert.ok(four.members.some(m=>m.member===guest))
    await four.kick(creds[2].author)
    await waitView(second,v=>v.members.length===3)
    await waitView(third,v=>v.members.length===3)
    await assert.rejects((await third.read()).propose(host.empty))
    await (await second.read()).propose(host.empty)
    await waitView(owner,v=>v.state===host.empty)
    assert.equal((await third.read()).state,replacement)
    console.log('Passed group views, votes, state replacement, consensus change, invitation and removal')
    // Disconnect both stores and give each a different locally approved
    // child. They will observe those children in opposite orders.
    for (const connection of imports.splice(0)) await connection.close()
    const base = await owner.read()
    const otherBase = await second.read()
    assert.equal(base.head,otherBase.head)
    const red = await host.text('red'), blue = await stores[1].text('blue')
    await base.propose(red)
    await otherBase.propose(blue)
    const redRoot = (await owner.read()).root
    const blueRoot = (await second.read()).root
    // Effects are private receipts on the device which performed them.
    // Choosing a sibling should undo the losing branch only.
    let reversals = 0
    const cap = await stores[1].symbol('reserve')
    const inverse = async record=>{
      assert.equal(await stores[1].lookup(record,'result'),blue)
      reversals++
      return blue
    }
    const reserve = await second.effect(cap,input=>input,{reverse:inverse})
    const manual = await second.effect(await stores[1].symbol('send'),input=>input,{title:'Undo delivery'})
    const failing = await second.effect(await stores[1].symbol('notify'),input=>input,{
      reverse:()=>{ throw Error('Service offline') },title:'Undo notification'})
    const keep = await owner.effect(await host.symbol('keep'),input=>input)
    const perform = async (g,key,handler,input)=>Array.fromAsync(ids(g,await g.capability(key),input,{
      handlers:new Map([[key,handler]])}))
    assert.deepEqual(await perform(stores[1],cap,reserve,blue),[blue])
    await manual(blue)
    await failing(blue)
    await keep(red)
    await link(1)
    const [left,right] = await Promise.all([owner,second].map(t=>waitView(t,v=>v.merge)))
    assert.equal(left.merge.base,base.head)
    assert.equal(left.root,right.root)
    assert.equal(left.head,right.head)
    assert.equal(left.state,right.state)
    assert.deepEqual(new Set(left.merge.options.map(x=>x.option)),new Set([redRoot,blueRoot]))
    const crimson = await host.text('crimson')
    await (await owner.read(redRoot)).propose(crimson)
    const edited = await waitView(second,v=>v.merge?.options.some(x=>x.state===crimson))
    assert.equal(edited.head,left.head)
    assert.equal(reversals,0)
    assert.ok((await second.effects()).every(r=>!r.task && !r.proof))
    await edited.choose(redRoot)
    const resolved = await waitView(owner,v=>v.state===crimson)
    assert.equal(resolved.merge,undefined)
    assert.equal((await owner.read(blueRoot)).state,blue)
    const settled = Promise.withResolvers()
    const signal = AbortSignal.timeout(90000)
    signal.addEventListener('abort',()=>settled.reject(Error('Missing effect receipts')),{once:true})
    const stopEffects = await second.watchEffects(rows=>{
      if (rows.filter(r=>r.proof).length===1 && rows.filter(r=>r.task).length===2) settled.resolve(rows)
    },{signal})
    const receipts = await settled.promise
    await stopEffects()
    assert.equal(reversals,1)
    assert.equal((await owner.effects()).length,1)
    assert.ok((await owner.effects()).every(r=>!r.task && !r.proof))
    const titles = []
    for (const row of receipts) {
      await assert.rejects(second.undo(row.id))
      if (!row.task) continue
      titles.push(await stores[1].readText(await stores[1].lookup(row.task,'title')))
      await second.completeUndo(row.id,blue)
    }
    assert.deepEqual(titles.sort(),['Undo delivery','Undo notification'])
    assert.ok((await second.effects()).every(r=>r.proof))
    assert.equal(reversals,1)
    console.log('Passed automatic reversal, private task fallback, completion proofs and single claim')
    console.log('Passed deterministic merge across a partition, branch extension, choice and retained alternative')
  } finally {
    for (const board of boards) board.close()
    for (const connection of imports) await connection.close()
    for (const g of stores.reverse()) await g.close()
    http.closeAllConnections()
    http.close()
    await rm(dir,{recursive:true,force:true})
  }
  process.exit(0)
}
// The local project launches ordinary child processes. A connected peer
// may invoke an explicit grant without hosting a process handler itself.
if (process.argv[2]==='--browser') {
  const {createServer} = await import('node:http')
  const {spawn} = await import('node:child_process')
  const {once} = await import('node:events')
  const {mkdtemp,readFile,rm} = await import('node:fs/promises')
  const {tmpdir} = await import('node:os')
  const {join} = await import('node:path')
  const dir = await mkdtemp(join(tmpdir(),'graphlang-launch-'))
  const host = await openProject(join(dir,'project'),{create:{ref:'main'}})
  const web = {user:'visitor',client:'chrome',token:crypto.randomUUID()}
  const device = {user:'operator',client:'desktop',token:crypto.randomUUID()}
  const laptop = {user:device.user,client:'laptop',token:crypto.randomUUID()}
  const authenticate = req=>[web,device,laptop].find(c=>req.headers.authorization==='Bearer '+c.token)
  const done = Promise.withResolvers()
  const wrapper = readFileSync(new URL('../dist/graphlang-wasm.mjs',import.meta.url))
  const http = createServer(async(req,res)=>{
    if (req.url==='/') return res.writeHead(200,{'Content-Type':'text/html'}).end(page(offer.port))
    if (req.url==='/graphlang-wasm.mjs') return res.writeHead(200,{'Content-Type':'text/javascript'}).end(wrapper)
    if (req.url==='/graphlang.wasm') return res.end(binary)
    if (req.url.startsWith('/peer?')) return host.register(req,res,{authenticate})
    if (req.url==='/result') {
      let result = ''
      for await (const part of req) result+=part
      res.end()
      if (result==='ok') done.resolve()
      else done.reject(Error(result))
      return
    }
    res.writeHead(404).end()
  })
  const page = exposedPort=>`<script type="module">
    import {load,subprocess} from '/graphlang-wasm.mjs'
    async function denied(action,pattern) {
      try { await action() } catch (e) { if (pattern.test(e.message)) return; throw e }
      throw Error('Unexpected browser authority')
    }
    async function check() {
      const g = await load({parallelism:2,endpoint:'/peer',credentials:()=> (${JSON.stringify(web)})})
      await (${parallelReads})(g)
      const peer = await g.connected()
      const who = await g.symbol('test.identity')
      const forged = await g.named({user:await g.text('operator')})
      const inspect = async view=>{
        for (const key of ['user','client','session']) {
          const actual = await view.lookup(view.root,key)
          const expected = g.identity(peer)[key]
          if (await view.readText(actual)!==expected)
            throw Error('Wrong direct caller '+key)
        }
      }
      await Promise.all([g.callPeer(peer,who,forged,inspect),g.callPeer(peer,who,g.empty,inspect)])
      const profile = await g.groupMember()
      if ((await g.groupMember()).author!==profile.author) throw Error('Browser signing key changed')
      const command = await g.named({program:await g.text('/bin/bash'),
        args:await g.record(await g.text('-c'),await g.text('echo ran >> marker'))})
      const scope = await g.lookup(g.stdlib,'subprocess')
      await denied(()=>g.call('run',command,{scope}),/No handler/)
      await denied(()=>subprocess(g,command),/No subprocess handler/)
      const port = await g.lookup(scope,'handler')
      await denied(()=>g.submit(peer,port,command),/unavailable/)
      await denied(()=>g.submit(peer,'${exposedPort}',command),/unavailable/)
      const project = g.remoteProject('${host.projectId}',{peer,submit:true})
      const confirm = await g.lookup(await g.lookup(g.stdlib,'confirm'),'handler')
      const unit = await g.lookup(await g.lookup(g.stdlib,'data'),'unit')
      await g.rewrite(confirm,undefined,await g.clause({side:await g.symbol('server')},g.empty))
      g.accept(confirm,({root})=>root===command ? unit : undefined,{relay:true})
      const ticket = await project.submitProject(command)
      await new Promise((resolve,reject)=>project.watchReceipt(ticket,h=>{
        if (h!==ticket) resolve()
      }).catch(reject))
      await denied(()=>g.call('run',command,{scope}),/No handler/)
      await g.close()
      return 'ok'
    }
    check().catch(e=>String(e)+' '+e.stack).then(body=>fetch('/result',{method:'POST',body}))
  </script>`
  let chrome, remote, other, offer
  const timeout = setTimeout(()=>done.reject(Error('Browser test timed out')),240000)
  try {
    http.listen(0,'127.0.0.1')
    await once(http,'listening')
    const url = 'http://127.0.0.1:'+http.address().port
    const checkout = join(dir,'desktop')
    const offline = await openProject(checkout,{create:{ref:'main'}})
    const localID = offline.projectId
    await offline.close()
    remote = await openProject(checkout,{endpoint:url+'/peer',credentials:()=>device})
    const peer = await remote.connected()
    const addressOnly = view=>view.root
    const who = await host.symbol('test.identity')
    await host.rewrite(who,undefined,await host.clause({client:await host.text(web.client)},host.empty))
    const exposeIdentity = (_,grant,source)=>{
      assert.equal(source.identity.user,web.user)
      assert.equal(source.identity.client,web.client)
      return source.actor
    }
    host.accept(who,exposeIdentity,{reply:true})
    await assert.rejects(remote.callPeer(peer,who,remote.empty,addressOnly),/unavailable/)
    const approved = await host.named({program:await host.text('/bin/bash'),
      args:await host.record(await host.text('-c'),await host.text('echo ran >> marker'))})
    const grant = await subprocess(host,approved,{cwd:dir})
    const delegated = await subprocess(host,approved,{cwd:dir})
    const home = await host.symbol('home')
    const policy = await host.lookup(host.stdlib,'home')
    const member = async ({user,client})=>callId(host,'member',{
      user:await host.text(user),client:await host.text(client)
    },{scope:policy})
    const members = await host.record(await member(device))
    let head = await callId(host,'commit',{state:host.empty})
    const board = await host.mount(home,policy,{members,head})
    const privatePort = await host.symbol('test.private')
    await host.rewrite(privatePort,undefined,await host.clause({},host.empty))
    host.accept(privatePort,()=>head,{relay:true})
    await assert.rejects(remote.callPeer(peer,privatePort,remote.empty,addressOnly),/unavailable/)
    other = await load({name:join(dir,'laptop'),endpoint:url+'/peer',credentials:()=>laptop})
    const second = await other.connected()
    const post = async (g,role,value)=>g.submit(await g.connected(),
      await g.subpeer(home,await g.symbol(role)),value)
    const directVote = async (g,candidate)=>{
      await g.depend(home,v=>g.adopt(v,v.root),{live:false,peer:await g.connected()})
      return post(g,'approve',candidate)
    }
    const invitation = await callId(remote,'enroll',{
      head:await remote.adopt(host,head),member:await remote.adopt(host,await member(laptop))
    },{scope:policy})
    const enrollment = await post(remote,'propose',invitation)
    await assert.rejects(post(other,'approve',enrollment),/unavailable/)
    head = enrollment
    async function changePolicy(rule) {
      const state = await remote.store.make([[await remote.lookup(policy,rule),await remote.adopt(host,delegated.action)]])
      const proposal = await remote.named({previous:await remote.adopt(host,head),state})
      const candidate = await post(remote,'propose',proposal)
      await assert.rejects(post(remote,'refuse',candidate),/unavailable/)
      assert.equal(await directVote(other,candidate),candidate)
      head=candidate
    }
    offer = await delegated.expose(home)
    const request = ()=>remote.submit(peer,offer.port,approved)
    await assert.rejects(request(),/unavailable/)
    await changePolicy('ask')
    await assert.rejects(request(),/unavailable/) // no confirmation handler
    offer.revoke()
    let approve = false
    const prompts = []
    const confirm = await host.lookup(await host.lookup(host.stdlib,'confirm'),'handler')
    const unit = await host.lookup(await host.lookup(host.stdlib,'data'),'unit')
    const direct = host.remoteHandler(await member(device),confirm,{direct:true,receive:addressOnly})
    const handlers = new Map([[confirm,direct]])
    const serverGrant = await remote.clause({side:await remote.symbol('server')},remote.empty)
    await remote.rewrite(confirm,undefined,serverGrant)
    const privateHandler = remote.accept(confirm,()=>unit)
    await assert.rejects(direct(host.empty),/unavailable/)
    privateHandler()
    const stopConfirm = remote.accept(confirm,async question=>{
      prompts.push(question.root)
      return approve ? unit : undefined
    },{relay:true})
    // An ordinary client forwarded through this same server lacks its authority.
    await assert.rejects(other.remoteHandler(await member(device),confirm,{receive:addressOnly})(other.empty),/unavailable/)
    offer = await delegated.expose(home,{handlers})
    await assert.rejects(remote.submit(peer,offer.port,remote.empty),/unavailable/)
    assert.equal(prompts.length,0)
    await assert.rejects(request(),/unavailable/)
    assert.equal(prompts.length,1)
    assert.equal(await host.lookup(prompts[0],'action'),delegated.action)
    assert.equal(await host.lookup(await host.lookup(prompts[0],'actor'),'client'),await host.text(device.client))
    await host.exposeProject({writes:[[await host.text(web.user),host.projectId]]})
    const arrived = Promise.withResolvers()
    const stop = await host.depend(host.inbox,v=>{ if (v) arrived.resolve(v.root) },{live:true})
    const executable = process.env.GRAPHLANG_CHROME ?? (process.platform==='darwin'
      ? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome' : 'google-chrome')
    chrome = spawn(executable,['--headless','--no-first-run','--no-default-browser-check','--disable-background-networking',
      '--user-data-dir='+join(dir,'chrome'),url],{stdio:'ignore'})
    chrome.once('error',done.reject)
    chrome.once('exit',code=>done.reject(Error('Chrome exited '+code)))
    // Chrome knows the exact port and command while the desktop grant is live.
    // Merely filing an inbox item must not dispatch it.
    const ticket = await Promise.race([arrived.promise,done.promise])
    await stop()
    const command = await host.lookup(ticket,'input')
    assert.equal(command,approved)
    const pageConfirm = host.remoteHandler(await member(web),confirm,{receive:addressOnly})
    assert.equal(await pageConfirm(host.empty),undefined)
    assert.equal(await pageConfirm(command),unit)
    await assert.rejects(callId(host,'run',command,{scope:await host.lookup(host.stdlib,'subprocess')}),/No handler/)
    await assert.rejects(readFile(join(dir,'marker')),{code:'ENOENT'})
    assert.equal(grant.child,undefined)
    assert.equal(delegated.child,undefined)
    const exited = async child=>assert.equal(child.exitCode ?? (await once(child,'exit'))[0],0)
    // Local approval requires no registration or connection for the child.
    const pid = await callId(host,'run',command,grant)
    assert.equal(await host.readText(pid),String(grant.child.pid))
    await exited(grant.child)
    assert.equal(await readFile(join(dir,'marker'),'utf8'),'ran\n')
    assert.equal(prompts.length,1)
    approve = true
    const confirmed = await request()
    await exited(delegated.child)
    assert.equal(await host.readText(confirmed),String(delegated.child.pid))
    stopConfirm()
    assert.equal(prompts.length,2)
    await assert.rejects(request(),/unavailable/)
    // Changing policy during a prompt invalidates its continuation.
    const automatic = await subprocess(host,approved,{cwd:dir})
    const asking = Promise.withResolvers(), decision = Promise.withResolvers()
    offer = await automatic.expose(home,{handlers:new Map([[confirm,()=>{
      asking.resolve()
      return decision.promise
    }]])})
    const stale = assert.rejects(request(),/unavailable/)
    await asking.promise
    await changePolicy('allow')
    decision.resolve(unit)
    await stale
    assert.equal(automatic.child,undefined)
    offer.revoke()
    // Only the newly agreed policy can run without a confirmation handler.
    offer = await automatic.expose(home)
    const attempts = await Promise.allSettled([request(),other.submit(second,offer.port,approved)])
    const winners = attempts.filter(r=>r.status==='fulfilled')
    assert.equal(winners.length,1)
    assert.match(attempts.find(r=>r.status==='rejected').reason.message,/unavailable/)
    assert.equal(await host.readText(winners[0].value),String(automatic.child.pid))
    await exited(automatic.child)
    await assert.rejects(remote.submit(peer,offer.port,approved),/unavailable/)
    assert.equal(await readFile(join(dir,'marker'),'utf8'),'ran\nran\nran\n')
    board.close()
    await host.replyProject(ticket,await host.text('finished'))
    await done.promise
    // Both the checkout and the confirmation UI dial out to the directory.
    const rights = {writes:[[localID,await remote.text(device.user)]]}
    await assert.rejects(remote.registerProject())
    await host.grantProjectCreation(device.user)
    assert.equal(await remote.registerProject(),localID)
    await assert.rejects(remote.registerProject())
    const hide = await remote.exposeProject(rights)
    assert.equal(await other.remoteProject(localID,{peer:second}).project(),await remote.project())
    await hide()

    const homeKey = await remote.symbol('home')
    const desktop = await remote.adopt(host,await member(device))
    const ui = await remote.adopt(host,await member(laptop))
    const initial = await callId(remote,'commit',{state:remote.empty})
    const group = await remote.mount(homeKey,policy,{members:await remote.record(desktop,ui),head:initial},{relay:true})
    const run = await subprocess(remote,approved,{cwd:dir})
    const state = await remote.store.make([[await remote.lookup(policy,'ask'),run.action]])
    const proposed = await remote.named({previous:initial,state})
    const vote = async (g,role,value)=>g.remoteHandler(desktop,await g.subpeer(homeKey,await g.symbol(role)),{receive:addressOnly})(value)
    const candidate = await vote(remote,'propose',proposed)
    const unwatch = remote.accept(homeKey,(_,snapshot)=>snapshot,{relay:true})
    // Keep the proposal locally to supply it in the subsequent vote.
    const pending = await other.remoteHandler(desktop,homeKey,{receive:v=>other.adopt(v,v.root)})(other.empty)
    assert.equal(await other.lookup(pending,'head'),initial)
    unwatch()
    assert.equal(await vote(other,'approve',candidate),candidate)
    await other.rewrite(confirm,undefined,await other.clause({
      side:await other.symbol('client'),user:await other.text(device.user),client:await other.text(device.client)
    },other.empty))
    const routed = await run.expose(homeKey,{relay:true,handlers:new Map([[confirm,remote.remoteHandler(ui,confirm,{receive:addressOnly})]])})
    const stranger = await load({name:join(dir,'visitor'),endpoint:url+'/peer',credentials:()=>web})
    try {
      await stranger.connected()
      await assert.rejects(stranger.remoteHandler(desktop,routed.port,{receive:addressOnly})(stranger.empty),/unavailable/)
    } finally { await stranger.close() }
    const launch = other.remoteHandler(desktop,routed.port,{receive:v=>v.readText(v.root)})
    await assert.rejects(launch(approved),/unavailable/)
    let accepted = false, asked = 0
    const cancel = other.accept(confirm,async question=>{
      asked++
      assert.equal(await question.lookup(question.root,'action'),run.action)
      assert.equal(await question.lookup(await question.lookup(question.root,'actor'),'client'),await other.text(laptop.client))
      return accepted ? unit : undefined
    },{relay:true})
    await assert.rejects(launch(approved),/unavailable/)
    assert.equal(asked,1)
    assert.equal(run.child,undefined)
    accepted=true
    const relayed = await launch(approved)
    await exited(run.child)
    assert.equal(relayed,String(run.child.pid))
    assert.equal(asked,2)
    assert.equal(await readFile(join(dir,'marker'),'utf8'),'ran\nran\nran\nran\n')
    cancel()
    group.close()
    await remote.close()
    remote = await openProject(checkout)
    const resumed = await remote.mount(homeKey,policy)
    let saved
    await remote.depend(homeKey,v=>{saved=v.root},{live:false})
    assert.equal(await remote.lookup(saved,'head'),candidate)
    resumed.close()
    // Keep even the test device keys out of the real home directory.
    const originalHome = process.env.HOME
    process.env.HOME = dir
    try {
      const location = url+'/peer'
      const created = await host.createGroup({endpoint:location})
      const card = await other.groupMember()
      const author = await host.adopt(other,card.author)
      const member = await host.adopt(other,card.member)
      const first = await created.read()
      await first.invite({member,author,endpoint:location})
      const {root} = await created.read()
      await assert.rejects(other.joinGroup(created.id,{root:first.root}))
      const joined = await other.joinGroup(created.id,{root})
      const next = await other.text('from the invited device')
      await (await joined.read()).propose(next)
      const synced = Promise.withResolvers()
      const stop = await created.watch(v=>{ if (v.state===next) synced.resolve() })
      await synced.promise
      await stop()
      created.close()
      joined.close()
      const reopened = await host.group(created.id)
      assert.equal((await reopened.read()).state,next)
      await (await reopened.read()).propose(host.empty)
      reopened.close()
      console.log('Passed group creation, pinned enrollment, state exchange and persistent device keys')
    } finally {
      if (originalHome===undefined) delete process.env.HOME
      else process.env.HOME = originalHome
    }
    console.log('Passed direct browser confirmation, home enrollment and restart')
    console.log('Passed local registration, relayed device voting, remote IO<Unit> and relayed execution')
    console.log('Passed Chrome isolation, home consensus, scoped confirmation and concurrent one-use launch')
  } finally {
    clearTimeout(timeout)
    if (chrome?.pid && chrome.exitCode===null && !chrome.signalCode) {
      const exit = once(chrome,'exit')
      chrome.kill()
      await exit
    }
    offer?.revoke()
    await other?.close()
    await remote?.close()
    await host.close()
    http.closeAllConnections()
    http.close()
    await rm(dir,{recursive:true,force:true,maxRetries:3})
  }
  process.exit(0)
}
{
  const {IDBFactory} = await import('fake-indexeddb')
  const indexedDB = new IDBFactory()
  const open = ()=>load({bytes:binary,indexedDB,name:'transactions'})
  let g=await open(), team=await g.createGroup()
  {
    const {InMemoryTransport} = await import('@modelcontextprotocol/sdk/inMemory.js')
    const {Client} = await import('@modelcontextprotocol/sdk/client/index.js')
    const [transport,other] = InMemoryTransport.createLinkedPair()
    const server = await serveMcp(g,team.id,{transport,group:{team,allow:['propose','commit','invite']}})
    const client = new Client({name:'test',version:'1'})
    await client.connect(other)
    try {
      const tools = (await client.listTools()).tools.map(t=>t.name)
      assert.ok(tools.includes('graphlang_group_read'))
      assert.ok(!tools.includes('graphlang_group_approve'))
      const info = await client.callTool({name:'graphlang_group_read',arguments:{}})
      const {head,root} = JSON.parse(info.content[0].text)
      const request = {name:'graphlang_group_propose',arguments:{root,head,text:'MCP state'}}
      assert.ok(!(await client.callTool(request)).isError)
      assert.equal((await team.read()).state,await g.text('MCP state'))
      assert.ok((await client.callTool(request)).isError)
      const v = await team.read()
      const base = {root:v.root,head:v.head}
      assert.ok((await client.callTool({name:'graphlang_group_invite',arguments:{...base,card:'unknown'}})).isError)
      assert.ok(!(await client.callTool({name:'graphlang_group_commit',arguments:{...base,text:'committed'}})).isError)
      assert.equal((await team.read()).state,await g.text('committed'))
    } finally { await client.close(); await server.close() }
  }
  const {id}=team
  const dest=await g.symbol('inbox'), other=await g.symbol('elsewhere')
  const data=await g.lookup(g.stdlib,'data'), io=await g.lookup(g.stdlib,'io')
  const string=await g.lookup(await g.lookup(g.stdlib,'string'),'type')
  const prompt=await callId(g,'type',{result:string},{scope:io})
  const answer=await callId(g,'string',{value:await g.text('ok')},{scope:data})
  {
    const scope = await g.lookup(g.stdlib,'transaction')
    const types = await g.named({author:string})
    const extra = await g.named({unused:g.empty})
    const missing = values=>callId(g,'missing',{types,values},{scope})
    assert.equal(await missing(extra),await g.named({author:g.empty}))
    assert.equal(await missing(await g.named({author:answer,unused:g.empty})),g.empty)
    assert.equal(await callId(g,'missing',{types:g.empty,values:extra},{scope}),g.empty)
    assert.equal(await callId(g,'missing',{values:extra},{scope}),g.empty)
    await assert.rejects(missing(await g.named({author:g.empty})),/Unresolved/)
  }
  const closed=await team.prepare()
  closed.setResult(answer)
  const first=await closed.commit()
  assert.equal(first.head,(await team.read()).head)
  assert.equal((await team.read()).state,answer)
  await assert.rejects(closed.commit())
  const tx=await team.prepare()
  tx.addVar('X').setVal(g.empty)
  const y=tx.addVar('Y').setType(prompt)
  tx.setResult(y)
  await assert.rejects(tx.commit(),e=>e.missing?.[0]?.name==='Y')
  assert.deepEqual(await team.tasks(dest),[])
  const {task}=await tx.commit(dest)
  assert.deepEqual(task.missing,[{name:'Y',type:prompt}])
  assert.equal((await team.read()).head,first.head)
  assert.deepEqual(await team.tasks(other),[])
  team.close()
  await g.close()
  g=await open()
  team=await g.group(id)
  const [pending]=await team.tasks(dest)
  assert.equal(pending.id,task.id)
  await assert.rejects(pending.provide('Y',g.empty))
  await assert.rejects(pending.provide('Y',()=>undefined))
  assert.equal((await team.tasks(dest))[0].node,pending.node)
  const result=await pending.provide('Y',()=>answer)
  assert.equal(result.head,(await team.read()).head)
  assert.equal((await team.read()).state,answer)
  assert.deepEqual(await team.tasks(dest),[])
  await assert.rejects(pending.provide('Y',answer))
  let prompts = 0
  await assert.rejects(pending.provide('Y',()=>{ prompts++; return answer }))
  assert.equal(prompts,0)
  const multi=await team.prepare()
  multi.addVar('a')
  multi.addVar('b').setType(string)
  const p=await multi.commit(dest)
  const partial=await p.task.provide('a',g.empty)
  assert.deepEqual(partial.task.missing,[{name:'b',type:string}])
  partial.task.missing.push({name:'a',type:g.empty})
  await assert.rejects(partial.task.provide('a',answer))
  await assert.rejects(p.task.provide('b',answer))
  await partial.task.provide('b',answer)
  assert.equal((await team.read()).state,await g.named({a:g.empty,b:answer}))
  const auto=await team.prepare()
  auto.addVar('Y').setType(prompt)
  auto.addVar('Z').setType(prompt)
  const queued=await auto.commit(dest)
  const seen=[], errors=[]
  const options={onError:e=>errors.push(e)}
  const handlers=['Y','Z'].map(name=>({name,result:string,run:request=>{
    seen.push([name,request])
    return answer
  }}))
  const elsewhere=await team.handleTasks(other,handlers,options)
  const mismatch=await team.handleTasks(dest,[{...handlers[0],result:g.empty}],options)
  assert.deepEqual(seen,[])
  mismatch()
  const drained=Promise.withResolvers()
  const stopWatching=await team.watchTasks(dest,(v,old)=>{
    if (!v && old!==queued.task.node) drained.resolve()
  })
  const unregister=await team.handleTasks(dest,handlers,options)
  mismatch()
  await drained.promise
  assert.equal(seen[0][1],queued.task.node)
  assert.deepEqual(seen.map(([name])=>name).sort(),['Y','Z'])
  assert.equal((await team.read()).state,await g.named({Y:answer,Z:answer}))
  await stopWatching()
  const fresh=await team.prepare()
  fresh.setResult(fresh.addVar('Y').setType(prompt))
  const updated=Promise.withResolvers()
  const stopState=await team.watch(v=>{if(v.state===answer) updated.resolve()})
  await fresh.commit(dest)
  await updated.promise
  await stopState()
  assert.equal(seen.length,3)
  assert.deepEqual(errors,[])
  unregister()
  elsewhere()
  const cancel=await team.prepare()
  cancel.addVar('Y').setType(prompt)
  const openTask=await cancel.commit(dest)
  const cancelled=Promise.withResolvers()
  const cancelHandler=await team.handleTasks(dest,[{...handlers[0],run:()=>undefined}],{
    onError:e=>{errors.push(e); cancelled.resolve()}
  })
  await cancelled.promise
  assert.equal(errors.length,1)
  assert.equal((await team.tasks(dest))[0].node,openTask.task.node)
  cancelHandler()
  await openTask.task.provide('Y',answer)
  const stale=await team.prepare()
  stale.addVar('stale')
  const waiting=await stale.commit(await g.symbol('elsewhere'))
  const direct=await team.prepare()
  direct.setResult(g.empty)
  assert.ok((await direct.commit(dest)).head)
  await assert.rejects(waiting.task.provide('stale',answer))
  assert.equal((await team.tasks(other))[0].node,waiting.task.node)
  assert.equal((await team.read()).state,g.empty)
  team.close()
  await g.close()
  console.log('Passed strict and scoped commits, typed IO, partial task resumption, restart and stale edits')
}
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
const {stream,first,index,record,at,apply,stdlib,resolve,lookup,bind,named,capability,symbol} = graph
const call = (...args)=>callId(graph,...args), evaluate = (...args)=>ids(graph,...args)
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
{
  const scope = await named({sample:u})
  const proof = await call('lookup',{scope,term:await symbol('sample')})
  assert.equal(await lookup(scope,'sample'),await at(proof,0))
  assert.ok(await at(proof,1))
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
{
  const scope = await lookup(stdlib,'confirm')
  const io = {scope:await lookup(stdlib,'io')}
  const unit = await lookup(await lookup(stdlib,'data'),'unit')
  const result = await symbol('unit'), operation = await symbol('confirm')
  const key = await call('handler',{operation,result},io)
  assert.equal(key,await lookup(scope,'handler'))
  assert.equal(await call('type',{result},io),await lookup(scope,'type'))
  const run = reply=>call('run',right,{scope,handlers:new Map([[key,()=>reply]])})
  await assert.rejects(call('run',right,{scope}),/No handler/)
  assert.equal(await run(undefined),undefined)
  assert.equal(await run(right),undefined)
  assert.equal(await run(unit),unit)
}
console.log('Passed scoped graph aliases, callable exports and handler isolation')
{
  const imports = await lookup(stdlib,'imports')
  const scope = await named({scl:await symbol('sites/scl')})
  const target = await symbol('published')
  const node = await call('live',{store:await symbol('scl'),target},{scope:imports})
  const key = await lookup(imports,'readHead')
  const request = {scope,imports,node}
  await assert.rejects(call('resolve',request,{scope:imports}),/No handler/)
  const handlers = new Map([[key,async args=>{
    assert.equal(await lookup(args,'location'),await lookup(scope,'scl'))
    assert.equal(await lookup(args,'target'),target)
    return left
  }]])
  assert.equal(await call('resolve',request,{scope:imports,handlers}),left)
  const ordinary = await bind(node,'extra',left)
  assert.equal(await call('resolve',{...request,node:ordinary},{scope:imports}),undefined)
  const alternate = await named({rules:z})
  assert.equal(await call('resolve',{...request,imports:alternate},{scope:imports,handlers}),undefined)
  await assert.rejects(call('resolve',{...request,scope:z},{scope:imports,handlers}),/Unresolved/)
  console.log('Passed graph-selected import rules and scoped capabilities')
}
{
  const lens = {scope:await lookup(stdlib,'lens')}
  const title = await symbol('title')
  const field = await call('field',{key:title},lens)
  const source = await named({title:left,untouched:right})
  const run = (scope,op,input,handlers)=>call(op,input,{scope,handlers})
  assert.equal(await run(field,'get',{source}),left)
  assert.equal(await run(field,'get',{source:z}),undefined)
  const ambiguous = store.make([[left,title],[right,title]])
  await assert.rejects(run(field,'get',{source:ambiguous}),/Unresolved/)
  await assert.rejects(run(field,'put',{source:ambiguous,value:u}),/Unresolved/)
  const edited = await named({title:u,untouched:right})
  assert.equal(await run(field,'put',{source,value:u}),edited)
  assert.equal(await run(field,'create',{value:left}),await named({title:left}))
  const [parse,print,fresh] = await Promise.all(['parse','print','fresh'].map(symbol))
  const format = await call('format',{parse:await capability(parse),print:await capability(print),fresh:await capability(fresh)},lens)
  const file = await record(source,right)
  const selected = await call('select',{scope:await named({markdown:format}),term:await symbol('markdown')},lens)
  assert.equal(selected,format)
  const leaf = await call('compose',{outer:selected,inner:field},lens)
  let printed = 0
  const handlers = new Map([[parse,async h=>h],[print,async h=>{printed++;return h}],[fresh,async()=>z]])
  await assert.rejects(run(leaf,'get',{source:file}),/No handler/)
  assert.equal(await run(leaf,'get',{source:file},handlers),left)
  assert.equal(await run(leaf,'put',{source:file,value:left},handlers),file)
  assert.equal(printed,0)
  const updated = await run(leaf,'put',{source:file,value:u},handlers)
  assert.equal(updated,await record(edited,right))
  assert.equal(await run(leaf,'get',{source:updated},handlers),u)
  assert.equal(await run(leaf,'create',{value:left},handlers),await record(await named({title:left}),z))
  printed=0
  assert.equal(await run(leaf,'put',{source:await record(z,right),value:u},handlers),undefined)
  assert.equal(printed,0)
  handlers.set(print,async()=>file)
  assert.equal(await run(leaf,'put',{source:file,value:u},handlers),undefined)
  const kind = await symbol('kind')
  const typed = store.make([[kind,source]])
  const focus = await call('focus',{key:title},lens)
  assert.equal(await run(focus,'get',{source:typed}),left)
  assert.equal(await run(focus,'put',{source:typed,value:u}),store.make([[kind,edited]]))
  assert.equal(await run(focus,'create',{value:left}),undefined)
  console.log('Passed graph lens composition, typed focus, layout preservation and rejected edits')
}
const within = async name => ({scope:await lookup(stdlib,name)})
{
  async function templateTools(g) {
    const {lookup,stdlib} = g, call = (...args)=>callId(g,...args)
    const templates = {scope:await lookup(stdlib,'template')}
    const make = (op,input)=>call(op,input,templates)
    const constant = value=>make('literal',{value})
    const param = key=>make('input',{key})
    const fields = async pairs=>{
      let base = await lookup(templates.scope,'empty')
      for (const [key,value] of pairs) base = await make('field',{base,key,value})
      return base
    }
    return {templates,make,constant,param,fields}
  }
  const {templates,make,constant,param,fields} = await templateTools(graph)
  // The graph resolves the nearest declaration before evaluating its template.
  // The home frame stays outside the public project.
  {
    const graph = await load({indexedDB:new (await import('fake-indexeddb')).IDBFactory()})
    const {symbol,named,record,index,lookup,stdlib,empty:z} = graph
    const call = (...args)=>callId(graph,...args)
    const within = async name=>({scope:await lookup(stdlib,name)})
    const {constant,param,fields} = await templateTools(graph)
    const u = await index(1), left = await graph.text('home'), right = await graph.text('here')
    const key = await symbol('agent'), prompt = await symbol('prompt'), mcp = await symbol('mcp')
    const scopes = await within('scope')
    const arg = await graph.text('two words; $(false) "quoted"')
    const scope = await graph.text('project/item')
    const inputs = await named({prompt:arg,mcp:scope})
    const script = await graph.text('if (process.argv[1] !== '+JSON.stringify(await graph.readText(arg))+' || process.argv[2] !== "project/item") process.exit(2)')
    const args = await fields([[z,await constant(await graph.text('-e'))],[u,await constant(script)],
      [await index(2),await param(prompt)],[await index(3),await param(mcp)]])
    const agent = await fields([[await symbol('program'),await constant(await graph.text(process.execPath))],
      [await symbol('args'),args]])
    const parent = await named({agent})
    const fallback = await named({agent:await constant(left)})
    const here = await named({title:right})
    const request = {key,scopes:await record(here,parent,fallback),inputs}
    const preview = await call('render',request,scopes)
    assert.equal(await lookup(preview,'source'),parent)
    const home = await call('render',{...request,scopes:await record(here,z,fallback)},scopes)
    assert.equal(await lookup(home,'source'),fallback)
    assert.equal(await lookup(home,'command'),left)
    assert.equal(await call('resolve',{key,scopes:await record(z,here)},scopes),undefined)
    await assert.rejects(call('render',{...request,inputs:z},scopes),/Unresolved/)
    const conflict = await graph.store.make([[agent,key],[await constant(left),key]])
    await assert.rejects(call('resolve',{key,scopes:await record(conflict,fallback)},scopes),/Unresolved/)
    const malicious = await named({agent:await lookup(await lookup(stdlib,'subprocess'),'run')})
    await assert.rejects(call('render',{...request,scopes:await record(malicious,parent)},scopes),/No handler/)
    const command = await lookup(preview,'command')
    await assert.rejects(call('run',command,await within('subprocess')),/No handler/)
    const grant = await subprocess(graph,command)
    assert.equal(grant.child,undefined)
    assert.equal(grant.program,process.execPath)
    assert.deepEqual(grant.args.slice(2),[await graph.readText(arg),'project/item'])
    await assert.rejects(call('run',left,grant),/outside grant/)
    const pid = await call('run',command,grant)
    const child = grant.child
    assert.equal(await graph.readText(pid),String(child.pid))
    assert.equal(child.exitCode ?? await new Promise(resolve=>child.once('exit',resolve)),0)
    await assert.rejects(call('run',command,grant),/outside grant/)
    await graph.close()
    console.log('Passed inherited graph commands, private defaults, literal argv and scoped subprocess grants')
  }
  const invoke = (fn,args)=>make('call',{fn,args})
  const method = await param(await symbol('method'))
  const computed = await make('apply',{fn:method,args:await param(await symbol('args'))})
  const swap = await lookup(stdlib,'converse')
  assert.deepEqual(await Array.fromAsync(evaluate(computed,{method:swap,args:left})),[right])
  await assert.rejects(Array.fromAsync(evaluate(computed,{args:left})),/Unresolved/)
  const title = await symbol('title'), heading = await param(title)
  const block = await fields([[title,heading]])
  const page = await fields([[z,block],[u,await constant(right)],[await index(2),block]])
  const library = await named({page})
  for (const input of [left,right,z]) {
    const h = await named({title:input})
    assert.equal(await call('page',h,{scope:library}),await record(h,right,h))
  }
  await assert.rejects(call('page',z,{scope:library}),/Unresolved/)
  await assert.rejects(call('page',store.make([[left,title],[right,title]]),{scope:library}),/Unresolved/)
  const rendered = await invoke(await lookup(await lookup(stdlib,'data'),'list'),await fields([[await symbol('value'),page]]))
  assert.equal((await Array.fromAsync(evaluate(rendered,{title:left})))[0],
    await call('list',{value:await record(await named({title:left}),right,await named({title:left}))},{scope:await lookup(stdlib,'data')}))
  const args = async obj=>fields(await Promise.all(Object.entries(obj).map(async ([k,v])=>[await symbol(k),v])))
  const imports = await lookup(stdlib,'imports')
  const node = await call('live',{store:title,target:await symbol('body')},{scope:imports})
  const imported = await invoke(await lookup(imports,'resolve'),await args({
    imports:await constant(imports),node:await constant(node),scope:await param(await symbol('catalog'))
  }))
  const blocks = await fields([[z,block],[u,imported]])
  const format = await call('format',{parse:await capability(title),print:external,fresh:await constant(z)},
    {scope:await lookup(stdlib,'lens')})
  const doc = await invoke(await lookup(format,'create'),await args({value:blocks}))
  const book = await named({doc})
  let body = left, reads = 0
  const handlers = new Map([[await lookup(imports,'readHead'),async()=>{reads++;return body}],
    [cap,async target=>at(target,0)],[title,async source=>record(source,z)]])
  assert.equal(reads,0)
  for (const part of [left,right]) {
    body = part
    const input = {title:part,catalog:await named({title:right})}
    assert.equal(await call('doc',input,{scope:book,handlers}),await record(await named({title:part}),part))
  }
  assert.equal(reads,2)
  body = await call('field',{key:title},{scope:await lookup(stdlib,'lens')})
  const getter = await invoke(await param(await symbol('get')),imported)
  const select = await make('apply',{fn:getter,args:await args({source:await constant(await named({title:left}))})})
  assert.deepEqual(await Array.fromAsync(evaluate(select,{catalog:await named({title:right})},{handlers})),[left])
  await assert.rejects(call('doc',{title:left,catalog:await named({title:right})},{scope:book}),/No handler/)
  const ambiguous = await fields([[title,await lookup(stdlib,'rows')]])
  await assert.rejects(Array.fromAsync(evaluate(ambiguous,await record(left,right))),/Unresolved/)
  await assert.rejects(Array.fromAsync(evaluate(ambiguous,z)),/Unresolved/)
  await assert.rejects(make('field',{base:block,key:title,value:await constant(right)}),/Unresolved/)
  const author = await symbol('author')
  const bodyProgram = await fields([[title,heading],[author,await param(author)]])
  const frontmatter = await named({title:left,author:right})
  const mapping = store.make([[await symbol('Yaml.map'),frontmatter]])
  const section = await call('document',{source:mapping,format,body:bodyProgram},{...templates,handlers})
  assert.equal(section,await named({frontmatter,body:bodyProgram}))
  const include = await lookup(templates.scope,'include')
  const use = async params=>invoke(include,await args({block:imported,params}))
  const twice = await fields([[z,await use(await constant(z))],[u,await use(block)]])
  body = section
  const catalog = await named({title:right})
  const scope = await named({twice})
  assert.equal(await call('twice',{catalog,title:z},{scope,handlers}),
    await record(frontmatter,await named({title:z,author:right})))
  assert.equal(await call('twice',{catalog,title:u},{scope,handlers}),
    await record(frontmatter,await named({title:u,author:right})))
  assert.equal(await lookup(section,'frontmatter'),frontmatter)
  await assert.rejects(make('include',{block:section,params:store.make([[left,title],[right,title]])}),/Unresolved/)
  {
    const inner=await named({body:await param(author),frontmatter:z})
    const nested=await invoke(include,await args({block:await constant(inner),params:await constant(z)}))
    const outer=await named({body:nested,frontmatter})
    const input={block:outer,params:z}
    await assert.rejects(make('include',input),err=>err.missingKey===author)
    const keys=[]
    assert.equal(await call('include',input,{...templates,onMissing:key=>keys.push(key)}),undefined)
    assert.deepEqual(keys,[author])
  }
  // A share of one field of a versioned branch must commit the new state.
  const source = await param(await symbol('source')), value = await param(await symbol('value'))
  const commit = await lookup(stdlib,'commit')
  const version = await named({
    get:await invoke(await lookup(stdlib,'state'),source),
    put:await invoke(commit,await args({previous:source,state:value})),
    create:await invoke(commit,await args({state:value}))
  })
  const lenses = await within('lens')
  const inner = await call('field',{key:title},lenses)
  const share = {scope:await call('compose',{outer:version,inner},lenses)}
  const old = await call('commit',{state:frontmatter})
  assert.equal(await call('get',{source:old},share),left)
  const updated = await call('put',{source:old,value:u},share)
  assert.equal(updated,await call('commit',{state:await named({title:u,author:right}),previous:old}))
  console.log('Passed composable templates, frontmatter overrides, live imports and checked rendering')
}
{
  const machine = await lookup(stdlib,'group')
  const vote = await lookup(await lookup(machine,'ports'),'approve')
  const user = await symbol('alice'), term = await symbol('board'), yes = await symbol('approve')
  const actor = await named({user,client:u,session:z})
  const members = store.make([[yes,user],[yes,await symbol('bob')]])
  const head = await call('commit',{state:z})
  const input = await call('commit',{state:u,previous:head,author:actor},await within('reference'))
  const snapshot = await named({members,head,requests:store.make([[z,input]])})
  async function decide(program) {
    const effects = await Array.fromAsync(evaluate(vote,{term,input,actor,snapshot,scope:z,program}))
    assert.equal(effects.length,1)
    return lookup(effects[0],'receipt')
  }
  assert.equal(await decide(machine),head)
  // Replace only the decision rule with a projection of the candidate.
  const plan = await record(await record(await symbol('candidate')))
  const immediate = await record(await record(plan,undefined,z))
  const key = await symbol('unanimous')
  const updated = await call('change',{node:machine,
    before:store.make([[await lookup(machine,'unanimous'),key]]),after:store.make([[immediate,key]])})
  assert.equal(await decide(updated),input)
  console.log('Passed group policy replacement with the same voting program')
}
{
  const scope = await lookup(stdlib,'home')
  const user = await symbol('owner'), term = await symbol('home')
  const member = client=>call('member',{user,client},{scope})
  const a = await member(u), b = await member(z), c = await member(await index(2))
  const yes = await symbol('approve')
  const actor = await named({user,client:u,session:z})
  const head = await call('commit',{state:z})
  const proposal = await call('enroll',{head,member:c},{scope})
  const candidate = await call('commit',{state:await lookup(proposal,'state'),previous:head,author:actor},
    {scope:await lookup(stdlib,'reference')})
  const snapshot = await named({members:store.make([[yes,a],[yes,b]]),head,requests:store.make([[z,candidate]])})
  const decide = async (program,role)=>{
    const fn = await lookup(await lookup(program,'ports'),role)
    const effects = await Array.fromAsync(ids(graph,fn,{term,input:candidate,actor,snapshot,scope:z,program}))
    assert.equal(effects.length,1)
    return lookup(effects[0],'receipt')
  }
  assert.equal(await decide(scope,'approve'),head)
  const decision = await lookup(scope,'anyApproval')
  const changed = await call('withDecision',{program:scope,decision},{scope})
  assert.equal(await decide(changed,'approve'),candidate)
  assert.equal(await decide(changed,'refuse'),head)
  for (const k of [1,2,3]) {
    const rule = await call('quorum',{threshold:await index(k)},{scope})
    for (const n of [0,1,2,3]) {
      const voters = [a,b,c].map((member,i)=>[i<n ? yes : z,member])
      const args = {candidate,previous:head,head,votes:store.make(voters)}
      assert.deepEqual(await Array.fromAsync(evaluate(rule,args)),n>=k ? [candidate] : [])
      assert.deepEqual(await Array.fromAsync(evaluate(rule,{...args,previous:z})),[])
    }
  }
  console.log('Passed home enrollment and graph-selected voting rules')
}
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
  const io = await within('io'), data = await within('data')
  const type = async name=>lookup((await within(name)).scope,'type')
  const wrap = (name,value)=>call(name,{value},data)
  const check = (result,value)=>call('check',{result,value},io)
  const bool = await type('bool'), natType = await type('nat')
  const no = await wrap('bool',z), yes = await wrap('bool',u)
  const count = await wrap('nat',await bitsOf(1000000))
  const operation = await symbol('prompt'), request = await named({label:await symbol('Continue?')})
  const key = await call('handler',{operation,result:bool},io)
  const ask = handlers=>call('run',{operation,result:bool,request},{...io,handlers})
  await assert.rejects(ask(),/No handler/)
  for (const reply of [yes,no,undefined,count]) {
    let calls = 0
    assert.equal(await ask(new Map([[key,input=>{
      calls++
      assert.equal(input,request)
      return reply
    }]])),reply===count ? undefined : reply)
    assert.equal(calls,1)
  }
  // The UI supplies the effect. The rendering relation chooses which one.
  const dialog = await symbol('yesNo')
  const renderers = store.make([[await capability(dialog),bool]])
  const prompt = show=>ask(new Map([[key,question=>call('render',{
    result:bool,request:question,renderers
  },{...io,handlers:new Map([[dialog,show]])})]]))
  assert.equal(await prompt(async form=>{
    assert.equal(await lookup(form,'request'),request)
    return no
  }),no)
  assert.equal(await prompt(()=>undefined),undefined)
  const notify = await symbol('notify'), result = await type('unit')
  const notice = await call('handler',{operation:notify,result},io)
  const unit = await lookup(data.scope,'unit')
  assert.equal(await call('run',{operation:notify,result,request},
    {...io,handlers:new Map([[notice,()=>unit]])}),unit)
  assert.equal(await check(natType,count),count)
  const negative = await wrap('int',await signed(-15))
  assert.equal(await check(await type('int'),negative),negative)
  const text = await wrap('string',await symbol('Δ'))
  assert.equal(await check(await type('string'),text),text)
  assert.equal(await check(await type('string'),await wrap('string',await record(z))),undefined)
  const many = await call('list',{element:bool},io)
  const choices = await wrap('list',await record(no,no,yes)), none = await wrap('list',z)
  const nested = await wrap('list',await record(choices,none,choices))
  assert.equal(await check(await call('list',{element:many},io),nested),nested)
  assert.equal(await check(many,await wrap('list',await record(no,count))),undefined)
  const both = await call('product',{first:bool,second:natType},io)
  const fields = await call('pair',{first:no,second:count},await within('product'))
  const pair = await wrap('product',fields)
  assert.equal(await check(both,pair),pair)
  const conditional = await call('sigma',{first:bool,cases:store.make([[natType,no],[bool,yes]])},io)
  const dependent = await wrap('sigma',fields)
  assert.equal(await check(conditional,dependent),dependent)
  const either = await call('sum',{left:bool,right:natType},io)
  for (const [side,value] of [['left',no],['right',count]]) {
    const answer = await wrap('sum',await call(side,{value},await within('sum')))
    assert.equal(await check(either,answer),answer)
  }
  const options = await call('choice',{options:store.make([[yes,yes],[no,no]])},io)
  const selected = await wrap('choice',no)
  assert.equal(await check(options,selected),selected)
  assert.equal(await check(options,await wrap('choice',count)),undefined)
  // A particular list type can override the generic list renderer.
  const add = await symbol('add item'), toggle = await symbol('toggle all')
  const generic = [await capability(add),await type('list')]
  const special = [await capability(toggle),many]
  const render = (...rows)=>call('render',{result:many,request,renderers:store.make(rows)},
    {...io,handlers:new Map([[add,()=>none],[toggle,async form=>{
      assert.equal(await lookup(form,'result'),many)
      assert.equal(await lookup(form,'request'),request)
      return choices
    }]])})
  assert.equal(await render(generic),none)
  assert.equal(await render(generic,special),choices)
  console.log('Passed typed IO, cancellation, nested forms and graph-selected renderers')
}
{
  const data = await within('data')
  const raw = await record(u,z,u)
  const parts = await record(z,raw,z,raw)
  assert.deepEqual(await Array.fromAsync(evaluate(await lookup(list.scope,'each'),raw)),[u,z,u])
  assert.equal(await call('concat',parts,list),await record(u,z,u,u,z,u))
  assert.equal(await call('concat',z,list),z)
  const string = await within('string')
  assert.equal(await call('concat',await record(await symbol('λ'),z,await symbol('abc')),list),await symbol('λabc'))
  const typed = async (...items)=>call('list',{value:await record(...items)},data)
  const a = await call('string',{value:await symbol('a')},data)
  const b = await call('string',{value:await symbol('b')},data)
  const chunk = await typed(a,b)
  assert.equal(await call('concat',chunk,string),await call('string',{value:await symbol('ab')},data))
  assert.equal(await call('concat',await typed(),string),await call('string',{value:z},data))
  await assert.rejects(call('concat',await typed(a,chunk),string),/Unresolved/)
  const input = await typed(a,chunk,await typed(),chunk,b)
  assert.equal(await call('flatten',input,list),await typed(a,a,b,a,b,b))
  const layout = await lookup(data.scope,'layout'), size = await at(layout,2)
  let width = 0
  for (let i=0;i<8;i++) if (await at(size,i)===u) width += 2**i
  const page = async (...children)=>named({pages:await record(...children),height:u})
  const items = Array(width).fill(a), full = await record(...items), end = await record(b)
  const paged = await page(full,end), each = await lookup(list.scope,'each')
  assert.equal(await call('concat',await record(full,z,end),list),paged)
  assert.deepEqual(await Array.fromAsync(evaluate(each,paged)),[...items,b])
  assert.equal(await call('each',await page(full,crypto.randomUUID()),list),a)
  const packed = await call('list',{value:paged},data)
  assert.equal(await call('flatten',await typed(packed,a),list),
    await call('list',{value:await page(full,await record(b,a))},data))
  const long = await symbol('a'.repeat(width))
  assert.equal(await call('concat',await record(long,await symbol('Δ')),list),
    await page(long,await symbol('Δ')))
  const str = value=>call('string',{value},data)
  const pagedText = await str(await page(long,await symbol('Δ')))
  const io = await within('io'), result = await lookup(string.scope,'type')
  assert.equal(await call('check',{result,value:pagedText},io),pagedText)
  assert.equal(await call('check',{result:await call('list',{element:result},io),value:packed},io),packed)
  const pattern = await str(await symbol('{{'))
  const match = await lookup(string.scope,'matchPair')
  const split = await str(await page(await symbol('a'.repeat(width-1)+'{'),await symbol('{{')))
  assert.deepEqual(await Array.fromAsync(evaluate(match,{value:split,pattern})),[await index(width-1),await index(width)])
  assert.deepEqual(await Array.fromAsync(evaluate(match,{value:a,pattern})),[])
  const delta = await symbol('Δ')
  assert.equal(await call('concat',await typed(await str(await page(long,delta)),a),string),
    await str(await page(long,await symbol('Δa'))))
  // Change only the layout rows to exercise a second directory level.
  const tiny = await record(await at(layout,0),await at(layout,1),await record(z,u,z,z,z,z,z,z))
  function narrow(program) {
    const [[cfg,cap]] = store.rows(program)
    return store.make([[store.make(store.rows(cfg).map(([v,k])=>[v===layout?tiny:v,k])),cap]])
  }
  const ab = await record(a,b)
  const deep = await named({pages:await record(await page(ab,ab),await page(end)),height:await index(2)})
  assert.deepEqual(await Array.fromAsync(evaluate(narrow(await lookup(list.scope,'concat')),
    await record(ab,ab,end))),[deep])
  assert.deepEqual(await Array.fromAsync(evaluate(narrow(each),deep)),[a,b,a,b,b])
  const lens = await within('lens')
  const intro = await typed(a), header = await typed(b), sub = await typed(a,b), stop = await typed(b,a)
  const doc = await typed(intro,header,a,sub,b,stop,b)
  const stops = store.make([[u,header],[u,stop]])
  const section = {scope:await call('section',{start:header,stops},lens)}
  assert.equal(await call('get',{source:doc},section),await typed(header,a,sub,b))
  const changed = await call('put',{source:doc,value:await typed(header,b)},section)
  assert.equal(changed,await typed(intro,header,b,stop,b))
  const entries = store.make([[a,header],[b,sub]])
  const order = await typed(sub,stop,header,sub)
  assert.deepEqual(await Array.fromAsync(evaluate(await lookup(list.scope,'indexed'),{order,entries})),[b,a,b])
  const constructor = async name=>call('constructor',{value:await symbol(name)},data)
  const hole = await constructor('Inline.text'), paragraph = await constructor('Paragraph')
  const makeText = async value=>store.make([[hole,await named({value})]])
  const textA = await makeText(a), textB = await makeText(b)
  const node = async child=>store.make([[paragraph,await named({child})]])
  const targets = store.make([[u,hole]])
  const find = await lookup(await lookup(stdlib,'template'),'find')
  const targetDoc = await typed(await node(textA),b)
  const answers = await Array.fromAsync(evaluate(find,{source:targetDoc,targets}))
  assert.equal(answers.length,1)
  assert.equal(await lookup(answers[0],'value'),textA)
  const matchLens = {scope:await lookup(answers[0],'lens')}
  assert.equal(await call('get',{source:targetDoc},matchLens),textA)
  assert.equal(await call('put',{source:targetDoc,value:textB},matchLens),await typed(await node(textB),b))
  const beyond = await call('list',{value:await page(full,await record(textA,textA))},data)
  const repeats = await Array.fromAsync(evaluate(find,{source:beyond,targets}))
  assert.equal(repeats.length,2)
  assert.notEqual(await lookup(repeats[0],'lens'),await lookup(repeats[1],'lens'))
  for (const match of repeats) assert.equal(await call('get',{source:beyond},{scope:await lookup(match,'lens')}),textA)
  console.log('Passed indexed lookup, section edits and occurrence-specific template lenses')
  console.log('Passed ordered streaming, concat and typed list splicing')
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
const query = (name,input,emit,options)=>graph.query(name,input,row=>emit(row.cid),options)
const edge = (value,key) => store.make([[value,key]])
const taskView = await within('taskOutline')
{
  const line = (op,input)=>call(op,input,taskView)
  assert.equal(await line('describe',{title:u}),await named({label:u}))
  const resource = await symbol('account'), unit = await symbol('USD')
  const title = await symbol('Travel'), rank = await symbol('a'), raw = await symbol('$ 50 Travel')
  const amount = await bitsOf(50), key = await symbol('grant'), second = await symbol('another')
  const allocation = await line('allocation',{title,rank,raw,resource,unit,amount})
  assert.equal(await line('kind',allocation),await symbol('allocation'))
  assert.equal(await line('payload',allocation),await named({resource,unit,amount}))
  const description = await line('describe',allocation)
  assert.equal(await lookup(description,'kind'),await symbol('allocation'))
  assert.equal(await lookup(description,'payload'),await line('payload',allocation))
  assert.equal(await lookup(description,'label'),title)
  assert.equal(await lookup(description,'raw'),raw)
  assert.equal(await lookup(description,'order'),rank)
  await assert.rejects(line('allocation',{title,resource,unit}),/Unresolved/)
  const bank = await line('bank',{title,rank,resource,unit})
  const funded = await line('deposit',{bank,key,allocation})
  assert.equal(await line('issue',{title,rank,resource,unit,key,allocation}),funded)
  assert.equal(await line('kind',funded),await symbol('bank'))
  assert.equal(await line('withdraw',{bank:funded,key,allocation}),bank)
  await assert.rejects(line('deposit',{bank:funded,key,allocation}),/Unresolved/)
  await assert.rejects(line('withdraw',{bank,key,allocation}),/Unresolved/)
  const wrong = await line('allocation',{title,amount,resource,unit:await symbol('EUR')})
  await assert.rejects(line('deposit',{bank,key,allocation:wrong}),/Unresolved/)
  const goal = await lookup(allocation,'content'), evaluator = await lookup(taskView.scope,'manual')
  const requirement = await line('requirement',{title,goal,context:z,evaluator})
  assert.equal(await line('kind',requirement),await symbol('requirement'))
  assert.equal(await line('run',requirement),undefined)
  const supplied = await line('solve',{row:requirement,rows:edge(left,goal)})
  assert.equal(await call('value',supplied),left)
  const paid = await line('pay',{bank:funded,requirement,key})
  assert.equal(await lookup(paid,'bank'),bank)
  assert.equal(await call('value',await lookup(paid,'proof')),goal)
  const remaining = await lookup(paid,'bank')
  await assert.rejects(line('pay',{bank:remaining,requirement,key}),/Unresolved/)
  const duplicate = await line('deposit',{bank:funded,key:second,allocation})
  const single = await line('pay',{bank:duplicate,requirement,key:second})
  assert.equal(await lookup(single,'bank'),funded)
  const mismatched = await line('requirement',{title,goal:await lookup(wrong,'content'),context:z})
  await assert.rejects(line('pay',{bank:funded,requirement:mismatched,key}),/Unresolved/)
  const context = store.make([[left,goal],[right,goal]])
  const search = await line('query',{title,goal,context,evaluator})
  assert.equal(await line('kind',search),await symbol('query'))
  const hits = []
  await query('run',search,async proof=>{hits.push(await call('value',proof))},taskView)
  assert.deepEqual(new Set(hits),new Set([left,right]))
  assert.equal(await query('run',search,()=>false,taskView),false)
  const children = edge(requirement,key)
  const template = await line('template',{title,children})
  assert.equal(await line('kind',template),await symbol('template'))
  const blank = await line('template',{title})
  assert.equal(await line('kind',blank),await symbol('template'))
  const first = await line('instantiate',{template:blank,title,request})
  assert.equal(await lookup(first,'title'),title)
  const instance = await line('instantiate',{template,title:second,request,rank})
  assert.equal(await lookup(instance,'rank'),rank)
  assert.equal(await lookup(instance,'children'),children)
  assert.equal(await lookup(instance,'request'),request)
  assert.equal(await lookup(instance,'title'),second)
  assert.equal(await line('atPath',{root:instance,path:await record(key)}),requirement)
  const path = await record(key)
  const edited = await line('changeAt',{root:instance,path,before:requirement,after:allocation})
  assert.equal(await line('atPath',{root:edited,path}),allocation)
  assert.equal(await line('atPath',{root:template,path}),requirement)
  console.log('Passed typed outline rows, request witnesses, exact grant use and template instantiation')
}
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
  // Named conflicts via mergeReport (flat & arbitrary-depth per-scope policy)
  // plus server-only (`local`) isolation against unchanged-server overwrites/deletions.
  {
    const threeWay = await lookup(rules,'threeWay')
    const localRule = await lookup(rules,'local')
    const decodePaths = async node => {
      const out = []
      for (let i = 0; ; i++) {
        const p = await at(node,i)
        if (p === undefined) break
        const segs = []
        for (let j = 0; ; j++) {
          const s = await at(p,j)
          if (s === undefined) break
          segs.push(s)
        }
        out.push(segs)
      }
      return out
    }
    // 1. Flat mergeReport without policy: clean merge vs named conflict path.
    const cleanFlat = await call('mergeReport',{base:await title(u),local:await title(left),incoming:await title(u)})
    assert.equal(await lookup(cleanFlat,'merged'),await title(left))
    assert.equal(await lookup(cleanFlat,'conflicts'),z)
    const flatConflict = await call('mergeReport',collision)
    await assert.rejects(lookup(flatConflict,'merged'),/Missing binding/)
    const flatConflictCid = await lookup(flatConflict,'conflicts')
    assert.deepEqual(await decodePaths(flatConflictCid),[[await symbol('title')]])
    await assert.rejects(call('merge',collision),err => {
      assert.match(err.message,/Unresolved/)
      assert.equal(err.conflicts,flatConflictCid)
      return true
    })
    // 2. Pudding-style multi-scope policy: posts (nested 2-level threeWay),
    // sections (threeWay), secrets (server-only local rule).
    const policy = await named({
      root: await named({
        fields: await named({
          posts: await symbol('postMap'),
          sections: await symbol('threeWayScope'),
          secrets: await symbol('serverOnly')
        })
      }),
      postMap: await named({default: await symbol('threeWayScope')}),
      threeWayScope: await named({rule: threeWay}),
      serverOnly: await named({rule: localRule})
    })
    const tok0 = await symbol('server-v0'), tokHack = await symbol('client-hack')
    const sec0 = await named({token: tok0}), secHack = await named({token: tokHack})
    const p1Base = await named({title: await symbol('T0'), body: await symbol('B0')})
    const p2Base = await named({title: await symbol('P2'), body: await symbol('B2')})
    // 2a. Server-only invariant: even when local.secrets == base.secrets,
    // incoming cannot overwrite, delete, or inject secrets.
    {
      const base = await named({posts: await named({p1: p1Base}), secrets: sec0})
      const local = base
      const incomingOverwrite = await named({
        posts: await named({p1: await named({title: await symbol('T0'), body: await symbol('B1')})}),
        secrets: secHack
      })
      const r1 = await call('mergeReport',{base,local,incoming:incomingOverwrite,policy})
      assert.equal(await lookup(r1,'conflicts'),z)
      const m1 = await lookup(r1,'merged')
      assert.equal(await lookup(m1,'secrets'),sec0)
      assert.equal(await lookup(await lookup(await lookup(m1,'posts'),'p1'),'body'),await symbol('B1'))
      assert.equal(await call('mergeWith',{base,local,incoming:incomingOverwrite,policy}),m1)
      // Client deletes secrets completely: server keeps sec0.
      const incomingDelete = await named({posts: await named({p1: p1Base})})
      const r2 = await call('mergeReport',{base,local,incoming:incomingDelete,policy})
      assert.equal(await lookup(r2,'conflicts'),z)
      assert.equal(await lookup(await lookup(r2,'merged'),'secrets'),sec0)
      // Client injects secrets when absent on server: server keeps it absent.
      const emptyBase = await named({posts: await named({p1: p1Base})})
      const r3 = await call('mergeReport',{base:emptyBase,local:emptyBase,incoming:incomingOverwrite,policy})
      assert.equal(await lookup(r3,'conflicts'),z)
      await assert.rejects(lookup(await lookup(r3,'merged'),'secrets'),/Missing binding/)
    }
    // 2b. Multiple deep nested conflicts reported as exact full paths, while
    // non-conflicting siblings and server-only scopes do not appear in conflicts.
    {
      const base = await named({
        posts: await named({p1: p1Base, p2: p2Base}),
        sections: await named({s1: await symbol('S0'), s2: await symbol('S2')}),
        secrets: sec0
      })
      const local = await named({
        posts: await named({
          p1: await named({title: await symbol('T-local'), body: await symbol('B0')}),
          p2: await named({title: await symbol('P2'), body: await symbol('B2-local')})
        }),
        sections: await named({s2: await symbol('S2')}),
        secrets: sec0
      })
      const incoming = await named({
        posts: await named({
          p1: await named({title: await symbol('T-in'), body: await symbol('B-in')}),
          p2: await named({title: await symbol('P2'), body: await symbol('B2-in')})
        }),
        sections: await named({s1: await symbol('S1-in'), s2: await symbol('S2-in')}),
        secrets: secHack
      })
      const rep = await call('mergeReport',{base,local,incoming,policy})
      await assert.rejects(lookup(rep,'merged'),/Missing binding/)
      const repConflictCid = await lookup(rep,'conflicts')
      const got = await decodePaths(repConflictCid)
      const expected = [
        [await symbol('posts'), await symbol('p1'), await symbol('title')],
        [await symbol('posts'), await symbol('p2'), await symbol('body')],
        [await symbol('sections'), await symbol('s1')]
      ]
      const keyOf = xs => xs.join('/')
      assert.deepEqual(got.map(keyOf).sort(), expected.map(keyOf).sort())
      await assert.rejects(call('mergeWith',{base,local,incoming,policy}),err => {
        assert.match(err.message,/Unresolved/)
        assert.equal(err.conflicts,repConflictCid)
        return true
      })
    }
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
// A deep left premise cannot starve a right hit at the same level.
{
  const branch=store.make([[unknown,unknown]])
  const term=store.make([[branch,z]])
  const plan=planFor(store.make([[z,z],[z,await lookup(rules,'rowLeft')],[z,await lookup(rules,'rowRight')]]))
  reads.length=0
  const result=await first(await apply(evaluator,{scope:left,term,evaluator:plan}))
  assert.equal(await value(result),store.make([[branch,u]]))
  assert.ok(!reads.includes(unknown))
}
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
// The empty right sibling has both a hit and an identity. Both are
// delivered before another step down the infinite left spine.
for(const depth of [0,1,2,2,2,3,3,3,4,4,4,5]) {
  assert.equal((await infinite.next()).done,false)
  assert.equal(generated,depth)
}
await infinite.return()
assert.equal(generated,5)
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
  let g,b
  try {
    {
      // Independent checkouts. No server is running on either side.
      const repo = join(name,'repo'), consumer = join(name,'consumer'), clone = join(name,'clone')
      const git = (...args)=>execFileSync('git',args,{encoding:'utf8'}).trim()
      const run = (...args)=>git('-C',repo,...args)
      git('init','-q','-b','main',repo)
      const commit = ()=>{
        run('add','graphlang.rows','sample.txt')
        run('-c','user.name=Test','-c','user.email=test@example.org','-c','commit.gpgSign=false','commit','-qm','snapshot')
        return run('rev-parse','HEAD')
      }
      const host = await openProject(repo,{create:{ref:'main'}})
      const publicRoot = await host.project(), id = await host.readText(host.projectId)
      await writeFile(join(repo,'sample.txt'),'first')
      const prior = commit()
      const files = await gitRepository(host,repo,{repository:host.projectId,ref:'main'})
      const branch = await host.lookup(publicRoot,'source')
      assert.equal(files.branch,branch)
      const path = await host.symbol('sample.txt')
      const pinned = await callId(host,'snapshot',{branch},files)
      assert.equal(await host.readText(await host.lookup(pinned,'revision')),prior)
      await assert.rejects(callId(host,'read',{branch,path},{scope:files.scope}),/No handler/)
      await assert.rejects(callId(host,'read',{branch:host.empty,path},files),/outside grant/)
      await assert.rejects(callId(host,'read',{branch,path:await host.symbol('../secret')},files))
      const updated = await host.bind(publicRoot,'todos',await host.text('ship'))
      assert.ok(await host.publishProject(publicRoot,updated))
      assert.equal(await host.publishProject(publicRoot,updated),false)
      await host.intern('private',await host.text('off graph export'))
      await writeFile(join(repo,'sample.txt'),'next')
      const next = commit()
      const file = async (snapshot)=>callId(host,'file',{branch,path,revision:await host.lookup(snapshot,'revision')},files)
      assert.equal(await host.readText(await file(pinned)),'first')
      assert.equal(await host.readText(await callId(host,'read',{branch,path},files)),'next')
      const current = await callId(host,'snapshot',{branch},files)
      const parents = await callId(host,'parents',current,files)
      assert.equal(await host.at(parents,0),await host.text(prior))
      const tree = await callId(host,'list',{branch,path:host.empty},files)
      assert.equal(await host.lookup(await host.lookup(tree,'sample.txt'),'type'),await host.text('blob'))
      run('checkout','-q',prior)
      assert.equal(await host.project(),publicRoot)
      run('checkout','-q','main')
      assert.equal(await host.project(),updated)
      git('clone','-q',repo,clone)
      const copy = await openProject(clone)
      assert.equal(await copy.project(),updated)
      assert.equal(await copy.store.head('main'),undefined)
      await copy.close()
      const bare = join(name,'bare')
      git('clone','-q','--bare',repo,bare)
      git('-C',bare,'update-ref','refs/heads/main',prior,next)
      const term = await host.symbol('release team')
      const target = await gitRepository(host,bare,{repository:host.projectId,ref:'main',publishGroup:term})
      await assert.rejects(callId(host,'file',{branch,path,revision:await host.text(next)},target))
      const base = await callId(host,'commit',{state:pinned})
      const head = await callId(host,'commit',{state:current,previous:base})
      await assert.rejects(target.publish(),/Missing group/)
      await host.rewrite(term,undefined,await host.clause({local:host.empty},await host.named({head})))
      await target.publish()
      assert.equal(git('-C',bare,'rev-parse','main'),next)
      await assert.rejects(target.publish(),/update-ref/)
      await host.close()
      const client = await openProject(consumer,{create:{ref:'main',dependencies:{lib:id}}})
      await assert.rejects(client.peerProject('lib',consumer).depend(null,assert.fail),/identity changed/)
      const peer = client.peerProject('lib',repo)
      assert.equal(peer.submitProject,undefined)
      await peer.depend(null,async v=>assert.equal(await v.readText(await v.lookup(v.root,'todos')),'ship'))
      await client.close()
      const wrapper = fileURLToPath(new URL('../dist/graphlang-wasm.mjs',import.meta.url))
      const mcp = await connectMcp({command:process.execPath,args:[wrapper,'--mcp',consumer,'--project','--submit','--peer','lib',repo]})
      const listening = await openProject(repo)
      const arrival = Promise.withResolvers()
      const stopListening = await listening.depend(listening.inbox,v=>{if (v) arrival.resolve(v.root)},{live:true})
      let receipt
      try {
        const read = await mcp.callTool({name:'graphlang_text',arguments:{path:['todos']}})
        assert.equal(JSON.parse(read.content[0].text).text,'ship')
        const result = await mcp.callTool({name:'graphlang_submit',arguments:{fields:{title:'Improve blob writes'}}})
        assert.ok(!result.isError,JSON.stringify(result))
        receipt = JSON.parse(result.content[0].text).receipt
      } finally { await mcp.close() }
      assert.equal(await arrival.promise,receipt)
      await stopListening()
      await listening.close()
      const awake = await openProject(repo)
      const incoming = []
      await awake.depend(awake.inbox,async v=>{
        incoming.push(v.root)
        assert.equal(await awake.readText(await v.lookup(await v.lookup(v.root,'input'),'title')),'Improve blob writes')
      },{live:false})
      assert.deepEqual(incoming,[receipt])
      assert.equal(await awake.project(),updated)
      assert.equal(run('status','--porcelain'),'')
      const sender = await openProject(consumer)
      const contact = sender.peerProject('lib',repo)
      assert.equal(await contact.receipt(receipt),receipt)
      const stranger = await openProject(join(name,'unrelated'),{create:{ref:'main',dependencies:{lib:id}}})
      assert.equal(await stranger.peerProject('lib',repo).receipt(receipt),undefined)
      const updates = [], answered = Promise.withResolvers()
      const unwatch = await contact.watchReceipt(receipt,async (h,v)=>{
        updates.push(h)
        if (h!==receipt) answered.resolve(await sender.adopt(v,h))
      })
      const competitor = await openProject(repo)
      const races = await Promise.allSettled([awake.claimProject(receipt),competitor.claimProject(receipt)])
      assert.equal(races.filter(r=>r.status==='fulfilled').length,1)
      const winner = races.find(r=>r.status==='fulfilled').value
      assert.equal(await awake.projectStatus(receipt),winner.claim)
      await awake.releaseProject(winner.claim)
      await assert.rejects(winner.submitProject(winner.claim))
      await competitor.close()
      const worker = await connectMcp({command:process.execPath,args:[wrapper,'--mcp',repo,'--project','--work',receipt]})
      try {
        const task = await worker.callTool({name:'graphlang_text',arguments:{path:['title']}})
        assert.equal(JSON.parse(task.content[0].text).text,'Improve blob writes')
        assert.ok((await worker.callTool({name:'graphlang_lookup',arguments:{path:['snapshot']}})).isError)
        const report = ()=>worker.callTool({name:'graphlang_submit',arguments:{fields:{summary:'done'}}})
        const result = await report()
        assert.ok(!result.isError,JSON.stringify(result))
        assert.ok((await report()).isError)
        const proposal = await awake.projectStatus(receipt)
        assert.equal(JSON.parse(result.content[0].text).receipt,proposal)
        const output = await awake.lookup(proposal,'result')
        assert.equal(await awake.readText(await awake.lookup(output,'summary')),'done')
        assert.equal(await contact.receipt(receipt),receipt)
        assert.deepEqual(updates,[receipt])
      } finally { await worker.close() }
      const reply = await awake.replyProject(receipt,await awake.text('received'))
      assert.equal(await answered.promise,reply)
      await unwatch()
      assert.equal(await awake.projectStatus(receipt),reply)
      await assert.rejects(awake.claimProject(receipt))
      const options = {scope:await sender.lookup(sender.stdlib,'project')}
      assert.equal(await callId(sender,'ready',{receipt,status:receipt},options),undefined)
      assert.equal(await callId(sender,'ready',{receipt:sender.empty,status:reply},options),undefined)
      const ready = await callId(sender,'ready',{receipt,status:reply},options)
      assert.equal(await sender.readText(ready),'received')
      console.log('Passed cross-process wakeup, exclusive worker claims, scoped MCP proposals and reviewed receipt delivery')
      await assert.rejects(awake.replyProject(receipt,awake.empty))
      assert.equal(await contact.receipt(receipt),reply)
      assert.equal(await sender.readText(await sender.lookup(reply,'answer')),'received')
      assert.equal(await stranger.peerProject('lib',repo).receipt(receipt),undefined)
      await stranger.close()
      await sender.close()
      const {user} = await awake.localPrincipal()
      const group = await awake.protectProject([user])
      const previous = await awake.lookup(await awake.groupState(),'head')
      const amended = await awake.bind(updated,'result',await awake.text('reviewed'))
      const candidate = await group.local('propose',{state:amended,previous})
      assert.equal(await awake.lookup(await awake.groupState(),'head'),candidate)
      await assert.rejects(group.local('propose',{state:publicRoot,previous}))
      await assert.rejects(awake.publishProject(updated,publicRoot),/requires group approval/)
      await awake.close()
      const reopened = await openProject(repo)
      assert.equal((await reopened.localPrincipal()).user,user)
      assert.equal(await reopened.lookup(await reopened.groupState(),'head'),candidate)
      await assert.rejects(reopened.publishProject(updated,publicRoot),/requires group approval/)
      assert.ok(await reopened.publishProject(updated,amended))
      assert.equal(await reopened.project(),amended)
      await reopened.close()
      console.log('Passed durable local membership, review-gated publication and private cross-project replies')
      console.log('Passed independent project snapshots, Git grants, guarded refs and on-demand MCP delivery')
    }
    // A directory reader owns one positional handle across overlapping
    // cursors. Closing an import also releases its independent reader.
    {
      const fs = (await import('node:fs/promises')).default
      const {syncBuiltinESMExports} = await import('node:module')
      const path = join(name,'cursors'), handles = [], open = fs.open
      const writer = await load({name:path}), reader = await load({name:path})
      const source = await writer.importStore(path)
      fs.open = async (...args)=>{
        const fd = await open(...args)
        if (args[0]===join(path,'graph.pack')) handles.push(fd)
        return fd
      }
      syncBuiltinESMExports()
      try {
        const first = await writer.text('concurrent positional reads')
        await assert.rejects(Array.fromAsync(reader.store.rows(first)),{code:'ENOENT'})
        await writer.store.save(first)
        const rows = await Array.fromAsync(writer.store.rows(first))
        const cursors = rows.map(()=>reader.store.rows(first))
        const heads = await Promise.all(cursors.map(c=>c.next()))
        assert.ok(heads.every(h=>!h.done))
        assert.equal(handles.length,1)
        await Promise.all(cursors.slice(1).map(c=>c.return()))
        assert.ok(handles[0].fd>=0)
        const second = await writer.text('appended')
        assert.ok(await writer.store.publish('latest',undefined,second))
        assert.equal(await reader.store.head('latest'),second)
        assert.deepEqual([heads[0].value,...await Array.fromAsync(cursors[0])],rows)
        assert.equal(handles.length,1)
        const suspended=reader.evaluate(await reader.lookup(reader.stdlib,'rows'),first)
        assert.equal((await suspended.next()).done,false)
        await reader.close()
        assert.equal(handles[0].fd,-1)
        await suspended.return()
        await source.depend('latest',async v=>assert.equal(await v.readText(v.root),'appended'),{head:true})
        assert.equal(handles.length,2)
        await source.close()
        assert.equal(handles[1].fd,-1)
      } finally {
        fs.open = open
        syncBuiltinESMExports()
        await Promise.all([writer.close(),reader.close(),source.close()])
      }
      assert.ok(handles.every(h=>h.fd===-1))
      console.log('Passed shared pack reads, early cursor cancellation, append and import cleanup')
    }
    const versions = new Map()
    g = await load({name,versions})
    b = await load({name})
    const allocation = g.fromAlias('allocation')
    await assert.rejects(allocation.cid(),/Missing binding/)
    const first = await g.intern('allocation')
    assert.equal(await first.cid(),g.empty)
    const left = await g.symbol('work'), right = await g.symbol('cost')
    const message = await g.text('Add cost')
    const old = await allocation.addRow(left,right,{message})
    const version1 = await b.store.head('main')
    assert.equal(await b.lookup(await callId(b,'state',version1),'allocation'),old)
    assert.equal(await callId(b,'message',version1,{scope:await b.lookup(b.stdlib,'reference')}),message)
    await assert.rejects(b.intern('allocation',left),/already bound/)
    await first.addRow(left,right)
    assert.equal(await g.store.head('main'),version1)
    const fos = await g.intern('fos')
    const nested = await fos.intern('allocation',old)
    const otherBranch = await b.intern('allocation',b.empty,{branch:'other'})
    await Promise.all([nested.changeRow(left,right,right,left),b.fromAlias('allocation').addRow(right,left)])
    const revised = await nested.cid()
    assert.equal(revised,await g.store.make([[right,left]]))
    assert.equal(await g.lookup(await fos.cid(),'allocation'),revised)
    assert.equal(await otherBranch.cid(),g.empty)
    const combined = await allocation.cid()
    assert.equal(combined,await g.store.make([[left,right],[right,left]]))
    await assert.rejects(nested.removeRow(left,right),/Unresolved/)
    assert.equal(await first.removeRow(right,left),old)
    const reopen = await load({name})
    assert.equal(await reopen.fromAlias('fos').fromAlias('allocation').cid(),revised)
    const edits = await Array.fromAsync(reopen.fromAlias('allocation').history())
    assert.deepEqual(edits.map(e=>e.cid),[old,combined,old,g.empty])
    assert.equal(edits[2].version,version1)
    assert.equal(await reopen.lookup(edits[2].root,'allocation'),old)
    await reopen.close()
    console.log('Passed scoped, concurrent and versioned alias edits')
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
    const version = await callId(g,'publish',{state},await g.reference('outline'))
    const wasmEmb = await g.embed(state,{persist:false})
    const [natSig,natHex] = native('embed '+state).split(' ')
    assert.equal(natSig,wasmEmb.sig,'native and WASM Haar signatures match bit-for-bit')
    assert.equal(natHex,wasmEmb.hex,'native and WASM packed 64-dim embeddings match byte-for-byte')
    // Cross-runtime auth interop: register/login/issue in native Lean (single batched CLI call), authenticate in JS/WASM
    const pw = 'correct-horse-battery-staple'
    const [authUser, loginLine] = execFileSync(exe,['--store',name],{
      input:`auth register pudding-user ${pw}\nauth login pudding-user ${pw} pudding-cli\n`,encoding:'utf8'
    }).split('\n.\n')
    const [loginUid, authTok] = loginLine.split(' ')
    assert.equal(loginUid,authUser)
    assert.ok(authTok.startsWith('gl1.'))
    const {createHash} = await import('node:crypto')
    const dirScope = await b.lookup(b.stdlib,'directory')
    const dirRoot = await b.store.head('graphlang.directory')
    const tokVerifier = createHash('sha256').update(authTok).digest('hex')
    assert.ok(await b.call('authenticate',{scope:dirRoot,input:await b.named({
      user:await b.symbol(authUser),client:await b.symbol('pudding-cli'),verifier:await b.text(tokVerifier)
    })},{scope:dirScope}),'JS/WASM stdlib.directory.authenticate verifies native Lean gl1. token')
    assert.equal(native('head '+branch),version)
    assert.equal(native('query '+g.stdlib+' state '+version),state)
    assert.equal(await b.store.head('outline'),version)
    assert.equal(await callId(b,'state',version),state)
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
    // A local input can still have a dependency on disk. An earlier
    // successful first result must not conceal a damaged child.
    const parent = await b.named({children:wide})
    const firstChild = ()=>b.call('rows',parent,{view:'taskOutline'})
    assert.ok(await firstChild())
    data[start] ^= 1
    await writeFile(file,data)
    assert.deepEqual(await Array.fromAsync(b.store.seek(wide,last)),[[15,state,last]])
    await assert.rejects(Array.fromAsync(b.store.rows(wide)),/damaged/)
    await assert.rejects(firstChild(),/damaged/)
    const ref = join(name,'ref-'+branch), bytes = await readFile(ref)
    assert.equal(bytes.subarray(0,-96).toString(),b.dataVersion)
    bytes[0] ^= 1
    await writeFile(ref,bytes)
    await assert.rejects(b.store.head('outline'),/damaged root/)
    console.log('Passed native/WASM interop, concurrent publication and authenticated seeks')
  } finally {
    await g?.close()
    await b?.close()
    await rm(name,{recursive:true,force:true})
  }
}

// Exercise the HTTP adapter and both directions without a network socket.
{
  const {EventEmitter} = await import('node:events')
  const previous = globalThis.EventSource, originalFetch = globalThis.fetch
  let source, openingSocket, allow = true, traffic = []
  globalThis.EventSource = class {
    constructor(url) { this.url = url; source = this; openingSocket?.resolve() }
    close() { this.closed = true }
  }
  const response = (target=source) => Object.assign(new EventEmitter(), {
    status:200,
    writeHead(status) { this.status = status; return this },
    setHeader() {}, end(body) { this.body = body; this.emit('close') },
    write(body) {
      if (body.startsWith('data: ask ')) assert.match(body,/^data: ask [a-f0-9-]+\n\n$/)
      this.delivered = target.onmessage({data:body.slice(6).trim()})
    }
  })
  const {mkdtemp,rm} = await import('node:fs/promises')
  const {tmpdir} = await import('node:os')
  const {join} = await import('node:path')
  const dir = await mkdtemp(join(tmpdir(),'graphlang-context-'))
  let server = await load({name:join(dir,'server')})
  const host = {authenticate:req=>{
    if (!req.headers.authorization) return
    if (allow && req.headers.authorization==='Bearer second') return {user:'bob',client:'laptop'}
    if (allow && req.headers.authorization==='Bearer desktop') return {user:'alice',client:'desktop'}
    assert.equal(req.headers.authorization,'Bearer verified-token')
    if (allow) return {user:'alice',client:'phone'}
  }}
  let hostRegister = (...args)=>server.register(...args)
  const both = (id,user)=>({writes:[[user,id],[id,user]]})
  const routes = new Map()
  const route = url=>routes.get(new URL(url).pathname) ?? host
  const pullsSent = [], pullsReceived = []
  let inFlight = 0, peak = 0
  const post = async (url,{body,headers})=>{
    const pulling = typeof body==='string' && body.startsWith('pull ')
    if (pulling) {
      const [,,,mode,node,...path] = body.split(' ')
      if (mode) pullsSent.push({mode,node,path})
      peak = Math.max(peak,++inFlight)
    }
    const res = response()
    traffic.push(typeof body==='string' ? body.split(' ')[0] : 'reply')
    await (routes.get(url.pathname)?.register ?? hostRegister)(Object.assign([body],{method:'POST',socket:{},url:url.href,
      headers:{host:'localhost',origin:'http://localhost',authorization:headers.Authorization,
        'x-graphlang-session':headers['X-Graphlang-Session'],'x-graphlang-link':headers['X-Graphlang-Link']}}),res,route(url))
    if (typeof res.body==='string' && res.body.startsWith('pull ')) {
      const [,,,mode,node] = res.body.split(' ')
      if (mode) pullsReceived.push(node)
    }
    if (pulling) inFlight--
    return {ok:res.status===200,status:res.status,text:async()=>res.body,arrayBuffer:async()=>res.body}
  }
  globalThis.fetch = post
  async function connect(credentials,asImport=false,options={},app) {
    const destination = options.to ?? server
    const endpoint = 'http://localhost/graphlang'+(options.to ? '/'+crypto.randomUUID() : app ? '/'+app : '')
    const register = options.to ? destination.register : hostRegister
    if (options.to) routes.set(new URL(endpoint).pathname,{...host,register})
    if (app) routes.set('/graphlang/'+app,{app})
    openingSocket = Promise.withResolvers()
    const opening = asImport ? (options.into ?? server).importStore(endpoint,{credentials}) :
      options.checkout ? openProject(options.checkout,{endpoint,credentials,create:options.create}) :
      load({endpoint,credentials,name:join(dir,crypto.randomUUID()),...options})
    await Promise.race([openingSocket.promise,opening])
    const req = {method:'GET',url:source.url.href,socket:{},
      headers:{host:'localhost',accept:'text/event-stream',origin:'https://elsewhere.invalid'}}
    const denied = response()
    await register(req,denied,route(req.url))
    assert.equal(denied.status,403)
    req.headers.origin = 'http://localhost'
    const advertised = new URL(req.url)
    advertised.searchParams.set('stdlib','FOREIGN-'+destination.stdlib.split('-')[1])
    req.url = advertised.href
    const res = response()
    await register(req,res,route(req.url))
    assert.equal(res.status,200)
    await res.delivered
    const client = await opening
    if (asImport) return {client,close(){client.close();res.end()}}
    const socket = source, peer = await client.connected()
    const [[,entry]] = await Array.fromAsync(destination.store.seek(await destination.peers(),peer))
    assert.equal(await destination.lookup(entry,'dataVersion'),await destination.text('FOREIGN'))
    assert.notEqual(await client.peers(),client.empty)
    const sid = client.identity(peer)?.session
    return {client,peer,sid,slot:sid && await destination.text(sid),close:async()=>{
      res.end()
      socket.onerror()
      assert.equal(await client.peers(),client.empty)
      assert.deepEqual(await Array.fromAsync(destination.store.seek(await destination.peers(),peer)),[])
      await client.close()
      assert.ok(socket.closed)
    }}
  }
  try {
    // Pause the client in the presence write, after authentication and
    // before channel insertion. A caller arriving now must still wait.
    {
      const client=await load({endpoint:'http://localhost/graphlang',name:join(dir,'joining')})
      const make=client.store.make, key=await client.symbol('stdlib')
      const entered=Promise.withResolvers(), resume=Promise.withResolvers()
      client.store.make=async rows=>{
        if (rows.some(([,k])=>k===key)) {
          entered.resolve()
          await resume.promise
        }
        return make(rows)
      }
      const res=response()
      await server.register({method:'GET',url:source.url.href,socket:{},
        headers:{host:'localhost',accept:'text/event-stream',origin:'http://localhost'}},res,host)
      try {
        await entered.promise
        let ready=false
        const connection=client.connected().then(peer=>{ready=true;return peer})
        await new Promise(setImmediate)
        assert.equal(ready,false)
        resume.resolve()
        await res.delivered
        const peer=await connection
        await client.depend(await client.symbol('unpublished'),assert.fail,{live:false,peer})
      } finally {
        resume.resolve()
        res.end()
        await client.close()
      }
    }
    {
      const checkout = join(dir,'outbound')
      const login = ()=>({user:'alice',client:'phone',token:'verified-token'})
      const writer = ()=>({user:'bob',client:'laptop',token:'second'})
      const denied = await connect(login)
      await assert.rejects(denied.client.createProject())
      await server.grantProjectCreation('alice')
      await server.grantProjectCreation('bob')
      await denied.close()
      const publisher = await connect(login,false,{checkout,create:{ref:'main'}})
      const id = publisher.client.projectId
      const principal = await publisher.client.lookup(await publisher.client.project(),'owner')
      assert.equal(await publisher.client.lookup(principal,'user'),await publisher.client.text('alice'))
      await server.revokeProjectCreation('alice')
      await assert.rejects(publisher.client.createProject())
      const consumer = join(dir,'dependent')
      const dependencies = {upstream:await publisher.client.readText(id)}
      const reader = await connect(writer,false,{checkout:consumer,create:{ref:'main',dependencies}})
      const remote = reader.client.remoteProject(id,{peer:reader.peer,submit:true})
      const dependency = reader.client.peerProject('upstream',undefined,{submit:true})
      const bob = await publisher.client.text('bob')
      await assert.rejects(remote.project())
      await publisher.client.exposeProject({writes:[[bob,id]]})
      await assert.rejects(remote.project())
      const blind = await remote.submitProject(await reader.client.text('blind submission'))
      assert.equal(await remote.receipt(blind,v=>v.lookup(v.root,'snapshot')),reader.client.empty)
      const revoke = await publisher.client.exposeProject({writes:[[id,bob]]})
      const initial = await publisher.client.project()
      traffic = []
      assert.equal(await remote.project(),initial)
      assert.ok(!traffic.includes('pull'))
      assert.equal(await remote.project(v=>v.lookup(v.root,'id')),id)
      assert.ok(!traffic.includes('pull'))
      await assert.rejects(remote.submitProject(reader.client.empty))
      const update = Promise.withResolvers()
      const stop = await dependency.depend(null,v=>{if(v && v.root!==initial) update.resolve(v.root)},{live:true})
      const next = await publisher.client.bind(initial,'todos',await publisher.client.text('new'))
      assert.ok(await publisher.client.publishProject(initial,next))
      assert.equal(await update.promise,next)
      await stop()
      await publisher.client.exposeProject(both(id,bob))
      await revoke()
      await publisher.close()
      const item = await reader.client.named({title:await reader.client.text('queued'),user:await reader.client.text('alice')})
      const ticket = await dependency.submitProject(item)
      assert.equal(await remote.receipt(ticket),ticket)
      await reader.close()
      const originalServer = server
      server = await load({name:join(dir,'server')})
      try {
        const back = await connect(login,false,{checkout})
        const project = back.client
        const hide = await project.exposeProject(both(id,await project.text('bob')))
        assert.equal(await project.projectStatus(ticket),ticket)
        assert.equal(await project.lookup(await project.lookup(ticket,'actor'),'user'),bob)
        assert.equal(await project.lookup(ticket,'snapshot'),next)
        const stranger = project.remoteProject(id,{peer:back.peer})
        assert.equal(await stranger.receipt(ticket),undefined)
        await assert.rejects(stranger.project())
        const again = await connect(writer,false,{checkout:consumer})
        const peer = again.client.peerProject('upstream',undefined,{submit:true})
        const final = Promise.withResolvers()
        const cancel = await peer.watchReceipt(ticket,h=>{if (h!==ticket) final.resolve(h)})
        const reply = await project.replyProject(ticket,await project.text('approved'))
        assert.equal(await final.promise,reply)
        assert.equal(await peer.receipt(ticket),reply)
        await cancel()
        const arrived = Promise.withResolvers()
        const done = await project.depend(project.inbox,v=>{if(v && v.root!==ticket && v.root!==blind) arrived.resolve(v.root)},{live:true})
        const live = await peer.submitProject(again.client.empty)
        assert.equal(await arrived.promise,live)
        await done()
        await hide()
        await assert.rejects(peer.submitProject(item))
        await assert.rejects(again.client.remoteProject(id,{peer:again.peer}).project())
        await again.close()
        await back.close()
        console.log('Passed outbound routing, offline delivery across restart, live replies and remote dependencies')
      } finally { await server.close(); server = originalServer }
    }
    {
      const login = ()=>({user:'alice',client:'phone',token:'verified-token'})
      const writer = ()=>({user:'bob',client:'laptop',token:'second'})
      await server.grantProjectCreation('alice')
      const services = {scope:await server.lookup(server.stdlib,'services')}
      const self = (await server.localPrincipal()).user
      const choose = (prior,candidate)=>callId(server,'choose',{self,prior,candidate},services)
      const path = await server.store.make([[server.empty,self]])
      const loop = await server.named({path})
      assert.equal(await choose(server.empty,loop),server.empty)
      const creator = await connect(login,false,{checkout:join(dir,'mesh-origin'),create:{ref:'main'}})
      const origin = creator.client, id = origin.projectId
      const bob = await origin.text('bob')
      const a = await connect(writer)
      const hide = await origin.exposeProject(both(id,bob))
      const disconnectA = await a.client.routeProject(id,both(id,await a.client.text('alice')))
      const b = await load({name:join(dir,'independent-store')})
      const sourceB = await connect(login,true,{to:a.client,into:b})
      const disconnectB = await b.routeProject(id,both(id,await b.text('bob')))
      const c = await connect(writer,false,{to:b})
      const remote = c.client.remoteProject(id,{peer:c.peer,submit:true})
      // Import a direct path after the indirect one, then drop it. No
      // caller selects a peer or supplies an authorization classification.
      const direct = await connect(writer,true,{into:b})
      const automatic = b.remoteProject(id,{submit:true})
      assert.equal(await automatic.project(),await origin.project())
      const first = Promise.withResolvers()
      const unwatch = await origin.depend(origin.inbox,v=>{if(v) first.resolve(v.root)},{live:true})
      const sent = await automatic.submitProject(await b.text('direct'))
      assert.equal(await first.promise,sent)
      await unwatch()
      await origin.replyProject(sent,await origin.text('ack'))
      await direct.close()
      assert.equal(await automatic.project(),await origin.project())
      const base = await origin.project()
      assert.equal(await remote.project(),base)
      const next = await origin.bind(base,'version',await origin.text('live update'))
      const updated = Promise.withResolvers(), revoked = Promise.withResolvers()
      const stop = await remote.depend(null,(v,old)=>{
        if (v?.root===next) updated.resolve()
        // A retraction of the base snapshot is part of the update.
        if (!v && old===next) revoked.resolve()
      },{live:true})
      assert.ok(await origin.publishProject(base,next))
      await updated.promise
      const arrived = Promise.withResolvers()
      const unsub = await origin.depend(origin.inbox,v=>{if(v && v.root!==sent)arrived.resolve(v.root)},{live:true})
      const value = await c.client.text('from a remote store')
      const local = await remote.submitProject(value)
      const forwarded = await arrived.promise
      assert.equal(await origin.lookup(forwarded,'input'),value)
      const hop = await origin.lookup(forwarded,'actor')
      const middle = await origin.lookup(hop,'origin')
      const sender = await origin.lookup(middle,'origin')
      assert.equal(await origin.lookup(hop,'user'),bob)
      assert.equal(await origin.lookup(middle,'user'),await origin.text('alice'))
      assert.equal(await origin.lookup(sender,'session'),await origin.text(c.sid))
      const replied = Promise.withResolvers()
      const cancel = await remote.watchReceipt(local,async (h,v)=>{ if(h!==local) replied.resolve(await v.readText(await v.lookup(h,'answer'))) })
      await origin.replyProject(forwarded,await origin.text('returned'))
      assert.equal(await replied.promise,'returned')
      await cancel(); await unsub()
      // Withdrawal propagates independently for each direction.
      const closed = Promise.withResolvers()
      const terms = await callId(c.client,'paths',{id},{scope:await c.client.lookup(c.client.stdlib,'services')})
      const watch = await c.client.depend(await c.client.lookup(terms,'incoming'),v=>{
        if (!v) closed.resolve()
      },{peer:c.peer,live:true})
      await hide()
      await Promise.all([revoked.promise,closed.promise])
      await watch()
      await assert.rejects(remote.project())
      await assert.rejects(remote.submitProject(value))
      await stop()
      await c.close()
      await disconnectB(); await sourceB.close(); await b.close()
      await disconnectA(); await a.close()
      await creator.close()
      console.log('Passed independent stores, recursive grants, multi-hop provenance, live views, replies and withdrawal')
    }
    {
      const team = await server.symbol('project team')
      const head = await callId(server,'commit',{state:server.empty})
      const members = await server.record(await server.text('alice'))
      const group = await server.mount(team,await server.lookup(server.stdlib,'group'),{members,head})
      const other = await connect(()=>({user:'bob',client:'laptop',token:'second'}))
      await assert.rejects(other.client.createProject({group:await other.client.symbol('project team')}))
      await other.close()
      const owner = await connect(()=>({user:'alice',client:'phone',token:'verified-token'}),false,
        {checkout:join(dir,'team'),create:{ref:'main',group:'project team'}})
      const g = owner.client
      const rights = {writes:[[g.projectId,await g.text('bob')]]}
      assert.equal(await g.lookup(await g.lookup(await g.project(),'owner'),'group'),team)
      await assert.rejects(g.exposeProject(rights))
      const state = await g.projectOffer(rights)
      const post = async (role,value)=>g.submit(owner.peer,await g.subpeer(team,await g.symbol(role)),value)
      const candidate = await post('propose',await g.named({previous:await callId(g,'commit',{state:g.empty}),state}))
      await g.depend(team,async v=>assert.equal(await g.lookup(await g.adopt(v,v.root),'head'),candidate),{live:false,peer:owner.peer})
      await g.exposeProject(rights)
      await assert.rejects(g.exposeProject({writes:[[await g.text('bob'),g.projectId]]}))
      await owner.close()
      group.close()
      console.log('Passed group creator membership and exact publication approval')
    }
    const down = await load({endpoint:'http://localhost/down',name:join(dir,'down')})
    const retry = down.reconnect()
    source.onerror()
    await assert.rejects(retry,/not connected/)
    const controller = new AbortController()
    const interrupted = down.reconnect({signal:controller.signal})
    controller.abort()
    await assert.rejects(interrupted)
    down.close()
    {
      const saved = server
      server = await openProject(join(dir,'workspace'),{create:{ref:'main'}})
      try {
        const alice = await connect(()=>({user:'alice',client:'phone',token:'verified-token'}),
          false,{indexedDB:new (await import('fake-indexeddb')).IDBFactory()})
        const bob = await connect(()=>({user:'bob',client:'laptop',token:'second'}))
        const address = server.projectId
        const project = alice.client.remoteProject(address,{peer:alice.peer,submit:true})
        const reader = bob.client.remoteProject(address,{peer:bob.peer,submit:true})
        await assert.rejects(project.project())
        const hide = await server.exposeProject({writes:[[address,await server.text('bob')],...both(address,await server.text('alice')).writes]})
        const original = await server.project()
        assert.equal(await project.project(),original)
        assert.equal(await reader.project(),original)
        await assert.rejects(reader.submitProject(bob.client.empty))
        const delivery = Promise.withResolvers()
        const stop = await project.depend(null,v=>{if (v && v.root!==original) delivery.resolve(v.root)},{live:true})
        const task = await server.named({title:await server.text('published'),rank:await server.text('a'),children:server.empty})
        const hidden = await server.named({body:await server.text('offscreen')})
        const sibling = await server.named({title:await server.text('second'),children:hidden})
        const outline = await server.named({children:await server.named({first:task,second:sibling})})
        const base = await callId(server,'commit',{state:outline})
        const next = await server.bind(original,'todos',base)
        assert.ok(await server.publishProject(original,next))
        assert.equal(await delivery.promise,next)
        await stop()
        // A read sent during delivery can reach the host after acknowledgement.
        const sent = Promise.withResolvers(), releaseRead = Promise.withResolvers()
        const register = hostRegister
        let reading
        try {
          await project.project(async v=>{
            hostRegister = async (req,...args)=>{
              if (req[0]?.startsWith('read ')) { sent.resolve(); await releaseRead.promise }
              return register(req,...args)
            }
            reading = v.lookup(next,'todos')
            await Promise.race([sent.promise,reading])
          })
        } finally { hostRegister = register; releaseRead.resolve() }
        assert.equal(await reading,base)
        const resume = Promise.withResolvers(), started = Promise.withResolvers()
        let copying, edited, draft, editTicket
        const retained = await project.project(async v=>{
          copying = alice.client.adopt(v,next,{onLevel:async depth=>{
            if (!depth) { started.resolve(); await resume.promise }
          }})
          await Promise.race([started.promise,copying])
          return v
        })
        try {
          const scope = await alice.client.lookup(alice.client.stdlib,'taskOutline')
          const subtree = await callId(retained,'state',await retained.lookup(next,'todos'))
          for (const options of [{scope},{view:'taskOutline'}]) {
            const rows = []
            await retained.query('rows',subtree,async ({id,task,display,completion})=>{
              const shown = await display.asObject()
              rows.push([await id.asString(),(await task.first()).cid,await shown.label.asString(),await completion.first()])
            },{...options,concurrency:4,pattern:{id:'key',task:'value',display:['value','describe'],completion:['value','completed']}})
            assert.deepEqual(rows.sort(),[['first',task,'published',undefined],['second',sibling,'second',undefined]])
          }
          // Edit and submit through the normal graph programs before the
          // initial copy has progressed past the project root.
          const v = retained
          pullsSent.length=0
          assert.equal(await v.store.publish('outline',undefined,base),true)
          const branch = await v.reference('outline')
          const replacement = await v.named({title:await v.text('edited')})
          const path = await v.record(await v.symbol('first'))
          edited = await callId(v,'changeAt',{root:subtree,path,before:task,after:replacement},{scope})
          draft = await callId(v,'publish',{state:edited,previous:base},branch)
          assert.ok(draft)
          assert.equal(await callId(v,'publish',{state:subtree,previous:base},branch),undefined)
          v.store.evict()
          assert.equal(await v.store.head('outline'),draft)
          assert.equal(await callId(v,'state',draft),edited)
          assert.equal(await alice.client.store.head('outline'),undefined)
          await assert.rejects(alice.client.store.rows(hidden).next())
          pullsReceived.length=0
          const edit = await v.named({previous:base,state:edited})
          editTicket = await project.submitProject(edit,v.store)
          assert.equal(await server.lookup(editTicket,'input'),edit)
          assert.equal(await server.lookup(await server.lookup(edited,'children'),'second'),sibling)
          assert.ok(!pullsReceived.includes(sibling) && !pullsReceived.includes(hidden))
          assert.ok(!pullsSent.some(({node})=>node===sibling || node===hidden))
          assert.equal(await server.project(),next)
        } finally { resume.resolve(); await copying }
        assert.equal(await copying,next)
        pullsSent.length=0
        assert.equal(await alice.client.adopt(retained,draft),draft)
        assert.equal(pullsSent.length,0)
        assert.ok(await alice.client.store.publish('outline',undefined,draft))
        assert.equal(await alice.client.lookup(await alice.client.lookup(edited,'children'),'second'),sibling)
        const subtree = await retained.lookup(next,'todos')
        assert.equal(await alice.client.adopt(retained,subtree),base)
        // A restarted client recovers a partial branch using a fresh
        // authenticated view, without importing the offscreen subtree.
        const device={indexedDB:new (await import('fake-indexeddb')).IDBFactory(),name:'draft-app'}
        const login=()=>({user:'alice',client:'phone',token:'verified-token'})
        const open=async connection=>connection.client.remoteProject(address,{peer:connection.peer}).project(v=>v)
        const firstWindow=await connect(login,false,device)
        const firstView=await open(firstWindow)
        const previous=await firstView.lookup(firstView.root,'todos')
        const state=await callId(firstView,'state',previous)
        const changed=await callId(firstView,'changeAt',{root:state,path:await firstView.record(await firstView.symbol('first')),
          before:task,after:await firstView.named({title:await firstView.text('edited')})},{view:'taskOutline'})
        assert.equal(changed,edited)
        assert.ok(await firstView.store.publish('draft',undefined,changed))
        await firstView.close()
        await firstWindow.close()
        const stranger=await connect(()=>({user:'bob',client:'laptop',token:'second'}),false,device)
        assert.equal(await (await open(stranger)).store.head('draft'),undefined)
        await stranger.close()
        const reopened=await connect(login,false,device)
        assert.equal(reopened.sid,firstWindow.sid)
        const secondView=await open(reopened)
        pullsSent.length=0
        assert.equal(await secondView.store.head('draft'),edited)
        const list=await secondView.lookup(edited,'children')
        assert.equal(await secondView.lookup(list,'second'),sibling)
        assert.equal(await secondView.readText(await secondView.lookup(await secondView.lookup(list,'first'),'title')),'edited')
        assert.equal(pullsSent.length,0)
        await assert.rejects(reopened.client.store.rows(hidden).next())
        assert.equal(await secondView.lookup(sibling,'children'),hidden)
        assert.equal(await secondView.store.publish('draft',undefined,edited),false)
        await secondView.close()
        await reopened.close()
        const submission = await alice.client.named({title:await alice.client.text('hello'),user:await alice.client.text('bob')})
        const receipt = await project.submitProject(submission)
        assert.equal(await project.receipt(receipt),receipt)
        assert.equal(await reader.receipt(receipt),undefined)
        const actor = await server.lookup(receipt,'actor')
        assert.equal(await server.lookup(actor,'user'),await server.text('alice'))
        const replies = Promise.withResolvers()
        const cancel = await project.watchReceipt(receipt,h=>{if (h!==receipt) replies.resolve(h)})
        const reply = await server.replyProject(receipt,await server.text('done'))
        assert.equal(await replies.promise,reply)
        await cancel()
        assert.equal(await project.receipt(receipt),reply)
        assert.equal(await reader.receipt(receipt),undefined)
        assert.equal(await project.receipt(receipt,async v=>v.readText(await v.lookup(v.root,'answer'))),'done')
        const stopReading = await server.exposeProject({writes:[[address,await server.text('alice')]]})
        await hide()
        assert.equal(await project.project(),next)
        await assert.rejects(project.submitProject(submission))
        const during = project.project().catch(()=>undefined)
        await assert.rejects(alice.client.adopt(retained,next,{onLevel:stopReading}),/unavailable/)
        await during
        await assert.rejects(alice.client.adopt(retained,next),/unavailable/)
        await assert.rejects(project.project())
        await assert.rejects(project.submitProject(submission))
        const withdraw = await server.exposeProject(both(address,await server.text('bob')))
        const unroute = await bob.client.routeProject(address,both(address,await bob.client.text('alice')))
        const downstream = await connect(()=>({user:'alice',client:'phone',token:'verified-token'}),false,{to:bob.client})
        const through = downstream.client.remoteProject(address,{peer:downstream.peer,submit:true})
        assert.equal(await through.project(),next)
        const delivered = Promise.withResolvers()
        const unsubscribe = await server.depend(server.inbox,v=>{if (v && v.root!==receipt && v.root!==editTicket) delivered.resolve(v.root)},{live:true})
        const item = await through.submitProject(downstream.client.empty)
        const ticket = await delivered.promise
        const result = Promise.withResolvers()
        const end = await through.watchReceipt(item,async (value,v)=>{if (value!==item) result.resolve(await v.readText(await v.lookup(value,'answer')))})
        await server.replyProject(ticket,await server.text('from local checkout'))
        assert.equal(await result.promise,'from local checkout')
        await end(); await unsubscribe(); await downstream.close(); await unroute(); await withdraw()
        await alice.close()
        await bob.close()
        console.log('Passed remote projects, read and submit grants, live snapshots and isolated replies')
      } finally { await server.close(); server = saved }
    }
    const tasks = await server.symbol('tasks')
    const alice = await server.text('alice'), bob = await server.text('bob')
    const role = await server.symbol('client'), phone = await server.text('phone')
    const aliceFields = {user:alice,side:role,client:phone}
    const info = await server.named({title:await server.text('Private')})
    const data = await server.named({info})
    const initial = await server.clause(aliceFields,data)
    await server.rewrite(tasks,undefined,initial)
    const bobOnly = await server.clause({user:bob},info)
    await server.rewrite(tasks,undefined,bobOnly)
    const pub = await server.symbol('public')
    await server.rewrite(pub,undefined,await server.clause({},info))
    {
      const {pathToFileURL,fileURLToPath} = await import('node:url')
      const path = join(dir,'server')
      const importer = await load({name:join(dir,'importer')})
      const from = await importer.importStore(pathToFileURL(path))
      const bound = await from.bind(importer.empty,'linked','public')
      await assert.rejects(callId(importer,'linked',importer.empty,{scope:bound.scope}),/No handler/)
      assert.equal(await callId(importer,'linked',importer.empty,bound),info)
      const missing = await from.bind(importer.empty,'missing')
      await assert.rejects(callId(importer,'missing',importer.empty,missing),/Missing import/)
      const old = await server.clause({},info), next = await server.clause({},data)
      await server.rewrite(pub,old,next)
      assert.equal(await callId(importer,'linked',importer.empty,bound),data)
      const updated = Promise.withResolvers(), imported = []
      const stop = await from.depend('public',async v=>{
        if (!v) return
        imported.push(v.root)
        if (v.root===info) { updated.resolve(); return false }
        assert.equal(await v.lookup(v.root,'info'),info)
      })
      await server.rewrite(pub,next,old)
      await updated.promise
      await stop()
      assert.deepEqual(imported,[data,info])
      await from.close()
      await assert.rejects(callId(importer,'linked',importer.empty,bound),/Import closed/)
      await importer.close()
      const remote = await connect(undefined,true)
      const observed = []
      await remote.client.depend('public',async view=>{
        observed.push(await view.lookup(view.root,'title'))
      },{live:false})
      assert.deepEqual(observed,[await server.text('Private')])
      await remote.client.depend('tasks',assert.fail,{live:false})
      await assert.rejects(remote.client.depend('public',assert.fail,{head:true}),/local snapshots/)
      remote.close()
      const wrapper = fileURLToPath(new URL('../dist/graphlang-wasm.mjs',import.meta.url))
      const tools = await connectMcp({command:process.execPath,args:[wrapper,'--mcp',path,'public']})
      try {
        const names = (await tools.listTools()).tools.map(t=>t.name)
        assert.deepEqual(names.sort(),['graphlang_lookup','graphlang_rows'])
        const result = await tools.callTool({name:'graphlang_rows',arguments:{count:1}})
        assert.ok(!result.isError,JSON.stringify(result))
        const {node,rows} = JSON.parse(result.content[0].text)
        assert.equal(node,info)
        assert.equal(rows.length,1)
        assert.equal(rows[0].value,observed[0])
        assert.equal(rows[0].key,await server.symbol('title'))
        assert.ok(rows[0].witness)
        const field = await tools.callTool({name:'graphlang_lookup',arguments:{path:['title']}})
        assert.equal(JSON.parse(field.content[0].text).node,observed[0])
        assert.ok((await tools.callTool({name:'graphlang_lookup',arguments:{path:['tasks']}})).isError)
      } finally { await tools.close() }
      const note = await server.intern('note',server.empty,{branch:'editor'})
      const editor = await connectMcp({command:process.execPath,args:[wrapper,'--mcp',path,'note','--edit','editor']})
      try {
        const write = (op,args)=>editor.callTool({name:'graphlang_'+op,arguments:args})
        const row = {key:'title',value:'before'}
        assert.ok(!(await write('add',row)).isError)
        assert.ok(!(await write('change',{...row,replacement:'after'})).isError)
        const read = await write('lookup',{path:['title']})
        assert.equal(JSON.parse(read.content[0].text).node,await server.text('after'))
        assert.ok((await write('add',{...row,path:['outside']})).isError)
        assert.ok(!(await write('remove',{...row,value:'after'})).isError)
        assert.equal(await note.cid(),server.empty)
      } finally { await editor.close() }
      console.log('Passed file and HTTP imports and scoped MCP stdio tools')
    }
    const secret = await server.symbol('local')
    await server.rewrite(secret,undefined,await server.clause({local:server.empty},data))
    const seen = []
    await server.depend(secret,view=>seen.push(view.root),{live:false})
    assert.deepEqual(seen,[data])
    const reopen = await load({name:join(dir,'server')})
    await reopen.depend(tasks,view=>seen.push(view.root),{live:false,context:await reopen.frame({user:bob})})
    assert.deepEqual(seen,[data,info])
    reopen.close()
    async function verifyDirectory() {
      const {createServer,request} = await import('node:http')
      const {duplexPair} = await import('node:stream')
      const jose = await import('jose')
      const {privateKey,publicKey} = await jose.generateKeyPair('RS256',{extractable:true})
      const issuer = 'http://localhost'
      const options = {issuer,cookieKeys:[crypto.randomUUID()],jwks:{keys:[
        {...await jose.exportJWK(privateKey),use:'sig',alg:'RS256',kid:crypto.randomUUID()}]}}
      let auth = await server.sso(options)
      const http = createServer((req,res)=>auth.handle(req,res))
      const cookies = new Map()
      function send(url,{body,headers={}}={}) {
        return new Promise((resolve,reject)=>{
          const [socket,remote] = duplexPair()
          http.emit('connection',remote)
          const req = request(new URL(url,issuer),{createConnection:()=>socket,method:body?'POST':'GET',
            headers:{connection:'close',cookie:[...cookies].map(([k,v])=>k+'='+v).join('; '),
              ...(body ? {'content-type':'application/x-www-form-urlencoded',...(url==='/token' ? {} : {origin:issuer})} : {}),...headers}},res=>{
            for (const c of res.headers['set-cookie'] ?? []) {
              const [k,v] = c.split(';')[0].split('=')
              cookies.set(k,v)
            }
            let data = ''
            res.on('data',chunk=>data+=chunk)
            res.on('end',()=>resolve({ok:res.statusCode===200,status:res.statusCode,location:res.headers.location,
              json:()=>JSON.parse(data),data}))
          })
          req.on('error',reject)
          req.end(body?.toString())
        })
      }
      const api = server.authClient(issuer,{request:send})
      const signup = async (username,client,activation)=>{
        const password = crypto.randomUUID()
        const {user} = await api.register({username,password,confirmPassword:password,activation})
        const credentials = await api.login({username,password,client})
        assert.equal(credentials.user,user)
        const jwt = await jose.jwtVerify(credentials.token,publicKey,{issuer,audience:issuer+'/graphlang'})
        assert.equal(jwt.payload.sub,user)
        return {credentials,password}
      }
      const login = (credentials,options={})=>connect(()=>credentials,false,options,credentials.app)
      const verify = (token,app)=>auth.verify({headers:{authorization:'Bearer '+token}},{app})
      await assert.rejects(api.register({username:'alice',password:crypto.randomUUID()}),/must match/)
      await assert.rejects(api.register({username:'alice',password:crypto.randomUUID(),confirmPassword:crypto.randomUUID()}),/must match/)
      assert.equal((await send('/register',{body:new URLSearchParams({username:'alice',password:crypto.randomUUID()})})).status,403)
      const discovery = (await send('/.well-known/openid-configuration')).json()
      assert.equal(discovery.issuer,issuer)
      assert.equal(discovery.authorization_endpoint,issuer+'/auth')
      const {credentials:alice,password} = await signup('Alice','workstation')
      await assert.rejects(signup('alice','other'),/denied/)
      await assert.rejects(api.login({username:'alice',password:crypto.randomUUID(),client:'other'}),/denied/)
      hostRegister = auth.register
      assert.deepEqual(await verify(alice.token),{user:alice.user,client:alice.client})
      await assert.rejects(verify(alice.token+'x'))
      await assert.rejects(auth.verify({headers:{}}))
      const A = await login(alice)
      const first = await A.client.account()
      const {credentials:bob} = await signup('bob','phone')
      assert.notEqual(alice.user,bob.user)
      const B = await login(bob)
      {
        const {client,peer}=A
        const aliceFields={user:await server.text(alice.user)}
        const topic = await server.symbol('lazy outline')
        const key = await server.symbol('one')
        const hidden = await server.named({deep:await server.text('unopened')})
        const task = await server.named({title:await server.text('visible'),children:hidden})
        const untouched = await server.named({children:hidden,title:await server.text('untouched')})
        const other = await server.symbol('two')
        const level = await server.store.make([[task,key],[untouched,other]])
        const root = await server.named({children:level})
        const base = await server.clause(aliceFields,root)
        await server.rewrite(topic,undefined,base)
        const port=await server.symbol('return edit')
        await server.rewrite(port,undefined,await server.clause(aliceFields,server.empty))
        const accepted=[]
        const stop=server.accept(port,async submission=>{accepted.push(await server.adopt(submission,submission.root))})
        let partial
        await client.depend(topic,async v=>{
          pullsSent.length=0
          const policy=await client.call('literal',{value:client.empty},{scope:await client.lookup(client.stdlib,'template')})
          assert.equal(await client.adopt(v,root,{observations:await policyWith(client,'frontier',policy.cid)}),undefined)
          assert.deepEqual(pullsSent.map(x=>x.node),[root])
          await assert.rejects(client.store.rows(root).next())
          pullsSent.length=0
          const depths=[]
          assert.equal(await client.adopt(v,root,{onLevel:depth=>{
            depths.push(depth)
            if (depth===0) assert.deepEqual(pullsSent.map(x=>x.node),[root])
            if (depth===1) return false
          }}),undefined)
          assert.deepEqual(depths,[0,1])
          assert.ok(!pullsSent.some(x=>x.node===task))
          const seen=[]
          await v.query('rows',root,async ({id,value})=>{
            seen.push([await id.asString(),(await value.first()).cid])
          },{view:'taskOutline',pattern:{id:'key',value:'value'}})
          assert.deepEqual(seen.sort(),[['one',task],['two',untouched]])
          assert.equal(pullsSent.filter(x=>x.node===level).length,1)
          const revised=await v.named({title:await v.text('changed')})
          const edited=await v.call('changeAt',{root,path:await v.record(key),before:task,after:revised},{view:'taskOutline'})
          assert.equal((await v.call('atPath',{root:edited,path:await v.record(key)},{view:'taskOutline'})).cid,revised)
          assert.ok(!pullsSent.some(x=>x.node===task || x.node===hidden))
          await assert.rejects(client.store.rows(root).next())
          partial={v,edited}
        },{live:false,peer})
        const {v,edited}=partial
        assert.ok(v.store.evict()>0)
        assert.equal(await v.lookup(await v.lookup(edited.cid,'children'),'two'),untouched)
        pullsReceived.length=0
        await client.submit(peer,port,edited,v.store)
        assert.deepEqual(accepted,[edited.cid])
        assert.ok(pullsReceived.includes(edited.cid))
        assert.ok(!pullsReceived.includes(untouched) && !pullsReceived.includes(hidden))
        assert.equal(await server.lookup(await server.lookup(edited.cid,'children'),'two'),untouched)
        await server.store.save(edited.cid)
        await v.close()
        await assert.rejects(v.store.rows(edited.cid).next())
        const attempt=await B.client.named({child:untouched})
        await server.rewrite(port,undefined,await server.clause({user:await server.text(bob.user)},server.empty))
        await assert.rejects(B.client.submit(B.peer,port,attempt))
        await server.rewrite(topic,base,undefined)
        const forged=await client.named({child:untouched})
        await assert.rejects(client.submit(peer,port,forged))
        assert.deepEqual(accepted,[edited.cid])
        stop()
        console.log('Passed JWT-scoped first-level reads and edits without descending into hidden tasks')
      }
      {
        const publishing = await login(alice,{checkout:join(dir,'directory-project'),create:{ref:'main'}})
        const owner = publishing.client, id = owner.projectId
        const hide = await owner.exposeProject(both(id,await owner.text(bob.user)))
        const remote = B.client.remoteProject(id,{peer:B.peer,submit:true})
        const snapshot = await remote.project()
        assert.equal(snapshot,await owner.project())
        const hijack = await B.client.named({id,snapshot,writes:B.client.empty})
        const route = await B.client.subpeer(await B.client.symbol('relay'),await B.client.symbol('offer'))
        await assert.rejects(B.client.submit(B.peer,route,hijack))
        const delivered = Promise.withResolvers()
        const stop = await owner.depend(owner.inbox,v=>{if(v) delivered.resolve(v.root)},{live:true})
        const ticket = await remote.submitProject(await B.client.named({actor:await B.client.text(alice.user)}))
        assert.equal(await delivered.promise,ticket)
        const author = await owner.lookup(ticket,'actor')
        assert.equal(await owner.lookup(author,'user'),await owner.text(bob.user))
        assert.equal(await owner.lookup(author,'client'),await owner.text(bob.client))
        assert.equal(await owner.lookup(author,'session'),await owner.text(B.sid))
        await stop()
        await hide()
        await publishing.close()
        console.log('Passed directory-bound relay ownership and authenticated submission identity')
      }
      {
        const hosts = new Map()
        const stop = server.onPeer((peer,id,signal,account)=>hosts.set(peer,account))
        const temporary = await api.guest('trial')
        const trialBrowser = {name:'trial',indexedDB:new (await import('fake-indexeddb')).IDBFactory()}
        const trial = await login(temporary,trialBrowser)
        const draftGraph = await trial.client.account()
        const saved = await draftGraph.text('only on the device')
        assert.ok(await draftGraph.store.publish('main',undefined,saved))
        await trial.client.detachSession()
        await trial.close()
        const username = 'Trial+Me@Example.org', password = crypto.randomUUID()
        const registration = {username,password,confirmPassword:password}
        assert.equal((await api.promote(temporary.token,registration)).user,temporary.user)
        await assert.rejects(api.promote(temporary.token,registration))
        const session = await api.login({username,password,client:'trial'})
        const promoted = await login(session,trialBrowser)
        assert.equal(await (await promoted.client.account()).store.head('main'),saved)
        await promoted.close()
        const next = crypto.randomUUID(), replacement = {password:next,confirmPassword:next}
        await assert.rejects(api.changePassword(session.token,{...replacement,currentPassword:next}))
        await api.changePassword(session.token,{...replacement,currentPassword:password})
        await assert.rejects(verify(session.token))
        await assert.rejects(api.login({username,password,client:'trial'}))
        const fresh = await api.login({username,password:next,client:'trial'})
        const reset = await auth.createPasswordReset(fresh.user,{expiresAt:Date.now()+60000})
        await api.resetPassword(reset,registration)
        await assert.rejects(api.resetPassword(reset,replacement))
        await assert.rejects(verify(fresh.token))
        const final = await api.login({username,password,client:'trial'})
        await api.deleteAccount(final.token,password)
        await assert.rejects(verify(final.token))
        await assert.rejects(api.login({username,password,client:'trial'}))
        await assert.rejects(auth.account(final.user))
        console.log('Passed guest promotion, password rotation, one-use recovery and account deletion')
        const guest = await api.guest('phone')
        await assert.rejects(verify(guest.token))
        await assert.rejects(api.createLink('outline',guest.token))
        const browser = {name:'visitor-device',indexedDB:new (await import('fake-indexeddb')).IDBFactory()}
        const solo = await login(guest,browser)
        const personal = await solo.client.account()
        assert.equal(personal.addClient,undefined)
        const secret = await personal.text('private notes')
        assert.ok(await personal.store.publish('main',undefined,secret))
        await assert.rejects(personal.propose(secret))
        await solo.client.detachSession()
        await solo.close()
        const poll = await api.createLink('public',alice.token)
        const publicGraph = await auth.linkWorkspace(alice.user,'public')
        const original = await publicGraph.text('host seed')
        assert.ok(await publicGraph.store.publish('main',undefined,original))
        const g = await login({...guest,...poll},browser)
        const connected = await g.client.account()
        assert.equal(await connected.store.head('main'),secret)
        assert.equal(await connected.lookup(await connected.poll(),'seed'),original)
        const home = await hosts.get(g.peer)()
        const frame = server.identity(g.peer).sessionNode
        const waiting = await server.lookup(frame,'waiting')
        assert.equal(await server.lookup(waiting,'submission'),await server.lookup(await server.lookup(server.stdlib,'visitor'),'propose'))
        assert.equal(home.workspace,undefined)
        assert.equal(server.identity(g.peer).workspace,publicGraph.workspace)
        const firstVote = await connected.text('first vote')
        await connected.propose(firstVote)
        await g.client.detachSession()
        const offline = await g.client.offlineAccount(guest)
        const draft = await offline.text('offline proposal')
        assert.ok(await offline.store.publish('draft',undefined,draft))
        await g.close()
        const back = await login({...guest,...poll},browser)
        assert.equal(back.sid,g.sid)
        assert.equal(server.identity(back.peer).sessionNode,frame)
        const resumed = await back.client.account()
        assert.equal(await resumed.store.head('draft'),draft)
        assert.equal(await resumed.lookup(await resumed.poll(),'seed'),original)
        const owner = await auth.account(alice.user)
        const inbox = async()=>Array.fromAsync(owner.store.rows(await owner.store.head('graphlang.proposals')))
        assert.equal(await owner.lookup((await inbox())[0][0],'candidate'),firstVote)
        const proposal = await resumed.propose(draft)
        const source = await owner.lookup(proposal,'source')
        assert.deepEqual(await inbox(),[[proposal,source]])
        assert.equal(await owner.lookup(source,'user'),await owner.text(guest.user))
        assert.equal(await owner.lookup(source,'workspace'),publicGraph.workspace)
        assert.equal(await owner.lookup(proposal,'candidate'),draft)
        const own = await hosts.get(back.peer)()
        assert.deepEqual(await Array.fromAsync(own.store.rows(await own.store.head('graphlang.submissions'))),[[proposal,source]])
        await assert.rejects(owner.lookup(secret,'anything'),/unknown node|missing node/i)
        assert.equal(await publicGraph.store.head('main'),original)
        const other = await login({...bob,...poll})
        const otherHome = await other.client.account()
        assert.equal(await otherHome.lookup(await otherHome.poll(),'seed'),original)
        await assert.rejects(otherHome.lookup(draft,'anything'))
        const observed = Promise.withResolvers()
        const stopWatching = await otherHome.watch(async snapshot=>{
          const v = await otherHome.lookup(snapshot,'seed')
          if (v!==original) observed.resolve(v)
        })
        const nextSeed = await publicGraph.text('updated host seed')
        assert.ok(await publicGraph.store.publish('main',original,nextSeed))
        assert.equal(await observed.promise,nextSeed)
        await stopWatching()
        assert.equal(await otherHome.lookup(await otherHome.poll(),'seed'),nextSeed)
        const fake = await otherHome.named({user:await otherHome.text(guest.user)})
        const secondVote = await otherHome.propose(fake)
        assert.equal(await owner.lookup(await owner.lookup(secondVote,'source'),'user'),await owner.text(bob.user))
        assert.equal((await inbox()).length,2)
        assert.equal(await otherHome.store.head('graphlang.proposals'),undefined)
        const policy = await owner.lookup(owner.stdlib,'visitor')
        const accept = await owner.lookup(policy,'accept'), reject = await owner.lookup(policy,'reject')
        const delivery = Promise.withResolvers()
        const stopDecisions = await resumed.watchReceipt(async h=>{if (h!==proposal) delivery.resolve(h)})
        const pending = [], changedInbox = Promise.withResolvers()
        const stopInbox = await first.proposals(async v=>{
          for await (const [item] of v.store.rows(v.root)) {
            if (item!==proposal && item!==secondVote) changedInbox.resolve(item)
            else pending.push(item)
          }
        },{live:true})
        assert.deepEqual(new Set(pending),new Set([proposal,secondVote]))
        assert.equal(resumed.review,undefined)
        assert.equal(otherHome.proposals,undefined)
        const unrelated = await B.client.account()
        await unrelated.proposals(v=>assert.equal(v.root,unrelated.empty),{live:false})
        await assert.rejects(unrelated.review(accept,proposal))
        await assert.rejects(first.review(await owner.lookup(policy,'propose'),proposal))
        const accepted = await first.review(accept,proposal)
        assert.equal(await delivery.promise,accepted)
        assert.equal(await changedInbox.promise,accepted)
        await stopInbox()
        await stopDecisions()
        await assert.rejects(publicGraph.applyReceipt(accepted))
        const rejected = await first.review(reject,secondVote)
        await assert.rejects(owner.review(reject,proposal))
        assert.equal(await resumed.receipt(),accepted)
        assert.equal(await otherHome.receipt(),rejected)
        assert.equal(await resumed.lookup(accepted,'decision'),await resumed.symbol('accepted'))
        assert.equal(await otherHome.lookup(rejected,'decision'),await otherHome.symbol('rejected'))
        assert.equal(await publicGraph.store.head('main'),nextSeed)
        await other.close()
        await back.client.closeSession()
        await assert.rejects(back.client.offlineAccount(guest))
        await back.close()
        await assert.rejects(login(guest),/not connected/)
        assert.equal((await inbox()).length,2)
        await assert.rejects(api.createLink('past',alice.token,{expiresAt:Date.now()-1}))
        const bound = await auth.linkWorkspace(alice.user,'bound')
        const lens = await callId(bound,'field',{key:await bound.symbol('shared')},
          {scope:await owner.lookup(owner.stdlib,'lens')})
        const privateField = await owner.text('do not share')
        const root = await owner.named({shared:original,private:privateField})
        assert.ok(await owner.store.publish('document',undefined,root))
        assert.ok(await bound.follow('document',lens))
        const short = await api.createLink('bound',alice.token,{expiresAt:Date.now()+120000})
        const now = Date.now
        try {
          Date.now = ()=>now()+120001
          await assert.rejects(api.redeem(short.link))
        } finally { Date.now = now }
        const reader = await login({...bob,...await api.createLink('bound',alice.token,{readOnly:true,expiresAt:Date.now()+120000})})
        const readOnly = await reader.client.account()
        assert.equal(await readOnly.lookup(await readOnly.poll(),'seed'),original)
        await assert.rejects(readOnly.propose(original))
        await reader.close()
        const writer = await login({...bob,...await api.createLink('bound',alice.token)})
        const writable = await writer.client.account()
        await writable.poll()
        const updated = await writable.text('replacement')
        const filed = await writable.propose(updated)
        const receipt = await first.review(accept,filed)
        await assert.rejects(unrelated.applyReceipt(receipt))
        await first.applyReceipt(receipt)
        await assert.rejects(first.applyReceipt(receipt))
        console.log('Passed session-bound owner inbox, review and conditional publication')
        const finalRoot = await owner.store.head('document')
        assert.equal(await owner.lookup(finalRoot,'shared'),updated)
        assert.equal(await owner.lookup(finalRoot,'private'),privateField)
        await assert.rejects(bound.applyReceipt(receipt))
        await writer.close()
        await bound.close()
        await owner.close()
        await publicGraph.close()
        const {link} = await api.createLink('outline',alice.token)
        const shared = await auth.linkWorkspace(alice.user,'outline')
        const data = await shared.text('shared outline')
        assert.ok(await shared.store.publish('main',undefined,data))
        await shared.close()
        for (const isolated of [await auth.account(alice.user),await auth.linkWorkspace(bob.user,'outline'),
          await auth.linkWorkspace(alice.user,'elsewhere')]) {
          assert.equal(await isolated.store.head('main'),undefined)
          await isolated.close()
        }
        const one = await api.redeem(link), two = await api.redeem(link)
        assert.notEqual(one.user,two.user)
        const opened = await login(one)
        assert.equal(await (await hosts.get(opened.peer)()).store.head('main'),undefined)
        await assert.rejects(api.revokeLink(link,bob.token))
        await api.revokeLink(link,alice.token)
        await assert.rejects(api.redeem(link))
        await assert.rejects(opened.client.account(),/unavailable/)
        await opened.close()
        const single = await api.createLink('outline',alice.token,{once:true})
        const results = await Promise.allSettled([api.redeem(single.link),api.redeem(single.link)])
        assert.equal(results.filter(r=>r.status==='fulfilled').length,1)
        const winner = await login(results.find(r=>r.status==='fulfilled').value)
        const winning = await winner.client.account()
        assert.equal(await winning.lookup(await winning.poll(),'seed'),data)
        await winner.client.closeSession()
        await winner.close()
        await assert.rejects(api.redeem(single.link))
        stop()
        console.log('Passed private guest graphs, participant-scoped proposals, offline guests, shared workspaces, revocation and single-use redemption')
      }
      const second = await B.client.account()
      const fos = await first.createApp('FOS')
      const pudding = await first.createApp('Pudding')
      const robot = await second.createApp('Robo1')
      const secret = crypto.randomUUID()
      const redirect = 'https://fos.example/callback'
      auth = await server.sso({...options,clients:[fos,pudding].map(client_id=>({
        client_id,client_secret:secret,redirect_uris:[redirect],grant_types:['authorization_code','client_credentials'],
        token_endpoint_auth_method:'client_secret_basic',response_types:['code']}))})
      hostRegister = auth.register
      async function getToken(app,args) {
        const res = await send('/token',{body:new URLSearchParams(args),
          headers:{Authorization:'Basic '+Buffer.from(app+':'+secret).toString('base64')}})
        assert.equal(res.status,200,res.status!==200 ? res.data : '')
        return res.json()
      }
      const machine = (await getToken(fos,{grant_type:'client_credentials',scope:'accounts:create'})).access_token
      await assert.rejects(api.provision('carol',machine),/denied/)
      await assert.rejects(second.allowProvision(fos),/unavailable/)
      await first.allowProvision(fos)
      const pending = await api.provision('carol',machine)
      await assert.rejects(signup('carol','web',crypto.randomUUID()),/denied/)
      const carol = await signup('carol','web',pending.activation)
      assert.equal(carol.credentials.user,pending.user)
      const activated = await login(carol.credentials)
      await assert.rejects(activated.client.createProject())
      await server.grantProjectCreation(pending.user)
      const created = await activated.client.createProject()
      assert.equal(await activated.client.lookup(created.owner,'user'),await activated.client.text(pending.user))
      await activated.close()
      await assert.rejects(signup('carol','web',pending.activation),/denied/)
      await first.denyProvision(fos)
      await assert.rejects(api.provision('dan',machine),/denied/)
      async function authorize(app,loginRequired) {
        const verifier = crypto.randomUUID()+crypto.randomUUID()
        const challenge = Buffer.from(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(verifier))).toString('base64url')
        const nonce = crypto.randomUUID()
        let res = await send('/auth?'+new URLSearchParams({client_id:app,response_type:'code',scope:'openid',
          redirect_uri:redirect,code_challenge:challenge,code_challenge_method:'S256',nonce,state:crypto.randomUUID()}))
        async function submit(action,fields={}) {
          assert.ok(res.location?.includes('/interaction/'),String(res.status))
          const page = await send(res.location)
          assert.ok(page.data.includes('value='+action),page.data)
          const posted = await send(res.location,{body:new URLSearchParams({action,...fields})})
          assert.ok(posted.location,String(posted.status))
          res = await send(posted.location)
        }
        if (loginRequired) await submit('login',{username:'alice',password})
        await submit('allow')
        const code = new URL(res.location).searchParams.get('code')
        assert.ok(code)
        const tokens = await getToken(app,{grant_type:'authorization_code',code,redirect_uri:redirect,code_verifier:verifier})
        const {payload} = await jose.jwtVerify(tokens.id_token,publicKey,{issuer,audience:app})
        assert.equal(payload.sub,alice.user)
        assert.equal(payload.nonce,nonce)
        return tokens
      }
      const tokens = await authorize(fos,true)
      assert.equal((await verify(tokens.access_token,fos)).user,alice.user)
      await assert.rejects(verify(tokens.access_token,pudding))
      await assert.rejects(verify(tokens.id_token))
      const otherTokens = await authorize(pudding,false)
      const viaPudding = await login(await api.appCredentials(pudding,alice.user,otherTokens.access_token))
      assert.equal((await viaPudding.client.account()).createApp,undefined)
      await viaPudding.close()
      const viaSSO = await login(await api.appCredentials(fos,alice.user,tokens.access_token))
      assert.equal(viaSSO.client.identity(viaSSO.peer).app,fos)
      await assert.rejects(api.provision('invalid',tokens.access_token),/denied/)
      const token = await first.authorizeApp(fos,'desktop')
      await assert.rejects(second.authorizeApp(fos,'phone'),/unavailable/)
      await assert.rejects(second.grantApp(fos,bob.user),/unavailable/)
      await assert.rejects(first.grantApp(fos,'unknown'),/unavailable/)
      await first.grantApp(fos,bob.user)
      await first.grantApp(pudding,bob.user)
      await second.grantApp(robot,alice.user)
      const f = await login(token)
      const F = await f.client.account()
      assert.equal(F.createApp,undefined)
      assert.equal(f.client.identity(f.peer).app,fos)
      const head = await F.text('personal outline')
      assert.ok(await F.store.publish('main',undefined,head))
      const p = await login(await first.authorizeApp(pudding,'desktop'))
      const bot = await login(await first.authorizeApp(robot,'desktop'))
      const otherToken = await second.authorizeApp(fos,'phone')
      const other = await login(otherToken)
      for (const peer of [p,bot,other]) {
        const app = await peer.client.account()
        assert.equal(await app.store.head('main'),undefined)
        assert.notEqual(app.identity(peer.peer).session,f.sid)
      }
      const desktop = await first.addClient('second device')
      assert.deepEqual(await verify(desktop.token),{user:alice.user,client:desktop.client})
      await assert.rejects(verify(token.token))
      assert.equal((await verify(token.token,fos)).user,alice.user)
      const d = await login(desktop)
      assert.equal(d.client.identity(d.peer).user,alice.user)
      await first.revokeCredential(desktop.token)
      await assert.rejects(verify(desktop.token))
      await assert.rejects(d.client.depend(await d.client.text('test'),assert.fail,{peer:d.peer}),/unavailable/)
      await first.revokeApp(fos,bob.user)
      await assert.rejects(second.authorizeApp(fos,'phone'),/unavailable/)
      await first.grantApp(fos,bob.user)
      const old = await other.client.account()
      await assert.rejects(old.depend(await old.text('test'),assert.fail,{peer:other.peer}),/unavailable/)
      await first.revokeApp(fos,alice.user)
      await first.grantApp(fos,alice.user)
      await assert.rejects(viaSSO.client.account(),/unavailable/)
      const renewed = await first.authorizeApp(fos,'desktop')
      await assert.rejects(first.revokeCredential(bob.token),/unavailable/)
      await second.revokeCredential(bob.token)
      await assert.rejects(verify(bob.token))
      await assert.rejects(B.client.depend(await B.client.text('test'),assert.fail,{peer:B.peer}),/unavailable/)
      for (const peer of [viaSSO,f,p,bot,d,other,A,B]) await peer.close()
      await server.close()
      server = await load({name:join(dir,'server')})
      auth = await server.sso(options)
      const again = await api.login({username:'alice',password,client:'workstation'})
      assert.equal(again.user,alice.user)
      await assert.rejects(auth.account('unknown'))
      await assert.rejects(auth.account(alice.user,{app:'unknown'}))
      const worker = await auth.account(alice.user)
      assert.equal(worker.addClient,undefined)
      const payment = await worker.text('payment confirmed')
      assert.ok(await worker.store.publish('outline',undefined,payment))
      await worker.close()
      await assert.rejects(worker.store.head('outline'))
      const appWorker = await auth.account(alice.user,{app:fos})
      assert.equal(await appWorker.store.head('outline'),undefined)
      await appWorker.close()
      hostRegister = auth.register
      const {IDBFactory} = await import('fake-indexeddb')
      const browser = {name:'remembered device',indexedDB:new IDBFactory()}
      const accounts = new Map()
      const off = server.onPeer((peer,identity,signal,account)=>accounts.set(peer,account))
      const online = await login(again,browser)
      const hosted = await accounts.get(online.peer)()
      assert.equal(await hosted.store.head('outline'),payment)
      const mine = await online.client.account()
      const saved = await mine.text('my private outline')
      assert.ok(await mine.store.publish('outline',undefined,saved))
      const kept = await mine.addClient('remembered')
      await online.close()
      const offline = await load({...browser,endpoint:'http://localhost/graphlang'})
      await assert.rejects(offline.offlineAccount({...kept,user:bob.user}))
      await assert.rejects(offline.offlineAccount({...kept,token:kept.token+'x'}))
      const local = await offline.offlineAccount(kept)
      assert.equal(local.addClient,undefined)
      assert.equal(await local.store.head('outline'),saved)
      const edited = await local.text('edited while offline')
      assert.ok(await local.store.publish('outline',saved,edited))
      await offline.close()
      const resumed = await login(kept,browser)
      assert.equal(await (await resumed.client.account()).store.head('outline'),edited)
      const cached = await resumed.client.offlineAccount(kept)
      await resumed.client.closeSession()
      await assert.rejects(cached.store.head('outline'))
      await assert.rejects(resumed.client.offlineAccount(kept))
      await resumed.close()
      off()
      const fresh = await login(renewed)
      assert.equal(fresh.client.identity(fresh.peer).user,alice.user)
      await fresh.close()
      hostRegister = (...args)=>server.register(...args)
      console.log('Passed directory sign-up, route verification, background writes, offline accounts and revocation')
    }
    await verifyDirectory()
    async function verifyAccounts() {
      const {IDBFactory} = await import('fake-indexeddb')
      const indexedDB = new IDBFactory()
      const browser = {name:'one browser',indexedDB}
      const login = token=>connect(()=>token==='second'
        ? {user:'bob',client:'laptop',token}
        : {user:'alice',client:token==='desktop'?'desktop':'phone',token},false,browser)
      const access = new Map()
      const off = server.onPeer((peer,identity,signal,account)=>{
        if (identity) access.set(peer,account)
      })
      const a = await login('verified-token'), b = await login('second')
      const alice = await a.client.account(), bob = await b.client.account()
      const hosted = await access.get(a.peer)(), other = await access.get(b.peer)()
      let accessSignal
      const offSignal = a.client.onPeer((_,__,signal)=>{accessSignal=signal})
      const temporary = await hosted.symbol('temporary')
      const available = await hosted.text('session only')
      await hosted.offer(temporary,available)
      const receivedOffers = []
      await alice.depend(temporary,v=>receivedOffers.push(v.root),{peer:a.peer,live:true,signal:accessSignal})
      assert.deepEqual(receivedOffers,[available])
      assert.equal(await hosted.store.head('graphlang.context'),undefined)
      const secret = await alice.named({confidential:await alice.text(crypto.randomUUID())})
      const allocation = await alice.intern('allocation',secret)
      await assert.rejects(bob.fromAlias('allocation').cid(),/Missing binding/)
      await bob.intern('allocation')
      assert.equal(await allocation.cid(),secret)
      const key = await alice.symbol('confidential')
      assert.equal(await alice.store.publish('outline',undefined,secret),true)
      assert.equal(await bob.store.head('outline'),undefined)
      assert.equal(await b.client.store.head('outline'),undefined)
      assert.equal(await bob.store.publish('outline',undefined,bob.empty),true)
      assert.equal(await alice.store.head('outline'),secret)
      assert.equal(await bob.store.head('outline'),bob.empty)
      async function isolated(g) {
        await assert.rejects(g.lookup(secret,'confidential'))
        await assert.rejects(Array.fromAsync(g.store.rows(secret)))
        await assert.rejects(Array.fromAsync(g.store.seek(secret,key)))
        await assert.rejects(g.store.publish('copy',undefined,secret))
        const forged = await g.named({child:secret})
        await assert.rejects(g.store.save(forged))
        assert.equal(await g.store.head('copy'),undefined)
        assert.equal(g.importStore,undefined)
      }
      await isolated(bob)
      // Opening every database by name gives no authority to decrypt it.
      for (const {name} of await indexedDB.databases()) {
        const raw = await load({name,indexedDB})
        assert.equal(await raw.store.head('outline'),undefined)
        await assert.rejects(raw.lookup(secret,'confidential'))
        raw.close()
      }
      // Knowing the address of a receiver's block isn't proof of possession.
      const privateNode = await server.text(crypto.randomUUID())
      await server.store.save(privateNode)
      const inbox = await server.symbol('test-submissions')
      await server.rewrite(inbox,undefined,await server.clause({},server.empty))
      const accepted = []
      const stop = server.accept(inbox,async v=>{accepted.push(await server.adopt(v,v.root))})
      await assert.rejects(b.client.submit(b.peer,inbox,privateNode),/unavailable/)
      const forged = await b.client.named({child:privateNode})
      await assert.rejects(b.client.submit(b.peer,inbox,forged),/unavailable/)
      assert.deepEqual(accepted,[])
      stop()
      // A private workspace's ordinary exports are scoped to its own channels.
      const term = await alice.symbol('shared')
      await alice.rewrite(term,undefined,await alice.clause({},secret))
      let received
      await hosted.depend(term,async v=>{ received = await hosted.adopt(v,v.root) },{live:false,peer:a.peer})
      assert.equal(received,secret)
      await hosted.intern('allocation',received)
      await assert.rejects(other.fromAlias('allocation').cid(),/Missing binding/)
      assert.ok(await hosted.store.publish('outline',undefined,received))
      assert.equal(await other.store.head('outline'),undefined)
      await isolated(other)
      await other.depend(term,assert.fail,{live:false,peer:b.peer})
      await server.depend(term,assert.fail,{live:false,peer:a.peer})
      await hosted.rewrite(term,undefined,await hosted.clause({},secret))
      await bob.depend(term,assert.fail,{live:false,peer:b.peer})
      const sibling = await login('desktop')
      const second = await sibling.client.account()
      assert.equal(await second.fromAlias('allocation').cid(),secret)
      assert.equal(await second.store.head('outline'),secret)
      assert.equal(await (await access.get(sibling.peer)()).store.head('outline'),secret)
      assert.equal(await second.lookup(secret,'confidential'),await alice.lookup(secret,'confidential'))
      await a.client.closeSession()
      assert.ok(accessSignal.aborted)
      offSignal()
      await assert.rejects(allocation.cid())
      await assert.rejects(alice.store.head('outline'))
      await assert.rejects(hosted.lookup(secret,'confidential'))
      assert.equal(await second.store.head('outline'),secret)
      await a.close(); await b.close(); await sibling.close()
      off()
    }
    await verifyAccounts()
    const original = server
    const {PGlite} = await import('@electric-sql/pglite')
    const pg = new PGlite()
    try {
      await pg.exec(`CREATE TABLE graphlang_nodes (id numeric(78) PRIMARY KEY, data bytea NOT NULL);
        CREATE TABLE graphlang_heads (id numeric(78) PRIMARY KEY REFERENCES graphlang_nodes,
          tip numeric(78) NOT NULL REFERENCES graphlang_nodes, data bytea NOT NULL);
        INSERT INTO graphlang_nodes VALUES (1,''::bytea);
        INSERT INTO graphlang_heads VALUES (1,1,''::bytea)`)
      server = await load({postgres:{query:q=>pg.exec(q)}})
      assert.equal((await pg.query('SELECT owner_id::text AS owner FROM graphlang_heads WHERE id=1')).rows[0].owner,'0')
      await verifyAccounts()
      await server.close()
    } finally { server = original; await pg.close() }
    console.log('Passed authenticated account isolation across IndexedDB, files and PostgreSQL')
    const guest = await connect()
    await assert.rejects(guest.client.account(),/unavailable/)
    await guest.client.depend(tasks,assert.fail,{live:false,peer:guest.peer})
    const publicResults = []
    await guest.client.depend(pub,v=>{publicResults.push(v.root)},{live:false,peer:guest.peer})
    assert.deepEqual(publicResults,[info])
    await guest.close()
    const {client,peer,close} = await connect(()=>({user:'alice',client:'phone',token:'verified-token'}),false,{transferConcurrency:3})
    {
      const feed=await server.symbol('two-derivations')
      const both=await server.clause(aliceFields,info), user=await server.clause({user:alice},info)
      await server.rewrite(feed,undefined,both)
      await server.rewrite(feed,undefined,user)
      const witnesses=new Set(), withdrawn=Promise.withResolvers()
      const cancel=await client.depend(feed,(v,old,{witness})=>{
        if (v) {
          assert.equal(v.root,info)
          assert.ok(witness)
          witnesses.add(witness)
        } else {
          assert.equal(old,info)
          assert.ok(witnesses.delete(witness))
          if (!witnesses.size) withdrawn.resolve()
        }
      },{peer,live:true})
      assert.equal(witnesses.size,2)
      await server.rewrite(feed,both)
      await server.rewrite(feed,user)
      await withdrawn.promise
      await cancel()
    }
    {
      const ask=await server.symbol('my-question')
      await server.rewrite(ask,undefined,await server.clause(aliceFields,server.empty))
      const title=await client.text('one field')
      const q=await client.named({title,large:await client.text('unread sibling'.repeat(50))})
      const answer=await server.named({info,other:await server.text('more'.repeat(60))})
      const offCursor=server.accept(ask,async view=>{
        assert.equal(await view.lookup(view.root,'title'),title)
        return answer
      },{reply:true})
      traffic=[]
      let expired
      pullsSent.length=0
      assert.equal(await client.callPeer(peer,ask,q,async v=>{
        expired=v
        const selected = await v.lookup(v.root,'info')
        return client.adopt(v,selected)
      }),info)
      assert.deepEqual(pullsSent[0].path,[info,await client.symbol('info'),'v'])
      assert.equal(await client.readText(await client.lookup(info,'title')),'Private')
      await assert.rejects(client.lookup(answer,'other'))
      await assert.rejects(expired.lookup(answer,'other'))
      offCursor()
      const desk=await connect(()=>({user:'alice',client:'desktop',token:'desktop'}))
      const desktop=await callId(client,'member',{user:alice,client:await client.text('desktop')},{scope:await client.lookup(client.stdlib,'home')})
      await desk.client.adopt(server,await server.named({...aliceFields,ask}))
      await desk.client.rewrite(ask,undefined,await desk.client.clause(aliceFields,desk.client.empty))
      await desk.client.adopt(server,answer)
      const offRelay=desk.client.accept(ask,async (view,_,{actor})=>{
        assert.equal(await view.lookup(view.root,'title'),title)
        assert.equal(await desk.client.lookup(actor,'client'),phone)
        return answer
      },{relay:true})
      traffic=[]
      const request=client.remoteHandler(desktop,ask,{receive:v=>v.lookup(v.root,'info')})
      assert.equal(await request(q),info)
      assert.deepEqual(pullsSent.filter(x=>x.path.length).map(x=>x.path[1]),[await client.symbol('info'),await client.symbol('actor')])
      offRelay()
      desk.client.accept(ask,()=>answer,{relay:true})
      await assert.rejects(client.remoteHandler(desktop,ask)(q),/result callback/)
      assert.equal(await client.remoteHandler(desktop,ask,{receive:v=>client.adopt(v,v.root)})(q),answer)
      await desk.close()
      // Hold the first callback while both later versions are published.
      // Revoke the second subscription before it gets a chance to pull.
      for (const revoke of [false,true]) {
        const key = await server.symbol('queued-'+revoke)
        const values = await Promise.all(['A','B','C'].map(async item=>server.named({item:await server.symbol(item)})))
        const rows = await Promise.all(values.map(v=>server.clause(aliceFields,v)))
        await server.rewrite(key,undefined,rows[0])
        const done = Promise.withResolvers(), seen = []
        const unsubscribe = await client.depend(key,async (v,old)=>{
          try {
            if (v) seen.push(v.root)
            if (v?.root===values[0]) {
              await server.rewrite(key,rows[0],rows[1])
              await server.rewrite(key,rows[1],revoke ? undefined : rows[2])
              if (revoke) await assert.rejects(client.adopt(v,v.root),/unavailable/)
            }
            if (v && !revoke) assert.equal(await v.lookup(v.root,'item'),await server.lookup(v.root,'item'))
            if (revoke ? old===values[0] : v?.root===values[2]) done.resolve()
          } catch (error) { done.reject(error) }
        },{peer,live:true})
        await done.promise
        await unsubscribe()
        assert.deepEqual(seen,revoke ? values.slice(0,1) : values)
      }
      console.log('Passed scoped direct and relayed cursors, backpressure and revocation')
    }
    {
      const channel=await server.symbol('events')
      const seen=[], got=Promise.withResolvers()
      const end=await client.depend(channel,async view=>{
        seen.push(await view.lookup(view.root,'title'))
        got.resolve()
        return false
      },{peer})
      await server.emit(channel,await server.clause({user:bob},await server.named({title:await server.text('private')})))
      assert.deepEqual(seen,[])
      await server.emit(channel,await server.clause(aliceFields,info))
      await server.emit(channel,await server.clause(aliceFields,info))
      await got.promise
      await end()
      assert.deepEqual(seen,[await client.text('Private')])
      await client.depend(channel,assert.fail,{peer,live:false})
    }
    await client.depend(secret,assert.fail,{live:false,peer})
    await assert.rejects(client.depend(tasks,assert.fail,{peer,context:bob}),/supplies/)
    const wrong = await server.symbol('wrong')
    await server.rewrite(wrong,undefined,await server.clause({...aliceFields,client:bob},info))
    await server.rewrite(wrong,undefined,await server.clause({...aliceFields,side:await server.text('server')},info))
    await client.depend(wrong,assert.fail,{live:false,peer})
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
    assert.equal(traffic.filter(op=>op==='read').length,2)
    assert.ok(!traffic.includes('size'))
    const requestsBefore = traffic.length
    await Promise.all([view.root,info,info].map(h=>view.store.rows(h).next()))
    assert.equal(traffic.length-requestsBefore,1,'multiplex reads under one live grant')
    await assert.rejects(view.lookup(await server.text('Unrelated'),'secret'),/unavailable/)
    const identities = []
    const off = server.onPeer((key,identity,signal)=>{ identities.push({key,identity,signal}) })
    await Promise.resolve()
    assert.equal(identities.length,1)
    const {session,sessionNode} = identities[0].identity
    assert.deepEqual(identities[0].identity,{user:'alice',client:'phone',session,sessionNode})
    assert.equal(await server.lookup(sessionNode,'id'),session)
    assert.equal(await server.lookup(sessionNode,'waiting'),server.empty)
    assert.equal(client.identity(peer).session,session)
    assert.equal(identities[0].key,peer)
    // Keep the original cursor cold for the post-revocation read below.
    let retained
    await client.depend(tasks,v=>{retained=v},{live:false,peer})
    assert.equal(await client.adopt(retained,data),data)
    const unrelated = await server.text('Outside this answer')
    await client.depend(pub,async result=>{
      await assert.rejects(client.adopt(result,unrelated),/unavailable/)
    },{live:false,peer})
    // Each frontier is selected by the receiver. Repeated edges share
    // one position, and a verified closure has no new frontier.
    const nested = await server.symbol('nested')
    let deep = await server.text('shared leaf')
    for (let i=0;i<32;i++) deep=await server.store.make([[deep,deep]])
    await server.rewrite(nested,undefined,await server.clause(aliceFields,deep))
    traffic = []
    pullsSent.length=0
    await client.depend(nested,async result=>{
      assert.equal(await client.adopt(result,result.root),deep)
    },{live:false,peer})
    assert.deepEqual(pullsSent.slice(0,32).map(x=>x.mode),Array(32).fill('?'))
    pullsSent.length=0
    await client.depend(nested,v=>client.adopt(v,v.root),{live:false,peer})
    assert.deepEqual(pullsSent.map(x=>x.mode),['!'])
    {
      const rows = []
      for (let i=0;i<330;i++) rows.push([deep,await server.index(i)])
      const outline = await server.symbol('outline transfer')
      const transfer = async rows=>{
        const root = await server.store.make(rows)
        const clause = await server.clause(aliceFields,root)
        await server.rewrite(outline,prior,clause)
        prior = clause
        pullsSent.length=0
        await client.depend(outline,v=>client.adopt(v,v.root),{live:false,peer})
        await client.store.save(root)
        return pullsSent.map(x=>x.mode)
      }
      let prior
      await client.index(40)
      peak = 0
      const initial = await transfer(rows)
      assert.equal(peak,3)
      assert.equal(new Set(pullsSent.map(x=>x.node)).size,initial.length)
      assert.ok(initial.includes('#'),'verify blocks already present locally')
      assert.ok(!pullsSent.some(x=>x.node===deep),'skip previously verified children')
      const replacement = await server.store.make([[deep,await server.index(5)]])
      rows[3][0] = replacement
      const delta = await transfer(rows)
      assert.deepEqual(delta,['?','?'],'only the new parent and child')
      assert.equal(pullsSent[1].node,replacement)
      console.log('Passed incremental adoption of a 330-row outline')
    }
    let leaf=deep
    for (let i=0;i<32;i++) {
      const [[left,right]]=await Array.fromAsync(client.store.rows(leaf))
      assert.equal(left,right)
      leaf=left
    }
    assert.equal(await client.readText(leaf),'shared leaf')

    pullsSent.length=0
    // During delivery the answer remains pinned. Replace it before
    // reading it, then verify that the next callback receives the new one.
    const history = await server.symbol('history')
    const wide = await server.text('Repeated data '.repeat(100))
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
    assert.equal(pullsSent.filter(x=>x.node===wide).length,1)
    assert.equal(pullsSent.filter(x=>x.node===v1).length,1)
    assert.deepEqual(pullsSent.slice(pullsSent.findIndex(x=>x.node===v2)).filter(x=>x.mode==='?').map(x=>x.node),[v2])
    assert.ok(pulls>pullsSent.length,'the wide node should need multiple pages')
    assert.ok(!traffic.includes('read') && !traffic.includes('size'))
    console.log('Copied two versions with a mid-copy edit in',pulls,'page requests')
    const input = await client.symbol('input')
    const inputRow = await client.clause({side:await client.text('server'),user:alice},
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
    await assert.rejects(client.adopt(view,data),/unavailable/)
    allow = false
    await assert.rejects(client.depend(pub,assert.fail,{peer}),/unavailable/)
    await close()
    assert.ok(identities[0].signal.aborted)
    off()
    await assert.rejects(server.depend(input,assert.fail,{peer}),/not connected/)
    await server.close()
    server = await load({name:join(dir,'server')})
    allow = true
    const restoredSession = await connect(()=>({user:'alice',client:'phone',token:'verified-token'}))
    assert.equal(restoredSession.sid,session)
    await restoredSession.client.closeSession()
    await restoredSession.close()
    const A = await connect(()=>({user:'alice',client:'phone',token:'verified-token'}))
    assert.notEqual(A.sid,session)
    const B = await connect(()=>({user:'bob',client:'laptop',token:'second'}))
    const visitor = await connect()
    const board = await server.symbol('board')
    const base = await callId(server,'commit',{state:server.empty})
    const machine = await server.lookup(server.stdlib,'group')
    const members = await server.record(alice,bob)
    let group = await server.mount(board,machine,{members,head:base})
    const endpoints = async term=>Object.fromEntries(await Promise.all(
      ['propose','approve','refuse','revoke','fork'].map(async name=>[name,await A.client.subpeer(term,await A.client.symbol(name))])))
    const ports = await endpoints(await A.client.symbol('board'))
    const postTo = (who,port,value)=>who.client.submit(who.peer,port,value)
    {
      const session = await server.lookup(server.stdlib,'session')
      const same = () => connect(()=>({user:'alice',client:'phone',token:'verified-token'}))
      const C = await same(), D = await same(), E = await same()
      assert.notEqual(C.peer,A.peer)
      const editor = await server.symbol('editor'), pilot = await server.symbol('pilot')
      const issue = async (mode,role)=>{
        const key = await server.named({role,user:alice,client:phone})
        const handler = await server.mount(key,await server.lookup(session,mode),{user:alice,client:phone,role})
        const port = await server.subpeer(key,await server.symbol('assume'))
        return {close:handler.close,claim:who=>postTo(who,port,who.client.empty)}
      }
      const shared = await issue('shared',editor), linear = await issue('linear',pilot)
      const work = await server.symbol('editing')
      await server.rewrite(work,undefined,await server.clause({role:editor},info))
      const ready = Promise.withResolvers(), revoked = Promise.withResolvers()
      const unsubscribe = await C.client.depend(work,(v,old)=>v ? ready.resolve(v.root) : revoked.resolve(old),
        {peer:C.peer,live:true})
      const desktop = await connect(()=>({user:'alice',client:'desktop',token:'desktop',role:'editor'}))
      await desktop.client.depend(work,assert.fail,{live:false,peer:desktop.peer})
      await assert.rejects(shared.claim(desktop),/unavailable/)
      await desktop.close()
      await assert.rejects(shared.claim(B),/unavailable/)
      await assert.rejects(shared.claim(visitor),/unavailable/)
      assert.equal(await shared.claim(C),editor)
      assert.equal(await ready.promise,info)
      await A.client.depend(work,assert.fail,{live:false,peer:A.peer})
      const results = await Promise.allSettled([linear.claim(E),linear.claim(D)])
      assert.equal(results.filter(x=>x.status==='fulfilled' && x.value===pilot).length,1)
      assert.equal(results.filter(x=>x.status==='rejected').length,1)
      const [winner,other] = results[0].status==='fulfilled' ? [E,D] : [D,E]
      assert.equal(await shared.claim(winner),editor)
      assert.equal(await shared.claim(other),editor)
      const controls = await server.symbol('controls')
      await server.rewrite(controls,undefined,await server.clause({role:pilot,session:winner.slot},data))
      const observed = []
      for (const who of [E,C,D]) {
        for (const term of [controls,work])
          await who.client.depend(term,v=>{observed.push([who.peer,v.root])},{live:false,peer:who.peer})
      }
      assert.equal(observed.length,4)
      assert.deepEqual(observed.filter(([,v])=>v===data),[[winner.peer,data]])
      assert.deepEqual(new Set(observed.filter(([,v])=>v===info).map(([p])=>p)),new Set([E.peer,C.peer,D.peer]))
      const binding = await server.clause({...aliceFields,session:C.slot},editor)
      await server.rewrite(await server.named({user:alice,client:phone,session:C.slot}),binding,undefined)
      assert.equal(await revoked.promise,info)
      await C.client.depend(work,assert.fail,{live:false,peer:C.peer})
      await unsubscribe()
      await other.client.detachSession()
      await other.close()
      await winner.client.detachSession()
      await winner.close()
      const resumed = await same(), editorAgain = await same()
      assert.equal(resumed.sid,winner.sid)
      assert.notEqual(resumed.peer,winner.peer)
      assert.equal(editorAgain.sid,other.sid)
      const access = []
      await resumed.client.depend(controls,v=>{access.push(v.root)},{live:false,peer:resumed.peer})
      await resumed.client.depend(work,v=>{access.push(v.root)},{live:false,peer:resumed.peer})
      assert.deepEqual(access,[data,info])
      await assert.rejects(linear.claim(A),/unavailable/)
      await resumed.client.adopt(server,base)
      const resource = await server.symbol('write-once')
      const once = await server.mount(resource,await server.lookup(session,'resource'),{user:alice,client:phone,head:base})
      const commit = await server.subpeer(resource,await server.symbol('commit'))
      await assert.rejects(postTo(resumed,commit,await resumed.client.named({previous:resumed.client.empty,state:resumed.client.empty})),/unavailable|Unresolved/)
      const version = await postTo(resumed,commit,await resumed.client.named({previous:base,state:resumed.client.empty}))
      assert.notEqual(version,base)
      await resumed.client.closeSession()
      await resumed.close()
      const fresh = await same()
      assert.notEqual(fresh.sid,winner.sid)
      assert.equal(await linear.claim(fresh),pilot)
      await fresh.client.adopt(server,version)
      await assert.rejects(postTo(fresh,commit,await fresh.client.named({previous:version,state:fresh.client.empty})),/unavailable/)
      await fresh.client.closeSession()
      await editorAgain.client.closeSession()
      await fresh.close(); await editorAgain.close()
      once.close(); shared.close(); linear.close()
      await C.close()
      console.log('Passed session-specific roles, shared grants and concurrent linear claims')
    }
    const follow = async (who,term)=>{
      const changes = [], waiting = []
      const stop = await who.client.depend(term,async view=>{
        if (!view) return
        const h = await who.client.adopt(view,view.root)
        if (waiting.length) waiting.shift()(h)
        else changes.push(h)
      },{peer:who.peer,live:true})
      return {stop,next:()=>changes.length ? changes.shift() : new Promise(resolve=>waiting.push(resolve))}
    }
    const a = await follow(A,board), b = await follow(B,board)
    const snapshot = async ()=>{
      const x = await a.next()
      assert.equal(x,await b.next())
      return x
    }
    const tip = async ()=>A.client.lookup(await snapshot(),'head')
    assert.equal(await tip(),base)
    await visitor.client.depend(board,assert.fail,{live:false,peer:visitor.peer})
    await assert.rejects(postTo(visitor,ports.propose,visitor.client.empty),/unavailable/)
    const send = async (previous,title)=>postTo(A,ports.propose,await A.client.named({
      previous,state:await A.client.text(title),author:await A.client.text('bob')
    }))
    const candidate = await send(base,'new app')
    const firstSnapshot = await snapshot()
    assert.equal(await A.client.lookup(firstSnapshot,'head'),base)
    const requests = await A.client.lookup(firstSnapshot,'requests')
    const [[votes,key]] = await Array.fromAsync(A.client.store.rows(requests))
    assert.equal(key,candidate)
    assert.deepEqual(await Array.fromAsync(A.client.store.rows(votes)),[[await A.client.symbol('approve'),alice]])
    await assert.rejects(postTo(B,ports.revoke,candidate),/unavailable/)
    await postTo(A,ports.revoke,candidate)
    assert.equal(await A.client.lookup(await snapshot(),'requests'),A.client.empty)
    assert.equal(await send(base,'new app'),candidate)
    assert.equal(await tip(),base)
    await assert.rejects(postTo(A,ports.refuse,candidate),/unavailable/)
    await assert.rejects(postTo(A,ports.fork,candidate),/unavailable/)
    group.close()
    group = await server.mount(board,machine)
    assert.equal(await postTo(B,ports.approve,candidate),candidate)
    assert.equal(await tip(),candidate)
    await assert.rejects(send(base,'stale'),/unavailable/)
    const contested = await send(candidate,'forked app')
    assert.equal(await tip(),candidate)
    await postTo(B,ports.refuse,contested)
    assert.equal(await tip(),candidate)
    await assert.rejects(postTo(B,ports.fork,contested),/unavailable/)
    const notices = await follow(A,ports.fork)
    const branch = await postTo(A,ports.fork,contested)
    assert.equal(await notices.next(),branch)
    await notices.stop()
    await B.client.depend(ports.fork,assert.fail,{live:false,peer:B.peer})
    const fork = await follow(A,branch)
    assert.equal(await A.client.lookup(await fork.next(),'head'),contested)
    await B.client.depend(branch,assert.fail,{live:false,peer:B.peer})
    const forkPorts = await endpoints(branch)
    const next = await postTo(A,forkPorts.propose,await A.client.named({previous:contested,state:A.client.empty}))
    await assert.rejects(postTo(B,forkPorts.approve,next),/unavailable/)
    assert.equal(await A.client.lookup(await fork.next(),'head'),next)
    await fork.stop()
    // The parent still advances from its last unanimous decision.
    const [concurrent,same] = await Promise.all([send(candidate,'concurrent'),
      postTo(B,ports.propose,await B.client.named({previous:candidate,state:await B.client.text('concurrent')}))])
    assert.equal(same,concurrent)
    assert.equal(await tip(),candidate)
    assert.equal(await tip(),concurrent)
    const restored = await load({name:join(dir,'server')})
    const reopened = await restored.mount(board,machine)
    const localTips = []
    await restored.depend(board,async v=>{localTips.push(await restored.lookup(v.root,'head'))},{live:false})
    assert.deepEqual(localTips,[concurrent])
    reopened.close()
    restored.close()
    await a.stop()
    await b.stop()
    group.close()
    // Visitor and A have no channel between them. Only the submission
    // port is relayed. The caller cannot select a different destination.
    const inbox = await server.subpeer(board,await server.symbol('public'))
    const sink = await A.client.subpeer(board,await A.client.symbol('write'))
    const target = await server.subpeer(board,await server.symbol('write'))
    assert.equal(target,sink)
    const grant = await server.clause({},target)
    await server.rewrite(inbox,undefined,grant)
    await A.client.rewrite(sink,undefined,await A.client.clause({side:await A.client.symbol('server'),user:alice},A.client.empty))
    const relayed = []
    const unmount = A.client.accept(sink,async v=>{relayed.push(await v.readText(v.root))})
    const relay = server.accept(inbox,(v,destination)=>server.submit(A.peer,destination,v.root,v.store))
    const note = await visitor.client.text('submitted through relay')
    await assert.rejects(postTo(visitor,sink,note),/unavailable/)
    assert.equal(await postTo(visitor,inbox,note),'ok')
    assert.deepEqual(relayed,['submitted through relay'])
    const redirected = await server.clause({},await server.subpeer(board,await server.symbol('unmounted')))
    await server.rewrite(inbox,grant,redirected)
    await assert.rejects(postTo(visitor,inbox,note),/unavailable/)
    await server.rewrite(inbox,redirected,undefined)
    await assert.rejects(postTo(visitor,inbox,note),/unavailable/)
    assert.equal(relayed.length,1)
    relay(); unmount()
    await visitor.close(); await B.close(); await A.close()
    console.log('Passed unanimous publication, refusal, fork and delegated multi-hop submission')
    console.log('Passed scoped variables, persisted definitions, isolated bilateral rewrites and revocation')
  } finally {
    await server.close()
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
    assert.equal(await callId(a,'firstByte',fromNative,{scope:await a.lookup(a.stdlib,'string')}),
      await callId(a,'firstByte',await a.text('inserted by Lean'),{scope:await a.lookup(a.stdlib,'string')}))
    console.log('Passed PostgreSQL restart, native/WASM interop and competing publishers')
  } finally { a.end(); b.end() }
}
