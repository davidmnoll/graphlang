import Graphlang
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import GraphlangWasm
import Std.Async.UDP
import Std.Async.TCP
import Std.Async.Timer
import Std.Http.Protocol.H1.Parser
import Std.Time.DateTime.Timestamp
import Std.Sync.Channel

open Graphlang Graphlang.Wasm Fos.Core.Finite

private def bounds (p : String) : IO (Nat × Nat) := do
  unless p.length ≤ 64 do throw (IO.userError "prefix exceeds address width")
  let mut n := 0
  for c in p.toLower.toList do
    let some d := "0123456789abcdef".toList.idxOf? c | throw (IO.userError "invalid hex prefix")
    n := 16*n+d
  let scale := 16^(64-p.length)
  return (n*scale,(n+1)*scale)

private def cancellable (s : Store) : Store :=
  -- Even a search producing no answers must release the process at EOF.
  { s with
    loaded := s.loaded.map fun read h key => do
      if ← IO.checkCanceled then throw (IO.userError "query cancelled")
      read h key
    range := fun root lo hi => do
      let next ← s.range root lo hi
      return do
        if ← IO.checkCanceled then throw (IO.userError "query cancelled")
        next }

private def domainName (authority : String) : IO String := do
  let .ok (host,port) := (Std.Http.URI.Parser.parseHostHeader {}).run authority.toUTF8
    | throw (IO.userError "invalid Host")
  if let .empty := port then throw (IO.userError "empty port")
  let name := (toString host).toLower.dropSuffix "." |>.toString
  unless name.length ≤ 253 && (name.splitOn ".").all (fun label =>
      !label.isEmpty && label.length ≤ 63 && !label.startsWith "-" && !label.endsWith "-" &&
        label.toList.all fun c => c.isAlphanum || c == '-') do throw (IO.userError "invalid domain")
  return name

-- Command descriptions, argument layouts and programs live in the library.
-- Only trusted local commands receive the head named by their description.
private def graphCommand (s : Store) (lib : Nat) (name : String) (args : List String)
    (emit : String → IO Unit) : IO Unit := do
  let resolve := Wasm.resolve s.access s.put
  let spec ← resolve (← resolve lib "commands") name
  let params ← resolve spec "parameters"
  let order ← resolve spec "values"
  let columns ← resolve spec "columns"
  let (s,effect) ← s.headGrant (← resolve spec "branch") ((← resolve spec "writable") == (← s.put fOne))
  let slot := fun node i => do
    let [v] ← s.access.fibre node (← s.put (fIndex i)) | throw (IO.userError "invalid command layout")
    pure v
  let mut fields := []
  for i in [:(← s.getRows order).length] do
    let key ← slot order i
    let [kind] ← s.access.fibre params key | throw (IO.userError "invalid command parameter")
    let kind ← s.readSymbol kind
    let value ← match args[i]? with
      | none =>
        unless kind == "optionalNode" do throw (IO.userError "missing argument")
        s.put fZero
      | some arg =>
        if kind == "authority" then s.symbol (← domainName arg)
        else if kind == "node" || kind == "optionalNode" then
          let h ← if (Store.parseCid? arg).isSome then s.resolveAddress arg else resolve lib arg
          discard (← s.range h 0 1)
          pure h
        else throw (IO.userError "unknown parameter type")
    fields := (value,key) :: fields
  if args.length > fields.length then throw (IO.userError "extra argument")
  let width := (← s.getRows columns).length
  let found ← IO.mkRef false
  discard <| Wasm.query s.access s.put spec "program" (← s.putRows fields) (fun answer => do
    found.set true
    if width == 0 then emit (Store.cid answer)
    else
      let mut output := #[]
      for i in [:width] do
        let value ← slot answer i
        let kind ← s.readSymbol (← slot columns i)
        let rendered ← if kind == "text" then s.readSymbol value else pure (Store.cid value)
        output := output.push rendered
      emit (String.intercalate " " output.toList)
    return true) (some effect)
  if width == 0 && !(← found.get) then throw (IO.userError "command declined")

private def request (s : Store) (library : IO Nat) (line : String) (emit : String → IO Unit)
    (cancelled : BaseIO Bool) : IO Unit := do
  let pool := s.scheduler (cancelled := cancelled)
  let address := s.resolveAddress
  let send := fun (v : Nat) => emit (Store.cid v)
  let scan := fun h lo hi => do
    let next ← s.range h lo hi
    while let some (_,l,r) ← next do emit s!"{Store.cid l} {Store.cid r}"
  let resolve := fun h name => do Wasm.resolve s.access s.put (← address h) name
  match line.splitOn " " with
  | ["version",h] =>
    let some (v,_) := Store.parseCid? h | throw (IO.userError "invalid address")
    emit v
  | ["stdlib"] =>
    send (← library)
  | "symbol" :: words => send (← symbol s.access s.put (String.intercalate " " words))
  | "put" :: pack =>
    let some n ← unpack s.putRows ((String.intercalate " " pack).replace ";" "\n")
      | throw (IO.userError "invalid row pack")
    send n
  | "make" :: words =>
    let mut rows := []
    let mut rest := words
    while let a :: b :: tail := rest do
      rows := (← address a,← address b) :: rows
      rest := tail
    unless rest.isEmpty do throw (IO.userError "incomplete pair")
    send (← s.putRows rows)
  | ["get",h] => emit ((← s.exportRows (← address h)).replace "\n" ";")
  | ["rows",h] => scan (← address h) 0 (2^256)
  | ["prefix",h,p] =>
    let (lo,hi) ← bounds p
    scan (← address h) lo hi
  | ["lookup",h,k] =>
    let key ← address k
    let next ← s.range (← address h) key (key+1)
    while let some (_,l,_) ← next do send l
  | "resolve" :: h :: words => send (← resolve h (String.intercalate " " words))
  | ["apply",h,name,input] => send (← s.putRows [(← address input,← resolve h name)])
  | ["query",h,name,input] =>
    discard <| Wasm.query s.access s.put (← address h) name (← address input)
      (fun answer => do send answer; return true) (pool := some pool)
  | ["group",term,"sync",path] =>
    let lib ← library
    let (peer,remote) ← (Store.directory path).withLibrary
    let dest ← s.deviceGroup lib (← address term)
    send (← dest.syncFrom (← peer.deviceGroup remote (← address term)))
  | ["group",term,operation,input] =>
    let lib ← library
    let device ← s.deviceGroup lib (← address term) ((← IO.getEnv "GRAPHLANG_DEVICE_KEY").map System.FilePath.mk)
    if operation == "author" then send device.author
    else send (← device.call operation (← address input))
  | "auth" :: args =>
    let dir := s.directoryAuth (← library)
    match args with
    | ["bootstrapAdmin",username] =>
      dir.bootstrapAdmin (← dir.userByName username)
      emit "ok"
    | ["register",username,password] =>
      emit (← dir.register username password)
    | ["login",username,password,client] =>
      let (user, current) ← dir.login username password
      let cred ← dir.issue user client current
      emit s!"{cred.identity.user} {cred.token}"
    | ["addClient",user,client] =>
      let cred ← dir.addClient user client
      emit cred.token
    | ["authorizeApp",user,appId,client] =>
      let cred ← dir.addClient user client (some appId)
      emit cred.token
    | ["verify",token] =>
      match ← dir.authenticate token with
      | some id => emit s!"{id.user} {id.client} {id.app.getD "-"}"
      | none => throw (IO.userError "Account request denied")
    | ["revoke",user,token] =>
      dir.revoke user token
      emit "ok"
    | ["rotate",username,oldPassword,newPassword] =>
      emit (← dir.rotatePassword username oldPassword newPassword)
    | ["delete",username,password] =>
      dir.deleteAccount username password
      emit "ok"
    | ["createApp",owner,appId,appName] =>
      dir.createApp owner appId appName
      emit "ok"
    | ["grantApp",owner,appId,target] =>
      dir.grantApp owner appId target
      emit "ok"
    | ["revokeApp",owner,appId,target] =>
      dir.revokeApp owner appId target
      emit "ok"
    | ["membership",user,appId] =>
      emit (if ← dir.hasMembership user appId then "+" else "-")
    | _ => throw (IO.userError "invalid auth command")
  | ["head",h] =>
    if let some root ← s.head (← address h) then send root
  | ["publishVersion",k,h] =>
    let lib ← library
    if let some v ← publishVersion s.access s.put lib (← address h) (s.compareExchange (← address k)) then send v
  | ["publish",k,old,h] =>
    let expected ← if old == "-" then pure none else some <$> address old
    emit (if ← s.compareExchange (← address k) expected (← address h) then "+" else "-")
  | "embed" :: h :: rest =>
    let maxDepth := match rest.head? >>= String.toNat? with | some d => d | none => 32
    let target ← address h
    let emptyNode ← s.address fZero
    let ((sig, vec), _) ← (embedNode s.access emptyNode (fun _ => pure none) (fun _ _ _ => pure ()) maxDepth target).run ∅
    emit s!"{sigHex sig} {Store.hex (packEmbed sig vec)}"
  | "near" :: q :: kStr :: cands =>
    let some k := kStr.toNat? | throw (IO.userError "expected k")
    let qh ← address q
    let emptyNode ← s.address fZero
    let runEmbed := fun h => embedNode s.access emptyNode (fun _ => pure none) (fun _ _ _ => pure ()) 32 h
    let (qEmb, memo) ← (runEmbed qh).run ∅
    let mut cache := memo
    let mut scoredInput := []
    for c in cands do
      let ch ← address c
      let ((cSig, cVec), nextCache) ← (runEmbed ch).run cache
      cache := nextCache
      scoredInput := (ch, cSig, cVec) :: scoredInput
    for (ch, score, ham, lcp) in rankNear qEmb scoredInput.reverse k do
      emit s!"{Store.cid ch} {score} {ham} {lcp}"
  | [op,h] =>
    unless op == "run" || op == "first" do return ← graphCommand s (← library) (op ++ " " ++ h) [] emit
    discard (serve s.access s.put (← address h) (fun v => do send v; return op == "run")
      (fun msg => throw (IO.userError msg)) (pool := some pool))
  | verb :: sub :: args => graphCommand s (← library) (verb ++ " " ++ sub) args emit
  | _ => throw (IO.userError "invalid request")

/-- A schedule is an ordinary guarded projection. The clock supplies UTC
    columns and literal keys denote themselves. Projecting a column onto
    a task yields (occurrence, task), shared by all polling processes. -/
private def cron (s : Store) (onHead : Nat → IO Unit := fun _ => pure ()) : IO Unit := do
  let sym := symbol s.access s.put
  let key := symbol { s.access with make := s.addressRows } s.address
  let branch ← key "cron"
  let mut library := none
  let named := fun (fields : List (String × Nat)) => do
    s.putRows (← fields.mapM fun (k,v) => do return (v,← sym k))
  let single := fun lib op input => do
    let result ← IO.mkRef (none : Option Nat)
    discard <| Wasm.query s.access s.put lib op input fun v => do
      result.set (some v)
      return false
    let some v ← result.get | throw (IO.userError s!"missing {op} result")
    return v
  let pair := fun left right => s.putRows [(left,right)]
  let split := fun node => do
    let some row ← s.access.singleton? node | throw (IO.userError "expected one process row")
    return row
  let log ← key "cron.log"
  let emptyNode ← s.address fZero
  let field := fun h name => do
    match ← s.access.fibre h (← key name) with
    | [] => return none
    | [v] => return some v
    | _ => throw (IO.userError s!"ambiguous {name}")
  let snapshot := fun lib tip => do
    let some version := tip | return (emptyNode,emptyNode)
    let state ← single lib "state" version
    return (← Wasm.resolve s.access s.put state "pending",(← field state "stock").getD emptyNode)
  -- Pending changes are persistent graph nodes. The local index follows
  -- their parent links only on recovery or when another publisher advances.
  let empty : Std.TreeMap Nat Nat := ∅
  let index ← Std.Mutex.new (emptyNode, empty)
  let waits := fun root => do
    let (cached,known) ← index.atomically get
    let mut node := root
    let mut changes := []
    while node != cached && node != emptyNode do
      changes := node :: changes
      node ← Wasm.resolve s.access s.put node "base"
    let mut live := if node == cached then known else empty
    for change in changes do
      if let some frame ← field change "retire" then live := live.erase frame
      let additions ← Wasm.resolve s.access s.put change "add"
      for (cursor,frame) in ← s.getRows additions do live := live.insert frame cursor
    return live
  -- The channel carries wakeups only. The durable version holds each
  -- ((continuation, application), origin) with its delivered prefix.
  let wake ← Std.Channel.new (α := Option (Nat × Nat × Nat))
  let publish : Nat → String → List (String × Nat) → Option (Nat × Nat) →
      List (Nat × Nat) → Option Nat → IO Bool := fun lib kind fields expected add take => do
    let now ← Std.Time.Timestamp.now
    let stamp ← sym (toString now.toMillisecondsSinceUnixEpoch.val)
    repeat
      let previous ← s.head log
      let (queue,stock) ← snapshot lib previous
      let mut live ← waits queue
      if let some (cursor,frame) := expected then
        unless live[frame]? == some cursor do return false
        live := live.erase frame
      let mut remaining := stock
      let mut accepted := true
      if let some debit := take then
        let (token,slot) ← split debit
        accepted := (← s.access.fibre stock slot) == [token]
        if accepted then
          let inventory ← Wasm.resolve s.access s.put lib "inventory"
          remaining ← single inventory "withdraw" (← named [("stock",stock),("take",debit)])
      let added := if accepted then add else []
      let updated ← if live.isEmpty && added.isEmpty then pure emptyNode else do
        let base := if live.isEmpty then emptyNode else queue
        named ([("base",base),("add",← s.putRows added)] ++
          expected.toList.map (fun (_,frame) => ("retire",frame)))
      -- Publish the specific consumer/resource pair in the same version
      -- as withdrawal. Other producers recheck this stock on their own CAS.
      let receipt ← match take,expected with
        | some debit, some (_,frame) =>
          if accepted then pure [("spent",← pair frame debit)] else pure []
        | _,_ => pure []
      let event := if accepted then kind else "unfunded"
      let details := if accepted then fields else fields.filter (fun f => f.1 != kind)
      let state ← named (("stock",remaining) :: ("pending",updated) :: ("cron",← sym event) ::
        ("unixMs",stamp) :: receipt ++ take.toList.map (fun v => ("take",v)) ++ details)
      let input ← named (("state",state) :: previous.toList.map (fun v => ("previous",v)))
      if (← publishVersion s.access s.put lib input (s.compareExchange log)).isSome then
        for (cursor,frame) in added do live := live.insert frame cursor
        index.atomically (set (updated,live))
        for (cursor,frame) in added do
          if cursor == emptyNode then discard <| wake.trySend (some (lib,cursor,frame))
        return true
  -- Only immutable applications enter this table. Wake followers on each
  -- new prefix, so even an infinite producer can share its first proof.
  let producing ← Std.Mutex.new (∅ : Std.HashMap Nat (IO.Promise Unit))
  let step := fun lib checkpoint frame => do
    let (wait,_) ← split frame
    let (continuation,request) ← split wait
    let debit ← field continuation "take"
    let cursor ← IO.mkRef checkpoint
    let push := fun port payload more (reuse : Option Nat) => do
      let before ← cursor.get
      let after ← if more then pair payload before else pure before
      let tag ← sym port
      let targets ← IO.mkRef []
      discard <| Wasm.query s.access s.put lib "resume"
        (← named [("scope",continuation),("term",tag),("payload",payload)]) fun listener => do
          targets.modify (listener :: ·)
          return true
      let listeners := (← targets.get).reverse
      let take := if more || !listeners.isEmpty then debit else none
      let mut add := if more && take.isNone then [(after,frame)] else []
      for suspended in listeners do
        let origin ← pair frame (← pair tag after)
        add := (emptyNode,← pair suspended origin) :: add
      let fields := [("process",frame),(port,payload)] ++ reuse.toList.map (fun v => ("reuse",v))
      let accepted ← publish lib port fields
        (some (before,frame)) add take
      -- Only an admitted top-level answer can advance this job's output.
      if accepted && port == "answer" then
        let (_,origin) ← split frame
        if let some job ← field origin "task" then
          if let some channel ← field job "output" then
            let head ← named [("cron.output",channel)]
            if ← s.compareExchange head (← s.head head) payload then
              onHead head
      cursor.set after
      return accepted && take.isNone
    -- Early call-stack grant check: if any required grant carried by this
    -- continuation has been revoked, emit a first-class `grant_revoked`
    -- error node on port "error" (triggering enclosing transaction unwind).
    if let some grants ← field continuation "grants" then
      for (grantId,_) in ← s.getRows grants do
        if let some rev ← s.head (← named [("revoked",grantId)]) then
          let revokedAt := (← field rev "revokedAt").getD emptyNode
          let revokedBy := (← field rev "revokedBy").getD emptyNode
          let revProof := (← field rev "revocationProof").getD emptyNode
          let errNode ← named [
            ("kind",← sym "grant_revoked"),("grant",grantId),
            ("revokedAt",revokedAt),("revokedBy",revokedBy),
            ("revocationProof",revProof),("frame",frame)]
          discard <| push "error" errNode false none
          return
    -- Each immutable application and answer prefix identifies one pure
    -- step. Replaying a step still goes through the same admission CAS.
    let memoKey := fun prefixNode => named [("application",request),("prefix",prefixNode)]
    let notify : Bool → IO Unit := fun more => producing.atomically do
      let some ready := (← get)[request]? | return
      if more then
        let next ← IO.Promise.new
        modify (·.insert request next)
      else modify (·.erase request)
      ready.resolve ()
    let remember := fun result => do
      let k ← memoKey (← cursor.get)
      unless ← s.compareExchange k none result do
        unless (← s.head k) == some result do throw (IO.userError "inconsistent rewrite")
      notify true
    repeat
      let before ← cursor.get
      let k ← memoKey before
      let other ← producing.atomically do return (← get)[request]?
      let some result ← s.head k | do
        if let some ready := other then
          if ready.result?.get.isNone then throw (IO.userError "lost producer")
          continue
        let acquired ← producing.atomically do
          if (← get).contains request then return false
          let ready ← IO.Promise.new
          modify (·.insert request ready)
          return true
        unless acquired do continue
        -- A previous producer may have finished between lookup and claim.
        try
          if (← s.head k).isNone then break
        catch err =>
          notify false
          throw err
        notify false
        continue
      if result == emptyNode then
        discard <| push "done" before false (some k)
        return
      let (answer,prior) ← split result
      unless prior == before do throw (IO.userError "invalid rewrite prefix")
      unless ← push "answer" answer true (some k) do return
    try
      let resume ← cursor.get
      let replay ← IO.mkRef (resume != emptyNode)
      cursor.set emptyNode
      let complete ← try
        invoke s.access s.put request fun answer => do
          if ← replay.get then
            let prefixNode ← pair answer (← cursor.get)
            cursor.set prefixNode
            replay.set (prefixNode != resume)
            return true
          remember (← pair answer (← cursor.get))
          push "answer" answer true none
      catch err =>
        if (← IO.checkCanceled) || (← replay.get) then throw err
        discard <| push "error" (← sym err.toString) false none
        return
      if ← replay.get then throw (IO.userError "changed rewrite prefix")
      if complete then
        remember emptyNode
        discard <| push "done" (← cursor.get) false none
    finally notify false
  -- Recover before starting the blocking receiver. EOF can cancel a store
  -- read here, and there must be no live receiver left waiting on failure.
  try
    if let some tip ← s.head log then
      library := some (← s.ensureLibrary)
      let some lib := library | throw (IO.userError "invalid stdlib")
      let (queue,_) ← snapshot lib (some tip)
      let live ← waits queue
      index.atomically (set (queue,live))
      for (frame,cursor) in live do
        discard <| wake.trySend (some (lib,cursor,frame))
  catch err =>
    if ← IO.checkCanceled then return
    throw err
  let dispatcher ← IO.asTask (prio := .dedicated) do
    let mut active : List (Task (Except IO.Error Unit)) := []
    repeat
      let some (lib,cursor,frame) := (← wake.recv).get | break
      active ← active.filterM fun t => do return !(← IO.hasFinished t)
      let worker ← IO.asTask do
        try step lib cursor frame
        catch err => unless ← IO.checkCanceled do IO.eprintln s!"rewrite: {err}"
      active := worker :: active
    for t in active do IO.cancel t
    for t in active do discard <| IO.ofExcept t.get
  let launch := fun lib schedule job slot claim => do
    let fields := [("schedule",schedule),("task",job),("slot",slot)]
    try
      let binding := Wasm.resolve s.access s.put job
      let arg ← match ← field job "source" with
        | none => named [("slot",slot)]
        | some source => do
          let some value ← s.head source | throw (IO.userError "missing input branch")
          pure value
      -- Only the projected input is visible to the callable, so changing
      -- an unselected field cannot affect this proof.
      let input ← match ← field job "dependencies" with
        | none => pure arg
        | some plan => do
          let (some rows,_) ← (← s.access.projection plan) (s.access.fibre arg) ∅
            | throw (IO.userError "unsatisfied dependencies")
          s.putRows rows
      let request ← pair input (← binding "query")
      let frame ← pair (← pair (← binding "continuation") request) claim
      discard <| publish lib "start" (("process",frame) :: fields) none [(emptyNode,frame)] none
    catch err =>
      discard <| publish lib "error" (("error",← sym err.toString) :: fields) none [] none
  let columns ← ["unixMs","unixSecond","unixMinute","unixHour","unixDay",
    "hour","minute","second","weekday"].mapM key
  while !(← IO.checkCanceled) do
    try
      if let some schedule ← s.head branch then
        let ms := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
        let sec := ms / 1000
        let min := sec / 60
        let hour := min / 60
        let day := hour / 24
        let clock := columns.zip [ms,sec,min,hour,day,hour % 24,min % 60,sec % 60,(day+3) % 7 + 1]
        -- Compare addresses without persisting unmatched clock readings.
        let readings ← IO.mkRef ([] : List (Nat × String))
        let read := fun k => do
          match clock.lookup k with
          | some n =>
            let value ← key (toString n)
            readings.modify ((value,toString n) :: ·)
            return [value]
          | none => return [k]
        let (due,_) ← (← s.access.projection schedule) read ∅
        for (slot,job) in due.getD [] do
          if ← IO.checkCanceled then break
          let fields := [(job,← key "task"),(slot,← key "slot")]
          if (← s.head (← s.addressRows fields)).isSome then continue
          if library.isNone then library := some (← s.ensureLibrary)
          let some lib := library | throw (IO.userError "invalid stdlib")
          if let some text := (← readings.get).lookup slot then discard (sym text)
          let claim ← named [("task",job),("slot",slot)]
          discard (sym "cron.log")
          unless ← s.compareExchange claim none schedule do continue
          launch lib schedule job slot claim
    catch err =>
      unless ← IO.checkCanceled do IO.eprintln s!"cron: {err}"
    IO.sleep 250
  discard <| wake.trySend none
  IO.ofExcept dispatcher.get

private def serveStore (store : Store) (schedule : Bool) : IO Unit := do
  let store := cancellable store
  let installed ← IO.mkRef none
  let library : IO Nat := do
    if let some lib ← installed.get then return lib
    let lib ← store.ensureLibrary
    installed.set (some lib)
    return lib
  let worker ← if schedule then some <$> IO.asTask (cron store) .dedicated else pure none
  let input ← IO.getStdin
  let out ← IO.getStdout
  let output ← Std.Mutex.new ()
  let write : String → IO Unit := fun msg => output.atomically do
    out.putStrLn msg
    out.flush
  let run := fun (tag line : String) (cancelled : BaseIO Bool) => do
    let emit := fun msg => write (tag ++ msg)
    try request store library line emit cancelled
    catch e => emit ("error " ++ e.toString.replace "\n" " ")
    emit "."
  -- A tag multiplexes independent streams. Mutations retain stdin order.
  let mut jobs : List (String × IO.CancelToken × Task (Except IO.Error Unit)) := []
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let command := line.trimAscii.toString
    if command.startsWith "@" then
      let tag := (command.takeWhile (· != ' ')).toString
      let body := (command.drop (tag.length + 1)).toString
      jobs ← jobs.filterM fun (_,_,t) => do return !(← IO.hasFinished t)
      if body == "cancel" then
        if let some (token,t) := jobs.lookup tag then
          token.set
          IO.cancel t
      else if jobs.any (·.1 == tag) then
        write ("error duplicate active query tag " ++ tag)
      else if body.startsWith "query " || body.startsWith "run " || body.startsWith "first " then
        let token ← IO.CancelToken.new
        jobs := (tag,token,← IO.asTask (run (tag ++ " ") body token.isSet)) :: jobs
      else
        run (tag ++ " ") "" (pure false)
    else run "" command (pure false)
  for (_,_,t) in jobs do IO.ofExcept t.get
  if let some task := worker then
    IO.cancel task
    IO.ofExcept task.get

@[extern "graphlang_hmac_sha1"] private opaque mac (key data : @& ByteArray) : IO ByteArray
@[extern "graphlang_pread_slice"] private opaque preadSlice (file : @& IO.FS.Handle) (offset length : UInt64) : IO ByteArray

-- Bounded non-persisted @ephemeral byte-slice pool shared by HTTP and UDP.
-- Raw media/upload bytes stay out of graph.pack and avoid per-byte DAG hashing.
private structure SlicePool where
  ref : Std.Mutex (Std.HashMap String ByteArray × Nat × Nat)
  maxBytes : Nat := 33554432

private def SlicePool.new (maxBytes : Nat := 33554432) : IO SlicePool :=
  return ⟨← Std.Mutex.new (∅, 0, 0), maxBytes⟩

private def SlicePool.put (pool : SlicePool) (bytes : ByteArray) : IO (Option String) := do
  let nonce := Store.hex (← IO.getRandomBytes 8)
  pool.ref.atomically do
    let (map, total, seq) ← get
    if total + bytes.size > pool.maxBytes then return none
    let id := s!"{seq + 1}-{nonce}"
    set (map.insert id bytes, total + bytes.size, seq + 1)
    return some id

private def SlicePool.lookup (pool : SlicePool) (id : String) : IO (Option ByteArray) :=
  pool.ref.atomically do return (← get).1[id]?

private def SlicePool.release (pool : SlicePool) (id : String) : IO Unit :=
  pool.ref.atomically do
    let (map, total, seq) ← get
    if let some b := map[id]? then
      set (map.erase id, total - b.size, seq)

private def fieldOpt (s : Store) (node : Nat) (name : String) : IO (Option Nat) := do
  match ← s.access.fibre node (← s.symbol name) with
  | [] => return none
  | [v] => return some v
  | _ => throw (IO.userError "invalid field")

private def sliceNode (s : Store) (id : String) (size : Nat) (head : Option Nat := none) : IO Nat := do
  let base := [("ephemeral", ← s.symbol id), ("size", ← s.symbol (toString size))]
  s.named (match head with | some h => base ++ [("head", h)] | none => base)

private def resolveSlice (pool : SlicePool) (s : Store) (node : Nat) : IO (Option ByteArray) := do
  let some idNode ← fieldOpt s node "ephemeral" | return none
  let id ← s.readSymbol idNode
  let some raw ← pool.lookup id | throw (IO.userError "expired ephemeral slice")
  let offset ← match ← fieldOpt s node "offset" with
    | none => pure 0
    | some o =>
      let some n := (← s.readSymbol o).toNat? | throw (IO.userError "invalid slice offset")
      pure n
  let len ← match ← fieldOpt s node "length" with
    | none => pure (raw.size - min offset raw.size)
    | some l =>
      let some n := (← s.readSymbol l).toNat? | throw (IO.userError "invalid slice length")
      pure n
  unless offset + len ≤ raw.size do throw (IO.userError "slice out of range")
  let slice := if offset == 0 && len == raw.size then raw else raw.extract offset (offset + len)
  match ← fieldOpt s node "prefix" with
  | none => return some slice
  | some pre => return some ((← s.readByteRecord pre) ++ slice)

private def readSliceWindow (pool : SlicePool) (s : Store) (args : Nat) : IO (Option Nat) := do
  let some sliceRef ← fieldOpt s args "slice" | return none
  let some idNode ← fieldOpt s sliceRef "ephemeral" | return none
  let id ← s.readSymbol idNode
  let some raw ← pool.lookup id | return none
  let offset ← match ← fieldOpt s args "offset" with
    | none => pure 0
    | some o =>
      let some n := (← s.readSymbol o).toNat? | return none
      pure n
  let reqLen ← match ← fieldOpt s args "length" with
    | none => pure (min 4096 (raw.size - min offset raw.size))
    | some l =>
      let some n := (← s.readSymbol l).toNat? | return none
      pure n
  unless reqLen ≤ 4096 && offset ≤ raw.size do return none
  let stop := min raw.size (offset + reqLen)
  return some (← Wasm.byteRecord s.access s.put (raw.extract offset stop))

-- Lightweight in-process head-change broadcast hub for zero-poll watch wakeups.
private structure WatchHub where
  ref : Std.Mutex (Nat × Std.HashMap Nat (List (Nat × IO.Ref Bool × Std.Channel Unit)))

private def WatchHub.new : IO WatchHub :=
  return ⟨← Std.Mutex.new (0, ∅)⟩

private def WatchHub.subscribe (hub : WatchHub) (key : Nat)
    (dirty : IO.Ref Bool) (wake : Std.Channel Unit) : IO (IO Unit) := do
  let id ← hub.ref.atomically do
    let (seq, map) ← get
    let id := seq + 1
    set (id, map.insert key ((id, dirty, wake) :: map.getD key []))
    return id
  return hub.ref.atomically do
    let (seq, map) ← get
    let next := (map.getD key []).filter (·.1 != id)
    set (seq, if next.isEmpty then map.erase key else map.insert key next)

private def WatchHub.notify (hub : WatchHub) (key : Nat) : IO Unit := do
  let targets ← hub.ref.atomically do return (← get).2.getD key []
  for (_, dirty, wake) in targets do
    dirty.set true
    discard <| wake.trySend ()

private def endpoint (host port : String) : IO Std.Net.SocketAddressV4 := do
  let some ip := Std.Net.IPv4Addr.ofString host | throw (IO.userError "expected IPv4 address")
  let some n := port.toNat? | throw (IO.userError "expected port")
  unless n ≤ 65535 do throw (IO.userError "invalid port")
  return ⟨ip,n.toUInt16⟩

private def net16 (n : UInt16) : ByteArray := ⟨#[(n >>> 8).toUInt8,n.toUInt8]⟩

private def addressBytes (a : Std.Net.SocketAddressV4) : ByteArray :=
  ByteArray.mk a.addr.octets.toArray ++ net16 a.port

-- A leased return address is always obtained from recv, never from packet data.
private structure ReturnPath where
  peer : Std.Net.SocketAddressV4
  expires : Nat
  value : ByteArray

private def udp (host port name : String) (link : Option Std.Net.SocketAddressV4 := none) : IO Unit := do
  let localAddr ← endpoint host port
  let (base,lib) ← Store.default.withLibrary
  let resolved ← if (Store.parseCid? name).isSome then base.resolveAddress name
    else Wasm.resolve base.access base.put lib name
  -- A UDP target may be either a plain callable (receiving a full byteRecord)
  -- or a graph descriptor {handler, ephemeral, peek?} opting into zero-copy
  -- @ephemeral payload slices (keeping high-rate A/V payloads out of the DAG).
  let (program, ephemeralMode, peekBytes) ←
    if (← base.access.singleton? resolved).isSome then
      pure (resolved, false, 0)
    else
      let some handler ← fieldOpt base resolved "handler"
        | throw (IO.userError "expected a callable node")
      unless (← base.access.singleton? handler).isSome do
        throw (IO.userError "expected a callable node")
      let eph := (← fieldOpt base resolved "ephemeral").isSome
      let peek ← match ← fieldOpt base resolved "peek" with
        | none => pure 64
        | some p => pure ((← base.readSymbol p).toNat?.getD 64)
      pure (handler, eph, min peek 4096)
  let slices ← SlicePool.new
  let sock ← Std.Async.UDP.Socket.mk
  sock.bind (.v4 localAddr)
  let ready := fun (socket : Std.Async.UDP.Socket) side =>
    Std.Async.Selectable.case (socket.recvSelector 65535) fun packet => pure (side,packet)
  let routes ← IO.mkRef (∅ : Std.HashMap Nat ReturnPath)
  let grant ← link.mapM fun target => do
    let some key := (← IO.getEnv "GRAPHLANG_HMAC_KEY").bind Store.bytesOf?
      | throw (IO.userError "expected hex GRAPHLANG_HMAC_KEY")
    unless key.size ≥ 16 do throw (IO.userError "HMAC key too short")
    let other ← Std.Async.UDP.Socket.mk
    other.bind (.v4 ⟨localAddr.addr,0⟩)
    other.connect (.v4 target)
    let .v4 bound ← other.getSockName | throw (IO.userError "expected IPv4 socket")
    return (other,bound,target,key)
  -- Shared structural indices and all byte values for successive messages.
  -- Only the immutable constructors survive the per-packet scratch view.
  discard <| Wasm.byteRecord base.access base.put ⟨(Array.range 2048).map Nat.toUInt8⟩
  let mut salt ← IO.getRandomBytes 32
  let mut active := false
  let sign ← base.symbol "hmac-sha1"
  let verify ← base.symbol "verify-sha1"
  let save ← base.symbol "lease"
  let send ← base.symbol "send"
  let ephRead ← base.symbol "ephemeral.read"
  let emptyNode ← base.put fZero
  IO.println (← sock.getSockName)
  (← IO.getStdout).flush
  repeat
    let packet : Bool × ByteArray × Option Std.Net.SocketAddress ← try
        (match grant with
        | none => do pure (false,← sock.recv 65535)
        | some (other,_) => Std.Async.Selectable.one #[ready sock false,ready other true]).block
      catch
        | .noSuchThing .. => pure (false,ByteArray.empty,none)
        | e => throw e
    let (side,data,some (.v4 peer)) := packet | continue
    if peer.port == 0 then continue
    let s ← base.scratch
    let bytes := Wasm.byteRecord s.access s.put
    let sliceId ← if ephemeralMode then slices.put data else pure none
    if ephemeralMode && sliceId.isNone then continue
    try
      let packetBody ← match sliceId with
        | some id =>
          let headNode ← bytes (data.extract 0 (min data.size peekBytes))
          sliceNode s id data.size (some headNode)
        | none => bytes data
      let mut fields := [packetBody, ← bytes ⟨peer.addr.octets.toArray⟩, ← bytes (net16 peer.port)]
      if let some (_,bound,target,_) := grant then
        let now ← IO.monoMsNow
        routes.modify (·.filter fun _ r => now < r.expires)
        let paths := (← routes.get).toList
        -- A new group of leases gets fresh endpoint tokens.
        if active && paths.isEmpty then salt ← IO.getRandomBytes 32
        active := !paths.isEmpty
        let origin := addressBytes peer
        fields := fields ++ [← s.put (if side then fOne else fZero),
          ← bytes ⟨bound.addr.octets.toArray⟩, ← bytes (net16 bound.port),
          ← bytes ⟨target.addr.octets.toArray⟩, ← bytes (net16 target.port),
          ← s.symbol (Store.hex (← mac salt origin)), ← bytes origin,
          ← s.putRows (← paths.mapM fun (k,r) => do return (← bytes (addressBytes r.peer),k)),
          ← s.putRows (← paths.mapM fun (k,r) => do return (← bytes r.value,k)),
          ← bytes (net16 data.size.toUInt16)]
      let input ← record s.access s.put fields
      let effect : Nat → Nat → Nat → IO (Option Nat) := fun cap (_ : Nat) arg => do
        if cap == ephRead then return ← readSliceWindow slices s arg
        let some (other,_,_,key) := grant | return none
        let field : Nat → IO Nat := fun i => do
          let [v] ← s.access.fibre arg (← s.put (fIndex i)) | throw (IO.userError "missing argument")
          return v
        let raw : Nat → IO ByteArray := fun i => do s.readByteRecord (← field i)
        let word : Nat → IO Nat := fun i => do
          let b ← raw i
          unless b.size == 2 do throw (IO.userError "expected network-order uint16")
          return 256*b[0]!.toNat + b[1]!.toNat
        if cap == sign then return some (← bytes (← mac key (← s.readByteRecord arg)))
        if cap == verify then
          let expected ← mac key (← raw 0)
          let supplied ← raw 1
          unless supplied.size == expected.size do return none
          let mut diff : UInt8 := 0
          for i in [:expected.size] do diff := diff ||| (expected[i]! ^^^ supplied[i]!)
          return if diff == 0 then some emptyNode else none
        if cap == save && !side then
          let slot ← field 0
          let ttl ← word 1
          let value ← raw 2
          if slot == emptyNode then return none
          let untilMs := (← IO.monoMsNow) + ttl*1000
          routes.modify fun m => if ttl == 0 then m.erase slot else m.insert slot ⟨peer,untilMs,value⟩
          return some emptyNode
        if cap == send then
          unless ← s.transferable arg do return none
          let slot ← field 0
          let pre ← raw 1
          let bodyNode ← field 2
          let body ← match ← resolveSlice slices s bodyNode with
            | some rawSlice => pure rawSlice
            | none => if bodyNode == packetBody then pure data else s.readByteRecord bodyNode
          let start ← word 3
          let size ← word 4
          unless start + size == body.size && pre.size + size ≤ 65507 do return none
          let out := pre ++ body.extract start body.size
          if slot == emptyNode then (other.send out).block
          else if let some r := (← routes.get)[slot]? then
            if (← IO.monoMsNow) < r.expires then (sock.send out (some (.v4 r.peer))).block
          return none
        throw (IO.userError "ungranted datagram capability")
      let request ← s.putRows [(input,program)]
      discard <| serve s.access s.put request (fun event => do
        unless side do
          for reply in ← s.access.fibre event emptyNode do
            unless ← s.transferable reply do continue
            let out ← match ← resolveSlice slices s reply with
              | some rawSlice => pure rawSlice
              | none => s.readByteRecord reply
            (sock.send out (some (.v4 peer))).block
        return true) (fun msg => throw (IO.userError msg)) (some effect)
      if grant.isSome && !(← routes.get).isEmpty then active := true
    finally
      if let some id := sliceId then slices.release id

-- Publish related directory edits together, against the authenticated revision.
private def stageDirectory (expected : Option Nat) (edit : Store.Directory → IO Unit) : IO Unit := do
  let base := Store.default
  let (staged,lib) ← base.withLibrary
  let key ← base.symbol (base.directoryAuth lib).branch
  let prior ← base.head key
  if let some revision := expected then
    unless prior == some revision do throw (IO.userError "directory changed")
  let pending ← IO.mkRef prior
  let view := { staged with
    head := fun k => do
      unless k == key do throw (IO.userError "unexpected directory branch")
      pending.get
    compareExchange := fun k old next => do
      unless k == key && old == (← pending.get) do return false
      pending.set (some next)
      return true }
  edit (view.directoryAuth lib)
  let some next ← pending.get | throw (IO.userError "missing directory")
  discard <| base.copyFrom staged next
  unless ← base.compareExchange key prior next do throw (IO.userError "directory changed")

namespace Web

open Std.Net Std.Async Std.Http

private abbrev Client := TCP.Socket.Client
private abbrev Header := List (String × String)

private def invalid {α : Type} : IO α := throw (IO.userError "invalid request")

private structure Input where
  socket : Client
  buffer : IO.Ref ByteArray

private def Input.more? (input : Input) (timeoutMs : Nat := 30000) : IO Bool := do
  let timer ← (Selector.sleep (Std.Time.Millisecond.Offset.ofNat timeoutMs)).block
  let some data ← (Selectable.one #[
    .case (input.socket.recvSelector 8192) pure, .case timer (fun _ => pure none)]).block
    | return false
  if data.isEmpty then return false
  input.buffer.modify (· ++ data)
  return true

private def Input.more (input : Input) : IO Unit := do
  unless ← input.more? do invalid

private def Input.take (input : Input) (n : Nat) : IO ByteArray := do
  while (← input.buffer.get).size < n do input.more
  let b ← input.buffer.get
  input.buffer.set (b.extract n b.size)
  return b.extract 0 n

private def Input.headers? (input : Input) (idleTimeoutMs : Nat := 30000) : IO (Option (Request.Head × Header)) := do
  let parser : Std.Internal.Parsec.ByteArray.Parser (Request.Head × Header) := do
    let head ← Protocol.H1.parseRequestLine {}
    let mut headers := []
    repeat
      let some (key,value) ← Protocol.H1.parseSingleHeader {} | break
      headers := (key.toLower,value) :: headers
    return (head,headers)
  let mut i := 0
  repeat
    let b ← input.buffer.get
    while i + 4 ≤ b.size do
      if i ≥ 16384 then invalid
      if b[i]! == 13 && b[i+1]! == 10 && b[i+2]! == 13 && b[i+3]! == 10 then
        let .ok parsed := parser.run (← input.take (i+4)) | invalid
        return some parsed
      i := i+1
    let got ← input.more? (if b.isEmpty then idleTimeoutMs else 30000)
    if !got then
      if (← input.buffer.get).isEmpty then return none
      invalid
  invalid

private def header (headers : Header) (name : String) : IO String := do
  match headers.filter (·.1 == name) with
  | [] => return ""
  | [(_,value)] => return value
  | _ => invalid

-- Last value sent on the wire (headers are accumulated in reverse order).
private def headerLast (headers : Header) (name : String) : String :=
  match headers.find? (·.1 == name) with
  | some (_, value) => value
  | none => ""

-- Extract the rightmost client token appended by a trusted local reverse proxy.
private def forwardedClient (headers : Header) : Option String := do
  let raw := headerLast headers "x-forwarded-for"
  if raw.isEmpty then none
  else
    let parts := (raw.splitOn ",").filterMap fun s =>
      let t := s.trimAscii.toString
      if t.isEmpty then none else some t
    let last ← parts.getLast?
    if last.length ≤ 64 && last.toList.all (fun c => 33 ≤ c.toNat && c.toNat < 127) then
      some last
    else none

private def parseByteRange (raw : String) (total : Nat) : Option (Except Unit (Nat × Nat)) := Id.run do
  let trimmed := raw.trimAscii.toString
  unless trimmed.startsWith "bytes=" do return none
  let spec := (trimmed.drop 6).toString.trimAscii.toString
  if spec.isEmpty || spec.contains ',' then return none
  let [leftStr, rightStr] := spec.splitOn "-" | return none
  let left := leftStr.trimAscii.toString
  let right := rightStr.trimAscii.toString
  if left.isEmpty then
    let some n := right.toNat? | return none
    if n == 0 || total == 0 then return some (Except.error ())
    let start := if n ≥ total then 0 else total - n
    return some (Except.ok (start, total - 1))
  else if right.isEmpty then
    let some s := left.toNat? | return none
    if s ≥ total then return some (Except.error ())
    return some (Except.ok (s, total - 1))
  else
    let some s := left.toNat? | return none
    let some e := right.toNat? | return none
    if s > e || s ≥ total then return some (Except.error ())
    return some (Except.ok (s, min e (total - 1)))

@[extern "graphlang_sha1"] private opaque sha1 (data : @& ByteArray) : IO ByteArray

private def base64 (data : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut bits := 0
  let mut n := 0
  let mut result := ByteArray.empty
  for b in data do
    bits := bits * 256 + b.toNat
    n := n + 8
    while n ≥ 6 do
      n := n - 6
      result := result.push alphabet[bits >>> n]!
      bits := bits % (2^n)
  if n > 0 then result := result.push alphabet[bits <<< (6-n)]!
  while result.size % 4 != 0 do result := result.push 61
  return String.fromUTF8! result

private def handshake (key : String) : IO String := do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  unless key.length == 24 && key.endsWith "==" &&
    (key.take 22).toString.toUTF8.data.all (alphabet.data.contains ·) do invalid
  let digest ← sha1 (key ++ "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").toUTF8
  return base64 digest

private def frame (socket : Client) (opcode : UInt8) (payload : ByteArray) : IO Unit := do
  let n := payload.size
  if n > 65535 then invalid
  let h := if n < 126 then ByteArray.mk #[128+opcode,n.toUInt8]
    else ByteArray.mk #[128+opcode,126] ++ net16 n.toUInt16
  (socket.sendAll #[h,payload]).block

-- Graph frames: stream id, flags, payload length. All integers are canonical
-- unsigned base-128, least significant group first. References are scoped to
-- one direction of one stream, never supplied as store addresses by a peer.
private def putVar (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut v := n
  let mut buf := out
  while v ≥ 128 do
    buf := buf.push (128 + v%128).toUInt8
    v := v/128
  return buf.push v.toUInt8

private def getVar (data : ByteArray) (pos : IO.Ref Nat) : IO Nat := do
  let mut i ← pos.get
  let mut n := 0
  for j in [:5] do
    if i ≥ data.size then invalid
    let b := data[i]!.toNat
    i := i+1
    n := n + (b%128) * 2^(7*j)
    if b < 128 then
      if (b == 0 && j > 0) || n > 2147483647 then invalid
      pos.set i
      return n
  invalid

private def chunkSize := 16384
private def wireLimit := 1048576

private def sendChunk (socket : Client) (id flags : Nat) (data : ByteArray := .empty) : IO Unit := do
  let header := putVar ((putVar .empty id).push flags.toUInt8) data.size
  frame socket 2 (header ++ data)

private structure Dictionary where
  ids : Std.HashMap Nat Nat := ∅
  edges : Nat := 0

private structure Received where
  store : Store
  nodes : Array Nat := #[]
  edges : Nat := 0
  root : Nat := 0
  owned : Std.HashSet Nat := ∅

private def receiveGraph (base : Store) (prior : Option Received) (data : ByteArray) : IO Received := do
  let state ← match prior with
    | some r => pure r
    | none => do pure {store := ← base.scratch : Received}
  let pos ← IO.mkRef 0
  let count ← getVar data pos
  if count + state.nodes.size > 65536 then invalid
  let mut nodes := state.nodes
  let mut edges := state.edges
  let mut owned := state.owned
  for _ in [:count] do
    if ← IO.checkCanceled then invalid
    let size ← getVar data pos
    edges := edges + size
    if edges > 131072 then invalid
    let mut rows := []
    for _ in [:size] do
      let some v := nodes[← getVar data pos]? | invalid
      let some k := nodes[← getVar data pos]? | invalid
      rows := (v,k) :: rows
    let h ← state.store.putRows rows
    nodes := nodes.push h
    owned := owned.insert h
  let some root := nodes[← getVar data pos]? | invalid
  unless (← pos.get) == data.size do invalid
  return {state with nodes,edges,root,owned}

private def encodeGraph (s : Store) (root : Nat) (prior : Dictionary) :
    IO (Dictionary × ByteArray × Bool) := do
  let reset := prior.ids.size > 32768 || prior.edges > 65536
  let old : Dictionary := if reset then {} else prior
  let (ids,rows,edges) ← s.postorder root old.ids (some (65536-old.ids.size,131072-old.edges))
  let mut out := putVar .empty rows.size
  for pairs in rows do
    out := putVar out pairs.size
    for (v,k) in pairs do out := putVar (putVar out v) k
  out := putVar out ids[root]!
  if out.size > wireLimit then invalid
  return (⟨ids,old.edges+edges⟩,out,reset)

private def websocket (input : Input) (run : String → ByteArray → IO Bool)
    (tick : Option (IO Nat)) (wake : Option (Std.Channel Unit) := none) : IO Unit := do
  let mut kind : UInt8 := 0
  let mut message := ByteArray.empty
  repeat
    if let some pump := tick then
      let delay ← pump
      if (← input.buffer.get).isEmpty && kind == 0 then
        if delay == 0 then continue
        let timer ← (Selector.sleep (Std.Time.Millisecond.Offset.ofNat delay)).block
        let selectors := match wake with
          | some ch => #[
              .case (input.socket.recvSelector 8192) pure,
              .case ch.recvSelector (fun _ => pure (some ByteArray.empty)),
              .case timer (fun _ => pure (some ByteArray.empty))]
          | none => #[
              .case (input.socket.recvSelector 8192) pure,
              .case timer (fun _ => pure (some ByteArray.empty))]
        let some data ← (Selectable.one selectors).block | return
        if data.isEmpty then continue
        input.buffer.set data
    let bytes ← input.take 2
    let op := bytes[0]! % 16
    let fin := bytes[0]! ≥ 128
    let mut n := bytes[1]!.toNat % 128
    if bytes[0]! &&& 112 != 0 || bytes[1]! < 128 || n == 127 || (op ≥ 8 && (!fin || n > 125)) then
      return ← frame input.socket 8 (net16 1002)
    if n == 126 then
      let size ← input.take 2
      n := 256*size[0]!.toNat + size[1]!.toNat
      if n < 126 then return ← frame input.socket 8 (net16 1002)
    if n + message.size > 65535 then return ← frame input.socket 8 (net16 1009)
    let mask ← input.take 4
    let mut data ← input.take n
    for i in [:n] do data := data.set! i (data[i]! ^^^ mask[i%4]!)
    match op with
    | 8 =>
      if n == 1 then return ← frame input.socket 8 (net16 1002)
      return ← frame input.socket 8 (net16 1000)
    | 9 => frame input.socket 10 data
    | 10 => pure ()
    | 0 | 1 | 2 =>
      if (kind == 0) == (op == 0) then return ← frame input.socket 8 (net16 1002)
      if op != 0 then kind := op
      message := message ++ data
      if fin then
        if kind == 1 && (String.fromUTF8? message).isNone then return ← frame input.socket 8 (net16 1007)
        unless ← run (if kind == 1 then "TEXT" else "BINARY") message do
          return ← frame input.socket 8 (net16 1008)
        kind := 0
        message := .empty
    | _ => return ← frame input.socket 8 (net16 1002)

private def base64url (bytes : ByteArray) :=
  (((base64 bytes).replace "+" "-").replace "/" "_").replace "=" ""

private def seconds : IO Nat := do
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat / 1000

private structure PendingCall where
  id : String
  frame : String
  sent : Bool := false
  answer : Option String := none
  reply : Std.Channel (Option String)

private structure Listener where
  host : String
  path : String
  expires : Nat
  fingerprint : String
  wake : Std.Channel Unit
  sign : Option (ByteArray → IO ByteArray) := none
  session : Option Nat := none
  pending : Option PendingCall := none

private abbrev Ports := Std.HashMap Nat Listener

private def signedFrame (port : Listener) (topic : Nat) (purpose : String)
    (fields : List (String × Lean.Json)) : IO String := do
  let header := Lean.Json.mkObj [("alg",.str "Ed25519"),("typ",.str purpose)]
  let payload := Lean.Json.mkObj ([("iss",.str port.host),("aud",.str port.path),
    ("sub",.str (Store.cid topic)),("exp",.num port.expires)] ++ fields)
  let body := base64url header.compress.toUTF8 ++ "." ++ base64url payload.compress.toUTF8
  let some sign := port.sign | invalid
  return body ++ "." ++ base64url (← sign body.toUTF8)

-- Match the exact pairing code or reconnect JWT. Never use client-supplied
-- claims to choose a topic, algorithm, key or expiry.
private def connectPort (ports : Std.Mutex Ports) (host path auth : String) : IO (Option (Nat × Nat)) := do
  unless auth.startsWith "Bearer " do return none
  let digest ← Store.digestHex (auth.drop 7).toString.toUTF8
  let now ← seconds
  let nonce := (← IO.getRandomBytes 16).foldl (fun n b => n*256+b.toNat) 0
  ports.atomically do
    for (topic,p) in (← get).toList do
      if p.host == host && p.path == path && p.expires > now && p.fingerprint == digest &&
          p.session.isNone then
        modify (·.insert topic {p with session := some nonce})
        return some (topic,nonce)
    return none

private def disconnectPort (ports : Std.Mutex Ports) (topic session : Nat) : IO Unit := do
  let aborted ← ports.atomically do
    if let some p := (← get)[topic]? then
      if p.session == some session then
        -- A callback may close immediately after sending a complete reply.
        let aborted := p.pending.filter (·.answer.isNone)
        let pending := p.pending.filter (·.answer.isSome)
        modify (·.insert topic {p with session := none, pending})
        return aborted
    return none
  if let some req := aborted then
    discard <| req.reply.trySend none

private def servePort (ports : Std.Mutex Ports) (topic session : Nat) (input : Input) : IO Unit := do
  let some port ← ports.atomically (do return (← get)[topic]?) | invalid
  unless port.session == some session do invalid
  if port.sign.isNone then
    -- The authenticated upgrade reserves the slot. Generate keys outside the lock.
    let (pub,sign) ← Store.newSigner
    let now ← seconds
    let paired := {port with expires := now + 3600, sign := some sign}
    let jwt ← signedFrame paired topic "graph-listener+jwt" [("jti",.str (Store.hex (← IO.getRandomBytes 16)))]
    let fingerprint ← Store.digestHex jwt.toUTF8
    ports.atomically do
      let some current := (← get)[topic]? | invalid
      unless current.session == some session && current.expires > now do invalid
      modify (·.insert topic {paired with fingerprint})
    let welcome := Lean.Json.mkObj [("token",.str jwt),("publicKey",.str (base64url pub))]
    frame input.socket 1 welcome.compress.toUTF8
  let run := fun kind (data : ByteArray) => do
    unless kind == "TEXT" && data.size ≤ 8192 do return false
    let .ok packet := Lean.Json.parse (String.fromUTF8! data) | return false
    let .ok (.str id) := packet.getObjVal? "id" | return false
    let .ok (.str value) := packet.getObjVal? "value" | return false
    unless value.utf8ByteSize ≤ 3000 && !value.contains '\x00' do return false
    let now ← seconds
    let replyCh ← ports.atomically do
      let some p := (← get)[topic]? | return none
      let some req := p.pending | return none
      unless p.session == some session && p.expires > now && req.sent &&
          req.id == id && req.answer.isNone do return none
      modify (·.insert topic {p with pending := some {req with answer := some value}})
      return some req.reply
    let some ch := replyCh | return false
    discard <| ch.trySend (some value)
    return true
  let tick : IO Nat := do
    let now ← seconds
    let packet ← ports.atomically do
      let some p := (← get)[topic]? | invalid
      unless p.session == some session && p.expires > now do invalid
      let some req := p.pending | return none
      if req.sent then return none
      modify (·.insert topic {p with pending := some {req with sent := true}})
      return some req.frame
    if let some data := packet then frame input.socket 1 data.toUTF8
    return 5000
  websocket input run (some tick) (some port.wake)

private def requestPort (ports : Std.Mutex Ports) (topic : Nat)
    (fields : List (String × Lean.Json)) : IO (Option String) := do
  let some p ← ports.atomically (do return (← get)[topic]?) | return none
  if p.expires ≤ (← seconds) || p.session.isNone || p.sign.isNone || p.pending.isSome then return none
  let id := Store.hex (← IO.getRandomBytes 16)
  let packet ← signedFrame p topic "graph-message+jwt" (("id",.str id)::fields)
  let replyCh ← Std.Channel.new (α := Option String)
  let accepted ← ports.atomically do
    let some current := (← get)[topic]? | return false
    unless current.session == p.session && current.pending.isNone do return false
    modify (·.insert topic {current with pending := some ⟨id,packet,false,none,replyCh⟩})
    return true
  unless accepted do return none
  discard <| p.wake.trySend ()
  try
    let timer ← (Selector.sleep 8000).block
    let answer ← (Selectable.one #[
      .case replyCh.recvSelector pure,
      .case timer (fun _ => pure none)]).block
    return answer
  finally
    ports.atomically do
      if let some current := (← get)[topic]? then
        if current.pending.any (·.id == id) then modify (·.insert topic {current with pending := none})

private structure ResponseData where
  listener : Bool := false
  code : Nat
  mime : String := "text/plain; charset=utf-8"
  body : ByteArray := .empty
  file : Option (System.FilePath × Nat) := none
  rangeable : Bool := false
  location : String := ""
  cookie : String := ""
  stream : Option (String → (ByteArray → IO Unit) → IO Unit) := none
  css : String := ""
  interactive : Bool := false
  etag : String := ""
  policy : String := ""
  graph : Bool := false
  node : Option (Store × Nat) := none
  watch : Option Nat := none
  shared : Bool := false

private def ResponseData.styleTag (r : ResponseData) : String :=
  if r.css.isEmpty then "" else "<style>" ++ r.css ++ "</style>"

private structure CachedPage where
  registry : Option Nat
  published : Option Nat
  modality : Option Nat
  expires : Nat
  lastUsed : Nat
  reply : ResponseData

private structure CachedAsset where
  modified : IO.FS.SystemTime
  size : Nat
  etag : String
  bytes : ByteArray

private structure ServerState where
  snapshot : Store
  pages : Std.HashMap (String × String) CachedPage := ∅
  assets : Std.HashMap System.FilePath CachedAsset := ∅
  root : Nat
  attempts : Std.HashMap String (Nat × Nat) := ∅
  requests : List String := []
  sockets : Std.HashMap Nat String := ∅
  sequence : Nat := 0

private structure Site where
  store : Store
  writeStore : Store
  lib : Nat
  registry : Nat
  ports : Std.Mutex Ports
  state : Std.Mutex ServerState
  slices : SlicePool
  watchHub : WatchHub
  localOnly : Bool
  trustProxy : Bool
  maxBody : Nat
  assets : System.FilePath
  publicDir : Option System.FilePath
  types : Store.Constructors

private def field (s : Store) (node : Nat) (name : String) : IO (Option Nat) := do
  match ← s.access.fibre node (← s.symbol name) with
  | [] => return none
  | [v] => return some v
  | _ => invalid

-- Flat projections can include untrusted query results. Never follow their
-- children. A handler can instead construct an explicit closed packet.
private def textModel (s : Store) (model : Nat) : IO Nat := do
  let mut rows := []
  for (v,k) in ← s.getRows model do
    try
      let name ← s.readSymbol k
      let value ← s.readSymbol v
      rows := (← s.symbol value,← s.symbol name) :: rows
    catch _ => continue
  s.putRows rows

-- Both public file grants and export destinations use literal URL components.
private def components (path : String) : IO (List String) := do
  let "" :: parts := path.splitOn "/" | invalid
  for part in parts do
    if part.isEmpty || part.startsWith "." ||
        !part.toList.all (fun c => c.isAlphanum || "-_.".contains c) then invalid
  return parts

private def assetFile (site : Site) (host name : String) : IO System.FilePath := do
  if ["/graphlang.wasm","/graphlang-wasm.mjs"].contains name then
    return site.assets / (name.drop 1).toString
  let some dir := site.publicDir | invalid
  let mut file := (← IO.FS.realPath dir) / host
  for part in ← components name do file := file / part
  unless (← IO.FS.realPath file) == file do invalid
  return file

private def response (site : Site) (host : String) (s : Store) (h : Nat) (binary : Bool) : IO ResponseData := do
  let text := fun name fallback => do
    let some v ← field s h name | return fallback
    s.readSymbol v
  let some code := (← text "status" "200").toNat? | invalid
  let mut mime ← text "type" ""
  let location ← text "location" ""
  let policy ← text "policy" ""
  unless [mime,location,policy].all (fun v => v.toList.all fun c => c.toNat ≥ 32 && c.toNat < 127) do invalid
  let mut body := ByteArray.empty
  let mut fileRef : Option (System.FilePath × Nat) := none
  let mut rangeable := false
  let mut node := none
  let mut stream := none
  let mut css := ""
  let mut interactive := false
  let mut etag := ""
  if let some asset ← field s h "asset" then
    let name ← s.readSymbol asset
    let some hit ← (try
        let file ← assetFile site host name
        let info ← file.metadata
        let sz := info.byteSize.toNat
        if sz > 4194304 then
          let tag := s!"W/\"{sz}-{info.modified.sec}-{info.modified.nsec}\""
          pure (some (ByteArray.empty, some (file, sz), tag))
        else
          let cached ← site.state.atomically do
            if let some c := (← get).assets[file]? then
              if c.modified == info.modified && c.size == sz then
                return some (c.bytes, c.etag)
            return none
          match cached with
          | some (bytes, tag) => pure (some (bytes, none, tag))
          | none =>
            let raw ← IO.FS.readBinFile file
            let tag := "\"" ++ (← Store.digestHex raw) ++ "\""
            site.state.atomically do
              let mut assets := (← get).assets
              if assets.size ≥ 32 && !assets.contains file then assets := ∅
              modify fun st => { st with assets := assets.insert file ⟨info.modified, sz, tag, raw⟩ }
            pure (some (raw, none, tag))
      catch _ => pure none) | return { code := 404 }
    let (bytes, fRef, tag) := hit
    body := bytes
    fileRef := fRef
    rangeable := true
    if mime.isEmpty then mime := "application/octet-stream"
    etag := tag
  else if let some packet ← field s h "packet" then node := some (s,packet)
  else if let some model ← field s h "model" then node := some (s,← textModel s model)
  else if let some data ← field s h "body" then
    if let some sliceBytes ← resolveSlice site.slices s data then
      body := sliceBytes
      rangeable := true
      if mime.isEmpty then mime := "application/octet-stream"
    else
      let t := site.types
      let codec : Store.Codec := ⟨s,t,fun i => s.put (fIndex i),s.symbol⟩
      let kind := (← s.access.singleton? data).map Prod.fst
      if kind == some t.blob then
        body ← codec.decodeBlob data
        rangeable := true
        if mime.isEmpty then mime := "application/octet-stream"
      else if !binary && (kind == some t.list || kind == some t.string || kind == some t.integer ||
          (← match kind with
             | none => pure false
             | some k => do pure ((← s.access.singleton? k).map Prod.fst == some t.named))) then
        if mime.isEmpty && kind != some t.string && kind != some t.integer then mime := "text/html; charset=utf-8"
        let html := (mime.splitOn ";").head!.trimAscii.toString.toLower == "text/html"
        let page ← if html then codec.presentation data else pure {}
        css := page.css.replace "\r\n" "\n" |>.replace "\r" "\n"
        let mut script := ""
        if !page.events.isEmpty then
          let some client ← field s h "client" | invalid
          let mut bindings := #[]
          for (ref,event,key,prevent) in page.events do
            let some program ← field s client key | invalid
            bindings := bindings.push (← codec.record #[← s.symbol ref,← s.symbol event,program,
              ← s.put (if prevent then fOne else fZero)])
          -- Serialize only the programs actually referenced by this document.
          let (_,bytes,_) ← encodeGraph s (← codec.record bindings) {}
          script := "<script type=\"module\" src=\"/graphlang-wasm.mjs\" data-gl-dom=\"" ++
            base64 bytes ++ "\"></script>"
          interactive := true
        stream := some fun styles => codec.writeBody data html page (styles ++ script)
      else
        body ← s.readByteRecord data
        rangeable := true
  let watch ← (← field s h "watch").mapM fun channel => s.named [("cron.output",channel)]
  if !binary then
    if let some (_,root) := node then body := (← s.exportRows root).toUTF8
  if mime.isEmpty then mime := "text/plain; charset=utf-8"
  return { code,mime,body,file := fileRef,rangeable,location,node,listener := (← text "format" "") == "listener",graph := (← text "format" "") == "graph",watch,stream,etag,policy,css,interactive }

private structure Exchange where
  site : Site
  host : String
  remote : String
  path : String
  query : URI.Query
  ticket : String
  allowSession : Bool
  form : Bool
  anonymous : Bool

private def Exchange.admit (x : Exchange) (bucket : String) (now : Nat) : IO Bool := do
  let key := bucket ++ "/" ++ x.remote
  x.site.state.atomically do
    let minute := now/60000
    let attempts := (← get).attempts.filter fun _ v => v.1 == minute
    let count := (attempts.getD key (minute,0)).2
    if count ≥ 10 then return false
    modify fun st => { st with attempts := attempts.insert key (minute,count+1) }
    return true

private def Exchange.verify (x : Exchange) (s : Store) (args : Nat) (payload : ByteArray)
    (revision now : Nat) : IO (Option Nat) := do
  unless x.form && payload.size ≤ 2048 do return none
  unless ← x.admit "login" now do return none
  try
    let dir := s.directoryAuth x.site.lib
    let read := fun k => do s.readSymbol (← Wasm.resolve s.access s.put args k)
    let (user,_) ← dir.login (← read "username") (← read "password")
    let admin ← field s revision "administrator"
    unless (admin == some (← s.symbol user) || (← dir.hasMembership user x.host)) &&
        (← dir.root) == revision do return none
    return some (← s.named [("user",← s.symbol user)])
  catch _ => return none

-- Publish only the returned graph state. Requests in flight retain an immutable
-- snapshot. Dropping the previous snapshot also releases retired sessions.
private def Site.publish (site : Site) (s : Store) (prior next : Nat) : IO Bool := do
  if next == prior then return true
  let snapshot ← site.store.scratch
  discard (snapshot.copyFrom s next)
  site.state.atomically do
    unless (← get).root == prior do return false
    modify fun st => {st with snapshot,root := next}
    return true

private def timeUTC (ms : Nat) : String :=
  let two := fun n : Nat => if n < 10 then "0" ++ toString n else toString n
  let n := ms / 1000
  s!"{two (n/3600%24)}:{two (n/60%60)}:{two (n%60)}"

-- Observe only metadata. Never retain the request query, body, cookie or result.
private def Exchange.note (x : Exchange) (kind : String) (code : Nat) : IO Unit := do
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  let path := (x.path.take 96).toString
  let line := s!"{timeUTC now}  {code}  {kind}  {x.host}{path}"
  x.site.state.atomically do
    modify fun st => {st with requests := (line :: st.requests).take 24}

private def Exchange.observe (x : Exchange) (s : Store) (revision stack : Nat)
    (caps : List String) : IO Nat := do
  let state ← x.site.state.atomically get
  let lib := x.site.lib
  let resolve := Wasm.resolve s.access s.put
  let directory ← resolve lib "directory"
  let publicUsers := fun scope op input => do
    let rows ← IO.mkRef ([] : List (Nat × String))
    discard <| Wasm.query s.access s.put scope op (← s.named [("scope",revision),("input",input)]) fun row => do
      let user ← resolve row "user"
      let name ← s.readSymbol (← resolve row "username")
      rows.modify ((user,name) :: ·)
      return true
    rows.get
  let users ← publicUsers directory "accounts" (← s.put fZero)
  let members ← publicUsers (← resolve directory "site") "members" (← s.named [("app",← s.symbol x.host)])
  let mut sessions := []
  let now ← IO.monoMsNow
  for (frame,id) in ← s.getRows (← resolve stack "active") do
    let info ← resolve frame "waiting"
    let host ← s.readSymbol (← resolve info "domain")
    let user ← resolve info "user"
    let name := (users.lookup user).getD "(unknown)"
    let created := (← s.readSymbol (← resolve info "created")).toNat?.getD now
    sessions := s!"{name}  {host}  {(now-created)/60000} min  {← s.readSymbol id}" :: sessions
  let domains ← IO.mkRef []
  graphCommand s lib "domain list" [] fun line => domains.modify (line :: ·)
  let mut jobs := []
  if let some schedule ← s.head (← s.symbol "cron") then
    for (mapNode,guard) in ← s.getRows schedule do
      let mut terms := []
      for (a,b) in ← s.getRows guard do
        let text := fun h => do try s.readSymbol h catch _ => pure (Store.cid h)
        terms := s!"{← text a}={← text b}" :: terms
      for (_,task) in ← s.getRows mapNode do
        let name ← match ← field s task "output" with
          | some out => do try s.readSymbol out catch _ => pure (Store.cid out)
          | none => pure (Store.cid task)
        jobs := s!"{name}  {String.intercalate " " terms}" :: jobs
  if let some tip ← s.head (← s.symbol "cron.log") then
    if let some info ← s.query? lib "state" tip then
      let stamp ← s.readSymbol (← resolve info "unixMs")
      let kind ← s.readSymbol (← resolve info "cron")
      jobs := s!"Last event  {timeUTC (stamp.toNat?.getD 0)} UTC  {kind}" :: jobs
  let programs ← (← s.getRows lib).mapM fun (_,k) => s.readSymbol k
  let lines := fun xs => s.symbol (String.intercalate "\n" xs)
  let sorted := fun xs => lines (xs.mergeSort)
  s.named [("requests",← lines state.requests),
    ("connections",← sorted (state.sockets.toList.map Prod.snd)),
    ("allSessions",← sorted sessions),("registrations",← sorted (← domains.get)),
    ("jobs",← lines jobs),("capabilities",← sorted caps),
    ("programs",← s.symbol (String.intercalate "  " programs.mergeSort)),
    ("members",← sorted (members.map Prod.snd)),("accounts",← sorted (users.map Prod.snd))]

-- Each accepted route receives one write-only update grant.
private def Exchange.update (x : Exchange) (s : Store) (value now : Nat) : IO Nat := do
  unless ← x.admit "update" now do return ← s.symbol "429"
  let bounded ← try
    discard (s.postorder value ∅ (some (5000,12000)))
    pure true
  catch _ => pure false
  unless bounded do return ← s.symbol "413"
  let dest := x.site.writeStore
  let branch ← s.named [("web.data",← s.symbol x.host),("path",← s.symbol x.path)]
  dest.updateHead s x.site.lib branch value
  x.site.watchHub.notify branch
  s.symbol "200"

private def Exchange.invoke (x : Exchange) (method : String) (payload : ByteArray)
    (incoming : Option Received := none) (event : Option Nat := none) : IO ResponseData := do
  let site := x.site
  let state ← site.state.atomically get
  -- Resolve only the nodes supplied on this stream against its private heap.
  -- The session and domain state are read again on every invocation.
  let base := match incoming with
    | none => state.snapshot
    | some packet =>
      let source := fun h => if packet.owned.contains h then packet.store else state.snapshot
      {state.snapshot with
        freeze := none
        range := fun h => (source h).range h
        loaded := some fun h key => do
          let some read := (source h).loaded | return none
          read h key}
  let s := cancellable (← base.scratch)
  let revision ← (s.directoryAuth site.lib).root
  let now ← IO.monoMsNow
  let registry ← s.head site.registry
  let modality ← s.modalityHead
  let publicKey ← s.named [("web.public",← s.symbol x.host)]
  let pageKey := (x.host,x.path)
  let eligible := method == "GET" && x.ticket.isEmpty && x.query.toRawString.isEmpty &&
    payload.isEmpty && !x.remote.isEmpty && x.anonymous
  if eligible then
    if let some page := state.pages[pageKey]? then
      if page.expires > now && registry == page.registry && modality == page.modality &&
          (← s.head publicKey) == page.published then
        site.state.atomically do
          if let some cur := (← get).pages[pageKey]? then
            modify fun st => { st with pages := st.pages.insert pageKey { cur with lastUsed := now } }
        return page.reply
  let rev ← s.symbol (Store.cid revision)
  let clockName := "clock.within"
  let checkAge := fun (cap config args : Nat) => do
    unless cap == (← s.symbol clockName) do return none
    let [ttl] ← s.access.fibre config (← s.put (fIndex 2)) | invalid
    let some seconds := (← s.readSymbol ttl).toNat? | invalid
    let some start := (← s.readSymbol (← Wasm.resolve s.access s.put args "created")).toNat? | invalid
    if start ≤ now && now < start + seconds*1000 then return some (← s.put fOne)
    return none
  let some stack ← s.query? site.lib "httpLive" (← s.named [("stack",state.root),("revision",rev)]) (some checkAge)
    | invalid
  let ticket ← s.symbol (← Store.Directory.sha256Hex x.ticket)
  let host ← s.symbol x.host
  let admin ← field s revision "administrator"
  let actor ← if x.ticket.isEmpty || admin.isNone then pure none else do
    s.query? site.lib "httpOperator" (← s.named [("stack",stack),("domain",host),
      ("administrator",admin.get!),("ticket",ticket)])
  let allow := x.allowSession && method == "POST"
  let who ← match actor with | some user => s.readSymbol user | none => pure ""
  let changes : List (String × (Store.Directory → String → String → IO Unit)) := [
    ("directory.add",fun dir name pass => do dir.grantSiteAccess who x.host (← dir.register name pass)),
    ("directory.reset",fun dir => dir.resetPassword who),
    ("directory.grant",fun dir name _ => do dir.grantSiteAccess who x.host (← dir.userByName name)),
    ("directory.revoke",fun dir name _ => do
      let user ← dir.userByName name
      if user == who then invalid
      dir.revokeApp who x.host user)]
  let password := "directory.password"
  let observe := "instance.observe"
  let runtime := s.runtimeGrants
  let updated ← IO.mkRef false
  let rejected ← IO.mkRef (none : Option Nat)
  let publicHead ← IO.mkRef (none : Option (Option Nat))
  let volatile ← IO.mkRef false
  let effect := fun cap config args => do
    -- A scoped head grant has a fixed branch and route supplied by the
    -- trusted library. A request cannot supply a branch or a store address.
    if actor.isSome then
      if let some grant ← field s site.lib "workspace" then
        if (← field s grant "path") == some (← s.symbol x.path) &&
            (← field s grant "grant") == some config then
          if cap == (← s.symbol "socket.attach") || cap == (← s.symbol "socket.request") then
            unless allow && x.form && (← rejected.get).isNone && !(← updated.get) do return none
            let resolve := Wasm.resolve s.access s.put args
            let topic ← resolve "topic"
            let nowSec ← seconds
            if cap == (← s.symbol "socket.attach") then
              let code := Store.hex (← IO.getRandomBytes 32)
              let fingerprint ← Store.digestHex code.toUTF8
              let wake ← Std.Channel.new (α := Unit)
              let p : Listener := {host := x.host, path := x.path, expires := nowSec + 300, fingerprint, wake}
              site.ports.atomically do
                let live := (← get).filter fun _ v => v.expires > nowSec
                if live.size ≥ 128 && !live.contains topic then invalid
                set (live.insert topic p)
              return some (← s.named [("code",← s.symbol code)])
            let some value ← field s args "message" | invalid
            unless ← s.transferable value do return some (← s.put fZero)
            let fields ← (← s.getRows value).mapM fun (v,k) => do
              return (← s.readSymbol k, Lean.Json.str (← s.readSymbol v))
            let some reply ← requestPort site.ports topic fields | return some (← s.put fZero)
            return some (← s.named [("value",← s.symbol reply)])
          unless cap == (← s.symbol "head.read") || cap == (← s.symbol "head.compareExchange") do return none
          let some branch ← field s grant "branch" | invalid
          let prior ← s.head branch
          let token ← s.symbol (prior.map Store.cid |>.getD "new")
          if cap == (← s.symbol "head.read") then
            return some (← s.named [("current",prior.getD (← s.put fZero)),("version",token)])
          unless allow && x.form && (← rejected.get).isNone && !(← updated.get) do return none
          updated.set true
          let no ← s.put fZero
          unless (← field s args "version") == some token do return some no
          let some next ← field s args "next" | invalid
          let dest := site.writeStore
          discard (dest.copyFrom s branch)
          discard (dest.copyFrom s next)
          let ok ← dest.compareExchange branch prior next
          if ok then site.watchHub.notify branch
          return some (← s.put (if ok then fOne else fZero))
    if cap == (← s.symbol "ephemeral.read") then
      return ← readSliceWindow site.slices s args
    if cap == (← s.symbol "head.read") then
      let published ← match ← publicHead.get with
        | some value => pure value
        | none => s.head publicKey
      publicHead.set (some published)
      return some (← s.named [("current",published.getD (← s.put fZero))])
    if cap == (← s.symbol "url.form") then
      if method == "POST" && !x.form then
        rejected.set (some 415)
        return none
      let raw ← try s.readByteRecord args catch _ => do
        rejected.set (some 400)
        return none
      if raw.size > 4096 then
        rejected.set (some 413)
        return none
      let some fields ← formFields s.access s.put raw | do
        rejected.set (some 400)
        return none
      return some fields
    if cap == (← s.symbol "head.update") then
      unless method == "POST" || (method == "BINARY" && incoming.isSome) do return none
      if (← rejected.get).isSome || (← updated.get) then return none
      updated.set true
      return some (← x.update s args now)
    if cap == (← s.symbol password) && allow then return ← x.verify s args payload revision now
    if cap == (← s.symbol clockName) then return ← checkAge cap config args
    for (key,run) in runtime do
      if cap == (← s.symbol key) then
        volatile.set true
        return some (← run args)
    if actor.isNone then return none
    if cap == (← s.symbol observe) then
      return some (← x.observe s revision stack ([clockName,password,observe,"head.read","url.form","head.update"] ++ changes.map Prod.fst ++ runtime.map Prod.fst))
    unless allow && x.form && payload.size ≤ 4096 do return none
    for (key,change) in changes do
      if cap == (← s.symbol key) then
        let ok ← try
          let read := fun k => do s.readSymbol (← Wasm.resolve s.access s.put args k)
          let name ← read "username"
          let secret ← read "password"
          stageDirectory (some revision) fun dir =>
            change dir name secret
          pure true
        catch _ => pure false
        return some (← record s.access s.put [← s.put (if ok then fOne else fZero)])
    return none
  let raw := Store.hex (← IO.getRandomBytes 32)
  let digest := fun value => do s.symbol (← Store.Directory.sha256Hex value)
  let sliceId ← if incoming.isNone && !payload.isEmpty then site.slices.put payload else pure none
  if incoming.isNone && payload.size > 65535 && sliceId.isNone then
    return { code := 413 }
  try
    let z ← s.put fZero
    let sliceRef ← match sliceId with
      | some id => sliceNode s id payload.size
      | none => pure z
    let body ← match incoming with
      | some packet => pure packet.root
      | none =>
        if payload.size > 65535 then pure sliceRef
        else byteRecord s.access s.put payload
    let input ← s.named [("domains",registry.getD (← s.put fZero)),
      ("domain",← s.symbol x.host),("method",← s.symbol method),("path",← s.symbol x.path),
      ("query",← s.symbol x.query.toRawString),("body",body),("slice",sliceRef),("event",event.getD z),
      ("operator",← s.put (if actor.isSome then fOne else fZero)),("stack",stack),("ticket",ticket),("fresh",← digest raw),
      ("revision",rev),("now",← s.symbol (toString now))]
    let program ← Wasm.resolve s.access s.put site.lib "http"
    let result ← IO.mkRef none
    discard <| serve s.access s.put (← s.putRows [(input,program)]) (fun event => do
      if let [v] ← s.access.fibre event (← s.put fZero) then result.set (some v)
      return false) (fun msg => throw (IO.userError msg)) (some effect) (pool := some s.scheduler)
    if let some code ← rejected.get then
      if incoming.isSome then return {code := 200, node := some (s,← s.symbol (toString code))}
      return {code}
    let some v ← result.get | return { code := 404, body := "Not found".toUTF8 }
    let answer ← Wasm.resolve s.access s.put v "reply"
    -- Check before formatting HTML, headers, client programs, or socket data.
    unless ← s.transferable answer do return {code := 403}
    let reply ← response site x.host s answer incoming.isSome
    let some next ← field s v "after" | do
      discard (site.publish s state.root stack)
      -- Retain only the public representation, never the invocation's scratch store.
      if eligible && reply.code == 200 && reply.etag.isEmpty && reply.node.isNone &&
          reply.watch.isNone && reply.file.isNone && !(← volatile.get) && (← field s answer "cache") == some (← s.symbol "public") then
        let mut body := reply.body
        if let some write := reply.stream then
          let bytes ← IO.mkRef ByteArray.empty
          write reply.styleTag fun part => bytes.modify fun acc =>
            if acc.size > 1048576 then acc else acc ++ part.extract 0 (1048577 - acc.size)
          body ← bytes.get
        if body.size ≤ 1048576 then
          let published ← match ← publicHead.get with
            | some value => pure value
            | none => s.head publicKey
          let etag := "\"" ++ (← Store.digestHex body) ++ "\""
          let page := {reply with stream := none,body,etag,shared := true,rangeable := true}
          site.state.atomically do
            let mut pages := (← get).pages.filter fun _ old => old.expires > now
            if pages.size ≥ 16 && !pages.contains pageKey then
              let mut oldestKey : Option (String × String) := none
              let mut oldestTime : Nat := now + 1
              for (k, v) in pages do
                if v.lastUsed < oldestTime then
                  oldestTime := v.lastUsed
                  oldestKey := some k
              if let some k := oldestKey then pages := pages.erase k
            modify fun st => {st with pages := pages.insert pageKey ⟨registry,published,modality,now+30000,now,page⟩}
          return page
      return reply
    unless allow do return {code := 403}
    let some age := (← s.readSymbol (← Wasm.resolve s.access s.put v "age")).toNat? | invalid
    unless ← site.publish s state.root next do return {code := 409}
    return {reply with cookie := s!"gl_session={if age == 0 then "" else raw}; Max-Age={age}"}
  finally
    if let some id := sliceId then site.slices.release id

private def sendFileRange (socket : Client) (file : System.FilePath) (start stop : Nat) : IO Unit := do
  let fd ← IO.FS.Handle.mk file .read
  let mut pos := start
  while pos < stop do
    let step := min 65536 (stop - pos)
    let chunk ← preadSlice fd pos.toUInt64 step.toUInt64
    (socket.send chunk).block
    pos := pos + step

private def respond (socket : Client) (r : ResponseData) (headOnly := false) (validator := "")
    (keepAlive := false) (rangeHeader := "") (ifRange := "") : IO Bool := do
  unless 200 ≤ r.code && r.code ≤ 599 do invalid
  let cached := r.code == 200 && !r.etag.isEmpty && (validator.splitOn ",").any fun raw =>
    let tag := raw.trimAscii.toString
    tag == "*" || tag == r.etag || tag == "W/" ++ r.etag
  let totalLen := match r.file with | some (_, sz) => sz | none => r.body.size
  let rangeAllowed := !cached && r.code == 200 && r.rangeable && r.stream.isNone && !rangeHeader.isEmpty &&
    (ifRange.isEmpty || (!r.etag.isEmpty && ifRange.trimAscii.toString == r.etag))
  let parsedRange := if rangeAllowed then parseByteRange rangeHeader totalLen else none
  let code := if cached then 304 else match parsedRange with
    | some (.error ()) => 416
    | some (.ok _) => 206
    | none => r.code
  let reason := ((Status.ofCode none code.toUInt16).map Status.reasonPhrase).getD ""
  let mut h := s!"HTTP/1.1 {code} {reason}\r\nContent-Type: {r.mime}\r\n"
  if r.rangeable && r.stream.isNone then h := h ++ "Accept-Ranges: bytes\r\n"
  if code == 416 then
    h := h ++ s!"Content-Range: bytes */{totalLen}\r\nContent-Length: 0\r\n"
  else if !cached then
    match parsedRange with
    | some (.ok (s, e)) =>
      h := h ++ s!"Content-Range: bytes {s}-{e}/{totalLen}\r\nContent-Length: {e - s + 1}\r\n"
    | _ =>
      h := h ++ (if r.stream.isSome then "Transfer-Encoding: chunked\r\n" else s!"Content-Length: {totalLen}\r\n")
  if !r.location.isEmpty then h := h ++ "Location: " ++ r.location ++ "\r\n"
  if !r.cookie.isEmpty then h := h ++ "Set-Cookie: " ++ r.cookie ++ "; Path=/; HttpOnly; SameSite=Strict\r\n"
  if r.etag.isEmpty || !r.cookie.isEmpty then h := h ++ "Cache-Control: no-store\r\n"
  else if r.shared then h := h ++ "Cache-Control: public, no-cache\r\nVary: Cookie, Authorization\r\nETag: " ++ r.etag ++ "\r\n"
  else h := h ++ "Cache-Control: private, no-cache\r\nETag: " ++ r.etag ++ "\r\n"
  let hash ← if r.css.isEmpty then pure "" else do
    let some digest := Store.bytesOf? (← Store.digestHex r.css.toUTF8) | invalid
    pure (" 'sha256-" ++ base64 digest ++ "'")
  let policy := if !r.policy.isEmpty then r.policy else
    "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'" ++ hash ++
    "; img-src 'self'; font-src 'self'; connect-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'"
  let conn := if keepAlive then "keep-alive" else "close"
  h := h ++ "X-Content-Type-Options: nosniff\r\nReferrer-Policy: same-origin\r\nContent-Security-Policy: " ++ policy ++ s!"\r\nConnection: {conn}\r\n\r\n"
  if cached || headOnly || code == 416 then
    (socket.send h.toUTF8).block
    return keepAlive
  if let some (filePath, sz) := r.file then
    let (start, stop) := match parsedRange with
      | some (.ok (s, e)) => (s, e + 1)
      | _ => (0, sz)
    (socket.send h.toUTF8).block
    try
      sendFileRange socket filePath start stop
      return keepAlive
    catch _ => return false
  let some write := r.stream | do
    let slice := match parsedRange with
      | some (.ok (s, e)) => r.body.extract s (e + 1)
      | _ => r.body
    (socket.sendAll #[h.toUTF8, slice]).block
    return keepAlive
  -- Hold headers until the first successful write. After a partial failure,
  -- close without the terminating chunk so clients detect a truncated body.
  let started ← IO.mkRef false
  let beginBody := do
    unless ← started.get do
      started.set true
      (socket.send h.toUTF8).block
  try
    write r.styleTag fun bytes => do
      if bytes.isEmpty then return
      beginBody
      let size := String.ofList (Nat.toDigits 16 bytes.size)
      (socket.sendAll #[(size ++ "\r\n").toUTF8,bytes,"\r\n".toUTF8]).block
    beginBody
    (socket.send "0\r\n\r\n".toUTF8).block
    return keepAlive
  catch _ =>
    unless ← started.get do
      (socket.send "HTTP/1.1 500 Internal Server Error\r\nConnection: close\r\nContent-Length: 0\r\n\r\n".toUTF8).block
    return false

private structure Delivery where
  packet : Received
  dict : Dictionary
  event : Option Nat
  flags : Nat
  data : ByteArray
  pos : Nat := 0

private structure GraphStream where
  prior : Option Received := none
  dict : Dictionary := {}
  event : Option Nat := none
  buffer : ByteArray := .empty
  reset : Bool := false
  pending : Bool := false
  job : Option (Task (Except IO.Error Delivery)) := none
  sending : Option Delivery := none
  waiting : Bool := false

-- The socket loop alone owns the table and writes frames. A stream has
-- one delivery credit, replenished after the receiver consumes its root.
-- Worker jobs signal `wake` immediately on completion and completed payloads
-- flush all chunks in one pass without artificial 1 ms sleep ticks.
private def graphWebSocket (x : Exchange) (input : Input) (grant : ResponseData) : IO Unit := do
  let streams ← IO.mkRef (∅ : Std.HashMap Nat GraphStream)
  let high ← IO.mkRef 0
  let wake ← Std.Channel.new (α := Unit)
  let watchDirty ← IO.mkRef false
  let unsub ← match grant.watch with
    | some key => x.site.watchHub.subscribe key watchDirty wake
    | none => pure (pure ())
  -- A cancelled evaluation still occupies a worker until it actually exits.
  let draining ← IO.mkRef ([] : List (Task (Except IO.Error Delivery)))
  let run := fun (kind : String) (data : ByteArray) => do
    if kind != "BINARY" then return false
    let pos ← IO.mkRef 0
    let id ← getVar data pos
    let flags ← getVar data pos
    let size ← getVar data pos
    let start ← pos.get
    if id == 0 || size > chunkSize || start + size != data.size then return false
    let table ← streams.get
    let st := table.getD id {}
    if flags == 5 && size == 0 then
      if let some job := st.job then
        IO.cancel job
        draining.modify (job :: ·)
      streams.set (table.erase id)
      return true
    if flags == 4 && size == 0 && st.waiting then
      streams.set (table.insert id {st with waiting := false})
      if grant.watch.isSome then watchDirty.set true
      return true
    if flags%8 != 1 || flags ≥ 32 || size == 0 || st.pending ||
        st.buffer.size + size > wireLimit || (flags ≥ 16 && !st.buffer.isEmpty) then return false
    unless table.contains id do
      let jobs ← (← draining.get).filterM fun job => return !(← IO.hasFinished job)
      draining.set jobs
      if id ≤ (← high.get) || table.size + jobs.length ≥ 8 then return false
      high.set id
    streams.set (table.insert id {st with
      buffer := st.buffer ++ data.extract start data.size,
      reset := st.reset || flags ≥ 16, pending := flags%16 == 1})
    return true
  let nextPoll ← IO.mkRef 0
  let pump : IO Nat := do
    let now ← IO.monoMsNow
    let table ← streams.get
    let timedPoll := now ≥ (← nextPoll.get)
    if timedPoll then nextPoll.set (now+500)
    let triggered ← watchDirty.swap false
    let poll := triggered || timedPoll
    let event ← match grant.watch with
      | some key => if poll || table.toList.any (fun p => p.2.pending) then x.site.store.head key else pure none
      | none => pure none
    for (id,initial) in table do
      let mut st := initial
      if st.waiting then continue
      if let some job := st.job then
        unless ← IO.hasFinished job do continue
        match job.get with
        | .error _ =>
          sendChunk input.socket id 6
          streams.modify (·.erase id)
          continue
        | .ok d =>
          st := {st with
            job := none, prior := some d.packet, dict := d.dict,
            event := d.event, sending := some d}
      if let some d := st.sending then
        -- Flush all chunks of the completed delivery immediately instead of
        -- sleeping 1 ms per 16 KiB chunk.
        let mut cur := d
        repeat
          let stop := min (cur.pos + chunkSize) cur.data.size
          let more := stop < cur.data.size
          sendChunk input.socket id (cur.flags + (if more then 8 else 0)) (cur.data.extract cur.pos stop)
          if !more then break
          cur := {cur with pos := stop, flags := cur.flags%8}
        st := {st with waiting := true, sending := none}
      else if st.pending || (poll && st.prior.isSome && event != st.event) then
        let job ← IO.asTask (prio := .dedicated) do
          try
            let packet ← if st.pending then
                receiveGraph x.site.store (if st.reset then none else st.prior) st.buffer
              else do
                let current ← x.invoke "UPGRADE" .empty
                unless current.code == 101 && current.graph && current.watch == grant.watch do invalid
                let some packet := st.prior | invalid
                pure packet
            let method := if st.pending then "BINARY" else "CHANGE"
            let reply ← x.invoke method .empty (some packet) event
            if st.pending then x.note method reply.code
            unless reply.code == 200 do invalid
            let some (s,root) := reply.node | invalid
            let (dict,data,reset) ← encodeGraph s root st.dict
            let flags := (if st.pending then 2 else 3) + (if reset then 16 else 0)
            return {packet,dict,event,flags,data : Delivery}
          finally
            discard <| wake.trySend ()
        st := {st with job := some job, pending := false, reset := false, buffer := .empty}
      streams.modify (·.insert id st)
    return if grant.watch.isSome then 500 else 30000
  try websocket input run (some pump) (some wake)
  finally
    unsub
    for (_,st) in ← streams.get do
      if let some job := st.job then IO.cancel job

private def connection (site : Site) (socket : Client) (onUpgrade : IO Bool := pure true) : IO Unit := do
  let input : Input := ⟨socket,← IO.mkRef .empty⟩
  let (peerRemote, peerLoopback) := match ← socket.getPeerName with
    | .v4 source => (toString source.addr, source.addr.octets[0] == 127)
    | .v6 source => (toString source.addr, toString source.addr == "::1")
  let trustedProxy := site.trustProxy && site.localOnly && peerLoopback
  let mut served := 0
  repeat
    let some (head,headers) ← input.headers? (if served == 0 then 30000 else 15000) | return
    let .originForm path _ := head.uri | invalid
    let authority := (← header headers "host").toLower
    let host ← domainName authority
    let forwardedHttps := trustedProxy && (headerLast headers "x-forwarded-proto").trimAscii.toString.toLower == "https"
    let remote := if trustedProxy then (forwardedClient headers).getD peerRemote else peerRemote
    let origin := (← header headers "origin").toLower
    let same := if forwardedHttps then origin == "https://" ++ authority
      else origin == "http://" ++ authority || origin == "https://" ++ authority
    if !origin.isEmpty && !same then
      discard (respond socket {code := 403})
      return
    if headers.any (fun h => h.1 == "transfer-encoding" || h.1 == "expect") then invalid
    let length ← header headers "content-length"
    let some size := if length.isEmpty then some 0 else length.toNat? | invalid
    if size > site.maxBody then
      discard (respond socket {code := 413})
      return
    let cookie ← header headers "cookie"
    let tickets := (cookie.splitOn ";").filterMap fun value =>
      let v := value.trimAscii.toString
      if v.startsWith "gl_session=" then some (v.drop 11).toString else none
    let ticket := if let [v] := tickets then v else ""
    let mime := ((← header headers "content-type").splitOn ";").head!.trimAscii.toString.toLower
    let form := mime == "application/x-www-form-urlencoded"
    if form && size > 4096 then
      discard (respond socket {code := 413})
      return
    let x : Exchange := ⟨site,host,remote,toString path,head.uri.query,ticket,
      same && site.localOnly,form,cookie.isEmpty && (← header headers "authorization").isEmpty⟩
    let method := toString head.method
    if !(← header headers "upgrade").isEmpty then
      unless method == "GET" && size == 0 && head.version == .v11 &&
        (← header headers "upgrade").toLower == "websocket" &&
        ((← header headers "connection").toLower.splitOn ",").any (fun k => k.trimAscii == "upgrade") &&
        (← header headers "sec-websocket-version") == "13" do invalid
      let accept ← handshake (← header headers "sec-websocket-key")
      let result ← x.invoke "UPGRADE" .empty
      unless result.code == 101 do
        x.note "UPGRADE" result.code
        discard (respond socket result)
        return
      unless ← onUpgrade do
        x.note "UPGRADE" 503
        discard (respond socket {code := 503})
        return
      let binding ← if result.listener then
          connectPort site.ports host x.path (← header headers "authorization")
        else pure none
      if result.listener && binding.isNone then
        x.note "UPGRADE" 403
        discard (respond socket {code := 403})
        return
      x.note "UPGRADE" 101
      try
        (socket.send ("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" ++
        "Sec-WebSocket-Accept: " ++ accept ++ "\r\n\r\n").toUTF8).block
      catch e =>
        if let some (topic,session) := binding then disconnectPort site.ports topic session
        throw e
      let id ← site.state.atomically do
        let id := (← get).sequence
        modify fun st => {st with sequence := id+1, sockets := st.sockets.insert id s!"{host}{x.path}"}
        return id
      try
        if let some (topic,session) := binding then servePort site.ports topic session input
        else if result.graph then graphWebSocket x input result
        else
          let run := fun kind data => do
            let reply ← x.invoke kind data
            x.note kind reply.code
            if reply.code != 200 || (kind == "TEXT" && (String.fromUTF8? reply.body).isNone) then return false
            frame socket (if kind == "TEXT" then 1 else 2) reply.body
            return true
          websocket input run none
      catch _ => return
      finally
        if let some (topic,session) := binding then disconnectPort site.ports topic session
        site.state.atomically do modify fun st => {st with sockets := st.sockets.erase id}
      return
    else
      if ["TEXT","BINARY","UPGRADE","CHANGE"].contains method then invalid
      let connHeader := (← header headers "connection").toLower
      let wantKeepAlive := head.version == .v11 && served < 63 &&
        !(connHeader.splitOn ",").any (fun k => k.trimAscii == "close")
      let result ← x.invoke (if method == "HEAD" then "GET" else method) (← input.take size)
      x.note method result.code
      let secure := (origin.startsWith "https://" || forwardedHttps) && !result.cookie.isEmpty
      let rangeHdr := if method == "GET" then headerLast headers "range" else ""
      let ifRangeHdr := if method == "GET" then headerLast headers "if-range" else ""
      let keep ← respond socket (if secure then {result with cookie := result.cookie ++ "; Secure"} else result)
        (method == "HEAD") (← if method == "GET" || method == "HEAD" then header headers "if-none-match" else pure "")
        wantKeepAlive rangeHdr ifRangeHdr
      served := served + 1
      unless keep do return

private def openSite (localOnly : Bool) : IO Site := do
  let (base,lib) ← Store.default.withLibrary
  let writeStore := Store.directory ".graphlang" true
  let mut root ← IO.appPath
  for _ in [:5] do root := root.parent.getD root
  let assets := (← IO.getEnv "GRAPHLANG_WEB_DIST").map System.FilePath.mk
  let state ← Std.Mutex.new ({snapshot := base, root := ← base.put fZero} : ServerState)
  let resolve := Wasm.resolve base.access base.put
  let registry ← resolve (← resolve lib "domainRegistry") "branch"
  let publicDir := (← IO.getEnv "GRAPHLANG_PUBLIC").map System.FilePath.mk
  let trustProxy := localOnly && ((← IO.getEnv "GRAPHLANG_TRUST_PROXY") == some "1")
  let maxBody := match (← IO.getEnv "GRAPHLANG_MAX_BODY").bind String.toNat? with
    | some n => min (max n 65535) 67108864
    | none => 16777216
  return ⟨base,writeStore,lib,registry,← Std.Mutex.new ∅,state,← SlicePool.new,← WatchHub.new,
    localOnly,trustProxy,maxBody,assets.getD (root / "wasm" / "dist"),publicDir,
    ← base.constructors lib base.symbol⟩

def exportSite (authority : String) (dest : System.FilePath) (paths : List String) : IO Unit := do
  let host ← domainName authority.toLower
  let site ← openSite false
  if paths.isEmpty then throw (IO.userError "specify the public paths to build")
  IO.FS.createDir dest
  for path in paths do
    let some target := RequestTarget.parse? path | invalid
    let file := if path.endsWith "/" then path ++ "index.html" else path
    let parts ← components file
    let x : Exchange := ⟨site,host,"",path,target.query,"",false,false,false⟩
    let reply ← x.invoke "GET" .empty
    unless reply.code == 200 && reply.cookie.isEmpty && reply.node.isNone do
      throw (IO.userError s!"cannot export {path} (HTTP {reply.code})")
    let out := parts.foldl (fun p part => p / part) dest
    let html := (reply.mime.splitOn ";").head!.trimAscii.toString.toLower == "text/html"
    let out := if html && !parts.getLast!.contains "." then out / "index.html" else out
    if ← out.pathExists then throw (IO.userError s!"duplicate output {file}")
    if let some dir := out.parent then IO.FS.createDirAll dir
    let mut styles := ""
    if !reply.css.isEmpty then
      let name := "gl-" ++ (← Store.digestHex reply.css.toUTF8) ++ ".css"
      let css := dest / name
      if ← css.pathExists then
        unless (← IO.FS.readFile css) == reply.css do invalid
      else IO.FS.writeFile css reply.css
      styles := "<link rel=\"stylesheet\" href=\"/" ++ name ++ "\">"
    if reply.interactive then
      for name in ["graphlang.wasm","graphlang-wasm.mjs"] do
        let file := dest / name
        let data ← IO.FS.readBinFile (site.assets / name)
        if ← file.pathExists then
          unless (← IO.FS.readBinFile file) == data do invalid
        else IO.FS.writeBinFile file data
    IO.FS.withFile out .write fun handle => do
      if let some write := reply.stream then write styles handle.write
      else if let some (srcFile, sz) := reply.file then
        let fd ← IO.FS.Handle.mk srcFile .read
        let mut pos := 0
        while pos < sz do
          let step := min 65536 (sz - pos)
          handle.write (← preadSlice fd pos.toUInt64 step.toUInt64)
          pos := pos + step
      else handle.write reply.body

def listen (host port : String) : IO Unit := do
  let addr ← endpoint host port
  let site ← openSite (addr.addr.octets[0] == 127)
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 addr)
  server.listen 64
  let _worker ← IO.asTask (cron Store.default site.watchHub.notify) .dedicated
  IO.println s!"HTTP {← server.getSockName}"
  (← IO.getStdout).flush
  -- Separate short-lived HTTP request slots (64) from long-lived WebSockets (512)
  -- so open WebSockets cannot starve new HTTP visitors.
  let counts ← Std.Mutex.new (0, 0) -- (activeHttp, activeWs)
  let slotFreed ← Std.Channel.new (α := Unit)
  repeat
    let canAccept ← counts.atomically do
      let (http, ws) ← get
      if http < 64 then
        set (http + 1, ws)
        return true
      return false
    unless canAccept do
      discard <| slotFreed.sync.recv
      continue
    let socket ← server.accept.block
    let _ ← IO.asTask (prio := .dedicated) do
      let upgraded ← IO.mkRef false
      let onUpgrade : IO Bool := do
        let ok ← counts.atomically do
          let (http, ws) ← get
          if ws ≥ 512 then return false
          set (http - 1, ws + 1)
          return true
        if ok then
          upgraded.set true
          discard <| slotFreed.trySend ()
        return ok
      try
        connection site socket onUpgrade
      catch _ =>
        try discard (respond socket { code := 400 }) catch _ => pure ()
      finally
        try socket.shutdown.block catch _ => pure ()
        let wasWs ← upgraded.get
        counts.atomically do
          let (http, ws) ← get
          if wasWs then set (http, ws - 1)
          else set (http - 1, ws)
        unless wasWs do discard <| slotFreed.trySend ()

end Web

-- Register and bootstrap the instance administrator in one directory CAS.
private def createSuperuser : IO Unit := do
  let name := "admin-" ++ Store.hex (← IO.getRandomBytes 6)
  let password := Store.hex (← IO.getRandomBytes 24)
  IO.FS.withFile ".env" .writeNew fun file => do
    try
      IO.setAccessRights ".env" {user := {read := true,write := true}}
      stageDirectory none fun directory => do
        let owner ← directory.register name password
        directory.bootstrapAdmin owner
        file.putStr s!"GRAPHLANG_ADMIN_USER={name}\nGRAPHLANG_ADMIN_PASSWORD={password}\n"
        file.flush
    catch err =>
      IO.FS.removeFile ".env"
      throw err
  IO.println "Created the instance administrator. Credentials saved to .env"

private def datagrams : List String → IO Unit
  | ["--udp",host,port,name] => udp host port name
  | ["--udp",host,port,name,"--link",addr,p] => do udp host port name (some (← endpoint addr p))
  | _ => throw (IO.userError "expected --udp IPv4 port program [--link IPv4 port]")

def main (args : List String) : IO Unit := do
  match args with
  | ["--create-superuser"] => createSuperuser
  | "--export-site" :: host :: dest :: paths => Web.exportSite host dest paths
  | "--udp" :: _ => datagrams args
  | ["--http",host,port] => Web.listen host port
  | "--http" :: host :: port :: rest => do
    let tcp ← IO.asTask (Web.listen host port) .dedicated
    let packet ← IO.asTask (datagrams rest) .dedicated
    IO.ofExcept (← IO.waitAny [tcp,packet])
  | [] =>
    match ← IO.getEnv "GRAPHLANG_POSTGRES" with
    | none | some "0" => serveStore Store.default true
    | some "1" => Store.withPostgres (serveStore · true)
    | _ => throw (IO.userError "expected GRAPHLANG_POSTGRES=0 or 1")
  | ["--snapshot",root] =>
    let h ← Store.readSnapshot root
    IO.println ((h.map Store.cid).getD "-")
  | ["--snapshot",root,old,next] =>
    let s := Store.directory (System.FilePath.mk root / ".graphlang")
    let expected ← if old == "-" then pure none else some <$> s.resolveAddress old
    IO.println (if ← Store.writeSnapshot root expected (← s.resolveAddress next) then "+" else "-")
  | ["--postgres"] => Store.withPostgres (serveStore · false)
  | ["--batch",path] =>
    serveStore (← (Store.directory path true).interning) false
    Store.flushPack path
  | ["--store",path] => serveStore (Store.directory path) false
  | _ => throw (IO.userError "usage: graphlang [--http IPv4 port] [--udp IPv4 port program [--link IPv4 port]] | --export-site host new-dir paths... | --create-superuser | --store directory | --postgres | --snapshot root [old new]")
