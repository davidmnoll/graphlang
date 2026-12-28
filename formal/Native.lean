import Graphlang
import GraphlangWasm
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
  { s with range := fun root lo hi => do
    let next ← s.range root lo hi
    return do
      if ← IO.checkCanceled then throw (IO.userError "query cancelled")
      next }

private def request (s : Store) (library : IO Nat) (line : String) (emit : String → IO Unit) : IO Unit := do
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
      (fun answer => do send answer; return true)
  | ["group",term,"sync",path] =>
    let lib ← library
    let peer ← (Store.directory path).scratch
    let some remote ← installStdlib peer.putRows | throw (IO.userError "invalid peer stdlib")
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
    unless op == "run" || op == "first" do throw (IO.userError "unknown operation")
    discard (serve s.access s.put (← address h) (fun v => do send v; return op == "run")
      (fun msg => throw (IO.userError msg)))
  | _ => throw (IO.userError "invalid request")

/-- A schedule is an ordinary guarded projection. The clock supplies UTC
    columns and literal keys denote themselves. Projecting a column onto
    a task yields (occurrence, task), shared by all polling processes. -/
private def cron (s : Store) : IO Unit := do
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
      library ← installStdlib s.putRows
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
      let some arg ← s.head (← binding "source") | throw (IO.userError "missing input branch")
      -- Only the projected input is visible to the callable, so changing
      -- an unselected field cannot affect this proof.
      let input ← match ← field job "dependencies" with
        | none => pure arg
        | some plan => do
          let (some rows,_) ← (← s.access.projection plan) (s.access.fibre arg) []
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
        let (due,_) ← (← s.access.projection schedule) read []
        for (slot,job) in due.getD [] do
          if ← IO.checkCanceled then break
          let fields := [(job,← key "task"),(slot,← key "slot")]
          if (← s.head (← s.addressRows fields)).isSome then continue
          if library.isNone then library ← installStdlib s.putRows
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
    let some lib ← installStdlib store.putRows | throw (IO.userError "invalid stdlib")
    installed.set (some lib)
    return lib
  let worker ← if schedule then some <$> IO.asTask (cron store) .dedicated else pure none
  let input ← IO.getStdin
  let out ← IO.getStdout
  let output ← Std.Mutex.new ()
  let write : String → IO Unit := fun msg => output.atomically do
    out.putStrLn msg
    out.flush
  let run := fun (tag line : String) => do
    let emit := fun msg => write (tag ++ msg)
    try request store library line emit
    catch e => emit ("error " ++ e.toString.replace "\n" " ")
    emit "."
  -- A tag multiplexes independent streams. Mutations retain stdin order.
  let mut jobs : List (String × Task (Except IO.Error Unit)) := []
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let command := line.trimAscii.toString
    if command.startsWith "@" then
      let tag := (command.takeWhile (· != ' ')).toString
      let body := (command.drop (tag.length + 1)).toString
      jobs ← jobs.filterM fun (_,t) => do return !(← IO.hasFinished t)
      if body == "cancel" then
        if let some t := jobs.lookup tag then IO.cancel t
      else if jobs.any (·.1 == tag) then
        write ("error duplicate active query tag " ++ tag)
      else if body.startsWith "query " || body.startsWith "run " || body.startsWith "first " then
        jobs := (tag,← IO.asTask (run (tag ++ " ") body)) :: jobs
      else
        run (tag ++ " ") ""
    else run "" command
  for (_,t) in jobs do IO.ofExcept t.get
  if let some task := worker then
    IO.cancel task
    IO.ofExcept task.get

def main (args : List String) : IO Unit := do
  match args with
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
    serveStore (Store.directory path true) false
    Store.flushPack path
  | ["--store",path] => serveStore (Store.directory path) false
  | _ => throw (IO.userError "usage: graphlang [--store directory | --postgres | --snapshot root [old new]]")
