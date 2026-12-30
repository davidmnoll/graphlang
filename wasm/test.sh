#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
node tests/test_wasm.mjs --http
node tests/test_wasm.mjs --parallel
node tests/test_wasm.mjs
"${WASMTIME_PYTHON:-python3}" - <<'PY'
import configparser, os, shutil, subprocess, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

exe = Path('../formal/.lake/build/bin/graphlang').resolve()
with tempfile.TemporaryDirectory() as cwd:
    tmp = Path(cwd)
    # Exercise the native library directly, including when no peer or JS host exists.
    probe = tmp/'Imports.lean'
    probe.write_text('''import Graphlang
open Graphlang Fos.Core.Finite Mesh.Canon
local instance : Ord FNode := ⟨cmp⟩
def checkSearch : IO Unit := do
  let a : Stdlib.Access Id FNode (List (Nat × FNode × FNode)) := {
    openRows := fun n key => (enumRows 0 (fRows n)).filter fun (_,_,k) => key.all (· == k)
    next := fun cur => match cur with | [] => none | h :: t => some (h,t)
    make := fun rows => canon (ofFRows rows)
    hit := Stdlib.Access.lookup }
  let grammar := ofFRows ([fZero,fOne,scopeKey,scopeNode fZero,scopeNode fOne].map (fZero,·))
  let program := FNode.row grammar fZero
  let rows := [(fZero,fZero),(fOne,fZero),(fZero,fOne),(fOne,fOne)]
  let nodes := (rows.foldl (fun prev p => prev ++ prev.map (p :: ·)) [[]]).map (canon ∘ ofFRows)
  let mut total := 0
  for e in nodes do
    for x in nodes do
      let actual : List TraceOut := a.search id program e x
        (fun w next => w :: next ()) (fun _ => []) (fun _ => [])
      let mut expected := stepResults e x
      for w in actual do
        unless expected.contains w do throw (IO.userError "unexpected derivation")
        expected := expected.erase w
      unless expected.isEmpty do throw (IO.userError "lost derivation")
      total := total + actual.length
  IO.println s!"Passed {nodes.length ^ 2} five-rule comparisons ({total} derivations with hit traces)"

def checkIndexes (base : Store) : IO Unit := do
  let custom := {base with addressRows := fun _ => pure 12345}
  let view ← custom.scratch
  assert! (← view.putRows [(1,2)]) == 12345
  let s ← base.scratch
  let high := 2^240
  let rows := (List.range 1024).map fun i => (1024-i,high + (i % 257)*17)
  let h ← s.putRows (rows.reverse ++ rows)
  assert! h == (← base.addressRows rows)
  let ordered ← s.getRows h
  assert! ordered.length == 1024
  -- Probe below, between and above keys before and after radix promotion.
  for _ in [:2] do
    for i in [:520] do
      let key := high + (i/2)*17 + i%2
      assert! (← s.access.fibre h key) == Stdlib.Access.lookup ordered key
  let next ← s.range h 0 (2^256)
  for (v,k) in ordered, i in [:ordered.length] do
    assert! (← next) == some (i,v,k)
  assert! (← next).isNone
  -- Interleaved guards share a clause, preserving first occurrence and
  -- mapping order. A failed guard must not open the mapping behind it.
  let a := {s.access with loaded := some fun n _ => do
    match n with
    | 0 => return some [(11,1),(12,2),(13,1),(14,3)]
    | 1 | 2 => return some []
    | 3 => return some [(1,2)]
    | 14 => throw (IO.userError "unguarded read")
    | _ => return some [(n,n)]}
  let (out,_) ← (← a.projection 0) (fun k => pure [k]) ∅
  assert! out == some [(12,12),(13,13),(11,11)]
  IO.println "Passed staged radix ranges and exact guard grouping"

def checkDelegation (s : Store) (lib : Nat) (root : System.FilePath) : IO Unit := do
  let get := Wasm.resolve s.access s.put
  let scope ← get lib "delegation"
  let branch ← s.symbol "delegation-test"
  let device := fun name => do
    let path := root / (name : String)
    discard <| IO.Process.run {cmd := "openssl", args := #["genpkey","-algorithm","ED25519","-out",path.toString]}
    s.signatures lib (some path)
  let (b,signB) ← device "b.pem"
  let (c,signC) ← device "c.pem"
  let (_,verify) ← s.signatures lib
  let verifyKey ← get (← get (← get lib "group") "replica") "verify"
  let source := fun op args => do
    let (view,head) ← s.headGrant branch true
    let some result ← view.query? scope op args (some fun cap config input => do
      if cap == verifyKey then return ← verify view cap config input
      for (key,run) in view.runtimeGrants do
        if cap == (← view.symbol key) then return some (← run input)
      head cap config input) | throw (IO.userError "no result")
    return result
  let empty ← s.putRows []
  let mode ← get (← get lib "modality") "linear"
  let first ← source "issue" (← s.named [("holder",b),("resource",branch),("modality",mode),("value",empty)])
  let rev ← get first "revision"
  let request ← s.named [("grant",← get first "root"),("revision",rev),("holder",c)]
  let some cert ← s.query? scope "delegate" request (some (signB s)) | throw (IO.userError "no grant")
  let value ← s.symbol "accepted"
  let args ← s.named [("grant",← get cert "grant"),("revision",rev),("value",value)]
  let some signed ← s.query? scope "authorize" args (some (signC s)) | throw (IO.userError "no signature")
  let proof ← s.named [("message",← get signed "message"),("signature",← get signed "signature"),("proof",cert)]
  let result ← source "redeem" proof
  assert! (← get result "value") == value && (← get result "active") == empty
  assert! (← source "redeem" proof) == empty
  assert! (← s.head branch) == some result
  IO.println "Passed native direct delegation and replay rejection"
  let roles ← get (← get lib "group") "roles"
  let run := fun scope op args => do
    let some value ← s.query? scope op (← s.named args) | throw (IO.userError "missing role result")
    return value
  let name ← s.symbol "editor"
  let group ← s.symbol "project"
  let member ← s.named [("user",← s.symbol "alice"),("client",← s.symbol "desktop")]
  let slot ← run roles "term" [("group",group),("name",name),("author",b)]
  let assignment ← run roles "key" [("name",name),("author",b)]
  let template ← run roles "template" [("resource",branch),("modality",mode)]
  let head ← run lib "commit" [("state",← s.putRows [(template,assignment)])]
  let resolve := fun author => do
    let roster ← s.named [("keys",← s.putRows [(member,author)])]
    let snapshot ← s.named [("root",roster),("group",group),("head",head)]
    run roles "resolve" [("slot",slot),("snapshot",snapshot)]
  assert! (← get (← resolve b) "member") == member
  assert! (← resolve c) == empty
  IO.println "Passed native group role assignment and roster removal"

def checkPortLarge (s copy copyB : Store) (url token : String) (roleNode branch persisted lib : Nat)
    (host path : String) (casHandler readHandler bigMount : Nat) : IO Nat := do
  -- Build a >131k-edge / >8 MiB frontier graph (exceeds single-packet Wire.encodeGraph limits).
  let mut keys : Array Nat := #[]
  let mut vals : Array Nat := #[]
  for j in [:200] do
    keys := keys.push (← copy.symbol s!"k-{j}")
    vals := vals.push (← copy.symbol s!"v-{j}")
  let mut bigRows : List (Nat × Nat) := []
  for i in [:700] do
    let mut itemRows : List (Nat × Nat) := []
    for j in [:190] do
      let v := vals[(i + j * 3) % vals.size]!
      itemRows := (v, keys[j]!) :: itemRows
    let item ← copy.putRows ((← copy.symbol s!"p-{i}", keys[190]!) :: itemRows)
    bigRows := (item, ← copy.symbol s!"post-{i}") :: bigRows
  let bigRoot ← copy.putRows bigRows
  -- Confirm `bigRoot` truly exceeds single-packet `Wire.encodeGraph` (1 MiB / 131k edges).
  let tooBigForOne ← try
    discard (Store.Wire.encodeGraph copy bigRoot {})
    pure false
  catch _ => pure true
  assert! tooBigForOne
  -- 1. Chunked >1 MiB upload (`0x00 0x01`/`0x00 0x02`) + >1 MiB Merkle frontier reply (`0x00 0x03`/`0x04`/`0x05`).
  assert! (← copy.submit url token roleNode (some persisted) bigRoot (known := none)) == bigRoot
  assert! (← s.head branch) == some bigRoot
  -- 2. Fresh copyB pulls the >1 MiB graph via readHandler (Merkle frontier pull).
  let bigReadMount ← s.mountPort lib host path roleNode branch readHandler (some bigMount)
  let pulled ← copyB.submit url token roleNode none (← copyB.put fZero)
  assert! (← Wasm.resolve copyB.access copyB.put pulled "content") == bigRoot
  -- 3. Edit 1 post out of 400 in copyB and delta-push with `known := some bigRoot`.
  let editMount ← s.mountPort lib host path roleNode branch casHandler (some bigReadMount)
  let post0Key ← copyB.symbol "post-0"
  let editedPost ← copyB.named [("k-0", ← copyB.symbol "edited-single-post")]
  let editedRows := (editedPost, post0Key) :: (← copyB.getRows bigRoot).filter (·.2 != post0Key)
  let editedRoot ← copyB.putRows editedRows
  assert! (← copyB.submit url token roleNode (some bigRoot) editedRoot (known := some bigRoot)) == editedRoot
  assert! (← s.head branch) == some editedRoot
  -- 4. Delta push whose `known` base is NOT on the server triggers `0x00 0x06` missing-CID backfill automatically!
  let _ := editMount
  let localOnlyBase ← copyB.named [("unseen", ← copyB.symbol "only-on-client-b")]
  let withUnseen ← copyB.named [("base", localOnlyBase), ("extra", ← copyB.symbol "second-edit")]
  assert! (← copyB.submit url token roleNode (some editedRoot) withUnseen (known := some localOnlyBase)) == withUnseen
  assert! (← s.head branch) == some withUnseen
  return withUnseen

def checkPort (root : System.FilePath) : IO Unit := do
  let host := "127.0.0.1"
  let path := "/publish"
  let dir := root / "port"
  IO.FS.createDirAll dir
  let s := Store.directory (dir / ".graphlang") true
  let lib ← s.ensureLibrary
  let get := Wasm.resolve s.access s.put
  let auth := s.directoryAuth lib
  let owner ← auth.register "alice" "alice scratch password"
  let other ← auth.register "bob" "bob scratch password"
  let outsider ← auth.register "carol" "carol scratch password"
  auth.createApp owner host "Site"
  auth.grantApp owner host other
  auth.grantApp owner host outsider
  let alice ← auth.addClient owner "copy" (some host)
  let bob ← auth.addClient other "copy" (some host)
  let carol ← auth.addClient outsider "copy" (some host)
  let group ← s.symbol "editors"
  let name ← s.symbol "publish"
  let branch ← s.symbol "articles"
  let memberA ← s.named [("user",← s.symbol owner),("client",← s.symbol "copy")]
  let memberB ← s.named [("user",← s.symbol other),("client",← s.symbol "copy")]
  let team ← s.deviceGroup lib group (some (root / "b.pem"))
  let (authorB, _) ← s.signatures lib (some (root / "c.pem"))
  let grpMod ← get lib "group"
  let roles ← get grpMod "roles"
  let run := fun scope name args => do
    let some value ← s.query? scope name (← s.named args) | throw (IO.userError "missing graph result")
    return value
  -- Mount ONCE per `(group, roleName)` (not per member/author!).
  let roleNode ← run roles "role" [("group",group),("name",name)]
  let keyA ← run roles "key" [("name",name),("author",team.author)]
  let keyB ← run roles "key" [("name",name),("author",authorB)]
  let mode ← get (← get lib "modality") "linear"
  let template ← run roles "template" [("modality",mode),("resource",branch),("thread",← s.symbol path)]
  discard <| team.create memberA (← s.putRows [(template,keyA)])
  -- Switch to 1-of-N owner consensus so owner can add/kick editors unilaterally.
  let snap0 ← team.read
  discard <| team.consensus snap0 (← get grpMod "anyApproval")
  let t ← get lib "template"
  let z ← s.put fZero
  let input ← run t "input" [("key",← s.symbol "input")]
  let expIn ← run t "input" [("key",← s.symbol "expected")]
  let verIn ← run t "input" [("key",← s.symbol "version")]
  let curIn ← run t "input" [("key",← s.symbol "current")]
  -- On-graph strict CAS check (`expected == version` via idempotent `stdlib.bind`).
  let scopeVer ← run t "field" [("key",z),("value",verIn),("base",← get t "empty")]
  let bindExp ← run t "field" [("key",z),("value",expIn),("base",← get t "empty")]
  let bindArgs ← run t "record" [("fields",← s.named [("scope",scopeVer),("binding",bindExp)])]
  let checkEq ← run t "call" [("fn",← get lib "bind"),("args",bindArgs)]
  let casHandler ← run t "record" [("fields",← s.named [("next",input),("reply",input),("checked",checkEq)])]
  let mount ← s.mountPort lib host path roleNode branch casHandler
  let copy := Store.directory (root / "client") true
  let copyB := Store.directory (root / "client-b") true
  discard (copy.copyFrom s roleNode)
  discard (copyB.copyFrom s roleNode)
  let content ← copy.named [("post",← copy.symbol "only the copy has this")]
  let exe := (← IO.currentDir) / ".lake/build/bin/graphlang"
  let server ← IO.Process.spawn {cmd := exe.toString, args := #["--http",host,"0"],cwd := some dir,stdout := .piped}
  try
    let line ← server.stdout.getLine
    unless line.startsWith "HTTP " do throw (IO.userError "HTTP listener failed")
    let url := "http://" ++ (line.drop 5).toString.trimAscii.toString ++ path
    let send := fun (st : Store) token expected payload => st.submit url token roleNode expected payload
    let refuse := fun (st : Store) token expected payload code => do
      let failed ← try
        discard (send st token expected payload)
        pure false
      catch e => pure (e.toString.contains ("HTTP " ++ code))
      unless failed do throw (IO.userError ("expected " ++ code))
    -- Bob does not hold the role yet; Carol never holds it.
    refuse copy bob.token none content "403"
    refuse copy carol.token none content "403"
    assert! (← s.head branch).isNone
    assert! (← send copy alice.token none content) == content
    assert! (← s.head branch) == some content
    -- Stale expected head rejected on-graph via `stdlib.bind` guard -> HTTP 409.
    refuse copy alice.token none content "409"
    assert! (← send copy alice.token (some content) content) == content
    -- Invite Bob and grant him the publish role in the group (ZERO extra mountPort calls!).
    let snap1 ← team.read
    discard <| team.invite snap1 memberB authorB
    let snap2 ← team.read
    discard <| team.propose snap2 (← s.putRows [(template,keyA),(template,keyB)])
    let fromBob ← copyB.named [("post",← copyB.symbol "written by bob")]
    discard (copyB.copyFrom s content)
    assert! (← send copyB bob.token (some content) fromBob) == fromBob
    assert! (← s.head branch) == some fromBob
    -- Kick Bob from the group: immediately refused while Alice still publishes.
    let snap3 ← team.read
    discard <| team.kick snap3 authorB
    refuse copyB bob.token (some fromBob) fromBob "403"
    discard (copy.copyFrom s fromBob)
    assert! (← send copy alice.token (some fromBob) content) == content
    let guarded ← s.publisher (← s.putRows [(roleNode,branch)]) (some content) [(branch,none)]
    assert! !(← guarded branch roleNode)
    -- On-graph read handler works with `expected = none` even after head has moved!
    let readPayload ← run t "record" [("fields",← s.named [("content",curIn),("version",verIn)])]
    let readHandler ← run t "record" [("fields",← s.named [("reply",readPayload)])]
    let mount2 ← s.mountPort lib host path roleNode branch readHandler (some mount)
    let readAns ← copyB.submit url alice.token roleNode none (← copyB.put fZero)
    assert! (← Wasm.resolve copyB.access copyB.put readAns "content") == content
    assert! (← copyB.readSymbol (← Wasm.resolve copyB.access copyB.put readAns "version")) == Store.cid content
    assert! (← s.head branch) == some content
    -- Server-owned `modality.private` scopes persist in `next` while blocked in `reply`.
    let modScope ← get lib "modality"
    let privMode ← get modScope "private"
    let sessMode ← get modScope "session"
    let formsPriv ← run modScope "annotate" [("value",← s.named [("lead",← s.symbol "secret")]),("mode",privMode)]
    let nextWithPriv ← run t "record" [("fields",← s.named [("post",input),("forms",← run t "literal" [("value",formsPriv)])])]
    let privHandler ← run t "record" [("fields",← s.named [("next",nextWithPriv),("reply",input)])]
    let mount3 ← s.mountPort lib host path roleNode branch privHandler (some mount2)
    let pubPost ← copy.symbol "published post"
    assert! (← copy.submit url alice.token roleNode (some content) pubPost) == pubPost
    let some persisted ← s.head branch | throw (IO.userError "missing published head")
    assert! (← Wasm.resolve s.access s.put persisted "forms") == formsPriv
    -- Returning a `modality.private` node in `reply` is rejected (HTTP 403).
    let leakHandler ← run t "record" [("fields",← s.named [("reply",← run t "literal" [("value",formsPriv)])])]
    let mount4 ← s.mountPort lib host path roleNode branch leakHandler (some mount3)
    refuse copy alice.token (some persisted) content "403"
    -- Persisting a `modality.session` node in `next` is rejected (HTTP 403).
    let sessVal ← run modScope "annotate" [("value",← s.symbol "ephemeral"),("mode",sessMode)]
    let sessHandler ← run t "record" [("fields",← s.named [("next",← run t "literal" [("value",sessVal)]),("reply",input)])]
    let mount5 ← s.mountPort lib host path roleNode branch sessHandler (some mount4)
    refuse copy alice.token (some persisted) content "403"
    assert! (← s.head branch) == some persisted
    -- Client refuses to transmit a `modality.private` input before sending.
    let copyLib ← copy.ensureLibrary
    let copyMod ← Wasm.resolve copy.access copy.put copyLib "modality"
    let copyPrivMode ← Wasm.resolve copy.access copy.put copyMod "private"
    let copyPriv ← copy.query? copyMod "annotate"
      (← copy.named [("value",← copy.symbol "local secret"),("mode",copyPrivMode)])
    let blocked ← try
      discard (copy.submit url alice.token roleNode (some persisted) copyPriv.get!)
      pure false
    catch e => pure (e.toString.contains "private graph")
    assert! blocked
    -- Large (>1 MiB) chunked push, Merkle frontier pull, delta-only push, and missing-CID backfill.
    let bigMount ← s.mountPort lib host path roleNode branch casHandler (some mount5)
    let bigRoot ← checkPortLarge s copy copyB url alice.token roleNode branch persisted lib host path casHandler readHandler bigMount
    -- Revoke Alice's app membership: refused with HTTP 403.
    auth.revokeApp owner host owner
    refuse copy alice.token (some bigRoot) content "403"
    assert! (← s.head branch) == some bigRoot
    IO.println "Passed native role-level mount, multi-member invite/kick, on-graph expected/read, private persist, and >1 MiB frontier sync"
  finally
    server.kill
    discard server.wait

def checkInputs (s : Store) (lib : Nat) : IO Unit := do
  let tx ← Wasm.resolve s.access s.put lib "transaction"
  let strings ← Wasm.resolve s.access s.put lib "string"
  let ty ← Wasm.resolve s.access s.put strings "type"
  let data ← Wasm.resolve s.access s.put lib "data"
  let key ← s.symbol "title"
  let empty ← s.putRows []
  let types ← s.putRows [(ty,key)]
  let missing := fun values => do
    let args ← s.putRows [(types,← s.symbol "types"), (values,← s.symbol "values")]
    s.query? tx "missing" args
  assert! (← missing empty) == some (← s.putRows [(empty,key)])
  let some title ← s.query? data "string" (← s.putRows [(← s.symbol "Post",← s.symbol "value")])
    | throw (IO.userError "missing typed title")
  assert! (← missing (← s.putRows [(title,key)])) == some empty
  IO.println "Passed native typed transaction requirements"

def checkRelative (src dest next : Store) (lib title live : Nat) (path root : System.FilePath) : IO Unit := do
  let some remoteLib ← installStdlib src.putRows | throw (IO.userError "missing source library")
  let nested ← src.importNode remoteLib "scl" (.inl "section") (some "remote")
  assert! ← dest.compareExchange (← dest.symbol "section") none title
  let outer ← dest.importNode lib "scl" (.inr nested)
  let scopedKey ← dest.importKey lib "scl" (some "remote")
  let scopedCatalog ← dest.putRows [(← dest.symbol path.toString,← dest.symbol "scl"),
    (← dest.symbol (root / "dmn").toString,scopedKey)]
  let relative ← dest.withImports lib scopedCatalog
  assert! (← relative.readSymbol outer) == "title"
  assert! (← relative.readSymbol live) == "two"
  let hidden ← try discard (next.readSymbol outer); pure false catch _ => pure true
  assert! hidden
  IO.println "Passed nested imports with distinct bindings of the same alias"

def checkComputed (src dest : Store) (lenses index source ref new catalog empty lib : Nat)
    (make : String → List (String × Nat) → IO Nat) : IO Unit := do
  let some remoteLens ← src.query? lenses "field" (← src.putRows [(index,← src.symbol "key")])
    | throw (IO.userError "missing remote lens")
  let lensRef ← dest.importNode lib "scl" (.inr remoteLens)
  let getter ← make "input" [("key",← dest.symbol "get")]
  let select ← make "call" [("fn",getter),("args",← make "literal" [("value",lensRef)])]
  let params ← make "field" [("base",empty),("key",source),("value",← make "literal" [("value",ref)])]
  let query ← make "apply" [("fn",select),("args",params)]
  let book ← dest.putRows [(query,← dest.symbol "select")]
  let linked ← dest.withImports lib catalog
  assert! (← linked.query? book "select" index) == some new
  IO.println "Passed computed getter from a remote lens on an imported document"

def checkCaching (dest : Store) (inputs title source lib catalog : Nat) : IO Unit := do
  let probes ← IO.mkRef 0
  let counted := {dest with range := fun h lo hi => do
    if h == inputs then probes.modify (·+1)
    dest.range h lo hi}
  let cached ← counted.withImports lib catalog
  assert! (← cached.getRows inputs) == [(title,title)]
  let once ← probes.get
  assert! once == 1
  assert! (← cached.resolveNode inputs) == inputs
  assert! (← cached.getRows inputs) == [(title,title)]
  assert! (← probes.get) == once
  for _ in [:2] do
    assert! (← cached.access.fibre inputs title) == [title]
    assert! (← cached.access.fibre inputs source).isEmpty
  assert! (← probes.get) == once + 2
  let many ← dest.putRows [(source,title),(title,title)]
  discard (← cached.range many 0 (2^256))
  for _ in [:2] do
    assert! (← cached.getRows many).length == 2
    assert! (← cached.access.fibre many title).length == 2

def checkPrivacy (src dest : Store) (lib title source catalog image imageRef : Nat) : IO Unit := do
  let ephemeral ← dest.scratch
  let secret ← ephemeral.symbol "session-only"
  let child ← ephemeral.named [("field",secret),("modality",← ephemeral.put fZero)]
  let parent ← ephemeral.named [("child",child)]
  let protectedView ← ephemeral.confine lib parent
  assert! !(← protectedView.transferable child)
  assert! !(← protectedView.transferable secret)
  assert! ← protectedView.transferable (← ephemeral.named [("field",source)])
  let narrowed ← protectedView.confine lib title
  let mixed ← narrowed.named [("hidden",secret),("visible",source)]
  assert! (← narrowed.readSymbol secret) == "session-only"
  assert! !(← narrowed.transferable mixed)
  assert! !(← narrowed.transferable title)
  assert! ← narrowed.transferable source
  assert! ← protectedView.transferable title
  let refused ← try discard (src.copyFrom narrowed mixed); pure false catch _ => pure true
  assert! refused
  let isolated ← dest.withImports lib catalog fun _ => src.confine lib image
  let hiddenImage ← try discard (isolated.resolveNode imageRef); pure false catch _ => pure true
  assert! hiddenImage
  IO.println "Passed session restrictions on exports, copies and imports"

def checkBuild (root : System.FilePath) (lib : Nat) : IO Unit := do
  let buildDir := root / "build"
  let disk := Store.directory buildDir true
  let hashes ← IO.mkRef 0
  let counted := {disk with addressRows := fun rows => do
    hashes.modify (·+1)
    disk.addressRows rows}
  let (stage,library) ← counted.withLibrary
  assert! library == lib
  assert! (← hashes.get) == 0
  let rootRows ← stage.getRows lib
  assert! !rootRows.isEmpty && (← hashes.get) == 1
  assert! (← stage.getRows lib) == rootRows && (← hashes.get) == 1
  let a := rootRows.head!
  let b := rootRows[1]!
  let pair ← stage.putRows [a,b]
  let once ← hashes.get
  assert! (← stage.putRows [b,a,b]) == pair && (← hashes.get) == once
  let templates ← Wasm.resolve stage.access stage.put library "template"
  let literal := fun text => do
    let args ← stage.named [("value",← stage.symbol text)]
    let some fn ← stage.query? templates "literal" args | throw (IO.userError "literal")
    return fn
  let fields ← stage.named [("title",← literal "First"),("body",← literal "Second")]
  let some program ← stage.query? templates "record" (← stage.named [("fields",fields)])
    | throw (IO.userError "record")
  assert! !(← buildDir.pathExists)
  assert! (← disk.copyFrom stage program) == program
  let size := (← (buildDir / "graph.pack").metadata).byteSize
  discard (disk.copyFrom stage program)
  assert! (← (buildDir / "graph.pack").metadata).byteSize == size
  let fresh ← (Store.directory buildDir true).scratch
  let some result ← fresh.query? (← fresh.named [("page",program)]) "page" (← fresh.putRows [])
    | throw (IO.userError "missing page")
  assert! result == (← fresh.named [("title",← fresh.symbol "First"),("body",← fresh.symbol "Second")])
  IO.println "Passed staged construction, selective publication and durable replay"

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.head!
  let path := root / "scl"
  let src := Store.directory path true
  let dest := Store.directory (root / "dmn") true
  let lib ← dest.ensureLibrary
  let reopened := {dest with putRows := fun _ => throw (IO.userError "reinstalled library")}
  assert! (← reopened.ensureLibrary) == lib
  checkBuild root lib
  checkSearch
  checkIndexes dest
  checkInputs dest lib
  checkDelegation dest lib root
  checkPort root
  let catalog ← dest.putRows [(← dest.symbol path.toString, ← dest.symbol "scl")]
  let live ← dest.importNode lib "scl" (.inl "section")
  let post ← dest.putRows [(live,← dest.symbol "slot")]
  let opens ← IO.mkRef 0
  let view ← dest.withImports lib catalog fun location => do
    opens.modify (·+1)
    return Store.directory location
  let [item] ← view.access.fibre post (← view.symbol "slot") | throw (IO.userError "missing slot")
  assert! item == live && (← opens.get) == 0
  assert! !(← path.pathExists)
  let head ← src.symbol "section"
  let old ← src.symbol "one"
  let new ← src.symbol "two"
  assert! ← src.compareExchange head none old
  let pin ← dest.importNode lib "scl" (.inr old)
  assert! (← view.readSymbol item) == "one"
  assert! ← src.compareExchange head (some old) new
  assert! (← view.readSymbol item) == "one"
  assert! (← opens.get) == 1
  let next ← dest.withImports lib catalog
  assert! (← next.readSymbol item) == "two"
  assert! (← next.readSymbol pin) == "one"
  assert! (← next.resolveNode live) == new
  assert! (← next.resolveNode pin) == old
  let state ← src.putRows [(new,← src.putRows [])]
  let ref ← dest.importNode lib "scl" (.inr state)
  let results ← IO.mkRef #[]
  discard <| Wasm.query next.access next.put lib "value" ref (fun v => do
    results.modify (·.push v)
    return true)
  assert! (← results.get) == #[new]
  let lenses ← Wasm.resolve next.access next.put lib "lens"
  let index ← next.putRows []
  let some field ← next.query? lenses "field" (← next.putRows [(index,← next.symbol "key")])
    | throw (IO.userError "missing field lens")
  let source ← next.symbol "source"
  assert! (← next.query? field "get" (← next.putRows [(ref,source)])) == some new
  let edit ← next.putRows [(ref,source),(old,← next.symbol "value")]
  let some changed ← next.query? field "put" edit | throw (IO.userError "lens write failed")
  assert! (← next.getRows changed) == [(old,index)]
  assert! (← src.getRows state) == [(new,index)]
  IO.println "Passed lens read and immutable edit through an imported value"
  let templates ← Wasm.resolve dest.access dest.put lib "template"
  let make := fun op (fields : List (String × Nat)) => do
    let input ← dest.putRows (← fields.mapM fun (k,v) => do pure (v,← dest.symbol k))
    let some result ← dest.query? templates op input | throw (IO.userError "template failed")
    pure result
  let title ← dest.symbol "title"
  let header ← make "input" [("key",title)]
  let body ← make "literal" [("value",live)]
  let empty ← Wasm.resolve dest.access dest.put templates "empty"
  let start ← make "field" [("base",empty),("key",title),("value",header)]
  let page ← make "field" [("base",start),("key",source),("value",body)]
  let pages ← dest.putRows [(page,← dest.symbol "page")]
  let inputs ← dest.putRows [(title,title)]
  for (reader,expected) in [(view,old),(next,new)] do
    let some result ← reader.query? pages "page" inputs | throw (IO.userError "missing page")
    assert! (← reader.access.fibre result title) == [title]
    let [link] ← reader.access.fibre result source | throw (IO.userError "missing body")
    assert! (← reader.resolveNode link) == expected
  IO.println "Passed parameterized templates over two imported snapshots"
  checkCaching dest inputs title source lib catalog
  let denied ← dest.withImports lib (← dest.putRows [])
  let rejected ← try discard (denied.readSymbol live); pure false catch _ => pure true
  assert! rejected
  let loop ← dest.importNode lib "local" (.inl "self")
  assert! ← dest.compareExchange (← dest.symbol "self") none loop
  let here ← dest.putRows [(← dest.symbol (root / "dmn").toString,← dest.symbol "local")]
  let cyclic ← dest.withImports lib here
  let defaults ← dest.putRows [(source,title)]
  let fragment ← dest.putRows [(header,← dest.symbol "body"),(defaults,← dest.symbol "frontmatter")]
  let sectionRef ← dest.importNode lib "local" (.inr fragment)
  let callSite := fun params => do
    let arg ← dest.putRows [(sectionRef,← dest.symbol "block"),(params,← dest.symbol "params")]
    cyclic.query? templates "include" arg
  assert! (← callSite index) == some source
  assert! (← callSite inputs) == some title
  assert! (← callSite index) == some source
  let author ← dest.symbol "author"
  let required ← make "input" [("key",author)]
  let incomplete ← dest.putRows [(required,← dest.symbol "body"),(defaults,← dest.symbol "frontmatter")]
  let child ← dest.importNode lib "local" (.inr incomplete)
  let given ← dest.putRows [(child,← dest.symbol "block"),(inputs,← dest.symbol "params")]
  let reported ← IO.mkRef #[]
  let answer ← cyclic.query? templates "include" given (onMissing := some fun h => reported.modify (·.push h))
  assert! answer.isNone
  assert! (← reported.get) == #[author]
  IO.println "Passed pinned template defaults and a missing key inside an import"
  let failed ← try discard (cyclic.getRows loop); pure false catch e => pure (e.toString.contains "cyclic import")
  assert! failed
  let missing ← dest.importNode lib "scl" (.inl "missing")
  let absent ← try discard (next.getRows missing); pure false catch _ => pure true
  assert! absent
  let types ← dest.constructors lib dest.symbol
  let q ← dest.scratch
  let c : Store.Codec := ⟨q,types,fun i => q.put (fIndex i),q.symbol⟩
  let formats ← Wasm.resolve q.access q.put lib "formats"
  for (name,before,after) in [
      ("markdown","# First *λ*","# Second *λ*"),
      ("html","<p title='{{title}}'>First</p>","<p title='{{title}}'>Second</p>"),
      ("yaml","title: 'First' # kept","title: 'Second' # kept")] do
    let scope ← Wasm.resolve q.access q.put formats name
    let run := fun op fields => do
      let some h ← q.query? scope op (← q.named fields) | throw (IO.userError s!"{name}.{op}")
      pure h
    let source ← c.encode (.str before)
    let target ← c.encode (.str after)
    let tree ← run "get" [("source",source)]
    let edit ← run "get" [("source",target)]
    assert! (← run "put" [("source",source),("value",tree)]) == source
    assert! (← run "put" [("source",source),("value",edit)]) == target
    let fresh ← run "create" [("value",tree)]
    assert! (← run "get" [("source",fresh)]) == tree
  IO.println "Passed standalone Markdown, YAML and HTML lenses"
  let lists ← Wasm.resolve q.access q.put lib "list"
  let strings ← Wasm.resolve q.access q.put lib "string"
  let xs := Array.replicate (types.layout.width+1) title
  let long ← c.encode (.seq xs)
  let bundle ← c.encode (.seq #[long,← c.encode (.seq #[source])])
  assert! (← q.query? lists "flatten" bundle) == some (← c.encode (.seq (xs.push source)))
  let raw := String.ofList (List.replicate (types.layout.width-1) 'x')
  let parts ← c.encode (.seq #[← c.encode (.str raw),← c.encode (.str "λ")])
  let some payload ← q.query? strings "concat" parts | throw (IO.userError "missing concat")
  assert! payload == (← c.encode (.str (raw ++ "λ")))
  IO.println "Passed page boundary CIDs for typed lists and UTF-8"
  checkRelative src dest next lib title live path root
  checkComputed src dest lenses index source ref new catalog empty lib make
  let mut indices := #[]
  for _ in [:types.blobLayout.width] do
    indices := indices.push (← src.putRows (if indices.isEmpty then [] else [(indices[0]!,indices.back!)]))
  let codec : Store.Codec := ⟨src,types,fun i => pure indices[i]!,src.symbol⟩
  discard <| src.symbol "blob"
  discard <| src.symbol "pages"
  discard <| src.symbol "height"
  let bytes := ByteArray.mk (Array.range (types.blobLayout.width+1) |>.map Nat.toUInt8)
  let tiny := {codec with types := {types with blobLayout := {types.blobLayout with width := 3}}}
  for n in [0,1,3,4,9,10,28] do
    let sample := bytes.extract 0 n
    assert! (← tiny.decodeBlob (← tiny.encodeBlob sample)) == sample
  let image ← codec.encodeBlob bytes
  let imageRef ← dest.importNode lib "scl" (.inr image)
  assert! (← {codec with store := next}.decodeBlob imageRef) == bytes
  checkPrivacy src dest lib title source catalog image imageRef
  IO.println "Passed lazy imports, live snapshots, pinned CIDs, missing grants and binary pages"
''')
    libs = Path('../formal/.lake/build/lib').resolve()
    suffix = 'dylib' if os.uname().sysname == 'Darwin' else 'so'
    flags = [f'--load-dynlib={libs}/libgraphlang_{stem}.{suffix}' for stem in ('io','Graphlang')]
    subprocess.run(['lake','env','lean',*flags,'--run',probe,tmp],cwd='../formal',check=True)
    store = tmp/'.graphlang'
    deviceKey = tmp/'test-device.pem'
    subprocess.run(['openssl','genpkey','-algorithm','Ed25519','-out',deviceKey],check=True)
    cli = subprocess.Popen([exe],cwd=cwd,text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
        env={**os.environ,'GRAPHLANG_DEVICE_KEY':str(deviceKey)})
    def raw(*args):
        print(*args,file=cli.stdin,flush=True)
        out = []
        for line in cli.stdout:
            if line == '.\n': return out
            out.append(line.strip())
        raise AssertionError(('CLI exited',args))
    def run(*args):
        out = raw(*args)
        assert not any(l.startswith('error ') for l in out), (args,out)
        return out
    def single(*args):
        [x] = run(*args)
        return x
    def make(*rows):
        return single('make',*(w for row in rows for w in row))
    def rows(h):
        return [tuple(p.split()) for p in run('rows',h)]
    tag = Path('../formal/data.version').read_text().strip()+'-'
    def number(h):
        assert h.startswith(tag) and len(h)==len(tag)+78
        return int(h[len(tag):])
    z = make()
    assert raw('rows',z[len(tag):])[0].startswith('error')
    assert raw('make',z,'FOREIGN-'+z[len(tag):])[0].startswith('error')
    u = make((z,z))
    ix = [z,u]
    def index(n):
        while len(ix)<=n: ix.append(make((z,ix[-1])))
        return ix[n]
    def record(*values):
        return make(*[(v,index(i)) for i,v in enumerate(values)])
    def at(h,n):
        return single('lookup',h,index(n))
    from functools import cache
    @cache
    def symbol(name): return single('symbol',name)
    def named(**fields): return make(*[(v,symbol(k)) for k,v in fields.items()])
    def app(name,h): return single('apply',lib,name,h)
    def result(name,h): return at(single('run',app(name,h)),0)
    assert single('put','-;0:0')==u
    assert raw('put','-;0:9')[0].startswith('error')
    assert raw('rows','../lock')[0].startswith('error')
    assert raw('prefix',u,'nothex')[0].startswith('error')
    assert raw('make',z)[0].startswith('error')
    root = make((u,z),(z,u))
    assert make((z,u),(u,z),(z,u))==root
    assert single('put',single('get',root))==root
    assert raw('rows',str(2**256))[0].startswith('error')
    config = configparser.ConfigParser()
    config.read('../formal/stdlib.conf')
    lib = single('stdlib')
    assert lib==config['stdlib']['bootstrap']
    # The same slot is shadowed by an inner frame. The left node refers
    # to both declarations, so neither a missing nor an ambiguous argument fits.
    def pair(a,b): return make((a,b))
    slot,ty = symbol('user'),symbol('identity')
    alice,bob = symbol('alice'),symbol('bob')
    def frame(args,outer=z,t=ty): return pair(pair(pair(t,slot),args),outer)
    outer = frame(pair(alice,slot))
    here,there = pair(z,slot),pair(u,slot)
    left = make((ty,here),(ty,there))
    bound = make((bob,here),(alice,there))
    clause = pair(left,pair(root,bound))
    def contextual(env):
        return app('instantiate',named(scope=pair(clause,slot),term=slot,context=env))
    scopedHit = contextual(frame(pair(bob,slot),outer))
    assert at(at(single('run',scopedHit),0),0)==root
    ambiguous = contextual(frame(make((alice,slot),(bob,slot)),outer))
    assert not run('run',ambiguous)
    for env in [outer,frame(z,outer),frame(pair(alice,slot),outer),frame(pair(bob,slot),outer,u)]:
        assert not run('run',contextual(env))
    print('Passed contextual binding, shadowing, declaration and uniqueness checks',flush=True)
    def scoped(scope,op,arg):
        return single('apply',single('resolve',lib,scope),op,arg)
    branchKey = symbol('test.reference')
    v1 = single('publishVersion',branchKey,named(state=z))
    v2 = single('publishVersion',branchKey,named(state=u,previous=v1))
    details = named(previous=v2,base=v1,state=root,author=root,message=z)
    v3 = single('publishVersion',branchKey,details)
    assert at(single('run',scoped('reference','details',v3)),0)==details
    assert run('publishVersion',branchKey,details)==[]
    assert single('head',branchKey)==v3
    # The CLI and JS open the same journal. Verify the native ballot in
    # WebCrypto, then replay it on an independent WASM replica.
    term = symbol('native-team')
    def group(op,node=z): return single('group',term,op,node)
    author = group('author')
    member = named(user=alice,client=bob)
    assert group('create',named(member=member,author=author,state=z)) == term
    snap = group('read')
    proposal = named(root=single('resolve',snap,'root'),head=single('resolve',snap,'head'),state=alice)
    change = group('propose',proposal)
    assert raw('group',term,'propose',proposal)[0].startswith('error')
    [(envelope,candidate)] = rows(group('evidence'))
    assert change == candidate
    subprocess.run(['node','--input-type=module','-',store,tmp/'independent',term,snap,envelope,alice,deviceKey],
      input='''import {load} from './dist/graphlang-wasm.mjs'
import assert from 'node:assert/strict'
import {readFile} from 'node:fs/promises'
import {createPrivateKey,createPublicKey} from 'node:crypto'
const [path,other,id,snapshot,envelope,state,pem] = process.argv.slice(2)
const a = await load({name:path}), b = await load({name:other})
try {
  const replica = await b.lookup(await b.lookup(b.stdlib,'group'),'replica')
  const {verify} = await b.signatures()
  const root = await a.lookup(snapshot,'root')
  const here = await a.lookup(snapshot,'here')
  await b.adopt(a,id)
  const board = await b.mount(id,replica,{root:await b.adopt(a,root),here:await b.adopt(a,here)},{handlers:verify})
  await board.local('record',await b.adopt(a,envelope))
  const heads = []
  for (const g of [a,b]) await g.depend(id,async v=>{heads.push(await g.lookup(v.root,'head'))},{live:false})
  assert.equal(heads.length,2)
  assert.equal(heads[0],heads[1])
  assert.equal((await b.call('state',heads[1])).cid,state)
  board.close()
  const sk = createPrivateKey(await readFile(pem))
  const key = {
    privateKey:await crypto.subtle.importKey('pkcs8',sk.export({format:'der',type:'pkcs8'}),'Ed25519',false,['sign']),
    publicKey:await crypto.subtle.importKey('spki',createPublicKey(sk).export({format:'der',type:'spki'}),'Ed25519',true,['verify'])
  }
  const team = await a.group(id,{key})
  const fresh = await crypto.subtle.generateKey('Ed25519',false,['sign','verify'])
  const {author} = await b.signatures(fresh)
  const member = await b.named({user:state,client:b.empty})
  await (await team.read()).invite({member:await a.adopt(b,member),author:await a.adopt(b,author),via:here})
  const peer = await load({name:other+'-joined'})
  try {
    await peer.adopt(a,id)
    const initial = {root:await peer.adopt(a,(await team.read()).root),here:await peer.adopt(b,member)}
    const joined = await peer.group(id,{key:fresh,initial})
    await (await joined.read()).propose(peer.empty)
    joined.close()
  } finally { await peer.close(); team.close() }
} finally { await a.close(); await b.close() }
''',text=True,check=True)
    synced = group('sync',tmp/'independent-joined')
    assert result('state',single('resolve',synced,'head'))==z
    assert group('sync',tmp/'independent-joined')==synced
    print('Passed native signing, stale proposal rejection and WASM replay on an independent replica',flush=True)
    committee=symbol('committee')
    group_start=scoped('group','start',named(term=committee,scope=z,input=named(head=v3,members=record(alice,bob))))
    assert single('resolve',at(single('run',group_start),0),'receipt')==committee
    machine=single('resolve',lib,'group')
    ports=single('resolve',machine,'ports')
    yes=symbol('approve')
    snapshot=named(head=v2,members=make((yes,alice),(yes,bob)),requests=pair(pair(yes,alice),v3))
    group_vote=single('apply',ports,'approve',named(term=committee,scope=z,program=machine,
        snapshot=snapshot,input=v3,actor=named(user=bob,client=u,session=v1)))
    assert single('resolve',at(single('run',group_vote),0),'receipt')==v3
    # One typed grant goes into a bank, pays an exact demand, and leaves a witness.
    def outline(op,**fields): return scoped('taskOutline',op,named(**fields))
    def outline_answer(req): return at(single('run',req),0)
    unit,asset=symbol('USD'),symbol('account')
    allocation=outline('allocation',title=alice,unit=unit,resource=asset,amount=record(u))
    grant=outline_answer(allocation)
    wanted=single('resolve',grant,'content')
    issue=outline('issue',title=bob,unit=unit,resource=asset,key=alice,allocation=grant)
    demand=outline('requirement',title=alice,context=z,goal=wanted)
    pay=outline('pay',bank=outline_answer(issue),requirement=outline_answer(demand),key=alice)
    receipt=outline_answer(pay)
    assert single('resolve',receipt,'bank')==outline_answer(outline('bank',title=bob,unit=unit,resource=asset))
    assert result('value',single('resolve',receipt,'proof'))==wanted
    template=outline('template',title=bob,children=pair(outline_answer(demand),alice))
    instance=outline('instantiate',template=outline_answer(template),title=alice,request=named(scope=z,term=bob))
    assert single('resolve',outline_answer(instance),'children')==pair(outline_answer(demand),alice)
    search=outline('query',title=alice,context=pair(grant,bob),goal=bob,
                   evaluator=single('resolve',single('resolve',lib,'taskOutline'),'manual'))
    run_search=scoped('taskOutline','run',outline_answer(search))
    assert result('value',outline_answer(run_search))==grant
    for name,expected in [('previous',v2),('base',v1),('state',root),('author',root),('message',z)]:
        assert result(name,v3)==expected
    def pathop(op,**fields):
        return single('query',single('resolve',lib,'prefix'),op,named(**fields))
    path=symbol('posts/2026')
    trie=pathop('put',root=z,path=path,value=v3)
    assert pathop('under',root=trie,path=symbol('posts/2'))==named(key=path,value=v3)
    assert pathop('get',root=trie,path=path)==v3
    assert pathop('remove',root=trie,path=path)==z
    succ=scoped('nat','succ',named(value=record(u)))
    pred=scoped('nat','pred',record(z,u))
    concat=scoped('list','concat',record(record(u,z),z,record(u,z)))
    assert at(single('run',concat),0)==record(u,z,u,z)
    ordered=scoped('list','each',record(u,z,u))
    assert [at(w,0) for w in run('run',ordered)]==[u,z,u]
    cons=scoped('list','cons',named(head=u,tail=z))
    negative=record(record(z,u,z),u)  # -6, followed by ones
    increment=scoped('int','succ',named(value=negative))
    decrement=scoped('int','pred',record(z,z))
    high=scoped('int','bitAt',named(value=negative,index=index(20)))
    lsb=scoped('int','head',record(z,u))
    for req,expected in [(increment,record(record(u,u,z),u)),(decrement,record(z,u)),(high,u),(lsb,u)]:
        assert at(single('run',req),0)==expected
    take=scoped('inventory','withdraw',named(stock=named(a=u,b=u),take=named(a=u)))
    for req,expected in [(succ,record(z,u)),(pred,record(u)),(cons,record(u)),(take,named(b=u))]:
        assert at(single('run',req),0)==expected
    assert run('query',single('resolve',lib,'nat'),'pred',z)==[]
    siblings=make((z,z),(root,z))
    level=run('query',lib,'rows',siblings)
    assert [single('resolve',r,'witness') for r in level]==run('query',lib,'lookup',named(scope=siblings,term=z))
    assert [(single('resolve',r,'value'),single('resolve',r,'key')) for r in level]==rows(siblings)
    assert run('query',single('resolve',lib,'taskOutline'),'rows',named(children=siblings))==level
    other_edge=make((root,z))
    assert result('add',named(node=u,after=other_edge))==siblings
    assert result('remove',named(node=siblings,before=u))==other_edge
    assert result('change',named(node=siblings,before=u,after=root))==make(*rows(root),*rows(other_edge))
    judgment=named(scope=u,term=z)
    proofs=run('query',lib,'eval',judgment)
    assert len(proofs)==2 and proofs==[at(event,0) for event in run('run',app('eval',judgment))]
    # Concurrent streams preserve each proof order and isolate failure.
    streams={'@proofs':[], '@level':[], '@bad':[]}
    for label,op,arg in [('@proofs','eval',judgment),('@level','rows',siblings),('@bad','unknown',z)]:
        print(label,'query',lib,op,arg,file=cli.stdin,flush=True)
    pending=set(streams)
    while pending:
        label,value=cli.stdout.readline().strip().split(' ',1)
        assert label in pending
        if value=='.': pending.remove(label)
        else: streams[label].append(value)
    assert streams['@proofs']==proofs and streams['@level']==level
    assert streams['@bad'][0].startswith('error ')
    assert 'unresolved' in raw('query',lib,'merge',named(base=z,local=u,incoming=root))[0]
    # A live process observes schedule changes while still serving requests.
    schedule,source,log=map(symbol,('cron','source','cron.log'))
    value=single('resolve',lib,'value')
    evaluate=single('resolve',lib,'eval')
    cont=named(answer=make((z,value)))
    wait=pair(cont,app('eval',judgment))
    assert run('query',lib,'stream',record(wait))==[result('value',p) for p in proofs]
    assert run('query',lib,'resume',named(scope=cont,term=symbol('answer'),payload=proofs[0]))==[pair(z,pair(proofs[0],value))]
    assert not run('query',lib,'resume',named(scope=cont,term=symbol('done'),payload=proofs[0]))
    job=named(query=evaluate,source=source,continuation=cont)
    assert single('publish',source,'-',judgment)=='+'
    def watch(kind,after=None):
        deadline=time.monotonic()+60
        while time.monotonic()<deadline:
            for tip in run('head',log):
                state=result('state',tip)
                if tip!=after and single('resolve',state,'cron')==symbol(kind) and single('resolve',state,'pending')==z:
                    return tip,state
            time.sleep(.1)
        raise AssertionError(('waiting for cron',kind))
    # Guarded projection: project unixDay onto the task on today's UTC weekday.
    mapping=make((symbol('unixDay'),job))
    never=make((mapping,named(weekday=symbol('8'))))
    assert single('publish',schedule,'-',never)=='+'
    time.sleep(.6)
    assert run('head',log)==[]
    active=make((mapping,named(weekday=symbol(str(time.gmtime().tm_wday+1)))))
    with subprocess.Popen([exe],cwd=cwd,text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as other:
        assert single('publish',schedule,never,active)=='+'
        tip,done=watch('done')
        prev=tip
        delivered,outputs,completed=[],[],[]
        while True:
            state=result('state',prev)
            kind=single('resolve',state,'cron')
            frame=single('resolve',state,'process')
            [(waiting,origin)]=rows(frame)
            [(continuation,request)]=rows(waiting)
            [(arg,program)]=rows(request)
            if kind==symbol('start'):
                assert arg==judgment and continuation==cont and program==evaluate
                assert single('resolve',state,'task')==job
                assert single('resolve',state,'schedule')==active
                assert single('resolve',state,'slot')==symbol(str(int(time.time()//86400)))
                assert run('query',lib,'parents',prev)==[]
                break
            if kind==symbol('answer'):
                answer=single('resolve',state,'answer')
                if program==evaluate:
                    if answer==proofs[0]: checkpoint=prev
                    delivered.append(answer)
                    delta=single('resolve',state,'pending')
                    children=[f for cursor,f in rows(single('resolve',delta,'add')) if cursor==z]
                    assert any(rows(rows(f)[0][0])==[(z,make((answer,value)))] for f in children)
                else:
                    assert program==value and continuation==z and answer==z
                    outputs.append(arg)
            else:
                assert kind==symbol('done')
                completed.append(frame)
            prev=result('parents',prev)
        assert delivered[::-1]==proofs and set(outputs)==set(proofs)
        assert len(completed)==len(set(completed))==3
        other.stdin.close()
        assert other.wait(timeout=30)==0
    # Simulate a restart from the version with one proof delivered and
    # its child already queued. The first proof must not be sent twice.
    assert single('publish',log,tip,checkpoint)=='+'
    cli.stdin.close()
    assert cli.wait(timeout=30)==0
    cli=subprocess.Popen([exe],cwd=cwd,text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    tip,_=watch('done')
    prev=tip
    replayed=[]
    while prev!=checkpoint:
        state=result('state',prev)
        if single('resolve',state,'cron')==symbol('answer'):
            replayed.append(single('resolve',state,'answer'))
        prev=result('parents',prev)
    assert sorted(replayed)==sorted([proofs[1],z,z]),replayed
    # A new task is picked up without a restart. Reusing its occurrence is suppressed.
    broken=named(query=single('resolve',lib,'eval'),source=symbol('absent'))
    updated=make((make((symbol('unixDay'),broken)),z))
    assert single('publish',schedule,active,updated)=='+'
    failure,error=watch('error')
    assert result('parents',failure)==tip
    assert single('publish',source,judgment,z)=='+'
    # Empty results still push completion to the next subquery.
    converse=single('resolve',lib,'converse')
    repeat_job=named(query=single('resolve',single('resolve',lib,'nat'),'pred'),
                     source=source,continuation=named(done=make((z,converse))))
    recurring=make((make((symbol('unixDay'),repeat_job)),z))
    assert single('publish',schedule,updated,recurring)=='+'
    last,_=watch('done',tip)
    assert single('publish',schedule,recurring,z)=='+'
    child=result('state',result('parents',last))
    assert single('resolve',child,'answer')==z
    waiting=rows(single('resolve',child,'process'))[0][0]
    assert rows(waiting)==[(z,make((z,converse)))]
    # Two distinct active waits on the same proof and token. Restore
    # both together, as if interrupted before the first delivery.
    grant=named(ticket=symbol('only-once'))
    paid=named(take=grant)
    request=app('eval',judgment)
    wait=make((paid,request))
    frames=[make((wait,origin)) for origin in (z,u)]
    queue=named(base=z,add=make(*[(z,f) for f in frames]))
    funded=result('commit',named(previous=last,state=named(stock=grant,pending=queue,cron=symbol('fund'))))
    assert single('publish',log,last,funded)=='+'
    cli.stdin.close()
    assert cli.wait(timeout=30)==0
    cli=subprocess.Popen([exe],cwd=cwd,text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    # The winning commit retires only its own wait. Its competitor
    # publishes a refusal when it tries to deliver against the new stock.
    refused,loser=watch('unfunded')
    spent=result('parents',refused)
    receipt=result('state',spent)
    assert result('parents',spent)==funded
    winner=single('resolve',receipt,'process')
    assert {winner,single('resolve',loser,'process')}==set(frames)
    assert rows(single('resolve',receipt,'spent'))==[(winner,grant)]
    assert run('lookup',loser,symbol('spent'))==[]
    assert run('lookup',loser,symbol('answer'))==[]
    change=single('resolve',receipt,'pending')
    assert single('resolve',change,'base')==queue
    assert single('resolve',change,'retire')==winner
    assert single('resolve',change,'add')==z
    assert single('resolve',receipt,'answer')==proofs[0]
    assert single('resolve',receipt,'stock')==z
    assert single('resolve',receipt,'take')==grant
    memo=single('resolve',receipt,'reuse')
    assert memo==named(application=request,prefix=z)
    # The projection ignores an unrelated field but retains the actual
    # scope and term. Reusing the witness cannot spend the token again.
    context=named(scope=u,term=z,other=root)
    assert single('publish',source,z,context)=='+'
    deps=make((named(scope=symbol('scope'),term=symbol('term')),z))
    def schedule_once(continuation,old):
        job=named(query=evaluate,source=source,dependencies=deps,continuation=continuation)
        plan=make((make((symbol('unixDay'),job)),z))
        assert single('publish',schedule,old,plan)=='+'
        return plan
    denied_job=schedule_once(paid,z)
    denied,refusal=watch('unfunded',refused)
    assert single('resolve',refusal,'reuse')==memo
    assert run('lookup',refusal,symbol('answer'))==[]
    assert result('parents',result('parents',denied))==refused
    # A different relevant premise gives a different request, with no hits.
    assert single('publish',source,context,named(scope=z,term=z,other=root))=='+'
    fresh=schedule_once(z,denied_job)
    fresh_tip,finished=watch('done',last)
    assert single('resolve',finished,'done')==z
    assert run('lookup',finished,symbol('reuse'))==[]
    assert single('publish',schedule,fresh,z)=='+'
    # Early call-stack grant revocation in native cron emits a proof-carrying
    # grant_revoked error node on port "error" and routes it to the error listener.
    rev_grant=symbol('grant-native-pay')
    rev_at=symbol('2026-12-28T10:00:00Z')
    rev_record=named(revokedAt=rev_at,revokedBy=alice,revocationProof=u)
    assert single('publish',named(revoked=rev_grant),'-',rev_record)=='+'
    rev_cont=named(grants=make((rev_grant,z)),error=make((z,converse)))
    rev_plan=schedule_once(rev_cont,z)
    rev_done,_=watch('done',fresh_tip)
    assert single('publish',schedule,rev_plan,z)=='+'
    rev_child=result('state',result('parents',rev_done))
    rev_err_state=result('state',result('parents',result('parents',rev_done)))
    assert single('resolve',rev_err_state,'cron')==symbol('error')
    err_node=single('resolve',rev_err_state,'error')
    assert single('resolve',err_node,'kind')==symbol('grant_revoked')
    assert single('resolve',err_node,'grant')==rev_grant
    assert single('resolve',err_node,'revokedAt')==rev_at
    assert single('resolve',err_node,'revokedBy')==alice
    assert single('resolve',err_node,'revocationProof')==u
    assert rows(rows(single('resolve',rev_child,'process'))[0][0])==[(z,make((err_node,converse)))]
    print('Passed native cron early grant_revoked error node and error-port routing',flush=True)
    # Zero-float Haar structural DAG embeddings & k-NN proximity in native CLI.
    e_rec1=named(title=alice,role=bob,flag=u)
    e_rec2=named(title=alice,role=bob,flag=z)
    e_rec3=named(other=root,count=u)
    emb1=single('embed',e_rec1).split()
    emb2=single('embed',e_rec2).split()
    assert len(emb1)==2 and len(emb1[0])==16 and len(emb1[1])==272
    assert emb1[1]!=emb2[1]
    near_out=[line.split() for line in run('near',e_rec1,'3',e_rec3,e_rec2,e_rec1)]
    assert len(near_out)==3
    assert near_out[0][0]==e_rec1 and int(near_out[0][1])==10000 and int(near_out[0][2])==0 and int(near_out[0][3])==64
    assert near_out[1][0]==e_rec2 and int(near_out[1][1])>int(near_out[2][1])
    print('Passed native zero-float Haar structural embeddings and k-NN proximity',flush=True)
    # Native Lean on-graph auth (stdlib.directory + Argon2id + gl1. bearer tokens).
    pw1='correct-horse-battery-staple'
    pw2='rotated-horse-battery-staple'
    u1=single('auth','register','alice',pw1)
    assert u1.startswith('gl_') and len(u1)==67
    [lu,tok1]=single('auth','login','alice',pw1,'pudding-cli').split()
    assert lu==u1 and tok1.startswith('gl1.')
    assert single('auth','verify',tok1)==f'{u1} pudding-cli -'
    u2=single('auth','register','bob',pw1)
    assert single('auth','createApp',u1,'pudding-site','Pudding')=='ok'
    assert single('auth','membership',u2,'pudding-site')=='-'
    assert single('auth','grantApp',u1,'pudding-site',u2)=='ok'
    assert single('auth','membership',u2,'pudding-site')=='+'
    app_tok=single('auth','authorizeApp',u2,'pudding-site','web-editor')
    assert single('auth','verify',app_tok)==f'{u2} web-editor pudding-site'
    assert single('auth','revoke',u1,tok1)=='ok'
    assert raw('auth','verify',tok1)[0].startswith('error ')
    assert single('auth','rotate','alice',pw1,pw2)==u1
    assert raw('auth','login','alice',pw1,'cli')[0].startswith('error ')
    [lu2,tok2]=single('auth','login','alice',pw2,'cli').split()
    assert lu2==u1 and single('auth','verify',tok2)==f'{u1} cli -'
    assert single('auth','delete','alice',pw2)=='ok'
    assert raw('auth','login','alice',pw2,'cli')[0].startswith('error ')
    print('Passed native Lean stdlib.directory auth, app membership, revocation and rotation',flush=True)
    def check_permissions():
        user=symbol('user')
        client=symbol('client')
        alice,bob=symbol('alice'),symbol('bob')
        desk,relay=symbol('desk'),symbol('relay')
        def context(who,where):
            return make((make((make((user,user),(client,client)),named(user=who,client=where))),z))
        def clause(value,**requirements):
            refs=[(symbol(k),make((z,symbol(k))),v) for k,v in requirements.items()]
            return make((make(*[(k,ref) for k,ref,v in refs]),make((value,make(*[(v,ref) for k,ref,v in refs])))))
        left=symbol('protected')
        key=named(permissions=left)
        parent=named(query=clause(u,user=alice))
        policy=named(parent=named(parent=parent),send=clause(u,client=desk))
        ok=context(alice,desk)
        wrong_user=context(bob,desk)
        wrong_peer=context(alice,relay)
        for op in ('instantiate','eval','route'):
            right=z if op=="eval" else symbol("message")
            value=clause(left) if op=='instantiate' else left
            def read(ctx,rule=policy,target=right):
                fields=dict(scope=make((value,target),(rule,key)),term=target)
                if op=='eval': fields['evaluator']=make((u,z))
                if ctx is not None:fields['context']=ctx
                return run('query',lib,op,named(**fields))
            for env in ([wrong_peer,wrong_user] if op=='instantiate' else [wrong_peer,wrong_user,None]):
                assert not read(env),(op,env)
            [answer]=read(ok)
            assert (answer if op=='route' else at(answer,0))==left
            assert not read(wrong_user,target=u if op=='eval' else symbol('alias'))
            assert not read(wrong_user,named(parent=parent,query=clause(u,user=bob)))
            assert not read(ok,named(query=z))
            assert read(ok,named(query=clause(u,user=alice)))
            assert read(wrong_user,z)
        def replay(rule):
            scope=make((clause(left),right),(rule,key))
            return run('query',lib,'replay',named(scope=scope,term=right,context=ok,bound=ok))
        assert replay(policy)
        assert not replay(named(parent=policy,send=clause(u,client=relay)))
        # The function is selected by the owner's scope. Its sole input
        # from the querying side is the ordinary term.
        secret=symbol('never-export-this-verifier')
        question=symbol('signed-in')
        account=make((secret,question),(symbol('private-salt'),symbol('salt')))
        public=symbol('yes')
        program=single('resolve',lib,'route')
        def ask(ctx,rule,operation='instantiate'):
            binding=clause(account) if operation=='instantiate' else account
            scope=make((binding,question),(rule,named(permissions=account)))
            return run('query',lib,operation,named(scope=scope,term=question,context=ctx))
        grant=clause(program,client=desk)
        rule=named(parent=parent,compute=grant,release=make((public,secret)))
        for operation in ('instantiate','route'):
            [answer]=ask(ok,rule,operation)
            assert answer==(public if operation=='route' else record(public,z))
            assert not ask(wrong_peer,rule,operation)
            assert not ask(wrong_user,rule,operation)
            assert not ask(ok,named(compute=grant),operation)
            assert not ask(ok,named(release=make((public,secret))),operation)
            assert not ask(ok,named(compute=grant,release=z),operation)
            assert ask(ok,named(parent=rule),operation)==[answer]
        # Even exporting the complete answer proof leaves the client's
        # private input, policy and evaluator out of the requester's store.
        [proof]=ask(ok,rule)
        with tempfile.TemporaryDirectory() as caller:
            commands=['put '+single('get',proof),'lookup '+proof+' '+z]
            commands.extend('rows '+h for h in (secret,account,rule,program))
            result=subprocess.run([exe,'--batch',caller],input='\n'.join(commands)+'\n',
                                  text=True,capture_output=True,check=True)
            replies=result.stdout.split('.\n')
            assert replies[:2]==[proof+'\n',public+'\n']
            assert len(replies)==7 and all(r.startswith('error unknown node') for r in replies[2:6])
        print('Passed inherited contextual query and delivery permissions',flush=True)
    check_permissions()
    def check_offline():
        endpoint=Path('../tools/local/graphlang').resolve()
        with tempfile.TemporaryDirectory() as folder:
            path=Path(folder)
            for name in ('sender','recipient','relay'):
                subprocess.run(['openssl','req','-x509','-newkey','rsa:2048','-nodes',
                    '-subj','/CN='+name,'-keyout',name+'.key','-out',name+'.pem'],
                    cwd=path,check=True,capture_output=True)
            def endpoint_call(op,peer,local,data):
                return subprocess.run([endpoint,op,peer+'.pem','--cert',local+'.pem',
                                       '--key',local+'.key'],input=data,capture_output=True,cwd=path)
            message=b'An offline message\x00with binary content\n'
            def seal():
                sent=endpoint_call('--seal-to','recipient','sender',message)
                sent.check_returncode()
                return sent.stdout.strip()
            packet=seal()
            assert packet!=seal()
            def restart():
                return subprocess.Popen([exe,'--batch',path/'queue'],stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE,text=True)
            def exchange(*words):
                print(*words,file=server.stdin,flush=True)
                replies=[]
                for line in server.stdout:
                    if line=='.\n': return replies
                    assert not line.startswith('error '),line
                    replies.append(line.strip())
                raise AssertionError('relay exited')
            def one(*args):
                [reply]=exchange(*args)
                return reply
            def stop():
                server.stdin.close()
                assert server.wait()==0
            def fields(**items):
                return one('make',*(h for k,v in items.items() for h in (v,one('symbol',k))))
            def operation(name,**items):
                return exchange('query',programs,name,fields(**items))
            def edit(port,scope,who,**body):
                frame=fields(term=branch,scope=scope,actor=fields(user=who),input=fields(**body))
                return one('query',ports,port,frame)
            def pending(scope,who):
                slot=one('symbol','user')
                context=one('make',one('make',one('make',slot,slot),fields(user=who)),zero)
                return operation('instantiate',scope=scope,term=inbox,context=context)
            # Transfer only the public programs. The recipient is offline.
            server=restart()
            mailbox=single('resolve',single('resolve',lib,'services'),'mailbox')
            public=named(mailbox=mailbox,**{k:single('resolve',lib,k) for k in ('subpeer','instantiate','change')})
            programs=one('put',single('get',public))
            ports=one('resolve',one('resolve',programs,'mailbox'),'ports')
            branch=one('symbol','pending')
            sender=one('symbol','sender')
            recipient=one('symbol','recipient')
            [inbox]=operation('subpeer',parent=branch,role=recipient)
            zero=one('make')
            sealed=one('put',packet.decode())
            post=edit('post',zero,sender,recipient=recipient,message=sealed)
            [queue]=operation('change',node=zero,after=one('resolve',post,'after'))
            assert one('publish',branch,'-',queue)=='+'
            stop()
            server=restart()
            tip=one('head',branch)
            assert not pending(tip,sender)
            [proof]=pending(tip,recipient)
            delivery=one('lookup',proof,zero)
            assert delivery==sealed
            # The sender cannot acknowledge another user's message.
            forged=edit('ack',tip,sender,message=sealed,recipient=recipient)
            assert one('resolve',forged,'before')!=one('resolve',post,'after')
            wire=one('get',delivery).encode()
            def reject(peer,local,data):
                failed=endpoint_call('--open-from',peer,local,data)
                assert failed.returncode and not failed.stdout
            reject('sender','relay',wire)
            reject('relay','recipient',wire)
            reject('sender','recipient',wire[:-8])
            # A well-formed record with a changed byte must also be rejected.
            octets=[row.split() for row in exchange('rows',delivery)]
            octets[0][0]=next(v for v,k in octets if v!=octets[0][0])
            altered=one('make',*(item for pair in octets for item in pair))
            reject('sender','recipient',one('get',altered).encode())
            received=endpoint_call('--open-from','sender','recipient',wire)
            received.check_returncode()
            assert received.stdout==message
            ack=edit('ack',tip,recipient,message=delivery)
            [empty]=operation('change',node=tip,before=one('resolve',ack,'before'))
            assert one('publish',branch,tip,empty)=='+'
            assert empty==zero and not pending(one('head',branch),recipient)
            stop()
    check_offline()
    print('Passed authenticated offline delivery through a restarted store',flush=True)
    # Run the directory programs against immutable snapshots. Only the kernel
    # decides which effects to return and applies them through stdlib.change.
    def check_directory():
        directory=single('resolve',lib,'directory')
        site=single('resolve',directory,'site')
        ports=single('resolve',directory,'ports')
        scope=z
        def request(source,op,who=None,**fields):
            frame=dict(scope=scope,input=named(**{k:symbol(v) for k,v in fields.items()}))
            if who is not None: frame['actor']=named(user=symbol(who))
            return run('query',source,op,named(**frame))
        def update(source,op,who=None,**fields):
            nonlocal scope
            [effect]=request(source,op,who,**fields)
            scope=single('query',lib,'change',make(*rows(effect),(scope,symbol('node'))))
        alice=dict(username='alice',user='a',salt='salt-a',verifier='hash-a')
        bob=dict(username='bob',user='b',salt='salt-b',verifier='hash-b')
        appFields=dict(app='site',name='Site')
        update(site,'add','a',**alice,**appFields,epoch='e1')
        update(site,'add','a',**bob,**appFields,epoch='e2')
        public=named(username=symbol('bob'),user=symbol('b'))
        assert request(directory,'byName',username='bob')==[public]
        assert set(request(site,'members',app='site'))=={public,named(username=symbol('alice'),user=symbol('a'))}
        session=dict(app='site',client='sync',credential='proof')
        assert not request(site,'signIn',**dict(bob,verifier='wrong'),**session)
        update(site,'signIn',**bob,**session)
        auth=dict(user='b',app='site',client='sync',verifier='proof')
        assert request(site,'check',**auth)==[public]
        assert not request(site,'check',**dict(auth,app='other'))
        update(ports,'revokeCredential','b',verifier='proof')
        assert not request(site,'check',**auth)
        update(site,'signIn',**bob,**dict(session,credential='web',client='editor'))
        auth.update(verifier='web',client='editor')
        assert request(site,'check',**auth)==[public]

        right=dict(user='b',app='site',right='read')
        assert not request(ports,'grantRight','b',**right,generation='g')
        update(ports,'grantRight','a',**right,generation='g')
        token=dict(right,verifier='limited',client='db',window='minute1')
        update(ports,'issueScoped','b',**token)
        assert request(directory,'authenticateScoped',**token)==[public]
        for k in ['window','client','right','user','app','verifier']:
            assert not request(directory,'authenticateScoped',**{**token,k:'wrong'})
        assert not request(site,'check',**token)
        update(ports,'revokeRight','a',**right)
        assert not request(directory,'authenticateScoped',**token)

        update(ports,'setSigningKey','b',publicKey='key')
        assert request(directory,'signingKey',user='b')==[symbol('key')]
        update(directory,'bootstrapAdmin',user='a')
        assert not request(directory,'bootstrapAdmin',user='b')
        assert not request(ports,'setSetting','b',name='socket',value='open')
        update(ports,'setSetting','a',name='socket',value='open')
        assert request(directory,'setting',name='socket')==[symbol('open')]

        for _ in range(10): update(directory,'attempt',address='ip',window='minute')
        assert not request(directory,'attempt',address='ip',window='minute')
        update(directory,'attempt',address='other',window='minute')
        update(directory,'attempt',address='ip',window='next')

        assert not request(site,'remove','a',username='alice',app='site')
        assert not request(site,'remove','b',username='bob',app='site')
        update(site,'remove','a',username='bob',app='site')
        assert not request(site,'check',**auth)
        assert public not in request(site,'members',app='site')
        assert not request(site,'signIn',**bob,**dict(session,credential='other'))

        legacy=dict(user='c',username='carol',salt='native',legacySalt='old',legacyHash='digest')
        assert not request(ports,'importAccount','b',**legacy)
        update(ports,'importAccount','a',**legacy)
        native=dict(user='c',username='carol',salt='native',verifier='fresh')
        assert not request(directory,'login',**native)
        upgrade=dict(legacy,verifier='fresh',generation='v1')
        assert not request(directory,'upgradePassword',**dict(upgrade,legacyHash='wrong'))
        update(directory,'upgradePassword',**upgrade)
        assert request(directory,'login',**native)
        assert not request(directory,'upgradePassword',**upgrade)
        reset=dict(user='c',verifier='new',generation='v2')
        assert not request(ports,'resetPassword','b',**reset)
        update(ports,'resetPassword','a',**reset)
        assert not request(directory,'login',**native)
        assert request(directory,'login',**dict(native,verifier='new'))
    check_directory()
    print('Passed on-graph directory, site sessions and scoped access',flush=True)
    print('Passed conditional proof reuse and single-spend listener delivery',flush=True)
    print('Passed in-process graph scheduling, concurrent claims, restart and proof logs',flush=True)
    # Two valid withdrawals from one snapshot. Only publication serializes them.
    account=symbol('account')
    initial=result('commit',named(state=named(a=u,b=u)))
    assert single('publish',account,'-',initial)=='+'
    def debit(tokens):
        req=scoped('inventory','withdraw',named(stock=result('state',initial),take=tokens))
        remaining=at(single('run',req),0)
        return result('commit',named(previous=initial,state=remaining))
    partial,full=debit(named(a=u)),debit(named(a=u,b=u))
    assert single('publish',account,initial,partial)=='+'
    assert single('publish',account,initial,full)=='-'
    assert result('state',single('head',account))==named(b=u)
    commit = single('resolve',lib,'commit')
    scope = result('bind',named(scope=z,binding=named(save=commit)))
    assert single('resolve',scope,'save')==commit
    assert result('bind',named(scope=scope,binding=named(save=commit)))==scope
    refused = single('run',app('bind',named(scope=scope,binding=named(save=u))))
    assert at(refused,1)==record(record(symbol('save')))
    bad = make((u,symbol('save')),(z,symbol('save')))
    assert 'ambiguous' in raw('resolve',bad,'save')[0]
    current = result('commit',named(state=z))
    other = result('commit',named(state=root,previous=current))
    assert result('ancestor',named(tip=other,base=current))==u
    assert result('ancestor',named(tip=current,base=other))==z
    assert result('state',other)==root
    a,b = make((u,z)),make((z,u))
    family = named(base=z,local=a,incoming=b)
    assert result('merge',family)==root
    stream = [at(h,0) for h in run('run',app('changes',family))]
    assert {at(h,0):at(at(h,1),0) for h in stream} == {z:u,u:z}
    conflict = named(base=z,local=a,incoming=u)
    assert at(single('run',app('merge',conflict)),1)==record(record(z))
    rep_ok = result('mergeReport',family)
    assert single('lookup',rep_ok,symbol('merged'))==root
    assert single('lookup',rep_ok,symbol('conflicts'))==z
    rep_bad = result('mergeReport',conflict)
    assert run('lookup',rep_bad,symbol('merged'))==[]
    assert single('lookup',rep_bad,symbol('conflicts'))==record(record(z))
    assert result('merge',named(base=a,local=z,incoming=a))==z
    def projection(plan,arg):
        program=make((record(plan),z))
        return at(single('run',make((arg,program))),0)
    assert 'no handler in scope' in raw('run',make((z,make((record(z),symbol('custom'))))))[0].lower()
    # A damaged first leaf must be irrelevant to a seek near the far end.
    keys = sorted([index(i) for i in range(63)],key=number)
    wide = make(*[(u,k) for k in keys],(z,keys[-1]))
    import runpy, io
    locate = runpy.run_path('../formal/closure.py')['locate']
    path = store/'graph.pack'
    def span(h):
        with path.open('rb') as f: return locate(f,number(h).to_bytes(32,'big'))
    def blockBytes(h):
        off,size = span(h)
        with path.open('rb') as f:
            f.seek(off)
            return f.read(size)
    # Byte records are still ordinary sets with exactly the same Merkle root.
    codec = runpy.run_path('../formal/closure.py')
    enc = lambda h: number(h).to_bytes(32,'big')
    octets = [record(*(u if b & (1<<i) else z for i in range(8))) for b in range(256)]
    assert symbol('AΔ')==record(octets[65],octets[0xce],octets[0x94])
    for n,pages in [(2,1),(64,1),(112,1),(113,3),(225,3),(226,7),(256,7)]:
        entries = sorted([(octets[i],index(i)) for i in range(n)],key=lambda r:number(r[1]))
        packed = make(*reversed(entries),entries[0])
        block = blockBytes(packed)
        assert len(block)==128*pages and rows(packed)==entries
        rawPairs = [enc(k)+enc(v) for v,k in entries]
        assert codec['tree'](rawPairs)==enc(packed)
        assert codec['unpack_pages']([block[i:i+128] for i in range(0,len(block),128)])==rawPairs
    offset = span(packed)[0]
    with path.open('r+b') as f:
        f.seek(offset+16)
        f.write(bytes([block[16]^1]))
    assert single('lookup',packed,entries[-1][1])==entries[-1][0]
    assert raw('lookup',packed,entries[0][1])[-1].startswith('error')
    with path.open('r+b') as f:
        f.seek(offset)
        f.write(block)
    print('Passed compact byte records, Merkle identity and lazy page verification',flush=True)
    start,_ = span(wide)
    original = blockBytes(wide)
    def restore():
        with path.open('r+b') as f:
            f.seek(start)
            f.write(original)
    # Interrupt a multi-page append, then keep using the same file.
    with path.open('ab') as f: f.write(b'x'*303)
    assert single('lookup',wide,keys[0])==u
    assert rows(make((wide,wide)))==[(wide,wide)]
    assert not any(p.name.isdecimal() for p in store.iterdir())
    assert len(original)==64*128
    def damage(i):
        with path.open('r+b') as f:
            f.seek(start+i*128)
            f.write(bytes([original[i*128]^1]))
    keyed=named(before=z,after=wide,keys=make((z,keys[-1])))
    damage(0)
    assert single('query',lib,'delta',keyed)==make((keys[-1],symbol('key')),(z,symbol('after')),(u,symbol('after')))
    assert set(run('lookup',wide,keys[-1]))=={u,z}
    for width in (1,3,8,64):
        prefix = f'{number(keys[-1]):064x}'[:width]
        want = {(u,k) for k in keys if f'{number(k):064x}'.startswith(prefix)} | {(z,keys[-1])}
        assert {tuple(r.split()) for r in run('prefix',wide,prefix)}==want
    assert raw('lookup',wide,keys[0])[-1].startswith('error')
    assert raw('rows',wide)[-1].startswith('error')
    assert projection(make((make((keys[-1],z)),z)),wide)==make((u,z),(z,z))
    restore()
    damage(63)
    assert single('lookup',wide,keys[0])==u
    assert len(run('first',app('eval',named(scope=wide,term=keys[0]))))==1
    assert len(run('first',app('changes',named(base=z,local=wide,incoming=z))))==1
    assert raw('rows',wide)[-1].startswith('error')
    restore()
    damage(32)
    assert raw('lookup',wide,keys[-1])[-1].startswith('error')
    restore()
    # Atomic publication, writer races and invalid heads.
    assert run('head',z)==[]
    assert single('publish',z,'-',current)=='+'
    assert single('publish',z,'-',root)=='-'
    def publish(h):
        return subprocess.check_output([exe],cwd=cwd,input=f'publish {z} {current} {h}\n',text=True,timeout=30)
    with ThreadPoolExecutor(3) as pool:
        assert list(pool.map(publish,[u,root,z])).count('+\n.\n')==1
    ref = store/('ref-'+z)
    from hashlib import sha256
    data = ref.read_bytes()
    version = Path('../formal/data.version').read_bytes().strip()
    assert data.startswith(version) and len(data)==96+len(version)
    # Neither a valid old checksum nor a checksum over a foreign version is sufficient.
    for foreign in (b'', b'X'*len(version)):
        body = foreign+data[-96:-32]
        wrong = body+sha256(body).digest()
        ref.write_bytes(wrong)
        assert 'damaged root' in raw('head',z)[0]
        assert raw('publish',z,'-',current)[0].startswith('error')
        assert ref.read_bytes()==wrong
    ref.write_bytes(data[:-1])
    assert raw('head',z)[0].startswith('error')
    print('Passed authenticated range seeks, streamed search, merge and atomic publication',flush=True)

    # Use the native store as the row provider for the import-free WASM reactor.
    if os.getenv('WASMTIME_PYTHON'):
        import wasmtime as w
        cfg=w.Config()
        cfg.wasm_exceptions=True
        engine=w.Engine(cfg)
        module=w.Module.from_file(engine,'dist/graphlang.wasm')
        assert not module.imports
        vm=w.Store(engine)
        api=w.Instance(vm,module,[]).exports(vm)
        api['_initialize'](vm)
        assert api['graphlang_start'](vm)==0
        memory=api['memory']
        def call(text):
            data=text.encode()+b'\0'
            src=api['malloc'](vm,len(data))
            memory.write(vm,data,src)
            dst=api['graphlang_call'](vm,src,len(data)-1)
            out=bytearray()
            while True:
                chunk=memory.read(vm,dst+len(out),dst+len(out)+256)
                assert chunk
                out.extend(chunk.split(b'\0')[0])
                if 0 in chunk: break
            for ptr in (src,dst):api['free'](vm,ptr)
            return out.decode()
        from hashlib import sha256
        def reactor(req,first=False,block=None,offset=0):
            storage=req.startswith('store ')
            ticket='storage ' if storage else 'test '
            data=req
            results=[]
            cursors={}
            def cursor(h,key):
                start,size=span(h)
                lo,hi=(number(key[0]),number(key[0])+1) if key else (0,2**256)
                with path.open('rb') as f:
                    for i,l,r in reactor(f'store range {h} {size} {lo} {hi}',block=f,offset=start):
                        yield f'{i} {l} {r}'
            while True:
                op,*args=call(ticket+data).split()
                if op=='done': return results
                if op in ('open','next'):
                    if op=='open':
                        h,*key=args
                        token=str(len(cursors))
                        cursors[token]=cursor(h,key)
                    else: token=args[0]
                    row=next(cursors[token],None)
                    data=f'{token} {row}' if row else '-'
                elif op in ('make','constant'): data=single('make',*args)
                elif op=='sha256':
                    data=sha256(b'' if args[0]=='-' else bytes.fromhex(args[0])).hexdigest()
                elif op=='read':
                    block.seek(offset+int(args[0])*128)
                    data=block.read(128).hex()
                elif op=='result':
                    results.append(args if storage else args[0])
                    if first:
                        assert call(ticket)=='done'
                        return results
                    data='+'
                else: raise AssertionError((op,args))
        [built]=reactor(f'store block {z} {u} {u} {z} {u} {z}')
        assert built[:2]==[root,blockBytes(root).hex()]
        assert [[(z,u),(u,z),(u,z)][int(i)] for i in built[2:]]==rows(root)
        with io.BytesIO(blockBytes(wide)) as block:
            selected=reactor(f'store range {wide} {len(original)} {number(keys[-1])} {number(keys[-1])+1}',block=block)
        assert {(v,k) for i,v,k in selected}=={(u,keys[-1]),(z,keys[-1])}
        ref=(store/('ref-'+branchKey)).read_bytes().hex()
        assert reactor(f'store decodeHead {branchKey} {ref}')==[[v3]]
        assert reactor(f'store encodeHead {branchKey} {v3}')==[[ref]]
        print('Passed Wasmtime store format and positional reads',flush=True)
        cases=Path('tests/cases.rows').read_text().splitlines()
        row=named(children=u)
        previousLevel=named(children=z)
        deep=scoped('taskOutline','changeAt',named(root=row,path=record(z),before=z,after=u))
        delta=scoped('taskOutline','delta',named(before=previousLevel,after=row))
        merge=scoped('taskOutline','merge',named(base=previousLevel,local=named(children=a),incoming=named(children=b)))
        under=scoped('prefix','under',named(root=trie,path=symbol('posts/2')))
        launch=scoped('template','input',named(key=symbol('command')))
        parent=named(agent=at(single('run',launch),0))
        private=named(agent=z)
        scopes=record(z,parent,private)
        resolved=scoped('scope','resolve',named(scopes=scopes,key=symbol('agent')))
        assert at(single('run',resolved),0)==named(source=parent,value=at(single('run',launch),0))
        cmd=named(program=symbol('example'),args=record(symbol('literal')))
        rendered=scoped('scope','render',named(scopes=scopes,key=symbol('agent'),inputs=named(command=cmd)))
        assert at(single('run',rendered),0)==named(source=parent,command=cmd)
        action=at(single('run',scoped('subprocess','action',named(command=cmd,cwd=symbol('checkout')))),0)
        device=named(user=alice,client=symbol('desktop'))
        allow=single('resolve',single('resolve',lib,'home'),'allow')
        decision=at(single('run',app('commit',named(state=pair(allow,action)))),0)
        home=named(members=pair(symbol('approve'),device),head=decision)
        permit=scoped('home','authorize',named(home=symbol('home'),snapshot=home,actor=device,action=action,input=cmd))
        assert at(single('run',permit),0)==named(action=action,head=decision)
        negative=pair(symbol('int'),record(z,u))
        check=scoped('io','check',named(result=symbol('int'),value=negative))
        assert at(single('run',check),0)==negative
        threshold=scoped('group','quorum',named(threshold=index(2)))
        rule=at(single('run',threshold),0)
        ballot=pair(named(candidate=v3,head=v2,previous=v2,votes=make((yes,alice),(yes,bob))),rule)
        assert at(single('run',ballot),0)==v3
        requests=(resolved,rendered,permit,check,threshold,ballot,allocation,issue,demand,pay,template,instance,search,run_search,
                  group_start,group_vote,succ,pred,cons,increment,decrement,high,lsb,take,
                  deep,delta,merge,under,concat,ordered,app('previous',v3),scopedHit,ambiguous)
        for req in requests:
            actual,expected=reactor(req),run('run',req)
            assert actual==expected,(req,actual,expected)
        for case in cases:
            mode,packtext=case.split(' ',1)
            h=single('put',packtext)
            assert reactor(h,mode=='first')==run(mode,h),case
        print('Passed',len(cases)+len(requests),'native/Wasmtime graph comparisons',flush=True)
    branch=make((index(2),u))
    assert branch==config['stdlib']['branch']
    shutil.copy('../formal/stdlib.rows',tmp)
    config['peers']={'local':'.graphlang','other':'other'}
    with (tmp/'stdlib.conf').open('w') as f:config.write(f)
    def sync():
        return subprocess.check_output(['python3','../formal/closure.py','--stdlib',tmp],text=True,stderr=subprocess.PIPE).strip()
    assert 'bootstrap' in sync()
    assert single('publish',branch,'-',lib)=='+'
    replica=tmp/'other'
    replica.mkdir()
    name='ref-'+branch
    shutil.copy(store/name,replica/name)
    assert sync()=='stdlib agreed '+lib
    changed=make(*rows(lib),(z,symbol('other')))
    assert single('publish',branch,lib,changed)=='+'
    assert sync()=='stdlib cached '+lib
    shutil.copy(store/name,replica/name)
    assert sync()=='stdlib agreed '+changed
    with path.open('r+b') as f:
        f.seek(span(changed)[0])
        f.write(b'broken')
    assert sync()=='stdlib cached '+changed
    (replica/name).unlink()
    assert sync()=='stdlib cached '+changed
    cli.stdin.close()
    assert cli.wait()==0
    print('Passed stdlib agreement, corruption and offline cache')
PY
