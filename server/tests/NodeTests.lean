import GraphlangServer.Node
open Lean Graphlang.Node PuddingDB Std Async

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"failed: {what}")

private def envelope (path : List String) (verb : String) (body : Lean.Json) (prev : String) (auth : Lean.Json) : Lean.Json :=
  Lean.Json.mkObj [("v", (0 : Nat)), ("path", toJson path), ("verb", verb), ("body", body), ("prev", prev), ("auth", auth)]

private def firstSeg (j : Lean.Json) : String :=
  ((j.getObjValAs? (List String) "path").toOption.bind (·.head?)).getD ""

/-- Send one envelope and collect what comes back, up to the `end` or `refuse`. -/
private def ask (c : TCP.Socket.Client) (e : Lean.Json) : Async (Array Lean.Json) := do
  Socket.writeFrame c e
  let mut out := #[]
  repeat
    let j ← Socket.readFrame c (timed := false)
    out := out.push j
    if firstSeg j == "end" || firstSeg j == "refuse" then break
  return out

private def reason (replies : Array Lean.Json) : String :=
  ((replies.back?.bind fun j => (j.getObjVal? "body" >>= (·.getObjValAs? String "reason")).toOption)).getD ""

private def value (replies : Array Lean.Json) : Lean.Json :=
  ((replies[0]?.bind fun j => (j.getObjVal? "body" >>= (·.getObjVal? "value")).toOption)).getD .null

/-- Facts are nodes, and are kept as nodes. -/
def facts : IO Unit := do
  let .ok written := Lean.Json.parse
      "{\"mode\":\"linear\",\"variable\":true,\"grants\":[\"*\",\"role:editor\"],\"stream\":{\"kind\":\"cue\",\"direction\":\"send\"},\"note\":{\"ref\":[\"a\"]},\"rate\":1.25,\"n\":-3}"
    | throw (IO.userError "test manifest is not JSON")
  let manifest := Graphlang.Eval.data written
  let value := Graphlang.Mesh.Read.encKept ⟨7, 2, [⟨5, 3, some 9⟩, ⟨6, 1, none⟩]⟩
  -- What the manifest says is read from the node.
  let says := Graphlang.Mesh.Read.Manifest.read manifest
  check (says.linear && says.var && !says.readOnly && !says.pool) "manifest flags"
  check (says.grants == ["*", "role:editor"] && says.stream == some ("cue", "send")) "manifest lists"
  check (validManifest manifest) "manifest is valid"
  check (!validManifest (Graphlang.Eval.data (Lean.Json.mkObj [("mode", "sometimes")]))) "bad mode refused"
  -- Data is shown as it was written, with nothing quoted.
  check (Graphlang.Eval.dataJson manifest == written) "data reads back as written"
  -- A node is its rows as a set: order and repeats are not part of it.
  let a := Graphlang.Mesh.Read.ofStr "a"
  let b := Graphlang.Mesh.Read.ofStr "b"
  let one := Graphlang.Mesh.Read.ofNat 1
  let ab := Graphlang.Mesh.Read.obj [("a", one), ("b", one)]
  let ba := Fos.Core.Finite.ofFRows [(one, b), (one, a), (one, b)]
  check (ab != ba && Graphlang.Mesh.Canon.same ab ba) "the same rows are the same node"
  check (Graphlang.Mesh.Cid.cid ab == Graphlang.Mesh.Cid.cid ba) "and have one identity"
  check (Graphlang.Mesh.Cid.cid ab != Graphlang.Mesh.Cid.cid (Graphlang.Mesh.Read.obj [("a", one)]))
    "different rows have another"
  check (Graphlang.Eval.dataJson ba == Lean.Json.mkObj [("a", (1 : Nat)), ("b", (1 : Nat))])
    "and read as the same data"
  -- The identity is the store's hash of the rows as edges, for text as for anything else.
  let edge := fun (i : Nat) (n : Fos.Core.Finite.FNode) => (⟨.at i, Graphlang.Mesh.Cid.cid n⟩ : PuddingDB.Log.Stored)
  let edges := [(edge 1 b, edge 2 one), (edge 3 a, edge 2 one), (edge 1 b, edge 2 one)]
  check ((Graphlang.Mesh.Stored.setNodeOf edges).1 == Graphlang.Mesh.Cid.cid ba)
    "rows have the hash the store gives their edges"
  check (Graphlang.Mesh.Cid.cid a != PuddingDB.Merkle.atomHash ⟨.str, "a"⟩) "a literal does not stand in for an identity"
  -- A literal is a shorter way of writing a node, and reads back as that node.
  check ((Graphlang.Mesh.Cid.literal? a).bind Graphlang.Mesh.Cid.ofLiteral == some a) "a literal reads back as its node"
  let fact : Fact := { path := ["ada", "wallet"], manifest, value, owner := "1", login := "ada", conn := none }
  -- What is kept is nodes, through the capability to persist: stored as their rows, found
  -- by their identity, and read back in their one form. Text and numbers are nodes like
  -- any other. What the instance keeps for itself is such nodes.
  let asker : Graphlang.Mesh.Journal.Asker := ⟨"1", "ada"⟩
  let charge : Graphlang.Mesh.Journal.Entry :=
    .effect "g1" ["ada", "charge"] (Graphlang.Mesh.Canon.canon value) (some ["ada", "refund"])
      (some (Graphlang.Mesh.Canon.canon manifest)) asker
  let entries : List Graphlang.Mesh.Journal.Entry :=
    [.lease "17" ["ada", "wallet"] 4 (some true) asker, charge,
     .effect "g2" ["ada", "charge"] Graphlang.Mesh.Read.null none none asker]
  let held : Conflict := { mine := Graphlang.Persist.put "notes" "head" one, theirs := some a }
  let open_ : OpenTx := { id := "t", owner := "1", parent := some "p", base := "b", tip := "c",
                          commits := 2, conflicts := [held] }
  IO.FS.withTempDir fun dir => do
    let kept ← Graphlang.Persist.graph (dir / "kept.graph")
    let big := Graphlang.Mesh.Read.ofInt (2 ^ 70)
    let nodes := [manifest, value, Fos.Core.Finite.fZero, Graphlang.Mesh.Read.null,
      Graphlang.Mesh.Read.ofStr "héllo", Graphlang.Mesh.Read.ofInt (-7), big, ab, ba]
    kept.keep "nodes" ((List.range nodes.length).zip nodes |>.map fun (i, n) => Graphlang.Persist.put "n" (toString i) n)
    let head ← kept.head
    for (i, n) in (List.range nodes.length).zip nodes do
      check ((← kept.at? head "n" (toString i)) == some (Graphlang.Mesh.Canon.canon n)) s!"node {i} is kept and read back"
    check ((← kept.mark head "n") != 0 && (← kept.at? head "n" "7") == (← kept.at? head "n" "8")) "the same rows are kept as one node"
    let through := fun (n : Fos.Core.Finite.FNode) => do
      kept.keep "one" [Graphlang.Persist.put "t" "x" n]
      kept.at? (← kept.head) "t" "x"
    let some back := (← through fact.kept).bind Fact.ofKept | throw (IO.userError "a stored fact is read back")
    check (back.path == fact.path && back.manifest == manifest && Graphlang.Mesh.Canon.same back.value value &&
      back.owner == "1" && back.login == "ada") "a stored fact is read back the same"
    check ((← through (Graphlang.Mesh.Journal.encAll entries)).bind Graphlang.Mesh.Journal.decAll == some entries)
      "a journal is kept as a node and read back"
    check ((← through (Graphlang.Mesh.Journal.owed charge "aborted")).bind Graphlang.Mesh.Journal.dec == some charge)
      "what is owed reads back as the entry"
    let some again := (← through open_.kept).bind OpenTx.ofKept | throw (IO.userError "an open transaction is read back")
    check (again.id == "t" && again.parent == some "p" && again.base == "b" && again.tip == "c" && again.commits == 2 &&
      (again.conflicts.map fun c => (c.scope, c.name, c.mine.node, c.theirs)) == [("notes", some "head", some one, some a)])
      "an open transaction is kept as a node and read back"
    check (((← through (chainKept ⟨"h", ["a", "b"]⟩ 5)).bind chainOfKept).map (fun (st, seq) => (st.head, st.seen, seq))
      == some ("h", ["a", "b"], 5)) "a chain is kept as a node and read back"
    -- A place holds the last node written to it, and writing elsewhere leaves it alone (`Mesh/Persist`).
    kept.keep "one" [Graphlang.Persist.put "s" "a" ab, Graphlang.Persist.put "s" "b" one, Graphlang.Persist.put "u" "a" one]
    kept.keep "two" [Graphlang.Persist.put "s" "a" ba, Graphlang.Persist.drop "s" "b", Graphlang.Persist.drop "s" "never"]
    let now ← kept.head
    check ((← kept.at? now "s" "a") == some (Graphlang.Mesh.Canon.canon ab)) "what was kept is held, in its one form"
    check ((← kept.at? now "s" "b") == none) "what was dropped is gone"
    check ((← kept.under "s").map (·.1) == ["a"] && (← kept.under "u").map (·.1) == ["a"]) "a scope lists what it holds"
    -- Lazy modal evaluation (`Mesh/Unfold.evalModal` via `Eval.evaluateLazy`):
    -- A 70,000-char string bound alongside 200 untouched variables evaluates lazily in milliseconds
    -- without unpacking its 70,000 characters, while still enforcing exact linearity!
    let bigStr := Graphlang.Mesh.Read.ofStr (String.ofList (List.replicate 70000 'z'))
    let filler := (List.range 200).map fun i => (["ada", s!"unused_{i}"], Graphlang.Mesh.Read.ofNat i)
    let lazyBound := (["ada", "big"], bigStr) :: (["ada", "tok"], one) :: filler
    let .ok lazyTerm := Graphlang.Eval.nodeOf (Lean.Json.mkObj [
        ("big", Lean.Json.mkObj [("ref", toJson (["ada", "big"] : List String))]),
        ("tok", Lean.Json.mkObj [("ref", toJson (["ada", "tok"] : List String))])])
      | throw (IO.userError "lazyTerm")
    let t0 ← IO.monoMsNow
    let lazyRes := Graphlang.Eval.evaluateModal .structural lazyBound [["ada", "tok"]] [] lazyTerm 8
    let t1 ← IO.monoMsNow
    match lazyRes with
    | .terminated [v] =>
      let bigVal := Graphlang.Mesh.Read.get v "big"
      let tokVal := Graphlang.Mesh.Read.get v "tok"
      check (bigVal == some bigStr && tokVal == some one) "lazy eval preserves 70KB string & linear token"
      check (t1 - t0 < 200) s!"lazy eval over 70KB string + 200 vars should be < 200 ms, took {t1 - t0} ms"
      IO.println s!"lazy modal eval (70,000-char string + 200 vars): {t1 - t0} ms"
    | _ => throw (IO.userError "expected terminated from lazy modal eval")
    -- Dropping the required linear token is still rejected lazily!
    let .ok dropTerm := Graphlang.Eval.nodeOf (Lean.Json.mkObj [
        ("big", Lean.Json.mkObj [("ref", toJson (["ada", "big"] : List String))])])
      | throw (IO.userError "dropTerm")
    match Graphlang.Eval.evaluateModal .structural lazyBound [["ada", "tok"]] [] dropTerm 8 with
    | .rejectedByConstraints => pure ()
    | _ => throw (IO.userError "expected rejectedByConstraints when linear token dropped")
    -- A record of the query languages is data, and so a node.
    let record := Value.make "Todo.mk" #[("done", .ctor "Bool.true" #[]), ("title", .seq #[.str "a", .int 2])]
    check (Graphlang.Persist.toValue? (Graphlang.Mesh.Canon.canon (Graphlang.Persist.ofValue record)) == some record)
      "a record reads back from its node"
  -- A pool's value is what `Mesh/Read` says, and a request changes it by `Mesh.Pool`.
  let .ok (after, _) := poolOp 0 11 value (.reserve 4 none)
    | throw (IO.userError "reserve refused")
  check ((Graphlang.Mesh.Read.decKept after).balance == 3 && (Graphlang.Mesh.Read.decKept after).held.length == 3)
    "a reservation is taken from the balance"
  check ((poolAt 9 value).held.map (·.id) == [6] && (poolAt 9 value).balance == 10) "a lapsed reservation goes back"

def run : IO Unit := do
  let root ← IO.FS.createTempDir
  let port : UInt16 := 55439
  discard <| Pudding.Auth.addUser root "ada" .admin "correct horse battery staple"
  let .success _ token ← Pudding.Auth.login root "ada" "correct horse battery staple"
    | throw (IO.userError "login failed")
  let auth : Lean.Json := token
  discard <| IO.asTask (prio := .dedicated) (serve port root)
  IO.sleep 500
  let scope := publicScope
  Async.block do
    let c ← TCP.Socket.Client.mk
    c.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
    -- A commit is delivered and answered.
    let tx (message text : String) (base : String) : Lean.Json := Lean.Json.mkObj [("transaction", Lean.Json.mkObj
      [("base", base), ("message", message),
       ("changes", Lean.Json.arr #[Lean.Json.mkObj [("scope", scope), ("add", Lean.Json.arr #[text]), ("remove", Lean.Json.arr #[])]])])]
    let first := tx "first" "hello" Graphlang.Persist.emptyId
    let r ← ask c (envelope ["commit", scope] "goal" first genesis auth)
    check (r.size == 2 && firstSeg r[0]! == "answer" && firstSeg r[1]! == "end") s!"commit answered: {r}"
    let .ok id := (value r).getObjValAs? String "id" | throw (IO.userError "no commit id")
    -- Sending it again changes nothing.
    let r ← ask c (envelope ["commit", scope] "goal" first genesis auth)
    check ((r[0]!.getObjVal? "body" >>= (·.getObjValAs? Bool "duplicate")).toOption == some true) s!"duplicate absorbed: {r}"
    -- A message that does not extend the chain is refused with the head.
    let second := tx "second" "world" id
    let r ← ask c (envelope ["commit", scope] "goal" second genesis auth)
    check (reason r == "diverged") s!"divergence reported: {r}"
    let head := messageHash ["commit", scope] "goal" first genesis auth
    check ((r[0]!.getObjVal? "body" >>= (·.getObjVal? "detail") >>= (·.getObjValAs? String "head")).toOption == some head) "head returned"
    let r ← ask c (envelope ["commit", scope] "goal" second head auth)
    check (firstSeg r[0]! == "answer") s!"chained commit delivered: {r}"
    -- A query by type, narrowed to the scope on the path.
    let anything := Lean.Json.mkObj [("language", "type"), ("spec", toJson ({ shapes := #[.any] } : Schema))]
    let r ← ask c (envelope ["store", scope] "goal" anything genesis auth)
    let rows := ((value r).getObjValAs? (Array Lean.Json) "rows").toOption.getD #[]
    check (rows.contains "hello" && rows.contains "world") s!"query returns both members: {r}"
    let r ← ask c (envelope ["store", "nowhere"] "goal" anything genesis auth)
    check (((value r).getObjValAs? (Array Lean.Json) "rows").toOption == some #[]) s!"another scope is empty: {r}"
    -- Rows are fetched by walking keys down from a commit; history is one key away.
    let r ← ask c (envelope ["node"] "goal" .null genesis auth)
    let keys := (((value r).getObjValAs? (Array (Array Lean.Json)) "rows").toOption.getD #[]).filterMap fun row =>
      (row[1]?.bind fun k => (k.getObjValAs? String "text").toOption)
    check (keys.contains "state" && keys.contains "previous" && keys.contains "message") s!"commit node rows: {keys}"
    let r ← ask c (envelope ["node", "previous", "message"] "goal" .null genesis auth)
    check (firstSeg r[0]! == "answer") s!"walked to the previous commit's message: {r}"
    let r ← ask c (envelope ["node", "missing"] "goal" .null genesis auth)
    check (reason r == "not_found") s!"a key that is not offered leads nowhere: {r}"
    -- No token, and operations the instance does not offer.
    let r ← ask c (envelope ["store", scope] "goal" anything genesis "not a token")
    check (reason r == "unauthorized") s!"bad token refused: {r}"
    let r ← ask c (envelope ["cap", "camera"] "goal" .null genesis auth)
    check (reason r == "unbound") s!"nobody serves this capability: {r}"
    -- Sessions through the protocol: log in without a token, ask who the token is.
    let creds := Lean.Json.mkObj [("login", "ada"), ("password", "correct horse battery staple")]
    let r ← ask c (envelope ["cap", "login"] "goal" creds genesis .null)
    let .ok fresh := (value r).getObjValAs? String "token" | throw (IO.userError s!"no login: {r}")
    let r ← ask c (envelope ["cap", "session"] "goal" .null genesis (fresh : Lean.Json))
    check (((value r).getObjValAs? String "login").toOption == some "ada") s!"session names the account: {r}"
    let wrong := Lean.Json.mkObj [("login", "ada"), ("password", "wrong")]
    let r ← ask c (envelope ["cap", "login"] "goal" wrong (messageHash ["cap", "login"] "goal" creds genesis .null) .null)
    check (reason r == "unauthorized") s!"wrong password refused: {r}"
    let r ← ask c (envelope ["store", scope] "goal" anything genesis .null)
    check (reason r == "forbidden") s!"nothing else without a token: {r}"
    -- A grant narrows; the narrowed token is refused where its limits do not reach.
    let limits := Lean.Json.mkObj [("read", Lean.Json.arr #[]), ("write", Lean.Json.arr #[])]
    let r ← ask c (envelope ["grant"] "proof" limits genesis auth)
    let .ok narrow := (value r).getObjValAs? String "token" | throw (IO.userError s!"no grant: {r}")
    let r ← ask c (envelope ["store", scope] "goal" anything genesis (narrow : Lean.Json))
    check (reason r == "forbidden") s!"narrowed token cannot read: {r}"
    let r ← ask c (envelope ["revoke"] "proof" .null genesis (narrow : Lean.Json))
    check (firstSeg r[0]! == "answer") s!"revoked: {r}"
    let r ← ask c (envelope ["grant"] "proof" limits genesis (narrow : Lean.Json))
    check (reason r == "unauthorized") s!"revoked token is dead: {r}"
  IO.println "node tests passed"

def main : IO Unit := do
  -- The instance's task never ends, so the process is ended explicitly either way.
  try facts; run catch e => IO.eprintln e; (← IO.getStderr).flush; IO.Process.exit 1
  (← IO.getStdout).flush
  IO.Process.exit 0
