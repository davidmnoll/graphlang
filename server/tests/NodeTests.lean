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
    let first := tx "first" "hello" History.emptyId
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
  try run catch e => IO.eprintln e; (← IO.getStderr).flush; IO.Process.exit 1
  (← IO.getStdout).flush
  IO.Process.exit 0
