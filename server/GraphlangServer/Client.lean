import GraphlangServer.Node

/-!
# A protocol client, for modules

A capability module is a separate program that connects to an instance and answers for
some capabilities: a file format, an outside database, a device. This is the client such a
program is built on. It logs in as an account, has the account delegate to a key it has
just made, and from then on signs what it sends, so it is not tied to a ten-minute session.
The account's login is the namespace its capabilities live under.

It keeps its own hash chains. A message is assumed delivered when sent; if the instance
answers that the chain has moved on (as after the module restarts), the message is sent
again from where the instance says the chain stands.
-/

namespace Graphlang.Client
open Std Async Lean Graphlang.Node

structure Sent where
  path : List String
  verb : String
  body : Lean.Json

structure Client where
  socket : TCP.Socket.Client
  auth : Lean.Json
  secret : Option Pudding.Signing.Secret
  heads : IO.Ref (Std.HashMap String String)
  unacked : IO.Ref (Std.HashMap String Sent)

def Client.connect (port : UInt16) (auth : Lean.Json) (secret : Option Pudding.Signing.Secret := none) :
    Async Client := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  return ⟨socket, auth, secret, ← IO.mkRef {}, ← IO.mkRef {}⟩

/-- Send a message on its chain. Returns its hash. -/
def Client.post (c : Client) (path : List String) (verb : String) (body : Lean.Json) : Async String := do
  let key := canonical (toJson path)
  let prev := ((← c.heads.get)[key]?).getD genesis
  let goal := messageHash path verb body prev c.auth
  c.heads.modify (·.insert key goal)
  c.unacked.modify (·.insert goal ⟨path, verb, body⟩)
  let envelope := Lean.Json.mkObj [("v", (0 : Nat)), ("path", toJson path), ("verb", verb), ("body", body),
    ("prev", prev), ("auth", c.auth)]
  let envelope ← match c.secret with
    | some secret => pure (envelope.setObjVal! "sig" (← Pudding.Signing.sign secret messageSpace goal.toUTF8))
    | none => pure envelope
  PuddingDB.Socket.writeFrame c.socket envelope
  return goal

private def kindOf (frame : Lean.Json) : String :=
  ((frame.getObjValAs? (List String) "path").toOption.bind (·.head?)).getD ""

private def bodyOf (frame : Lean.Json) : Lean.Json := (frame.getObjVal? "body").toOption.getD .null

/-- Take note of an answer to something this client sent. Returns the hash the message now
has, if it had to be sent again. -/
def Client.settle (c : Client) (frame : Lean.Json) : Async (Option String) := do
  let body := bodyOf frame
  let .ok goal := body.getObjValAs? String "goal" | return none
  let some sent := (← c.unacked.get)[goal]? | return none
  if kindOf frame == "refuse" && (body.getObjValAs? String "reason").toOption == some "diverged" then
    -- The chain stands elsewhere: send it again from there.
    c.unacked.modify (·.erase goal)
    let .ok head := (body.getObjVal? "detail" >>= (·.getObjValAs? String "head")) | return none
    c.heads.modify (·.insert (canonical (toJson sent.path)) head)
    return some (← c.post sent.path sent.verb sent.body)
  if kindOf frame == "end" || kindOf frame == "refuse" then c.unacked.modify (·.erase goal)
  return none

/-- Send a message and wait for its answers. -/
def Client.call (c : Client) (path : List String) (verb : String) (body : Lean.Json) :
    Async (Except (String × Lean.Json) (Array Lean.Json)) := do
  let mut goal ← c.post path verb body
  let mut answers := #[]
  repeat
    let frame ← PuddingDB.Socket.readFrame c.socket (timed := false)
    let about := (bodyOf frame).getObjValAs? String "goal" |>.toOption
    if let some again ← c.settle frame then
      if about == some goal then goal := again
      continue
    unless about == some goal do continue
    match kindOf frame with
    | "answer" => answers := answers.push ((bodyOf frame).getObjVal? "value" |>.toOption.getD .null)
    | "end" =>
      -- A message the instance has already seen (a login repeated after a restart): ask again.
      if ((bodyOf frame).getObjValAs? Bool "duplicate").toOption == some true then goal ← c.post path verb body
      else break
    | "refuse" =>
      return .error (((bodyOf frame).getObjValAs? String "reason").toOption.getD "refused",
        ((bodyOf frame).getObjVal? "detail").toOption.getD .null)
    | _ => pure ()
  return .ok answers

/-- What a handler gives back: answers, or a refusal. -/
abbrev Handler := Lean.Json → IO (Except (String × Lean.Json) (Array Lean.Json))

/-- Answer invocations until the connection ends. `handlers` are keyed by the capability's
path below `cap/`. -/
def Client.serve (c : Client) (handlers : List (List String × Handler))
    (pushed : Lean.Json → IO Unit := fun _ => pure ()) : Async Unit := do
  repeat
    let frame ← PuddingDB.Socket.readFrame c.socket (timed := false)
    let path := (frame.getObjValAs? (List String) "path").toOption.getD []
    if path.head? == some "cap" && (frame.getObjValAs? String "verb").toOption == some "goal" then
      let body := bodyOf frame
      let goal := (body.getObjVal? "goal").toOption.getD .null
      let args := (body.getObjVal? "args").toOption.getD .null
      match handlers.lookup path.tail with
      | none => discard <| c.post ("refuse" :: path) "proof" (Lean.Json.mkObj [("goal", goal), ("reason", "unbound")])
      | some handler =>
        let result ← try handler args catch e => pure (.error ("handler_error", toString e))
        match result with
        | .ok answers =>
          for value in answers do
            discard <| c.post ("answer" :: path) "proof" (Lean.Json.mkObj [("goal", goal), ("value", value)])
          discard <| c.post ("end" :: path) "proof" (Lean.Json.mkObj [("goal", goal)])
        | .error (reason, detail) =>
          discard <| c.post ("refuse" :: path) "proof"
            (Lean.Json.mkObj [("goal", goal), ("reason", reason), ("detail", detail)])
    else
      -- An answer to a subscription this client holds is passed on; anything else is an
      -- answer to something it sent.
      if path.take 2 == ["answer", "sub"] || path.take 3 == ["answer", "modules", "subscribe"] then pushed frame
      discard <| c.settle frame

/-- Log in as an account, have it delegate to a new key, and connect under that chain. The
chain lets the module state and answer for capabilities under the account's login, and
whatever other paths `also` lists. -/
def module (port : UInt16) (login password : String) (also : List (List String) := [])
    (exports : List (List String) := [["**"]]) : Async Client := do
  let first ← Client.connect port Lean.Json.null
  let .ok answers ← first.call ["cap", "login"] "goal" (Lean.Json.mkObj [("login", login), ("password", password)])
    | throw (IO.userError s!"could not log in as {login}")
  let .ok token := (answers[0]?.getD Lean.Json.null).getObjValAs? String "token" | throw (IO.userError "no token")
  let session ← Client.connect port token
  let secret ← Pudding.Signing.Secret.new
  let caveat := fun (path : List String) => Lean.Json.mkObj [("path", toJson path)]
  let paths := exports.flatMap fun suffix =>
    [["manifest", login] ++ suffix, ["answer", "cap", login] ++ suffix,
     ["end", "cap", login] ++ suffix, ["refuse", "cap", login] ++ suffix]
  let caveats := Lean.Json.arr ((paths ++ also).map caveat).toArray
  let .ok chains ← session.call ["cap", "delegate"] "goal"
      (Lean.Json.mkObj [("to", (← secret.publicText : String)), ("caveats", caveats)])
    | throw (IO.userError "could not delegate to the module's key")
  Client.connect port (chains[0]?.getD Lean.Json.null) (some secret)

/-- State a capability this module answers for. -/
def Client.declare (c : Client) (path : List String) (manifest : Lean.Json) : Async Unit := do
  let .ok _ ← c.call ("manifest" :: path) "proof" (Lean.Json.mkObj [("manifest", manifest)])
    | throw (IO.userError s!"could not declare {"/".intercalate path}")

end Graphlang.Client
