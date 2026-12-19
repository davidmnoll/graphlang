import GraphlangServer.Node

private def password : IO String := do
  let some p ← IO.getEnv "GRAPHLANG_PASSWORD" | throw (IO.userError "Set GRAPHLANG_PASSWORD")
  return p

/-- Run from the instance's directory.

- `graphlang-node` serves on `GRAPHLANG_PORT` (default 55433), loopback only.
- `graphlang-node add-admin NAME` adds an administrator; the password is `GRAPHLANG_PASSWORD`.
- `graphlang-node token NAME` prints a session token for that account.
- `graphlang-node open` lets accounts other than administrators connect; `close` undoes it. -/
def main (args : List String) : IO Unit := do
  let root ← IO.currentDir
  match args with
  | [] =>
    let raw := (← IO.getEnv "GRAPHLANG_PORT").getD "55433"
    let some port := raw.toNat? | throw (IO.userError "Invalid GRAPHLANG_PORT")
    unless port > 0 && port ≤ 65535 do throw (IO.userError "Invalid GRAPHLANG_PORT")
    Graphlang.Node.serve port.toUInt16 root
  | ["add-admin", name] =>
    discard <| Pudding.Auth.addUser root name .admin (← password)
    IO.println s!"added {name}"
  | ["token", name] =>
    match ← Pudding.Auth.login root name (← password) with
    | .success _ token => IO.println token
    | _ => throw (IO.userError "login refused")
  | ["open"] => discard <| Pudding.Auth.setSocketOpen root "local:user" true
  | ["close"] => discard <| Pudding.Auth.setSocketOpen root "local:user" false
  | _ => throw (IO.userError "usage: graphlang-node [add-admin NAME | token NAME | open | close]")
