import GraphlangServer.Service

def main (args : List String) : IO Unit := do
  let [] := args | throw (IO.userError "usage: run from the site directory, with no arguments")
  let root ← IO.currentDir
  let raw := (← IO.getEnv "PUDDING_DB_LISTEN_PORT").getD "55432"
  let some port := raw.toNat? | throw (IO.userError "Invalid database port")
  unless port ≤ 65535 do throw (IO.userError "Invalid database port")
  let store ← Graphlang.Persist.graph (Graphlang.Persist.storePath root)
  PuddingDB.Socket.serve port.toUInt16 (PuddingDB.Service.handle store root)
