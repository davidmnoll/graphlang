import GraphlangServer.Client
import GraphlangServer.Files

/-!
A directory of documents as an ejected store: a capability module that keeps a directory
and one scope of an instance's store in step.

Each file is a pointer in the scope, named by its path. A document in a format the module
knows (markdown, html, yaml, latex) is stored as the value it parses to, with its layout
kept beside it, so the store can query and change its structure and the file is printed
back with its spelling intact. Any other text file is stored as its text.

A sync is a three-way merge, as pudding's is: what changed on disk since the last sync is
committed against the version last synced with, then what changed in the store is written
to disk. A file changed on both sides in different ways is a conflict: it is reported and
neither side is touched. The module syncs when it starts, when the directory changes, when
the scope changes, and when asked.

Under the login it runs as (by default `files`): `cap/<login>/sync` asks for a sync now, and
`cap/<login>/report` is a variable holding what the last sync did.

Everything goes through the protocol: the module reads pointers with `store/<scope>` and
commits with `commit/<scope>`, under a chain delegated to its own key.
-/

open Lean Graphlang Pudding PuddingDB Std

/-- Lean files need a helper program and a project directory, so here they are text. -/
def kindFor (path : String) : Files.Kind :=
  if path.endsWith ".lean" then Files.text else Files.kindOf path

def recordFile (dir : System.FilePath) := dir / ".graphlang-synced"

structure Remote where
  client : Client.Client
  scope : String

/-- The scope's pointers at a commit (the current one if none is given), and that commit's id. -/
def Remote.pointers (r : Remote) (commit : Option String) :
    Async.Async (String × Std.HashMap String Repo.Target) := do
  let body := Lean.Json.mkObj ([("language", ("pointers" : Lean.Json)), ("prefix", "")] ++
    (commit.map fun c => [("commit", (c : Lean.Json))]).getD [])
  let .ok answers ← r.client.call ["modules", "query", "store", r.scope] "goal" body
    | throw (IO.userError "the scope could not be read")
  let answer := answers[0]?.getD Lean.Json.null
  let .ok id := answer.getObjValAs? String "id" | throw (IO.userError "no commit id")
  let named := (answer.getObjValAs? (Array History.Named) "pointers").toOption.getD #[]
  return (id, Std.HashMap.ofList (named.toList.map fun n => (n.name, n.target)))

/-- One sync. -/
def syncOnce (r : Remote) (dir : System.FilePath) :
    Async.Async (Files.Report × Array (String × String)) := do
  let baseId ← (do
    if ← (recordFile dir).pathExists then return (← IO.FS.readFile (recordFile dir)).trimAscii.toString
    else return History.emptyId : IO String)
  let (_, before) ← if baseId == History.emptyId then pure (baseId, {}) else r.pointers (some baseId)
  let (disk, skipped) ← Files.readTree dir
  -- A file that prints the same as its stored version has not changed, so it is not parsed again.
  let mut parsed : Array (String × Repo.Target) := #[]
  for (p, text) in disk do
    let kind := kindFor p
    let same ← match before.get? p with
      | some t => pure ((← kind.write dir p t) == some text)
      | none => pure false
    parsed := parsed.push (p, ← if same then pure (before.get! p) else kind.read dir p text)
  let onDisk := Std.HashMap.ofList parsed.toList
  let mut moves : Array Repo.Move := #[]
  for (path, t) in onDisk.toList do
    if before.get? path != some t then moves := moves.push { scope := r.scope, name := path, target := some t }
  for (path, _) in before.toList do
    unless onDisk.contains path do moves := moves.push { scope := r.scope, name := path, target := none }
  let mut report : Files.Report := { skipped }
  if !moves.isEmpty then
    let tx : History.Transaction := { base := baseId, message := "Sync files", changes := #[], moves := some moves }
    match ← r.client.call ["modules", "commit", "store", r.scope] "goal" (Lean.Json.mkObj [("transaction", toJson tx)]) with
    | .ok answers => report := { report with committed := ((answers[0]?.getD Lean.Json.null).getObjValAs? String "id").toOption }
    | .error ("conflict", _) =>
      -- Report each file changed both on disk and in the store, and change nothing.
      let (_, now) ← r.pointers none
      let conflicts := moves.filterMap fun m =>
        let was := before.get? m.name
        let there := now.get? m.name
        if there != was && there != m.target then some m.name else none
      return ({ report with conflicts }, disk)
    | .error (reason, _) => throw (IO.userError s!"the files could not be committed: {reason}")
  -- Write the store's changes to disk.
  let (head, after) ← r.pointers none
  for (path, t) in after.toList.toArray.qsort (·.1 < ·.1) do
    if onDisk.get? path == some t then continue
    let some contents ← (kindFor path).write dir path t
      | throw (IO.userError s!"{path} cannot be written as a {(kindFor path).name} file")
    let file := dir / path
    if let some parent := file.parent then IO.FS.createDirAll parent
    IO.FS.writeFile file contents
    report := { report with written := report.written.push path }
  for (path, _) in onDisk.toList do
    unless after.contains path do
      IO.FS.removeFile (dir / path)
      report := { report with removed := report.removed.push path }
  IO.FS.writeFile (recordFile dir) (head ++ "\n")
  return (report, disk)

def reportJson (r : Files.Report) : Lean.Json :=
  Lean.Json.mkObj [("committed", toJson r.committed), ("written", toJson r.written), ("removed", toJson r.removed),
    ("conflicts", toJson r.conflicts), ("skipped", toJson r.skipped)]

def main : IO Unit := do
  let port := (((← IO.getEnv "GRAPHLANG_PORT").getD "55433").toNat?.getD 55433).toUInt16
  let login := (← IO.getEnv "GRAPHLANG_MODULE_LOGIN").getD "files"
  let scope := (← IO.getEnv "GRAPHLANG_SCOPE").getD "files"
  let some password ← IO.getEnv "GRAPHLANG_PASSWORD" | throw (IO.userError "Set GRAPHLANG_PASSWORD")
  let dir : System.FilePath := (← IO.getEnv "GRAPHLANG_DIR").getD "."
  -- Set when the scope has changed, or a sync was asked for.
  let wanted ← IO.mkRef true
  -- One task syncs. It has its own connection, so that it never waits on the other.
  discard <| IO.asTask (prio := .dedicated) do
    let mut last : Array (String × String) := #[]
    repeat
      try
        Std.Async.Async.block do
          let remote : Remote := ⟨← Client.module port login password [["store", scope], ["commit", scope],
            ["manifest", login, "report"]] [], scope⟩
          let _ ← remote.client.call ["manifest", login, "report"] "proof"
            (Lean.Json.mkObj [("manifest", Lean.Json.mkObj [("module", "query"), ("variable", true), ("readOnly", true), ("grants", toJson ["*"])])])
          let mut last := last
          repeat
            let (disk, _) ← Files.readTree dir
            if (← wanted.get) || disk != last then
              wanted.set false
              let (report, scanned) ← syncOnce remote dir
              -- A fresh read here could swallow an edit made during the network round trip.
              -- Only mark the input actually processed by this pass as seen.
              last := scanned
              let _ ← remote.client.call ["manifest", login, "report"] "proof"
                (Lean.Json.mkObj [("value", reportJson report)])
            IO.sleep 500
      catch e => IO.eprintln s!"files module (sync): {e}"
      IO.sleep 1000
  -- The other listens: for the scope changing, and for being asked.
  repeat
    try
      Std.Async.Async.block do
        let client ← Client.module port login password [["sub", scope]] [["sync"]]
        client.declare [login, "sync"] (Lean.Json.mkObj [("module", "invoke"), ("mode", "linear"), ("grants", toJson ["*"])])
        discard <| client.post ["modules", "subscribe", "store", scope] "goal" (Lean.Json.mkObj [])
        IO.println s!"files module keeping {dir} and the scope {scope} in step"
        (← IO.getStdout).flush
        client.serve
          [([login, "sync"], fun _ => do
            wanted.set true
            return .ok #[Lean.Json.mkObj [("scheduled", true)]])]
          (fun _ => wanted.set true)
    catch e => IO.eprintln s!"files module: {e}"
    IO.sleep 1000
