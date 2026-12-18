import GraphlangServer.Client
import GraphlangServer.Files

/-!
The formats, as a capability module: a separate program that connects to an instance and
answers for reading and writing documents.

Under the login it runs as (by default `format`):

- `cap/<login>/<kind>/parse` with `{"text": …}` answers `{"value", "layout"}`: the
  document as a value the store can hold and query, and the layout that keeps its spelling;
- `cap/<login>/<kind>/print` with `{"value", "layout"}` answers `{"text": …}`, or refuses
  as `unprintable`.

The kinds are `markdown`, `html`, `yaml`, `latex` and `text`. Each is a `Format` from
`formats/`, whose laws (what is parsed prints back to the same text; what is printed parses
back to the same value) hold by construction.
-/

open Lean Graphlang Pudding PuddingDB

def kinds : List Files.Kind := [Files.markdown, Files.html, Files.yaml, Files.latex, Files.text]

def handlers (login : String) : List (List String × Client.Handler) :=
  kinds.flatMap fun kind =>
    [([login, kind.name, "parse"], fun args => do
        let .ok text := args.getObjValAs? String "text" | return .error ("invalid_request", .null)
        return .ok #[toJson (← kind.read "." "" text)]),
     ([login, kind.name, "print"], fun args => do
        let .ok (target : Repo.Target) := fromJson? args | return .error ("invalid_request", .null)
        match ← kind.write "." "" target with
        | some text => return .ok #[Lean.Json.mkObj [("text", text)]]
        | none => return .error ("unprintable", .null))]

def main : IO Unit := do
  let port := ((← IO.getEnv "GRAPHLANG_PORT").getD "55433").toNat?.getD 55433
  let login := (← IO.getEnv "GRAPHLANG_MODULE_LOGIN").getD "format"
  let some password ← IO.getEnv "GRAPHLANG_PASSWORD" | throw (IO.userError "Set GRAPHLANG_PASSWORD")
  -- If the instance goes away, wait for it and state everything again.
  repeat
    try
      Std.Async.Async.block do
        let client ← Client.module port.toUInt16 login password
        for (path, _) in handlers login do
          client.declare path (Lean.Json.mkObj [("grants", toJson ["*"])])
        IO.println s!"formats module serving under cap/{login}"
        (← IO.getStdout).flush
        client.serve (handlers login)
    catch e => IO.eprintln s!"formats module: {e}"
    IO.sleep 1000
