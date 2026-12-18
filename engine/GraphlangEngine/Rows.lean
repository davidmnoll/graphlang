import GraphlangEngine.Log

/-! The engine's side of `Graphlang.Mesh.Source.ofModel`: what are the rows at a link, read
from the log on disk. An edge is stored as (name, child); a row is (child, name), so the
name is the key. Atoms have no rows. -/

namespace PuddingDB.Log
open Merkle

def Log.rows (log : Log) (link : Link) : IO (List (Link × Link)) := do
  match link with
  | .atom _ => return []
  | .at offset =>
    if (← log.atom? link).isSome then return []
    return (← log.node offset).edges.map fun e => (e.2, e.1)

def kindName : Kind → String
  | .str => "str" | .int => "int" | .ctor => "ctor" | .seq => "seq"
  | .head => "head" | .arg => "arg" | .item => "item"
  | .member => "member" | .pointer => "pointer" | .branch => "branch"
  | .members => "members" | .pointers => "pointers" | .info => "info"

/-- A key on the wire is an atom's text, or `kind:text` to name its kind. -/
def keyMatches (key : String) (a : Atom) : Bool :=
  key == a.text || key == kindName a.kind ++ ":" ++ a.text

/-- What is offered at a key: the children of the rows whose name matches. -/
def Log.under (log : Log) (link : Link) (key : String) : IO (List Link) := do
  (← log.rows link).filterMapM fun (child, name) => do
    match ← log.atom? name with
    | some a => return if keyMatches key a then some child else none
    | none => return none

/-- Follow a path of keys. `none` if a key is not offered; an error if it is ambiguous. -/
def Log.walk (log : Log) (link : Link) : List String → IO (Except String (Option Link))
  | [] => return .ok (some link)
  | key :: rest => do
    match ← log.under link key with
    | [] => return .ok none
    | [next] => log.walk next rest
    | _ => return .error s!"the key {key} is ambiguous here; write it as kind:text"

end PuddingDB.Log
