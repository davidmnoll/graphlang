import GraphlangEngine.Graph
import GraphlangEngine.Shapes
import GraphlangServer.Eval

/-!
# What is kept, as it is written on the wire

Persistence is a capability (`GraphlangEngine/Graph`): nodes at places. This file is only
how a commit and what a name holds are written in JSON, for the drivers and between peers.

A commit on the wire is the query languages' (`{base, message, changes, moves, strict}`):
`changes` adds records to and removes them from a scope's set, and `moves` says what a
name holds, a record and optionally its layout. Each is a write of a node at a place.
-/

namespace Graphlang.Persist
open Lean Graphlang.Mesh PuddingDB PuddingDB.Log
open Fos.Core.Finite (FNode)

/-- Where an instance keeps what it serves, and what it keeps for itself. -/
def storePath (root : System.FilePath) : System.FilePath := root / ("." ++ projectName) / "store.graph"
def ownPath (root : System.FilePath) : System.FilePath := root / ("." ++ projectName) / "own.graph"

/-- What a name holds, as the query languages see it: a record, and its layout if it has one. -/
def ofTarget (t : Repo.Target) : FNode :=
  Canon.canon (Read.obj ([("value", ofValue t.value)] ++
    (match t.layout with | some l => [("layout", ofValue l)] | none => [])))

def targetOf? (n : FNode) : Option Repo.Target := do
  let value ← (Read.get n "value").bind toValue?
  let fields ← Read.fields? n
  guard (fields.all fun (k, _) => k == "value" || k == "layout")
  match Read.get n "layout" with
  | none => some { value }
  | some l => some { value, layout := some (← toValue? l) }

def recordNode (v : PuddingDB.Value) : FNode := Canon.canon (ofValue v)

/-- A write as it is said between peers and shown in a conflict. -/
def writeJson (w : Write) : Json :=
  Json.mkObj ([("scope", (w.place.scope : Json)), ("key", Eval.show_ w.place.key)] ++
    (match w.node with | some n => [("node", Eval.show_ n)] | none => []))

def writeOfJson (j : Json) : Except String Write := do
  let scope ← j.getObjValAs? String "scope"
  let key ← Eval.nodeOf (← j.getObjVal? "key")
  match j.getObjVal? "node" with
  | .error _ => return ⟨⟨scope, key⟩, none⟩
  | .ok n => return ⟨⟨scope, key⟩, some (← Eval.nodeOf n)⟩

/-- The writes a commit on the wire makes. -/
def writesOfWire (j : Json) : Except String (List Write) := do
  let changes ← match j.getObjVal? "changes" with
    | .ok c => (fromJson? c : Except String (List Repo.Change))
    | .error _ => pure []
  let moves ← match j.getObjVal? "moves" with
    | .ok .null | .error _ => pure []
    | .ok m => (fromJson? m : Except String (List Repo.Move))
  return (changes.flatMap fun c =>
      c.remove.toList.map (fun v => remove c.scope (recordNode v)) ++
      c.add.toList.map (fun v => add c.scope (recordNode v))) ++
    moves.map fun m => ⟨⟨m.scope, Read.ofStr m.name⟩, m.target.map ofTarget⟩

def txOfWire (j : Json) : Except String Transaction := do
  return { base := ← j.getObjValAs? String "base"
           message := (j.getObjValAs? String "message").toOption.getD ""
           writes := ← writesOfWire j
           strict := (j.getObjValAs? Bool "strict").toOption == some true }

/-- Writes as a commit on the wire, where they are records and names. What is neither is left out. -/
def wireOfWrites (base message : String) (writes : List Write) : Json :=
  let named := writes.filterMap fun w => do
    let name ← Read.str? w.place.key
    match w.node with
    | none => some (Json.mkObj [("scope", w.place.scope), ("name", name), ("target", .null)])
    | some n => (targetOf? n).map fun t => Json.mkObj [("scope", w.place.scope), ("name", name), ("target", toJson t)]
  let members := writes.filterMap fun w => do
    let member ← Read.untag 9 w.place.key
    let value ← toValue? member
    some (w.place.scope, w.node.isSome, value)
  let scopes := (members.map (·.1)).eraseDups
  let changes := scopes.map fun s => Json.mkObj [("scope", s),
    ("add", toJson (members.filterMap fun (s', added, v) => if s' == s && added then some v else none)),
    ("remove", toJson (members.filterMap fun (s', added, v) => if s' == s && !added then some v else none))]
  Json.mkObj [("base", base), ("message", message), ("changes", toJson changes), ("moves", toJson named)]

/-- What a name holds, as it is shown: a record with its layout, or the node itself. -/
def heldJson (n : FNode) : Json :=
  match targetOf? n with
  | some t => toJson t
  | none => Json.mkObj [("node", Eval.show_ n)]

instance : ToJson Rejection where
  toJson
    | .unknownBase => "unknownBase"
    | .invalid m => Json.mkObj [("invalid", m)]
    | .conflict head scopes => Json.mkObj [("conflict", Json.mkObj [("head", head), ("scopes", toJson scopes)])]

end Graphlang.Persist
