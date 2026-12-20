import Lean.Data.Json
import Graphlang.Mesh.ModalDependent
import Graphlang.Mesh.ContractBridge
import Graphlang.Mesh.Sources
import GraphlangServer.Eval

/-!
# Unified runtime dependent modal type & contract checker (`MDep.check`)

Routes BOTH structural/modal `TypeSpec` (`outcomeType`, `expectedType`) AND nominal dependent
telescope contracts (`inputs`, `outcomes`, via `Graphlang.Mesh.ContractBridge`) through ONE
proved `Graphlang.Mesh.MDep.check` checker over `Source.ofFNode`.

A type is a node and so is what is checked against it, both as `Eval.read` makes them: an
object is its fields as rows, so a product type is checked field by field with no other
encoding of the value. What says how a type is to be checked (`Spec`) is a node too.
-/

namespace Graphlang.DepCheck

open Lean Fos.Core.Finite Graphlang.Mesh Graphlang.Mesh.Modal

/-- A type, or a value offered for one, as a node: data, with `{"rows": [[l, r], …]}` for a
node given by its rows and `{"unit": true}` for the node whose one row is empty. -/
def typedNodeOf (j : Json) : Except String FNode := Eval.rowsNode j

def parseMode : String → Except String StructuralRules
  | "linear" => pure StructuralRules.linear
  | "affine" => pure StructuralRules.affine
  | "relevant" => pure StructuralRules.relevant
  | "unrestricted" => pure StructuralRules.unrestricted
  | other => throw s!"unknown structural mode: {other}"

/-- A node as it is written inside data: in the wire's notation for rows. -/
def writtenNode (n : FNode) : Except String FNode := typedNodeOf (Eval.dataJson n)

/-- How one node of a type is to be read. -/
structure Reading where
  node : FNode
  reading : MReading FNode
  mode : StructuralRules

/-- A type to check against: the type's node, how deep to look, and how its nodes are read.
It is stated as a node, an object, and read here and nowhere else. -/
structure Spec where
  type : FNode
  depth : Nat := 8
  default : MReading FNode
  readings : List Reading := []

private def text (n : FNode) (key : String) : Option String := (Read.get n key).bind Read.str?

private def written (n : FNode) (key : String) : Except String FNode :=
  writtenNode ((Read.get n key).getD Read.null)

def Reading.read (n : FNode) : Except String Reading := do
  let node ← written n "node"
  let some kind := text n "kind" | throw "reading entry requires string field 'kind'"
  let frame := ((Read.get n "frame").bind Read.bool?).getD true
  let mode ← match text n "mode" with
    | some m => parseMode m
    | none => pure StructuralRules.unrestricted
  match kind with
  | "product" => pure ⟨node, .plain .product frame mode, mode⟩
  | "sum" => pure ⟨node, .plain .sum frame mode, mode⟩
  | "any" => pure ⟨node, .plain (.base fun _ => true) frame mode, mode⟩
  | "enum" => do
    let some values := (Read.get n "values").bind Read.items?
      | throw "enum reading requires array field 'values'"
    let vals ← values.mapM writtenNode
    pure ⟨node, .plain (.base fun w => vals.contains w) frame mode, mode⟩
  | "dep" => do
    let d := ((Read.get n "depDepth").bind Read.nat?).getD 0
    pure ⟨node, .dep d (← written n "depSlot"), mode⟩
  | other => throw s!"unknown reading kind: {other}"

def Spec.read (n : FNode) : Except String Spec := do
  unless (Eval.scalar? n).isNone && (Read.items? n).isNone && (Read.fields? n).isSome do
    throw "a type spec is an object"
  let default : MReading FNode := match text n "defaultKind" with
    | some "sum" => .plain .sum true StructuralRules.unrestricted
    | _ => .plain .product true StructuralRules.unrestricted
  return { type := ← written n "type"
           depth := ((Read.get n "depth").bind Read.nat?).getD 8
           default
           readings := ← (((Read.get n "readings").bind Read.items?).getD []).mapM Reading.read }

/-- Check a node against a type under frame stack `frames`, by the proved
`Graphlang.Mesh.MDep.check` over `Source.ofFNode`. -/
def check (spec : Spec) (frames : List FNode) (value : FNode) : Bool :=
  let rd : FNode → MReading FNode := fun n =>
    match spec.readings.find? (·.node == n) with
    | some e => e.reading
    | none => spec.default
  let fmode : List FNode → FNode → StructuralRules := fun _ n =>
    match spec.readings.find? (·.node == n) with
    | some e => e.mode
    | none => StructuralRules.unrestricted
  MDep.check Source.ofFNode rd (fun _ _ => false) fmode spec.depth frames spec.type value

/-- A telescope in a capability manifest: each field is `[name, type, …earlier fields it is about]`. -/
def fieldsIn (manifest : FNode) (key : String) : Option (List Field) := do
  let rows ← (Read.get manifest key).bind Read.items?
  rows.mapM fun row => match Read.strs? row with
    | some (name :: type :: indices) => some ⟨name, type, indices⟩
    | _ => none

/-- The values offered for a telescope, read from the node offered: one `{type, id, indices}`
under each field's name. -/
def witnessesIn (fields : List Field) (offered : FNode) : Option (List Witness) :=
  fields.mapM fun f => do
    let w ← Read.get offered f.name
    let type ← (Read.get w "type").bind Read.str?
    let id ← (Read.get w "id").bind Read.str?
    some { type, id, indices := ((Read.get w "indices").bind Read.strs?).getD [] }

/-- Validate a nominal dependent contract telescope (`inputs` / `outcomes`) through the unified
`MDep.check` engine via `ContractBridge` (`contract_mdep_iff`), returning the extended witness
environment on acceptance. -/
def checkContract (env : Env) (fields : List Field) (offered : FNode) : Option Env :=
  if fields.isEmpty then
    some env
  else do
    let ws ← witnessesIn fields offered
    let names := fields.map (·.name)
    if names.eraseDups.length == names.length then
      let ok := MDep.check Source.ofFNode
        (ContractBridge.contractReading env fields ws)
        (fun _ _ => false)
        ContractBridge.contractFieldMode
        4 []
        (ContractBridge.contractTypeNode fields)
        (ContractBridge.contractRecordNode fields ws)
      if ok then
        some ((fields.zip ws).foldl (fun e (f, w) => (f.name, w) :: e) env)
      else
        none
    else
      -- Degenerate manifest with duplicate field names: fall back to sequential `validate`.
      validate env fields ws

end Graphlang.DepCheck
