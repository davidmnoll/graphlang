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
-/

namespace Graphlang.DepCheck

open Lean Fos.Core.Finite Graphlang.Mesh Graphlang.Mesh.Modal

/-- Convert JSON to an `FNode` suitable for `Source.ofFNode` structural/dependent typing:
- `{"rows": [[l, r], ...]}` becomes exact rows `ofFRows`;
- `{"unit": true}` becomes `fOne = [(fZero, fZero)]` (`Source.isUnit = true`);
- any other JSON object `{"k": v, ...}` becomes flat keyed rows `(typedNodeOf v, Data.enc (.str k))`;
- scalars and arrays use `Eval.dataNode`. -/
partial def typedNodeOf : Json → Except String FNode
  | .obj kvs =>
    match kvs.toList with
    | [("rows", .arr rows)] => do
      let pairs ← rows.toList.mapM fun row =>
        match row with
        | .arr #[l, r] => return (← typedNodeOf l, ← typedNodeOf r)
        | _ => throw "a row must be a 2-element array [left, right]"
      return ofFRows pairs
    | [("unit", .bool true)] => pure fOne
    | fields => do
      let pairs ← fields.mapM fun (k, v) =>
        return (← typedNodeOf v, Data.enc (.str k))
      return ofFRows pairs
  | j => Eval.dataNode j

def parseMode : String → Except String StructuralRules
  | "linear" => pure StructuralRules.linear
  | "affine" => pure StructuralRules.affine
  | "relevant" => pure StructuralRules.relevant
  | "unrestricted" => pure StructuralRules.unrestricted
  | other => throw s!"unknown structural mode: {other}"

private structure ReadingEntry where
  node : FNode
  reading : MReading FNode
  mode : StructuralRules

private def parseReadingEntry (j : Json) : Except String ReadingEntry := do
  let node ← typedNodeOf ((j.getObjVal? "node").toOption.getD .null)
  let kind ← match j.getObjValAs? String "kind" with
    | .ok k => pure k
    | .error _ => throw "reading entry requires string field 'kind'"
  let frame := (j.getObjValAs? Bool "frame").toOption.getD true
  let mode ← match j.getObjValAs? String "mode" with
    | .ok m => parseMode m
    | .error _ => pure StructuralRules.unrestricted
  match kind with
  | "product" => pure ⟨node, .plain .product frame mode, mode⟩
  | "sum" => pure ⟨node, .plain .sum frame mode, mode⟩
  | "any" => pure ⟨node, .plain (.base fun _ => true) frame mode, mode⟩
  | "enum" => do
    let valsJson ← match j.getObjValAs? (Array Json) "values" with
      | .ok arr => pure arr.toList
      | .error _ => throw "enum reading requires array field 'values'"
    let vals ← valsJson.mapM typedNodeOf
    pure ⟨node, .plain (.base fun w => vals.contains w) frame mode, mode⟩
  | "dep" => do
    let d := (j.getObjValAs? Nat "depDepth").toOption.getD 0
    let slot ← typedNodeOf ((j.getObjVal? "depSlot").toOption.getD .null)
    pure ⟨node, .dep d slot, mode⟩
  | other => throw s!"unknown reading kind: {other}"

/-- Validate a `TypeSpec` JSON object early (e.g., when declaring a manifest). -/
def validTypeSpec (spec : Json) : Bool :=
  match spec with
  | .obj _ =>
    match typedNodeOf ((spec.getObjVal? "type").toOption.getD .null) with
    | .error _ => false
    | .ok _ =>
      let entries := (spec.getObjValAs? (Array Json) "readings").toOption.getD #[]
      entries.toList.all fun e => (parseReadingEntry e).isOk
  | _ => false

/-- Check `val` against a dependent modal `TypeSpec` under frame stack `frames` using the proved
`Graphlang.Mesh.MDep.check` over `Source.ofFNode`. -/
def checkValue (spec : Json) (frames : List FNode) (val : Json) : Except String Bool := do
  let rootType ← typedNodeOf ((spec.getObjVal? "type").toOption.getD .null)
  let valNode ← typedNodeOf val
  let depth := (spec.getObjValAs? Nat "depth").toOption.getD 8
  let defaultKind := (spec.getObjValAs? String "defaultKind").toOption.getD "product"
  let defaultReading : MReading FNode :=
    match defaultKind with
    | "sum" => .plain .sum true StructuralRules.unrestricted
    | _ => .plain .product true StructuralRules.unrestricted
  let rawEntries := ((spec.getObjValAs? (Array Json) "readings").toOption.getD #[]).toList
  let entries ← rawEntries.mapM parseReadingEntry
  let rd : FNode → MReading FNode := fun n =>
    match entries.find? (·.node == n) with
    | some e => e.reading
    | none => defaultReading
  let fmode : List FNode → FNode → StructuralRules := fun _ n =>
    match entries.find? (·.node == n) with
    | some e => e.mode
    | none => StructuralRules.unrestricted
  return MDep.check Source.ofFNode rd (fun _ _ => false) fmode depth frames rootType valNode

/-- A telescope in a capability manifest: each field is `[name, type, …earlier fields it is about]`. -/
def fieldsIn (manifest : Json) (key : String) : Option (List Field) := do
  let rows ← (manifest.getObjValAs? (List (List String)) key).toOption
  rows.mapM fun row => match row with
    | name :: type :: indices => some ⟨name, type, indices⟩
    | _ => none

/-- The values offered for a telescope: one `{type, id, indices}` under each field's name. -/
def witnessesIn (fields : List Field) (offered : Json) : Option (List Witness) :=
  fields.mapM fun f => do
    let w ← (offered.getObjVal? f.name).toOption
    let type ← (w.getObjValAs? String "type").toOption
    let id ← (w.getObjValAs? String "id").toOption
    some { type, id, indices := (w.getObjValAs? (List String) "indices").toOption.getD [] }

/-- Validate a nominal dependent contract telescope (`inputs` / `outcomes`) through the unified
`MDep.check` engine via `ContractBridge` (`contract_mdep_iff`), returning the extended witness
environment on acceptance. -/
def checkContract (env : Env) (fields : List Field) (offered : Json) : Option Env :=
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
