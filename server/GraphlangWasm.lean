import Std.Data.TreeMap.Basic
import GraphlangServer.Eval

/-!
# Evaluation as a library function

The evaluator the instance runs for `cap/eval`, as one function from a string to a string, so it
can be compiled to WebAssembly and called from a page or from Node with no instance behind it.

The request is JSON:

    {"term": …, "bound": [{"path": ["a", "b"], "value": …}, …], "fuel": 4}

`term` is read as `cap/eval` reads it (`{"ref": […]}` is a reference, `{"quote": …}` is literal
data, `{"rows": [[l, r], …]}` is a node given directly). `bound` gives the variables: each `value`
is taken literally. `fuel` is optional.

The answer is `{"values": […], "unbound": [[…], …]}`, where `unbound` lists the references still
standing in the values, or `{"error": "…"}`.
-/

namespace Graphlang.Wasm
open Lean Graphlang.Eval

def parsePathsField (request : Json) (key : String) : Except String (Option (List (List String))) :=
  match request.getObjVal? key with
  | .error _ => pure none
  | .ok j => do
    let paths : List (List String) ← fromJson? j
    return some paths

def run (input : String) : Except String Json := do
  let request ← Json.parse input
  let rawTerm := (request.getObjVal? "term").toOption.getD .null
  let entries := match request.getObjVal? "bound" with
    | .ok (.arr xs) => xs.toList
    | _ => []
  let bound ← entries.mapM fun entry => do
    let path ← entry.getObjValAs? (List String) "path"
    let value ← dataNode ((entry.getObjVal? "value").toOption.getD .null)
    return (path, value)
  let modeOpt ← match request.getObjVal? "mode" with
    | .error _ => pure none
    | .ok (.str s) => pure (some (← parseEvalMode s))
    | .ok _ => throw "mode must be a string (opaque, structural, or workspace)"
  let linearOpt ← parsePathsField request "linear"
  let affineOpt ← parsePathsField request "affine"
  let written ← nodeOf rawTerm
  let boxed := hasBox written
  let outerMode := modeOpt.getD .structural
  let initialFuel := (request.getObjValAs? Nat "fuel").toOption.getD maxFuel
  let term ← if boxed then
      match (evalBoxes outerMode bound initialFuel written).run with
      | none =>
        return Json.mkObj [
          ("status", Json.str "rejectedByConstraints"),
          ("values", Json.arr #[]),
          ("unbound", Json.arr #[])]
      | some (.error e) => throw e
      | some (.ok n) => pure n
    else pure written
  let fuel := (request.getObjValAs? Nat "fuel").toOption.getD ((refsIn term).length + 1)
  if !boxed && modeOpt.isNone && linearOpt.isNone && affineOpt.isNone then
    let values := evaluate bound term fuel
    let left := (values.flatMap refsIn).eraseDups
    return Json.mkObj [("values", Json.arr (values.map show_).toArray), ("unbound", toJson left)]
  else
    let lin := linearOpt.getD []
    let aff := affineOpt.getD []
    let (status, values) := match evaluateModal outerMode bound lin aff term fuel with
      | .terminated vs => ("terminated", vs)
      | .suspended vs => ("suspended", vs)
      | .budgetExhausted vs => ("budgetExhausted", vs)
      | .rejectedByConstraints => ("rejectedByConstraints", [])
    let left := (values.flatMap refsIn).eraseDups
    return Json.mkObj [
      ("status", Json.str status),
      ("values", Json.arr (values.map show_).toArray),
      ("unbound", toJson left)
    ]

@[export graphlang_eval]
def eval (input : String) : String :=
  match run input with
  | .ok j => j.compress
  | .error e => (Json.mkObj [("error", Json.str e)]).compress

end Graphlang.Wasm

namespace Graphlang.Wasm
open Lean Graphlang.Mesh Fos.Core.Finite

/-- Private to one instantiated WASM module. Keys name canonical graph nodes.
The version is local to this tab, never a server commit. -/
structure LocalStore where
  entries : Std.TreeMap String FNode := {}
  version : Nat := 0

@[export graphlang_store_empty]
def emptyStore (_ : String) : LocalStore := {}

private def localStep (s : LocalStore) (request : Json) : Except String (LocalStore × Json) := do
  let op ← request.getObjValAs? String "op"
  let target := fun n => Json.mkObj [("value", Eval.dataJson n), ("layout", .null)]
  let response := fun (store : LocalStore) fields =>
    (store, Json.mkObj (("id", Json.str (toString store.version)) :: fields))
  if op == "pointers" then
    let pre ← if (request.getObjVal? "prefix").isOk then request.getObjValAs? String "prefix" else pure ""
    let limit ← if (request.getObjVal? "limit").isOk then request.getObjValAs? Nat "limit" else pure s.entries.size
    let mut key := s.entries.getKeyGE? pre
    if (request.getObjVal? "after").isOk then
      let after ← request.getObjValAs? String "after"
      unless after.startsWith pre do throw "invalid continuation"
      key := s.entries.getKeyGT? after
    let mut rows := #[]
    let mut last := ""
    for _ in [:limit] do
      let some k := key | break
      unless k.startsWith pre do break
      rows := rows.push (Json.mkObj [("name", .str k), ("target", target (s.entries.get! k))])
      last := k
      key := s.entries.getKeyGT? k
    let next := if !rows.isEmpty && key.any (·.startsWith pre) then [("next", Json.str last)] else []
    return response s (("pointers", .arr rows) :: next)
  let key ← request.getObjValAs? String "name"
  if key.isEmpty then throw "empty pointer name"
  if op == "pointer" then
    return response s [("target", (s.entries[key]?.map target).getD .null)]
  let entries ← match op with
    | "put" => do
      let value ← Eval.dataNode (← request.getObjVal? "value")
      pure (s.entries.insert key value)
    | "delete" => pure (s.entries.erase key)
    | _ => throw "unknown store operation"
  return response ⟨entries, s.version + 1⟩ [("name", .str key)]

@[export graphlang_store_step]
def storeStep (s : LocalStore) (input : String) : LocalStore × String :=
  match Json.parse input >>= localStep s with
  | .ok (next, output) => (next, output.compress)
  | .error reason => (s, (Json.mkObj [("error", .str reason)]).compress)

end Graphlang.Wasm
