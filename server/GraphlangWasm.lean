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

def parseMode : String → Except String Fos.Core.Finite.EvalMode
  | "opaque" => pure .opaqueLookup
  | "structural" => pure .structural
  | "workspace" => pure (.workspace 1)
  | other => throw s!"unknown evaluation mode: {other}"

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
  let boxed := hasBox rawTerm
  let outerMode := modeOpt.getD .structural
  let initialFuel := (request.getObjValAs? Nat "fuel").toOption.getD maxFuel
  let resolvedJson ← if boxed then
      match ← evalBoxes outerMode bound initialFuel rawTerm with
      | none =>
        return Json.mkObj [
          ("status", Json.str "rejectedByConstraints"),
          ("values", Json.arr #[]),
          ("unbound", Json.arr #[])]
      | some j => pure j
    else pure rawTerm
  let term ← nodeOf resolvedJson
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
