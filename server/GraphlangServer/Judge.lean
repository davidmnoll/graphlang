import Graphlang.Mesh.Judge
import GraphlangAccounts.Tokens
import GraphlangServer.Eval
import GraphlangServer.DepCheck

/-!
# Unified runtime `T ≥ W` (`SolSpace`) judgment engine

Consolidates the three previously split runtime engines into one judgment module backed by
`Graphlang.Mesh.Judge`:

1. **Authority (`Authority`)**: represents token `Limits` intersected with signed delegation
   `Caveat` steps as a portable `Mesh.Judge.AuthoritySpec` node (`toNode` / `ofNode`), so
   local ACL checks, evaluation variable filtering, handler invocation, and remote spatial
   `eval_at` hops all check the exact same `A ≥ r` bound (`spatial_transport_no_widening`).
2. **Dependent typing & contracts (`checkType`, `checkContract`)**: validates handler inputs,
   handler answers, and continuation results against `MDep.check` (`T ≥ v`).
3. **Modal & substructural evaluation (`evaluate`)**: evaluates a term under `(mode, linear,
   affine)` against the authority-filtered workspace and checks `expectedType ≥ v` in one
   unified `(T, W)` pass returning `Verdict`.
-/

namespace Graphlang.Judge

open Lean Fos.Core.Finite Graphlang.Mesh Graphlang.Mesh.Judge

/-- Runtime authority boundary for an authenticated actor: identity + portable `AuthoritySpec`
(`Limits` ∩ delegation `steps`), encodable as a pure `FNode` for cross-place spatial hops. -/
structure Authority where
  id : String
  login : String
  admin : Bool
  spec : AuthoritySpec
  deriving BEq

/-- Construct an `Authority` from an account's `Limits` and verified delegation caveat steps. -/
def Authority.ofLimits (id login : String) (admin : Bool)
    (limits : Pudding.Auth.Limits) (steps : List (List Caveat)) : Authority :=
  { id, login, admin
    spec := {
      ops := limits.ops.map Array.toList
      read := limits.read.map Array.toList
      write := limits.write.map Array.toList
      steps } }

/-- Fail-closed authority (admits no rights), used if a remote `eval_at` omits or corrupts its
portable authority node. -/
def Authority.denyAll (id login : String) (admin : Bool) : Authority :=
  { id, login, admin, spec := { steps := [[]] } }

/-- Check `A ≥ r` (authority admits right `r`). -/
def Authority.admits (opName : Tag → String) (a : Authority) (r : Right String) : Bool :=
  a.spec.admits opName r

/-- Check `A ≥ (path, .goal)` for capability/variable visibility and invocation. -/
def Authority.permitsGoal (parsePath : List String → Path String) (opName : Tag → String)
    (a : Authority) (path : List String) : Bool :=
  a.spec.admits opName (parsePath path, .goal)

/-- List of caveat predicates for `Mesh.Protocol.receive` (matches `AuthoritySpec.admits`). -/
def Authority.caveatPreds (opName : Tag → String) (a : Authority) : List (Right String → Bool) :=
  a.spec.limitsAdmits opName :: a.spec.steps.map caveatAdmits

/-- Encode the authority boundary as a portable `FNode` (`Mesh.Judge.decAuthority_encAuthority`). -/
def Authority.toNode (a : Authority) : FNode :=
  encAuthority a.spec

/-- Decode a portable authority `FNode` received across a spatial hop. -/
def Authority.ofNode (id login : String) (admin : Bool) (n : FNode) : Option Authority :=
  (decAuthority n).map fun spec => { id, login, admin, spec }

/-- Check dependent modal type `T ≥ val` at frame stack `frames` (`MDep.check`). -/
def checkType (spec : DepCheck.Spec) (frames : List FNode) (val : FNode) : Bool :=
  DepCheck.check spec frames val

/-- Check nominal dependent telescope contract `fields ≥ offered` via `MDep.check` (`ContractBridge`). -/
def checkContract (env : Env) (fields : List Field) (offered : FNode) : Option Env :=
  DepCheck.checkContract env fields offered

/-- Uniform verdict of the unified `(T, W)` judgment (`evaluate`). -/
inductive Verdict where
  | ok (status : Option String) (values : List FNode) (unbound : List (List String))
  | refused (reason : String) (detail : Json := .null)

/-- Unified `(T, W)` evaluation + modal/linear constraint + dependent type judgment.
Evaluates `term` in `bound` (already filtered by `Authority`), enforces `(mode, linear, affine)`,
and verifies `expectedType ≥ v` for every resulting value `v` at `frames`. -/
def evaluate (useModal : Bool) (mode : EvalMode) (bound : List (List String × FNode))
    (linear affine : List FNode) (term : FNode) (fuel : Nat)
    (expectedType : Option DepCheck.Spec := none) (frames : List FNode := []) : Verdict :=
  let typeOk (values : List FNode) : Bool :=
    match expectedType with
    | none => true
    | some spec => values.all (checkType spec frames)
  if useModal || !linear.isEmpty || !affine.isEmpty then
    match Eval.evaluateNamed mode bound linear affine term fuel with
    | .terminated values =>
      if typeOk values then .ok (some "terminated") values []
      else .refused "type_error" "continuation result failed dependent type check"
    | .suspended values =>
      let left := (values.flatMap Eval.refsIn).eraseDups
      if mode == .opaqueLookup then
        if typeOk values then .ok (some "suspended") values left
        else .refused "type_error" "continuation result failed dependent type check"
      else
        .refused "unbound" (toJson left)
    | .budgetExhausted _ => .refused "out_of_fuel"
    | .rejectedByConstraints => .refused "rejected_by_constraints"
  else
    let values := Eval.evaluate bound term fuel
    if values.isEmpty then .refused "out_of_fuel"
    else
      let left := (values.flatMap Eval.refsIn).eraseDups
      if !left.isEmpty then .refused "unbound" (toJson left)
      else if !typeOk values then
        .refused "type_error" "continuation result failed dependent type check"
      else .ok none values []

end Graphlang.Judge
