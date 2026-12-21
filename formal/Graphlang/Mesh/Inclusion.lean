import Graphlang.Mesh.Module
import Graphlang.Mesh.Protocol
import Graphlang.Mesh.Goal

/-! A module import names an endpoint, never a replacement principal. Its operation
selects exactly one ordinary protocol right. Transport admission still checks the
original caller at that right. An export can further restrict access. -/
namespace Graphlang.Mesh.Module

inductive Import where
  | query (scope : String)
  | subscribe (scope : String)
  | commit (scope : String)
  | handler (owner : String) (resource : List String) (mode : Mode)
  deriving DecidableEq, Repr

namespace Import

/-- No arbitrary path rewriting, nested dispatch, or unscoped store operation. -/
def decode : List String → Option Import
  | ["modules", "query", "store", s] => if s.isEmpty then none else some (.query s)
  | ["modules", "subscribe", "store", s] =>
    if s.isEmpty || s == "manifest" then none else some (.subscribe s)
  | ["modules", "commit", "store", s] => if s.isEmpty then none else some (.commit s)
  | "modules" :: op :: "cap" :: owner :: name :: rest =>
    if (owner :: name :: rest).any String.isEmpty then none
    else if op == "query" then some (.handler owner (name :: rest) .persistent)
    else if op == "invoke" then some (.handler owner (name :: rest) .linear)
    else none
  | _ => none

def target : Import → Path String
  | .query s => [.tag .store, .key s]
  | .subscribe s => [.tag .sub, .key s]
  | .commit s => [.tag .commit, .key s]
  | .handler owner resource _ => .tag .cap :: .key owner :: resource.map .key

/-- A query and a linear invocation may name the same path, but a handler
must opt into the requested operation with its actual discharge mode. -/
def exported (expected : Mode) (kind : String) (actual : Mode) : Bool :=
  expected == actual && kind == (if expected == .linear then "invoke" else "query")

/-- Only a read-only cell can be exported as data. A cell never handles
invocations, and a pool is excluded even if it also carries a variable flag. -/
def validExport (kind : String) (actual : Mode) (cell readOnly pool : Bool) : Bool :=
  if cell then exported .persistent kind actual && readOnly && !pool
  else exported actual kind actual && !readOnly && !pool

theorem no_mutable_cell (kind : String) (mode : Mode) (pool : Bool) :
    validExport kind mode true false pool = false := by simp [validExport]

theorem no_linear_as_query (kind : String) : exported .persistent kind .linear = false := rfl

theorem query_ne_commit (a b : String) : (query a).target ≠ (commit b).target := by
  simp [target]

/-- Selection changes the destination only. In particular the source token
and the signed request's body and predecessor stay attached. -/
def route {H N : Type} (i : Import) (e : Envelope String H N) : Envelope String H N :=
  { e with path := i.target }

variable {H N : Type} {base : Nat → Right String → Bool} {dead : Nat → Bool}
  {e : Envelope String H N} {i : Import}

def allowed (base : Nat → Right String → Bool) (dead : Nat → Bool)
    (i : Import) (e : Envelope String H N) : Bool :=
  e.verb == .goal && Token.authorized base dead (i.route e).auth ((i.route e).path, e.verb)

theorem native_right (h : allowed base dead i e = true) :
    e.verb = .goal ∧ Token.authorized base dead e.auth (i.target, .goal) = true := by
  simp [allowed, route] at h
  exact ⟨h.1, by rw [← h.1]; exact h.2⟩

/-- Re-export through any number of attenuating delegations cannot enable
a target the original caller could not use. -/
theorem relay_le (steps : List (Nat × (Right String → Bool)))
    (h : allowed base dead i {e with auth := e.auth.relay steps} = true) :
    allowed base dead i e = true := by
  simp only [allowed, route, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, Token.relay_le steps e.auth h.2⟩

theorem revoked (h : e.auth.live dead = false) : allowed base dead i e = false := by
  simp [allowed, route, Token.authorized, h]

/-- The protocol receiver verifies exactly the right selected by the import.
Even if the original envelope named an alias, successful delivery under a
relayed token implies authorization at the target before the first relay. -/
theorem delivered_le [DecidableEq H] (hash : Envelope String H N → H)
    (rc : Receiver String H) (steps : List (Nat × (Right String → Bool)))
    (goal : e.verb = .goal)
    (h : (receive base dead hash rc (i.route {e with auth := e.auth.relay steps})).2 = .delivered) :
    Token.authorized base dead e.auth (i.target, .goal) = true := by
  unfold receive at h
  split at h
  · rename_i ok
    rw [← goal]
    exact Token.relay_le steps e.auth ok
  · cases h

/-- Refusal at the native right leaves the chain untouched. -/
theorem denied_unchanged [DecidableEq H] (hash : Envelope String H N → H)
    (rc : Receiver String H) (goal : e.verb = .goal)
    (h : allowed base dead i e = false) :
    receive base dead hash rc (i.route e) = (rc, .refused) := by
  apply receive_unauthorized
  simp [allowed, route, goal] at h ⊢
  exact h

/-- Compose with any stateful module. Denial produces no output and leaves
the private state untouched. -/
@[reducible] def guard (base : Nat → Right String → Bool) (dead : Nat → Bool)
    (i : Import) {O : Type} (m : Module (Envelope String H N) O) :
    Module (Envelope String H N) O where
  State := m.State
  step s msg := if allowed base dead i msg then m.step s (i.route msg) else (s, [])

theorem denied {O : Type} (m : Module (Envelope String H N) O) (s : m.State)
    (h : allowed base dead i e = false) :
    (guard base dead i m).step s e = (s, []) := by simp [guard, h]

end Import
end Graphlang.Mesh.Module
