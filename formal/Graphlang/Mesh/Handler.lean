import Graphlang.Mesh.Stream

/-!
# Handlers and scopes

A capability is reached by a request to a handler that is in scope. Scopes nest; the
innermost registration wins; leaving a scope removes what was registered in it. Holding a
capability's name gives neither a handler nor permission: a request without a grant is
refused before any handler is looked up.

This is the second way an application uses graphlang: it keeps its own capabilities and
registers handlers for them. A handler answers with a stream, so none, one and many answers
need no separate cases.

Sources: fos `register` / `bound` / `Receiver.receive`, robo1 `register_provider` and
`admit_goal` (permission, then chain, then dispatch), pudding `Plugins.Registry`,
graphlang `Scopes` (push / pop / register / resolve outward).
-/

namespace Graphlang.Mesh

inductive Outcome (N : Type) where
  | answers (stream : Running N)
  | refused
  | unhandled

abbrev Handler (N : Type) := N → Outcome N
abbrev Scope (C N : Type) := List (C × Handler N)
/-- Innermost scope first. -/
abbrev Scopes (C N : Type) := List (Scope C N)

variable {C N : Type} [DecidableEq C]

def lookup (c : C) : Scope C N → Option (Handler N)
  | [] => none
  | (c', h) :: rest => if c' = c then some h else lookup c rest

def resolve (c : C) : Scopes C N → Option (Handler N)
  | [] => none
  | s :: outer =>
    match lookup c s with
    | some h => some h
    | none => resolve c outer

def register (c : C) (h : Handler N) : Scopes C N → Scopes C N
  | [] => [[(c, h)]]
  | s :: outer => ((c, h) :: s) :: outer

def push (ss : Scopes C N) : Scopes C N := [] :: ss

def pop : Scopes C N → Scopes C N
  | [] => []
  | _ :: outer => outer

theorem resolve_register_same (c : C) (h : Handler N) (ss : Scopes C N) :
    resolve c (register c h ss) = some h := by
  cases ss <;> simp [register, resolve, lookup]

theorem resolve_register_other {c c' : C} (hne : c' ≠ c) (h : Handler N) (ss : Scopes C N) :
    resolve c (register c' h ss) = resolve c ss := by
  cases ss <;> simp [register, resolve, lookup, hne]

/-- Opening a scope hides nothing. -/
theorem resolve_push (c : C) (ss : Scopes C N) : resolve c (push ss) = resolve c ss := by
  simp [push, resolve, lookup]

omit [DecidableEq C] in
/-- A handler registered inside a scope is gone when the scope closes. -/
theorem pop_register_push (c : C) (h : Handler N) (ss : Scopes C N) :
    pop (register c h (push ss)) = ss := rfl

/-- An inner registration shadows an outer one without destroying it. -/
theorem shadow_restores (c : C) (inner outer : Handler N) (ss : Scopes C N) :
    resolve c (pop (register c inner (push (register c outer ss)))) = some outer := by
  rw [pop_register_push, resolve_register_same]

def invoke (grant : C → Bool) (ss : Scopes C N) (c : C) (payload : N) : Outcome N :=
  if grant c then
    match resolve c ss with
    | some h => h payload
    | none => .unhandled
  else .refused

/-- Without a grant the request is refused, whatever handlers exist. -/
theorem invoke_ungranted {grant : C → Bool} {c : C} (h : grant c = false)
    (ss : Scopes C N) (x : N) : invoke grant ss c x = .refused := by
  simp [invoke, h]

/-- With a grant, the request reaches exactly the handler the application registered. -/
theorem invoke_registered {grant : C → Bool} {c : C} (hg : grant c = true)
    (h : Handler N) (ss : Scopes C N) (x : N) :
    invoke grant (register c h ss) c x = h x := by
  simp [invoke, hg, resolve_register_same]

/-- A grant alone is not a handler. -/
theorem invoke_unhandled {grant : C → Bool} {c : C} (hg : grant c = true)
    {ss : Scopes C N} (hr : resolve c ss = none) (x : N) :
    invoke grant ss c x = .unhandled := by
  simp [invoke, hg, hr]

/-- Registering one capability does not change how any other is served. -/
theorem invoke_register_other {grant : C → Bool} {c c' : C} (hne : c' ≠ c)
    (h : Handler N) (ss : Scopes C N) (x : N) :
    invoke grant (register c' h ss) c x = invoke grant ss c x := by
  simp [invoke, resolve_register_other hne]

end Graphlang.Mesh
