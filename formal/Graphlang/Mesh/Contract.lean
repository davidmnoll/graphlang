/-!
# Contracts

A contract is a telescope of named fields. Each field has a nominal type indexed by the
identities of earlier fields, so a value is acceptable only together with the particular
resources it is about: a photo of one target is not a photo of another. There is no
expression evaluation; indices are compared as identities.

Sources: robo1 `shared/composition` (`[name, nominalType, ...indexNames]`, runtime values
`{type, id, indices}`, `validate`). Structural types of stored values are `Schema` and
`Matches` in `Graphlang.Store`.
-/

namespace Graphlang.Mesh

structure Field where
  name : String
  type : String
  indices : List String
  deriving DecidableEq, Repr

structure Witness where
  type : String
  id : String
  indices : List String
  deriving DecidableEq, Repr

/-- Fields bound so far, newest first. -/
abbrev Env := List (String × Witness)

def Env.idOf (env : Env) (name : String) : Option String :=
  (env.lookup name).map (·.id)

/-- The identities a field's indices must carry, given what is already bound. -/
def expected (env : Env) (f : Field) : Option (List String) :=
  f.indices.mapM env.idOf

def validate (env : Env) : List Field → List Witness → Option Env
  | [], [] => some env
  | f :: fs, w :: ws =>
    if w.type = f.type ∧ expected env f = some w.indices then
      validate ((f.name, w) :: env) fs ws
    else none
  | _, _ => none

/-- What it means for values to inhabit a telescope. -/
inductive Inhabits : Env → List Field → List Witness → Env → Prop where
  | nil (env : Env) : Inhabits env [] [] env
  | cons {env env' : Env} {f : Field} {w : Witness} {fs : List Field} {ws : List Witness} :
      w.type = f.type → expected env f = some w.indices →
      Inhabits ((f.name, w) :: env) fs ws env' → Inhabits env (f :: fs) (w :: ws) env'

/-- The checker accepts exactly the values that inhabit the telescope. -/
theorem validate_iff {env env' : Env} {fs : List Field} {ws : List Witness} :
    validate env fs ws = some env' ↔ Inhabits env fs ws env' := by
  constructor
  · intro h
    induction fs generalizing env ws with
    | nil =>
      cases ws with
      | nil => simp [validate] at h; subst h; exact .nil _
      | cons => simp [validate] at h
    | cons f fs ih =>
      cases ws with
      | nil => simp [validate] at h
      | cons w ws =>
        simp only [validate] at h
        split at h
        · rename_i hc; exact .cons hc.1 hc.2 (ih h)
        · cases h
  · intro h
    induction h with
    | nil => rfl
    | cons ht hi _ ih => simp only [validate, ht, hi, and_self, ↓reduceIte, ih]

/-- A value whose indices name a different resource is rejected. -/
theorem validate_wrong_index {env : Env} {f : Field} {w : Witness} {fs : List Field}
    {ws : List Witness} (h : expected env f ≠ some w.indices) :
    validate env (f :: fs) (w :: ws) = none := by
  simp [validate, h]

/-! robo1's `Capture@1`: `captured(photo : Photo(target))` given `target` and `arrival(target)`. -/

private def captureInputs : List Field :=
  [⟨"target", "Target", []⟩, ⟨"arrival", "Arrival", ["target"]⟩]
private def capturedOutcome : List Field := [⟨"photo", "Photo", ["target"]⟩]
private def bound : Env :=
  [("arrival", ⟨"Arrival", "a1", ["t1"]⟩), ("target", ⟨"Target", "t1", []⟩)]

example : validate [] captureInputs [⟨"Target", "t1", []⟩, ⟨"Arrival", "a1", ["t1"]⟩] = some bound := by
  decide
example : (validate bound capturedOutcome [⟨"Photo", "p1", ["t1"]⟩]).isSome = true := by decide
example : validate bound capturedOutcome [⟨"Photo", "p2", ["t2"]⟩] = none := by decide

end Graphlang.Mesh
