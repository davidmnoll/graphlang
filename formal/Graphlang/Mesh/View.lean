import Graphlang.Mesh.Types

/-!
# Handles on data

`Mesh/Handle` is the handle of the protocol: a grant and a path. This is the same idea over
a `Source`: a view is where you were let in, the keys you have walked since, and where that
put you. The only way to get a view somewhere is to step there by key from a view you
already hold, so a view reaches exactly what its root leads to, and an address on its own
gives nothing (fos: "nothing outside these steps is reached").

Views respect types: from a view on a term of a product type, each key the type lists leads
to a term of the type listed there.

`Mesh/Held` joins this to `Mesh/Handle`: the keys a view has walked are the path of its
protocol handle.
-/

namespace Graphlang.Mesh

structure View (A : Type) where
  root : A
  path : List A
  here : A

namespace View

variable {A : Type} [DecidableEq A]

def «open» (a : A) : View A := ⟨a, [], a⟩

def rows (S : Source A) (v : View A) : List (A × A) := S.rows v.here

/-- Step down by key, if the key is offered here. -/
def step (S : Source A) (v : View A) (k : A) : Option (View A) :=
  (S.step? v.here k).map fun b => ⟨v.root, v.path ++ [k], b⟩

/-- The views obtainable from one opened at `r`. -/
inductive Derived (S : Source A) (r : A) : View A → Prop where
  | opened : Derived S r (View.open r)
  | step {v v' : View A} {k : A} : Derived S r v → v.step S k = some v' → Derived S r v'

theorem walk_snoc (S : Source A) : ∀ (p : List A) (a k : A),
    S.walk a (p ++ [k]) = (S.walk a p).bind fun b => S.step? b k
  | [], a, k => by simp [Source.walk]
  | j :: p, a, k => by
    simp only [List.cons_append, Source.walk]
    cases S.step? a j with
    | none => rfl
    | some b => simpa using walk_snoc S p b k

/-- A view stands exactly where its recorded path leads from its root. -/
theorem Derived.reach {S : Source A} {r : A} {v : View A} (d : Derived S r v) :
    v.root = r ∧ S.walk r v.path = some v.here := by
  induction d with
  | opened => exact ⟨rfl, rfl⟩
  | step _ hs ih =>
    rename_i v v' k
    simp only [View.step, Option.map_eq_some_iff] at hs
    obtain ⟨b, hb, rfl⟩ := hs
    exact ⟨ih.1, by rw [walk_snoc, ih.2]; simpa using hb⟩

/-- Every step a view takes follows a row that is really there. -/
theorem step_row {S : Source A} {v v' : View A} {k : A} (h : v.step S k = some v') :
    (v'.here, k) ∈ S.rows v.here := by
  simp only [View.step, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact Source.step?_row hb

/-- From a view on a term of a product type, each key the type lists leads to a term of
the type listed there. -/
theorem typed_step {S : Source A} {rd : A → Reading A} {T B k : A} {v : View A}
    (h : S.Inhabits rd T v.here) (hu : S.isUnit T = false) (hp : rd T = .product)
    (hB : (B, k) ∈ S.rows T) : ∃ b ∈ S.under v.here k, S.Inhabits rd B b := by
  obtain ⟨b, hb, hty⟩ := h.field hu hp hB
  exact ⟨b, Source.mem_under.2 hb, hty⟩

end View

end Graphlang.Mesh
