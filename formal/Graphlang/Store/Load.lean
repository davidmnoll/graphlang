import Graphlang.Store.Graph
import Graphlang.Store.Values

/-! The objects and triples that a caller may see, as the query languages are given them. -/

namespace PuddingDB
open Merkle Log Graph

/-! ### What a view means -/

/-- The objects that can be reached from some values by following their edges, including themselves. -/
inductive Reachable (roots : Value → Prop) : Value → Prop
  | root {v : Value} : roots v → Reachable roots v
  | edge {v : Value} {edges : List (Atom × Value)} {e : Atom × Value} :
      Reachable roots v → v.edges? = some edges → e ∈ edges → Reachable roots e.2

/-- A value's own triples, as pairs of an edge and a child. Literals have none. -/
def Value.pairs (v : Value) : List Pair :=
  match v.edges? with
  | none => []
  | some edges => (atomHash headEdge, atomHash v.head) :: edges.map fun e => (atomHash e.1, e.2.hash)

/-- What has been loaded. `links` says where each object is stored, so that a hash is never enough on its
own to treat two objects as the same. -/
structure Loaded where
  objects : Array (Hash × Value) := #[]
  values : Std.HashMap Hash Value := {}
  links : Std.HashMap Hash Link := {}
  triples : List Triple := []

/-- These are exactly the given objects and their triples, and no two of them have the same hash. -/
structure Loaded.Exact (b : Loaded) (visible : Value → Prop) : Prop where
  values : ∀ h v, b.values[h]? = some v ↔ visible v ∧ v.hash = h
  objects : ∀ h v, (h, v) ∈ b.objects ↔ visible v ∧ v.hash = h
  triples : ∀ t, t ∈ b.triples ↔ ∃ v, visible v ∧ v.hash = t.parent ∧ (t.edge, t.child) ∈ v.pairs

/-! ### Loading -/

def Loaded.add (b : Loaded) (stored : Stored) (value : Value) (pairs : List Pair) : Loaded where
  objects := b.objects.push (stored.hash, value)
  values := b.values.insert stored.hash value
  links := b.links.insert stored.hash stored.link
  triples := pairs.foldl (fun ts p => ⟨stored.hash, p.1, p.2⟩ :: ts) b.triples

/-! ### Reachable values -/

theorem Reachable.mono {p q : Value → Prop} (h : ∀ v, p v → q v) {v : Value} (r : Reachable p v) : Reachable q v := by
  induction r with
  | root hv => exact .root (h _ hv)
  | edge _ edges mem ih => exact .edge ih edges mem

def Closed (p : Value → Prop) : Prop :=
  ∀ v edges, p v → v.edges? = some edges → ∀ e ∈ edges, p e.2

theorem Reachable.closed (p : Value → Prop) : Closed (Reachable p) := fun _ _ h edges _ he => .edge h edges he

theorem Reachable.sub {p q : Value → Prop} (closed : Closed q) (h : ∀ v, p v → q v) {v : Value}
    (r : Reachable p v) : q v := by
  induction r with
  | root hv => exact h _ hv
  | edge _ edges mem ih => exact closed _ _ ih edges _ mem

/-- What can be reached from one value. -/
abbrev Below (v : Value) : Value → Prop := Reachable (· = v)

/-- A closed set that has a value also has everything that can be reached from it. -/
theorem below_sub {q : Value → Prop} (closed : Closed q) {v w : Value} (hv : q v) (r : Below v w) : q w := by
  refine Reachable.sub closed (fun u hu => ?_) r
  rw [hu]
  exact hv

theorem below_iff {v : Value} {edges : List (Atom × Value)} (h : v.edges? = some edges) (w : Value) :
    Below v w ↔ w = v ∨ ∃ e ∈ edges, Below e.2 w := by
  constructor
  · intro r
    induction r with
    | root eq => exact .inl eq
    | @edge u es e _ hes he ih =>
      rcases ih with rfl | ⟨x, hx, hr⟩
      · rw [h] at hes
        cases hes
        exact .inr ⟨e, he, .root rfl⟩
      · exact .inr ⟨x, hx, .edge hr hes he⟩
  · rintro (rfl | ⟨e, he, r⟩)
    · exact .root rfl
    · exact below_sub (Reachable.closed _) (.edge (.root rfl) h he) r

theorem below_literal {v : Value} (h : v.edges? = none) (w : Value) : Below v w ↔ w = v := by
  constructor
  · intro r
    induction r with
    | root eq => exact eq
    | edge _ hes _ ih => rw [ih, h] at hes; cases hes
  · rintro rfl; exact .root rfl

theorem below_size {v w : Value} (r : Below v w) : sizeOf w ≤ sizeOf v := by
  induction r with
  | root eq => rw [eq]; exact Nat.le_refl _
  | edge _ hes he ih => exact Nat.le_trans (Nat.le_of_lt (Value.sizeOf_edge hes he)) ih

end PuddingDB
