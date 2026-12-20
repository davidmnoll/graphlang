import Graphlang.Mesh.Canon

/-!
# Persistence

To persist is a capability: to keep a node at a place, and to read what is kept there.
A place is a scope and a key, and the key is a node. Several writes are made at once, in order, or not at all.
What is read back is the node in its one form (`Mesh/Canon`), since a node is the set of
its rows and that is all that is kept of it.

This is all an instance may assume of whatever keeps its state: a place holds what was
last written to it (`held_keep_last`), and writing elsewhere leaves it alone
(`held_keep_untouched`).
-/

namespace Graphlang.Mesh.Persist
open Fos.Core.Finite

structure Place where
  scope : String
  /-- A key is a node, as every key is. A name is one kind of node. -/
  key : FNode
  deriving DecidableEq

/-- One write: the node now kept at a place, or nothing kept there. -/
structure Write where
  place : Place
  node : Option FNode

/-- Everything kept. -/
structure Table where
  rows : List (Place × FNode)

namespace Table

def empty : Table := ⟨[]⟩

def held (t : Table) (p : Place) : Option FNode := (t.rows.find? fun r => r.1 = p).map (·.2)

def write (t : Table) (w : Write) : Table :=
  let rest := t.rows.filter fun r => r.1 ≠ w.place
  match w.node with
  | some n => ⟨(w.place, Canon.canon n) :: rest⟩
  | none => ⟨rest⟩

def keep (t : Table) (ws : List Write) : Table := ws.foldl write t

def under (t : Table) (scope : String) : List (FNode × FNode) :=
  (t.rows.filter fun r => r.1.scope = scope).map fun r => (r.1.key, r.2)

private theorem find_filter_other (rows : List (Place × FNode)) {p q : Place} (h : p ≠ q) :
    ((rows.filter fun r => r.1 ≠ q).find? fun r => r.1 = p) = rows.find? fun r => r.1 = p := by
  rw [List.find?_filter]
  congr 1
  funext r
  by_cases hp : r.1 = p
  · simp [hp, h]
  · simp [hp]

private theorem find_filter_same (rows : List (Place × FNode)) (q : Place) :
    ((rows.filter fun r => r.1 ≠ q).find? fun r => r.1 = q) = none := by
  rw [List.find?_filter]
  refine List.find?_eq_none.2 fun x _ => ?_
  by_cases hq : x.1 = q <;> simp [hq]

/-- A place holds what was written to it. -/
theorem held_write (t : Table) (w : Write) : (t.write w).held w.place = w.node.map Canon.canon := by
  obtain ⟨place, node⟩ := w
  cases node with
  | none => simp only [write, held, find_filter_same, Option.map_none]
  | some n => simp [write, held]

/-- Writing to one place leaves the others as they were. -/
theorem held_write_other (t : Table) (w : Write) {p : Place} (h : p ≠ w.place) :
    (t.write w).held p = t.held p := by
  obtain ⟨place, node⟩ := w
  have hne : place ≠ p := fun e => h e.symm
  cases node with
  | none => simp only [write, held, find_filter_other _ h]
  | some n => simp only [write, held, List.find?, hne, decide_false, find_filter_other _ h]

theorem keep_nil (t : Table) : t.keep [] = t := rfl

theorem keep_append (t : Table) (a b : List Write) : t.keep (a ++ b) = (t.keep a).keep b := by
  simp [keep, List.foldl_append]

/-- After several writes, a place holds the last one made to it. -/
theorem held_keep_last (t : Table) (ws : List Write) (w : Write) :
    (t.keep (ws ++ [w])).held w.place = w.node.map Canon.canon := by
  rw [keep_append]
  exact held_write _ w

/-- Writes that do not name a place leave it as it was. -/
theorem held_keep_untouched (t : Table) (ws : List Write) {p : Place}
    (h : ∀ w ∈ ws, p ≠ w.place) : (t.keep ws).held p = t.held p := by
  induction ws generalizing t with
  | nil => rfl
  | cons w rest ih =>
    have := ih (t.write w) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simpa [keep, List.foldl] using this.trans (held_write_other t w (h w (List.mem_cons_self ..)))

end Table

end Graphlang.Mesh.Persist
