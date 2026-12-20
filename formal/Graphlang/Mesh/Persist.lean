import Graphlang.Mesh.Canon

/-!
# Persistence

To persist is a capability: to keep a node at a place, and to read what is kept there.
A place is a scope and a key, and the key is a node. Several writes are made at once, in order, or not at all.
What is read back is the node in its one form (`Mesh/Canon`), since a node is the set of
its rows and that is all that is kept of it.

This is all an instance may assume of whatever keeps its state: a place holds what was
last written to it (`held_keep_last`), and writing elsewhere leaves it alone
(`held_keep_untouched`). A commit written against one version and landing on another is
merged place by place (`mergeOne`): after one that merges, every place it wrote holds
what it wrote (`merge_held`) and every other place is as it was (`merge_frame`).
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

/-! ## Merging a commit

A commit is written against one version and lands on another. Each place it writes is
decided on its own, from what the place held where the commit was written (`before`),
what it holds where the commit lands (`now`), and what the commit would have it hold
(`wanted`). -/

inductive Merged where
  /-- The place has not changed since, and is to change: write it. -/
  | write
  /-- It already holds what is wanted. -/
  | same
  /-- It has changed since, to something else. -/
  | clash
  deriving DecidableEq, Repr

def mergeOne {α : Type} [DecidableEq α] (before now wanted : Option α) : Merged :=
  if now = before then (if wanted = now then .same else .write)
  else if now = wanted then .same else .clash

/-- A place nothing else has written never clashes. -/
theorem mergeOne_unchanged {α : Type} [DecidableEq α] (now wanted : Option α) :
    mergeOne now now wanted ≠ .clash := by
  unfold mergeOne
  split <;> split <;> simp_all

/-- Where nothing is to be done, the place already holds what is wanted. -/
theorem mergeOne_same {α : Type} [DecidableEq α] {before now wanted : Option α}
    (h : mergeOne before now wanted = .same) : now = wanted := by
  unfold mergeOne at h
  split at h
  · split at h
    · rename_i hw; exact hw.symm
    · cases h
  · split at h
    · rename_i hw; exact hw
    · cases h

namespace Table

/-- What becomes of one write of a commit made against `base` when it lands on `tip`. -/
def decide (base tip : Table) (w : Write) : Merged :=
  mergeOne (base.held w.place) (tip.held w.place) (w.node.map Canon.canon)

/-- The writes to make on `tip`, or the scopes in which the commit clashes with it. -/
def merge (base tip : Table) (ws : List Write) : Except (List String) (List Write) :=
  if ws.all (fun w => decide base tip w ≠ .clash) then .ok (ws.filter fun w => decide base tip w = .write)
  else .error ((ws.filter fun w => decide base tip w = .clash).map (·.place.scope))

/-- Among writes to different places, a place holds what its write says. -/
theorem held_keep_mem (t : Table) {ws : List Write} {w : Write} (hw : w ∈ ws)
    (only : ∀ x ∈ ws, x.place = w.place → x = w) :
    (t.keep ws).held w.place = w.node.map Canon.canon := by
  induction ws generalizing t with
  | nil => cases hw
  | cons x rest ih =>
    by_cases hx : x = w
    · subst hx
      by_cases hin : x ∈ rest
      · exact ih (t.write x) hin fun y hy => only y (List.mem_cons_of_mem _ hy)
      · have other : ∀ y ∈ rest, x.place ≠ y.place := fun y hy e =>
          hin ((only y (List.mem_cons_of_mem _ hy) e.symm) ▸ hy)
        have := held_keep_untouched (t.write x) rest other
        simpa [keep, List.foldl] using this.trans (held_write t x)
    · have hin : w ∈ rest := by
        rcases List.mem_cons.1 hw with h | h
        · exact absurd h.symm hx
        · exact h
      exact ih (t.write x) hin fun y hy => only y (List.mem_cons_of_mem _ hy)

/-- After a commit that merges, every place it wrote holds what it wrote. -/
theorem merge_held {base tip : Table} {ws apply : List Write} (h : merge base tip ws = .ok apply)
    {w : Write} (hw : w ∈ ws) (only : ∀ x ∈ ws, x.place = w.place → x = w) :
    ((tip.keep apply).held w.place) = w.node.map Canon.canon := by
  unfold merge at h
  split at h
  · rename_i hall
    cases h
    have sub : ∀ x, x ∈ ws.filter (fun w => decide base tip w = .write) → x ∈ ws :=
      fun x hx => (List.mem_filter.1 hx).1
    cases hd : decide base tip w with
    | write =>
      exact held_keep_mem tip (List.mem_filter.2 ⟨hw, by simp [hd]⟩) fun x hx => only x (sub x hx)
    | same =>
      have other : ∀ x ∈ ws.filter (fun w => decide base tip w = .write), w.place ≠ x.place := by
        intro x hx e
        have := only x (sub x hx) e.symm
        subst this
        have := (List.mem_filter.1 hx).2
        simp [hd] at this
      rw [held_keep_untouched tip _ other]
      exact mergeOne_same hd
    | clash =>
      have := List.all_eq_true.1 hall w hw
      simp [hd] at this
  · cases h

/-- And every place it did not write is as it was. -/
theorem merge_frame {base tip : Table} {ws apply : List Write} (h : merge base tip ws = .ok apply)
    {p : Place} (hp : ∀ w ∈ ws, p ≠ w.place) : (tip.keep apply).held p = tip.held p := by
  unfold merge at h
  split at h
  · cases h
    exact held_keep_untouched tip _ fun w hw => hp w (List.mem_filter.1 hw).1
  · cases h

end Table

end Graphlang.Mesh.Persist
