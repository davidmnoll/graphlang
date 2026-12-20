import Graphlang.Mesh.Rows
import Graphlang.Kernel.Finite

/-!
# One form for each node

A node is a set of rows (`Mesh/Rows`), but `FNode` is a list of them, so one node can be
written as many lists. `canon` picks one: every row's two nodes in their own form first,
then the rows sorted with no repeats. Two lists with the same rows have the same form
(`canon_ext`), so the order rows were written in and how often each was written cannot be
told from it. That makes `canon a = canon b` the equality of nodes.

The order is by key and then value, each compared structurally (`cmp`). Any strict total
order would do; this one needs no hashing.
-/

namespace Graphlang.Mesh.Canon

open Fos.Core.Finite

/-! ## A total order on nodes -/

mutual
  def cmp : FNode → FNode → Ordering
    | .mk a, .mk b => cmpRows a b
  /-- Row by row, the key before the value. A list that runs out first is less. -/
  def cmpRows : FRowList → FRowList → Ordering
    | .nil, .nil => .eq
    | .nil, .cons _ _ _ => .lt
    | .cons _ _ _, .nil => .gt
    | .cons l r t, .cons l' r' t' => (cmp r r').then ((cmp l l').then (cmpRows t t'))
end

theorem then_eq_lt {a b : Ordering} : a.then b = .lt ↔ a = .lt ∨ (a = .eq ∧ b = .lt) := by
  cases a <;> simp [Ordering.then]

theorem then_eq_eq {a b : Ordering} : a.then b = .eq ↔ a = .eq ∧ b = .eq := by
  cases a <;> simp [Ordering.then]

theorem then_eq_gt {a b : Ordering} : a.then b = .gt ↔ a = .gt ∨ (a = .eq ∧ b = .gt) := by
  cases a <;> simp [Ordering.then]

mutual
  theorem cmp_refl : ∀ a : FNode, cmp a a = .eq
    | .mk a => by rw [cmp]; exact cmpRows_refl a
  theorem cmpRows_refl : ∀ a : FRowList, cmpRows a a = .eq
    | .nil => by rw [cmpRows]
    | .cons l r t => by rw [cmpRows, cmp_refl r, cmp_refl l, cmpRows_refl t]; rfl
end

mutual
  theorem cmp_eq : ∀ {a b : FNode}, cmp a b = .eq → a = b
    | .mk a, .mk b, h => by rw [cmp] at h; rw [cmpRows_eq h]
  theorem cmpRows_eq : ∀ {a b : FRowList}, cmpRows a b = .eq → a = b
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _ _, h => by rw [cmpRows] at h; cases h
    | .cons _ _ _, .nil, h => by rw [cmpRows] at h; cases h
    | .cons l r t, .cons l' r' t', h => by
      rw [cmpRows, then_eq_eq, then_eq_eq] at h
      rw [cmp_eq h.1, cmp_eq h.2.1, cmpRows_eq h.2.2]
end

mutual
  theorem cmp_swap : ∀ a b : FNode, cmp b a = (cmp a b).swap
    | .mk a, .mk b => by rw [cmp, cmp]; exact cmpRows_swap a b
  theorem cmpRows_swap : ∀ a b : FRowList, cmpRows b a = (cmpRows a b).swap
    | .nil, .nil => by rw [cmpRows]; rfl
    | .nil, .cons _ _ _ => by rw [cmpRows, cmpRows]; rfl
    | .cons _ _ _, .nil => by rw [cmpRows, cmpRows]; rfl
    | .cons l r t, .cons l' r' t' => by
      rw [cmpRows, cmpRows, cmp_swap r r', cmp_swap l l', cmpRows_swap t t']
      cases cmp r r' <;> cases cmp l l' <;> cases cmpRows t t' <;> rfl
end

mutual
  theorem cmp_trans : ∀ {a b c : FNode}, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
    | .mk a, .mk b, .mk c, h1, h2 => by
      rw [cmp] at h1 h2 ⊢
      exact cmpRows_trans h1 h2
  theorem cmpRows_trans : ∀ {a b c : FRowList},
      cmpRows a b = .lt → cmpRows b c = .lt → cmpRows a c = .lt
    | .nil, .nil, _, h1, _ => by rw [cmpRows] at h1; cases h1
    | .nil, .cons _ _ _, .nil, _, h2 => by rw [cmpRows] at h2; cases h2
    | .nil, .cons _ _ _, .cons _ _ _, _, _ => by rw [cmpRows]
    | .cons _ _ _, .nil, _, h1, _ => by rw [cmpRows] at h1; cases h1
    | .cons _ _ _, .cons _ _ _, .nil, _, h2 => by rw [cmpRows] at h2; cases h2
    | .cons l r t, .cons l' r' t', .cons l'' r'' t'', h1, h2 => by
      rw [cmpRows, then_eq_lt, then_eq_lt] at h1 h2 ⊢
      rcases h1 with hr | ⟨hr, hl | ⟨hl, ht⟩⟩
      · rcases h2 with hr' | ⟨hr', _⟩
        · exact .inl (cmp_trans hr hr')
        · rw [← cmp_eq hr']; exact .inl hr
      · rcases h2 with hr' | ⟨hr', hl' | ⟨hl', _⟩⟩
        · rw [cmp_eq hr]; exact .inl hr'
        · rw [cmp_eq hr]; exact .inr ⟨hr', .inl (cmp_trans hl hl')⟩
        · rw [cmp_eq hr, ← cmp_eq hl']; exact .inr ⟨hr', .inl hl⟩
      · rcases h2 with hr' | ⟨hr', hl' | ⟨hl', ht'⟩⟩
        · rw [cmp_eq hr]; exact .inl hr'
        · rw [cmp_eq hr, cmp_eq hl]; exact .inr ⟨hr', .inl hl'⟩
        · rw [cmp_eq hr, cmp_eq hl]; exact .inr ⟨hr', .inr ⟨hl', cmpRows_trans ht ht'⟩⟩
end

/-- Rows ordered by key, then by value. -/
def rowOrder : Rows.StrictOrder (FNode × FNode) where
  lt p q := (cmp p.2 q.2).then (cmp p.1 q.1) = .lt
  irrefl p := by simp [cmp_refl, Ordering.then]
  trans := by
    intro p q s h1 h2
    rw [then_eq_lt] at h1 h2 ⊢
    rcases h1 with h | ⟨h, h'⟩
    · rcases h2 with g | ⟨g, _⟩
      · exact .inl (cmp_trans h g)
      · rw [← cmp_eq g]; exact .inl h
    · rcases h2 with g | ⟨g, g'⟩
      · rw [cmp_eq h]; exact .inl g
      · rw [cmp_eq h]; exact .inr ⟨g, cmp_trans h' g'⟩
  total p q := by
    have swap2 := cmp_swap p.2 q.2
    have swap1 := cmp_swap p.1 q.1
    cases h2 : cmp p.2 q.2 with
    | lt => exact .inr (.inl (by simp [h2, Ordering.then]))
    | gt => exact .inr (.inr (by simp [swap2, h2, Ordering.then]))
    | eq =>
      cases h1 : cmp p.1 q.1 with
      | lt => exact .inr (.inl (by simp [h2, h1, Ordering.then]))
      | gt => exact .inr (.inr (by simp [swap2, swap1, h2, h1, Ordering.then]))
      | eq => exact .inl (Prod.ext (cmp_eq h1) (cmp_eq h2))

instance : DecidableRel rowOrder.lt := fun p q =>
  inferInstanceAs (Decidable ((cmp p.2 q.2).then (cmp p.1 q.1) = .lt))

/-! ## The form -/

mutual
  /-- A node's one form: its rows' nodes in their forms, sorted, each once. -/
  def canon : FNode → FNode
    | .mk rows => ofFRows (Rows.canon rowOrder (canonRows rows))
  def canonRows : FRowList → List (FNode × FNode)
    | .nil => []
    | .cons l r t => (canon l, canon r) :: canonRows t
end

theorem canonRows_eq : ∀ rows : FRowList,
    canonRows rows = (frowListToList rows).map fun p => (canon p.1, canon p.2)
  | .nil => rfl
  | .cons l r t => by simp [canonRows, frowListToList, canonRows_eq t]

theorem canon_ofFRows (rs : List (FNode × FNode)) :
    canon (ofFRows rs) = ofFRows (Rows.canon rowOrder (rs.map fun p => (canon p.1, canon p.2))) := by
  have h := canonRows_eq (listToFRowList rs)
  have hl : frowListToList (listToFRowList rs) = rs := fRows_ofFRows rs
  rw [hl] at h
  show ofFRows (Rows.canon rowOrder (canonRows (listToFRowList rs))) = _
  rw [h]

/-- The rows of a node's form are the forms of its rows. -/
theorem mem_canon {n : FNode} {z : FNode × FNode} :
    z ∈ fRows (canon n) ↔ ∃ p ∈ fRows n, z = (canon p.1, canon p.2) := by
  cases n with
  | mk rows =>
    rw [canon, fRows_ofFRows, Rows.mem_canon, canonRows_eq]
    simp only [List.mem_map, fRows]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

/-- Nodes with the same rows, in whatever order and however often, have the same form. -/
theorem canon_ext {a b : List (FNode × FNode)} (h : ∀ z, z ∈ a ↔ z ∈ b) :
    canon (ofFRows a) = canon (ofFRows b) := by
  rw [canon_ofFRows, canon_ofFRows]
  refine congrArg ofFRows (Rows.canon_ext rowOrder fun z => ?_)
  simp only [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (h p).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (h p).2 hp, rfl⟩

/-- Writing a row again changes nothing. -/
theorem canon_repeat (x : FNode × FNode) (rs : List (FNode × FNode)) :
    canon (ofFRows (x :: x :: rs)) = canon (ofFRows (x :: rs)) :=
  canon_ext fun z => by simp

/-- Nor does the order rows are written in. -/
theorem canon_swap (x y : FNode × FNode) (rs : List (FNode × FNode)) :
    canon (ofFRows (x :: y :: rs)) = canon (ofFRows (y :: x :: rs)) :=
  canon_ext fun z => by simp [or_left_comm]

/-- A node with at most one row, each of whose nodes is its own form, is its own form.
Scalars, keys and positions are all built this way. -/
theorem canon_row {l r : FNode} (hl : canon l = l) (hr : canon r = r) :
    canon (FNode.row l r) = FNode.row l r := by
  show ofFRows (Rows.canon rowOrder [(canon l, canon r)]) = _
  rw [hl, hr]; rfl

theorem canon_zero : canon fZero = fZero := rfl

/-- The same node. -/
def same (a b : FNode) : Bool := canon a == canon b

example :
    canon (ofFRows [(fOne, fOne), (fZero, fOne), (fOne, fOne), (fOne, fZero)]) =
      ofFRows [(fOne, fZero), (fZero, fOne), (fOne, fOne)] := by decide

end Graphlang.Mesh.Canon
