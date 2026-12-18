/-!
# Transactions

A transaction says what it expects to find and what it writes. If everything it expects is
there, all of its writes happen; otherwise none do. That is the whole mechanism, and it is
enough for a client to read, compute and write without a lock: it states what it read, and
if someone else changed any of it in between, the transaction does nothing and the client
reads again.

Proved: a transaction that fails changes nothing (`run_failed`); one that succeeds writes
everything it said (`run_written`) and touches nothing else (`run_untouched`); a write is
never silently overwritten by someone who had read the old value (`no_lost_update`); and
two transactions that do not touch what the other reads or writes give the same result in
either order (`run_comm`).

Sources: pudding `Transaction` and `State.Allows` (a commit against a base, three-way
merged), robo1's compare-and-set on chain heads, fos's linear policy.
-/

namespace Graphlang.Mesh

structure Tx (K V : Type) where
  expect : List (K × Option V) := []
  writes : List (K × V) := []

namespace Tx

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- Everything the transaction expects is as it expects. `none` expects nothing bound. -/
def holds (s : K → Option V) (tx : Tx K V) : Bool := tx.expect.all fun e => s e.1 == e.2

/-- The state after some writes, the last write to a key winning. -/
def put (s : K → Option V) : List (K × V) → K → Option V
  | [] => s
  | (k, v) :: rest => put (fun x => if x = k then some v else s x) rest

/-- All of it, or none of it. -/
def run (s : K → Option V) (tx : Tx K V) : (K → Option V) × Bool :=
  if tx.holds s then (put s tx.writes, true) else (s, false)

theorem run_failed {s : K → Option V} {tx : Tx K V} (h : tx.holds s = false) : tx.run s = (s, false) := by
  simp [run, h]

theorem put_untouched : ∀ (ws : List (K × V)) (s : K → Option V) {k : K},
    (∀ w ∈ ws, w.1 ≠ k) → put s ws k = s k
  | [], _, _, _ => rfl
  | (j, v) :: rest, s, k, h => by
    have hj : k ≠ j := fun e => h (j, v) (by simp) e.symm
    rw [put, put_untouched rest _ fun w hw => h w (by simp [hw])]
    simp [hj]

/-- A transaction touches nothing it does not write. -/
theorem run_untouched {s : K → Option V} {tx : Tx K V} {k : K} (h : ∀ w ∈ tx.writes, w.1 ≠ k) :
    (tx.run s).1 k = s k := by
  unfold run
  split
  · exact put_untouched tx.writes s h
  · rfl

theorem put_written : ∀ (ws : List (K × V)) (s : K → Option V) {k : K} {v : V},
    (ws.map (·.1)).Nodup → (k, v) ∈ ws → put s ws k = some v
  | (j, u) :: rest, s, k, v, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [put]
    rcases List.mem_cons.1 hm with he | hr
    · cases he
      rw [put_untouched rest _ fun w hw e => hn.1 (List.mem_map.2 ⟨w, hw, e⟩)]
      simp
    · exact put_written rest _ hn.2 hr

/-- A transaction that succeeds writes everything it said. -/
theorem run_written {s : K → Option V} {tx : Tx K V} (hok : tx.holds s = true)
    (hn : (tx.writes.map (·.1)).Nodup) {k : K} {v : V} (hm : (k, v) ∈ tx.writes) :
    (tx.run s).1 k = some v := by
  simp only [run, hok, ↓reduceIte]
  exact put_written tx.writes s hn hm

/-- No lost update: if one transaction changed a value, another that had read the old value
does nothing. -/
theorem no_lost_update {s : K → Option V} {a b : Tx K V} (hok : a.holds s = true)
    (hn : (a.writes.map (·.1)).Nodup) {k : K} {new : V} {old : Option V}
    (hw : (k, new) ∈ a.writes) (hr : (k, old) ∈ b.expect) (hne : old ≠ some new) :
    b.run (a.run s).1 = ((a.run s).1, false) := by
  apply run_failed
  have hval := run_written hok hn hw
  cases hb : b.holds (a.run s).1
  · rfl
  · simp only [holds, List.all_eq_true, beq_iff_eq] at hb
    exact absurd ((hb (k, old) hr).symm.trans hval) hne

theorem all_put {s : K → Option V} {ws : List (K × V)} : ∀ (es : List (K × Option V)),
    (∀ e ∈ es, ∀ w ∈ ws, w.1 ≠ e.1) →
    es.all (fun e => put s ws e.1 == e.2) = es.all (fun e => s e.1 == e.2)
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.all_cons]
    rw [put_untouched ws s (h e (by simp)), all_put es fun e' he' => h e' (by simp [he'])]

/-- A transaction is unaffected by writes to keys it does not read. -/
theorem holds_put {s : K → Option V} {tx : Tx K V} {ws : List (K × V)}
    (h : ∀ e ∈ tx.expect, ∀ w ∈ ws, w.1 ≠ e.1) : tx.holds (put s ws) = tx.holds s :=
  all_put tx.expect h

theorem put_comm : ∀ (xs ys : List (K × V)) (s : K → Option V),
    (∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) → put (put s xs) ys = put (put s ys) xs
  | [], _, _, _ => rfl
  | (k, v) :: rest, ys, s, h => by
    have hy : ∀ y ∈ ys, y.1 ≠ k := fun y hy e => h (k, v) (by simp) y hy e.symm
    have step : put (fun x => if x = k then some v else s x) ys =
        fun x => if x = k then some v else put s ys x := by
      funext x
      by_cases hx : x = k
      · subst hx
        rw [put_untouched ys _ hy]
        simp
      · simp only [hx, ↓reduceIte]
        clear h hy
        induction ys generalizing s with
        | nil => simp [put, hx]
        | cons y ys ih =>
          obtain ⟨j, u⟩ := y
          simp only [put]
          by_cases hjk : j = k
          · subst hjk
            have : (fun x => if x = j then some u else if x = j then some v else s x) =
                fun x => if x = j then some u else s x := by
              funext z; by_cases hz : z = j <;> simp [hz]
            rw [this]
          · have : (fun x => if x = j then some u else if x = k then some v else s x) =
                fun x => if x = k then some v else (fun z => if z = j then some u else s z) x := by
              funext z
              by_cases hz : z = j
              · subst hz; simp [hjk]
              · simp [hz]
            rw [this, ih]
    rw [put, put_comm rest ys _ fun x hx y hy => h x (by simp [hx]) y hy, put, step]

/-- Two transactions that do not touch what the other reads or writes give the same result
in either order. -/
theorem run_comm {s : K → Option V} {a b : Tx K V}
    (hab : ∀ e ∈ b.expect, ∀ w ∈ a.writes, w.1 ≠ e.1) (hba : ∀ e ∈ a.expect, ∀ w ∈ b.writes, w.1 ≠ e.1)
    (hww : ∀ x ∈ a.writes, ∀ y ∈ b.writes, x.1 ≠ y.1) :
    (b.run (a.run s).1).1 = (a.run (b.run s).1).1 := by
  by_cases ha : a.holds s = true <;> by_cases hb : b.holds s = true
  · simp [run, ha, hb, holds_put hab, holds_put hba, put_comm a.writes b.writes s hww]
  · simp [run, ha, hb, holds_put hab]
  · simp [run, ha, hb, holds_put hba]
  · simp [run, ha, hb]

/-- Writes made one after another are the writes made at once: this is what lets a
transaction be opened, written to in steps, and closed as one. -/
theorem put_append (s : K → Option V) : ∀ (xs ys : List (K × V)), put (put s xs) ys = put s (xs ++ ys)
  | [], _ => rfl
  | (k, v) :: rest, ys => by simp only [put, List.cons_append]; exact put_append _ rest ys

end Tx

/-! ## Squashing

A scope in the store is a set, and a change to it adds some members and removes others.
Several changes made in turn inside a transaction are closed as one change. `squash` is
that one change. It has exactly the effect of the two it replaces (`after_squash`), and it
is itself a change that could have been made directly: it removes only what was there and
adds only what was not (`squash_valid`). Something added and then removed inside the
transaction leaves no trace, and neither does something removed and put back.

A transaction opened inside another closes into it the same way, so nesting needs nothing
more: `squash` is associative in its effect (`after_squash` twice). -/

structure Change (V : Type) where
  add : List V := []
  remove : List V := []

namespace Change

variable {V : Type} [DecidableEq V]

/-- The members after a change. -/
def after (s : V → Bool) (c : Change V) : V → Bool :=
  fun x => (s x && !c.remove.contains x) || c.add.contains x

/-- A change is valid on a set when it removes only members and adds only non-members. -/
def Valid (s : V → Bool) (c : Change V) : Prop :=
  (∀ x ∈ c.remove, s x = true) ∧ (∀ x ∈ c.add, s x = false)

/-- Two changes in turn, as one. -/
def squash (c d : Change V) : Change V where
  add := c.add.filter (fun x => !d.remove.contains x) ++ d.add.filter (fun x => !c.remove.contains x)
  remove := c.remove.filter (fun x => !d.add.contains x) ++ d.remove.filter (fun x => !c.add.contains x)

/-- The squashed change does what the two did. -/
theorem after_squash {s : V → Bool} {c d : Change V} (hc : c.Valid s) (hd : d.Valid (after s c)) :
    after s (squash c d) = after (after s c) d := by
  funext x
  have h1 := hc.1 x
  have h2 := hc.2 x
  have h3 := hd.1 x
  have h4 := hd.2 x
  simp only [after, squash, List.contains_eq_mem, List.mem_append, List.mem_filter,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.decide_or, Bool.decide_and] at h3 h4 ⊢
  by_cases ha : x ∈ c.add <;> by_cases hr : x ∈ c.remove <;> by_cases hb : x ∈ d.add <;>
    by_cases hq : x ∈ d.remove <;> cases hs : s x <;> simp_all

/-- And it is a change that could have been made directly. -/
theorem squash_valid {s : V → Bool} {c d : Change V} (hc : c.Valid s) (hd : d.Valid (after s c)) :
    (squash c d).Valid s := by
  constructor
  · intro x hx
    simp only [squash, List.mem_append, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
      decide_eq_false_iff_not] at hx
    rcases hx with ⟨hr, _⟩ | ⟨hq, hna⟩
    · exact hc.1 x hr
    · have := hd.1 x hq
      simp only [after, List.contains_eq_mem, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · exact h.1
      · exact absurd h hna
  · intro x hx
    simp only [squash, List.mem_append, List.mem_filter, List.contains_eq_mem, Bool.not_eq_true',
      decide_eq_false_iff_not] at hx
    rcases hx with ⟨ha, _⟩ | ⟨hb, hnr⟩
    · exact hc.2 x ha
    · have := hd.2 x hb
      simp only [after, List.contains_eq_mem, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at this
      rcases this.1 with h | h
      · exact h
      · exact absurd h hnr

/-- Added and then removed inside a transaction: no trace. -/
theorem squash_add_remove (x : V) : squash ⟨[x], []⟩ ⟨[], [x]⟩ = (⟨[], []⟩ : Change V) := by
  simp [squash]

/-- Removed and then put back: no trace. -/
theorem squash_remove_add (x : V) : squash ⟨[], [x]⟩ ⟨[x], []⟩ = (⟨[], []⟩ : Change V) := by
  simp [squash]

end Change

end Graphlang.Mesh
