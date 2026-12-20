/-!
# Compensation

An effect asked for inside a transaction is written in the transaction's journal before
its handler is asked. If the transaction closes, the journal is dropped: what was done
stays done. If it aborts, each journaled effect is to be reversed, by asking the capability
its manifest names as its `undo`. A reversal can fail: nothing may answer at that name, or
what answers may refuse. An effect whose reversal has not succeeded is still owed one, and
the debt is kept as a capability that is declared and has no handler, until something
discharges it.

So an abort sorts the journal into two piles, and that is all it does. Nothing journaled
is lost (`unwind_accounts`), nothing is in either pile that was not journaled
(`mem_undone`, `mem_owed`), and when nothing can be reversed everything is owed
(`unwind_none`). An obligation is discharged at most once (`repay_once`).

What a transaction holds of a pool is the other half: a lease reserved inside it is settled
exactly once, released by an abort and consumed or released by a close (`Mesh/Lease`,
`settle_once`).
-/

namespace Graphlang.Mesh

/-- What became of an aborted transaction's effects. -/
structure Unwound (E : Type) where
  undone : List E
  owed : List E

/-- Sort the journal by whether each effect's reversal succeeded. -/
def unwind {E : Type} (attempts : List (E × Bool)) : Unwound E :=
  ⟨(attempts.filter (·.2)).map (·.1), (attempts.filter (!·.2)).map (·.1)⟩

theorem unwind_accounts {E : Type} (attempts : List (E × Bool)) :
    (unwind attempts).undone.length + (unwind attempts).owed.length = attempts.length := by
  induction attempts with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨e, ok⟩ := a
    cases ok <;> simp [unwind] at ih ⊢ <;> omega

theorem mem_undone {E : Type} {attempts : List (E × Bool)} {e : E} :
    e ∈ (unwind attempts).undone ↔ (e, true) ∈ attempts := by
  constructor
  · intro h
    obtain ⟨⟨e', ok⟩, hmem, rfl⟩ := List.mem_map.1 h
    obtain ⟨hin, hok⟩ := List.mem_filter.1 hmem
    cases ok
    · cases hok
    · exact hin
  · intro h
    exact List.mem_map.2 ⟨(e, true), List.mem_filter.2 ⟨h, rfl⟩, rfl⟩

theorem mem_owed {E : Type} {attempts : List (E × Bool)} {e : E} :
    e ∈ (unwind attempts).owed ↔ (e, false) ∈ attempts := by
  constructor
  · intro h
    obtain ⟨⟨e', ok⟩, hmem, rfl⟩ := List.mem_map.1 h
    obtain ⟨hin, hok⟩ := List.mem_filter.1 hmem
    cases ok
    · exact hin
    · cases hok
  · intro h
    exact List.mem_map.2 ⟨(e, false), List.mem_filter.2 ⟨h, rfl⟩, rfl⟩

/-- With nothing able to reverse anything, every effect is owed, in the order journaled. -/
theorem unwind_none {E : Type} (journal : List E) :
    (unwind (journal.map fun e => (e, false))).owed = journal ∧
    (unwind (journal.map fun e => (e, false))).undone = [] := by
  induction journal with
  | nil => exact ⟨rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [unwind] at h₁ h₂ ⊢
    exact ⟨by simp [h₁], by simp [h₂]⟩

/-- Discharge the obligation named `id`, if it is owed. -/
def repay {I : Type} [DecidableEq I] (id : I) (owed : List I) : Option (List I) :=
  if id ∈ owed then some (owed.filter (· ≠ id)) else none

/-- An obligation is discharged at most once. -/
theorem repay_once {I : Type} [DecidableEq I] {id : I} {owed owed' : List I}
    (h : repay id owed = some owed') : repay id owed' = none := by
  unfold repay at h ⊢
  split at h
  · cases h
    simp
  · cases h

/-- Discharging one obligation leaves the others owed. -/
theorem repay_frame {I : Type} [DecidableEq I] {id other : I} {owed owed' : List I}
    (h : repay id owed = some owed') (hne : other ≠ id) : other ∈ owed' ↔ other ∈ owed := by
  unfold repay at h
  split at h
  · cases h
    simp [hne]
  · cases h

end Graphlang.Mesh
