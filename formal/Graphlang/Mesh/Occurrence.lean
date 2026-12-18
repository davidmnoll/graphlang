import Graphlang.Foundations.Carry
import Graphlang.Mesh.Rows

/-!
# Occurrence keys are carry addresses

`Rows` keeps repeats apart with a numbered key. fos's carry module gives the key its real
shape: the addresses of `n` copies are the bit paths whose length is a set bit of `n`
(`FosCarry.WAddr n`), and writing one more copy is a binary carry
(`FosCarry.carryInsertEquiv`). This file states that the two are the same thing: a row that
occurs `n` times has exactly the addresses `WAddr n`, writing it again is the carry, and
the addresses determine the count.
-/

namespace Graphlang.Mesh.Rows

open FosCarry

variable {α : Type} [DecidableEq α]

/-- The numbered occurrences of `x` in `l`, as carry addresses. -/
def occurrenceAddr (l : List α) (x : α) : Equiv (Fin (l.count x)) (WAddr (l.count x)) :=
  (wAddrEquivFin (l.count x)).symm

/-- Writing `x` again is a binary carry on its addresses: the old ones are kept, up to the
reindexing the carry performs, and exactly one is added. -/
def writeAgain (l : List α) (x : α) :
    Equiv (WAddr (l.count x) ⊕ Unit) (WAddr ((x :: l).count x)) :=
  (carryInsertEquiv (l.count x)).trans (castWAddr List.count_cons_self.symm)

/-- Carry addresses determine the count. -/
theorem count_of_addr {m n : Nat} (e : Equiv (WAddr m) (WAddr n)) : m = n :=
  fin_equiv_eq ((wAddrEquivFin m).symm.trans (e.trans (wAddrEquivFin n)))

/-- Two lists give a row the same carry addresses exactly when it occurs equally often. -/
theorem addr_iff_count (a b : List α) (x : α) :
    Nonempty (Equiv (WAddr (a.count x)) (WAddr (b.count x))) ↔ a.count x = b.count x :=
  ⟨fun ⟨e⟩ => count_of_addr e, fun h => ⟨castWAddr h⟩⟩

end Graphlang.Mesh.Rows
