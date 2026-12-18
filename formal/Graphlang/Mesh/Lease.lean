/-!
# Pools and leases

A pool holds an amount of something that can run out. Reserving takes an amount out of the
pool and gives a lease for it. A lease is settled once, by consuming it (the amount is
spent) or releasing it (the amount goes back). Nothing is created or lost on the way:
what is in the pool, what is held under leases and what has been spent always add up to
what was deposited (`total_*`). A reservation larger than what is there fails and says how
much there is (`reserve_short`). A settled lease cannot be settled again (`settle_once`).

Sources: graphlang `docs/core-map.md` (`deposit / reserve(n) → Lease / consume / release /
balance`, "settling moves it"), robo1 billing holds, fos `LinearPolicy`. Accounting across
replicas is `EscrowState` in `Graphlang.Kernel.Distributed`.
-/

namespace Graphlang.Mesh

structure Pool where
  balance : Nat := 0
  /-- Open leases: an id and the amount it holds. -/
  leases : List (Nat × Nat) := []
  spent : Nat := 0

namespace Pool

def held (p : Pool) : Nat := (p.leases.map (·.2)).sum

/-- Everything that was ever deposited, wherever it is now. -/
def total (p : Pool) : Nat := p.balance + p.held + p.spent

def deposit (n : Nat) (p : Pool) : Pool := { p with balance := p.balance + n }

/-- Take `n` out under a new lease `id`, or fail with what is available. -/
def reserve (id n : Nat) (p : Pool) : Except Nat Pool :=
  if n ≤ p.balance then .ok { p with balance := p.balance - n, leases := (id, n) :: p.leases }
  else .error p.balance

/-- What the leases with this id hold. -/
def amount (id : Nat) (p : Pool) : Nat := ((p.leases.filter (·.1 == id)).map (·.2)).sum

/-- Settle a lease: spend what it holds, or put it back. `none` if there is no such lease. -/
def settle (consume : Bool) (id : Nat) (p : Pool) : Option Pool :=
  if p.leases.any (·.1 == id) then
    let rest := p.leases.filter (·.1 != id)
    some (if consume then { p with leases := rest, spent := p.spent + p.amount id }
          else { p with leases := rest, balance := p.balance + p.amount id })
  else none

theorem total_deposit (n : Nat) (p : Pool) : (p.deposit n).total = p.total + n := by
  simp [total, deposit, held]; omega

theorem total_reserve {id n : Nat} {p p' : Pool} (h : p.reserve id n = .ok p') : p'.total = p.total := by
  unfold reserve at h
  split at h
  · cases h
    simp [total, held]; omega
  · cases h

/-- A reservation larger than what is there fails, and says how much there is. -/
theorem reserve_short {id n : Nat} {p : Pool} (h : p.balance < n) : p.reserve id n = .error p.balance := by
  simp [reserve, Nat.not_le.2 h]

theorem sum_split (l : List (Nat × Nat)) (id : Nat) :
    ((l.filter (·.1 == id)).map (·.2)).sum + ((l.filter (·.1 != id)).map (·.2)).sum = (l.map (·.2)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = id
    · simp [List.filter_cons, hx] at ih ⊢; omega
    · simp [List.filter_cons, hx] at ih ⊢; omega

/-- Settling a lease, either way, neither creates nor loses anything. -/
theorem total_settle {consume : Bool} {id : Nat} {p p' : Pool} (h : p.settle consume id = some p') :
    p'.total = p.total := by
  unfold settle at h
  split at h
  · have hs := sum_split p.leases id
    cases consume <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;>
      simp only [total, held, amount] <;> omega
  · cases h

/-- A settled lease is gone: it cannot be consumed or released again. -/
theorem settle_once {consume consume' : Bool} {id : Nat} {p p' : Pool}
    (h : p.settle consume id = some p') : p'.settle consume' id = none := by
  unfold settle at h
  split at h
  · have : (p'.leases.any (·.1 == id)) = false := by
      cases consume <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;>
        simp [List.any_filter]
    simp [settle, this]
  · cases h

/-- Settling one lease leaves the others as they were. -/
theorem settle_frame {consume : Bool} {id other : Nat} {p p' : Pool}
    (h : p.settle consume id = some p') (hne : other ≠ id) : p'.amount other = p.amount other := by
  unfold settle at h
  split at h
  · cases consume <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;>
      simp only [amount, List.filter_filter] <;> congr 2 <;>
      apply List.filter_congr <;> intro x _ <;> by_cases hx : x.1 = other <;> simp [hx, hne]
  · cases h

/-- Releasing puts back exactly what was reserved. -/
theorem release_restores {id n : Nat} {p p' p'' : Pool} (hfresh : p.amount id = 0)
    (hr : p.reserve id n = .ok p') (hs : p'.settle false id = some p'') : p''.balance = p.balance := by
  unfold reserve at hr
  split at hr
  · cases hr
    simp only [settle, amount, List.any_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      Bool.false_eq_true, List.filter_cons, List.map_cons, List.sum_cons, Option.some.injEq] at hs
    subst hs
    simp only [amount] at hfresh
    simp; omega
  · cases hr

end Pool

end Graphlang.Mesh
