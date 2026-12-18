/-!
# Goals and proofs

A message is either a goal (something wanted) or a proof (evidence offered for it). Whether
the evidence is enough is judged by whoever receives it. A path is declared persistent, in
which case a new proof replaces the old one, or linear, in which case a goal is discharged
exactly once.

Sources: robo1 `Verb {GOAL, PROOF}` and `Mode {PERSISTENT, LINEAR}`, fos `LinearPolicy`,
graphlang `Lease` ("settling moves it"). Resource accounting across replicas is `EscrowState`
in `Graphlang.Kernel.Distributed`.
-/

namespace Graphlang.Mesh

inductive Mode where
  | persistent | linear
  deriving DecidableEq, Repr

structure Board (G P : Type) where
  pending : List G
  facts : List (G × P)

variable {G P : Type} [DecidableEq G]

def discharge (mode : Mode) (b : Board G P) (g : G) (p : P) : Option (Board G P) :=
  match mode with
  | .linear =>
    if g ∈ b.pending then some ⟨b.pending.filter (fun x => x ≠ g), (g, p) :: b.facts⟩ else none
  | .persistent => some ⟨b.pending, (g, p) :: b.facts.filter (fun x => x.1 ≠ g)⟩

/-- A linear goal cannot be discharged a second time, by the same proof or any other. -/
theorem linear_once {b b' : Board G P} {g : G} {p : P}
    (h : discharge .linear b g p = some b') (q : P) : discharge .linear b' g q = none := by
  simp only [discharge] at h ⊢
  split at h
  · cases h; simp
  · cases h

/-- Discharging one linear goal leaves the others pending. -/
theorem linear_frame {b b' : Board G P} {g g' : G} {p : P}
    (h : discharge .linear b g p = some b') (hne : g' ≠ g) (hg : g' ∈ b.pending) :
    g' ∈ b'.pending := by
  simp only [discharge] at h
  split at h
  · cases h; simp [hg, hne]
  · cases h

/-- A persistent path holds one fact per goal: stating it again changes nothing. -/
theorem persistent_idempotent {b b' : Board G P} {g : G} {p : P}
    (h : discharge .persistent b g p = some b') : discharge .persistent b' g p = some b' := by
  simp only [discharge, Option.some.injEq] at h ⊢
  subst h
  simp [List.filter_filter]

end Graphlang.Mesh
