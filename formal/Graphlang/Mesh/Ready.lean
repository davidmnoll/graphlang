/-!
# Readiness

A capability may require others. It is ready when it is declared, is not switched off, and
everything it requires is ready. `Ready` says exactly that, as an inductive definition, so
a capability can never be ready on the strength of a cycle through itself.

`readyWithin` is the version that runs, with a bound on depth. It never says ready when
`Ready` does not hold (`readyWithin_sound`), more depth never loses an answer
(`readyWithin_mono`), and some depth finds every ready capability (`readyWithin_complete`).

Source: robo1 `Broker._is_node_ready` and `Manifest.requires`.

Not proved: that the number of declared capabilities is always depth enough, which is what
the instance uses.
-/

namespace Graphlang.Mesh

variable {P : Type}

/-- `deps p` is what `p` requires, or `none` if `p` is not declared. `ok p` is false when
`p` is switched off. -/
inductive Ready (deps : P → Option (List P)) (ok : P → Bool) : P → Prop where
  | intro {p : P} {ds : List P} : deps p = some ds → ok p = true →
      (∀ d ∈ ds, Ready deps ok d) → Ready deps ok p

def readyWithin (deps : P → Option (List P)) (ok : P → Bool) : Nat → P → Bool
  | 0, _ => false
  | n + 1, p =>
    match deps p with
    | none => false
    | some ds => ok p && ds.all (readyWithin deps ok n)

variable {deps : P → Option (List P)} {ok : P → Bool}

theorem readyWithin_sound : ∀ {n : Nat} {p : P}, readyWithin deps ok n p = true → Ready deps ok p
  | 0, _, h => by simp [readyWithin] at h
  | n + 1, p, h => by
    unfold readyWithin at h
    split at h
    · cases h
    · rename_i ds hd
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact .intro hd h.1 fun d hmem => readyWithin_sound (h.2 d hmem)

theorem readyWithin_mono : ∀ {n : Nat} {p : P}, readyWithin deps ok n p = true →
    readyWithin deps ok (n + 1) p = true
  | 0, _, h => by simp [readyWithin] at h
  | n + 1, p, h => by
    unfold readyWithin at h ⊢
    split at h
    · cases h
    · rename_i ds hd
      simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun d hmem => readyWithin_mono (h.2 d hmem)⟩

theorem readyWithin_le {n m : Nat} {p : P} (hle : n ≤ m)
    (h : readyWithin deps ok n p = true) : readyWithin deps ok m p = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact readyWithin_mono ih

theorem exists_bound : ∀ (ds : List P), (∀ d ∈ ds, ∃ n, readyWithin deps ok n d = true) →
    ∃ n, ∀ d ∈ ds, readyWithin deps ok n d = true
  | [], _ => ⟨0, by simp⟩
  | d :: rest, h => by
    obtain ⟨a, ha⟩ := h d (by simp)
    obtain ⟨b, hb⟩ := exists_bound rest fun x hx => h x (by simp [hx])
    refine ⟨a + b, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact readyWithin_le (Nat.le_add_right a b) ha
    · exact readyWithin_le (Nat.le_add_left b a) (hb x hx)

theorem readyWithin_complete {p : P} (h : Ready deps ok p) :
    ∃ n, readyWithin deps ok n p = true := by
  induction h with
  | @intro p ds hd hok _ ih =>
    obtain ⟨n, hn⟩ := exists_bound ds ih
    exact ⟨n + 1, by simp only [readyWithin, hd, hok, Bool.true_and, List.all_eq_true]; exact hn⟩

/-- What a ready capability requires is ready. -/
theorem Ready.dep {p d : P} {ds : List P} (h : Ready deps ok p) (hd : deps p = some ds)
    (hmem : d ∈ ds) : Ready deps ok d := by
  cases h with
  | intro hd' _ hall =>
    rw [hd] at hd'
    cases hd'
    exact hall d hmem

/-- A capability that requires itself is never ready. -/
theorem not_ready_of_self {p : P} {ds : List P} (hd : deps p = some ds) (hmem : p ∈ ds) :
    ¬ Ready deps ok p := by
  intro h
  have key : ∀ q, Ready deps ok q → ∀ qs, deps q = some qs → q ∈ qs → False := by
    intro q hq
    induction hq with
    | @intro q qs' hq' _ _ ih =>
      intro qs hqs hin
      rw [hq'] at hqs
      cases hqs
      exact ih q hin qs' hq' hin
  exact key p h ds hd hmem

/-- Switching a capability off makes it, and whatever requires it, not ready. -/
theorem not_ready_of_off {p : P} (hoff : ok p = false) : ¬ Ready deps ok p := by
  intro h
  cases h with
  | intro _ hok _ => rw [hoff] at hok; cases hok

theorem not_ready_of_missing {p : P} (h : deps p = none) : ¬ Ready deps ok p := by
  intro hr
  cases hr with
  | intro hd _ _ => rw [h] at hd; cases hd

end Graphlang.Mesh
