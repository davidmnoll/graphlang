/-!
# Hash chains

Every message on a path names the hash of its writer's previous message. The receiver
admits a message only if it extends the current head, absorbs one it has already seen, and
reports anything else as divergence. There are no counters and no status fields: order,
duplicate suppression and resync all come from the chain.

Sources: robo1 `CapMessage.prev` and `_Chain.admit`, graphlang channel protocol rule 5
("replay is idempotent"), fos inbox/outbox chains.
-/

namespace Graphlang.Mesh

structure Msg (H B : Type) where
  prev : H
  body : B

structure ChainState (H : Type) where
  head : H
  seen : List H

inductive Verdict where
  | accepted | duplicate | diverged
  deriving DecidableEq, Repr

variable {H B : Type} [DecidableEq H]

def admit (hash : Msg H B → H) (st : ChainState H) (m : Msg H B) : ChainState H × Verdict :=
  if hash m ∈ st.seen then (st, .duplicate)
  else if m.prev = st.head then (⟨hash m, hash m :: st.seen⟩, .accepted)
  else (st, .diverged)

def run (hash : Msg H B → H) (st : ChainState H) : List (Msg H B) → ChainState H
  | [] => st
  | m :: ms => run hash (admit hash st m).1 ms

/-- The messages a receiver actually took, in order. -/
def accepted (hash : Msg H B → H) (st : ChainState H) : List (Msg H B) → List (Msg H B)
  | [] => []
  | m :: ms =>
    if (admit hash st m).2 = .accepted then m :: accepted hash (admit hash st m).1 ms
    else accepted hash (admit hash st m).1 ms

/-- Each message names the one before it. -/
inductive Linked (hash : Msg H B → H) : H → List (Msg H B) → Prop where
  | nil (h : H) : Linked hash h []
  | cons {h : H} {m : Msg H B} {ms : List (Msg H B)} :
      m.prev = h → Linked hash (hash m) ms → Linked hash h (m :: ms)

theorem admit_accepted {hash : Msg H B → H} {st : ChainState H} {m : Msg H B}
    (h : (admit hash st m).2 = .accepted) :
    m.prev = st.head ∧ (admit hash st m).1 = ⟨hash m, hash m :: st.seen⟩ := by
  unfold admit at h ⊢
  split at h
  · cases h
  · split at h
    · rename_i h1 h2; simp [h1, h2]
    · cases h

theorem admit_not_accepted {hash : Msg H B → H} {st : ChainState H} {m : Msg H B}
    (h : (admit hash st m).2 ≠ .accepted) : (admit hash st m).1 = st := by
  unfold admit at h ⊢
  split
  · rfl
  · split
    · rename_i h1 h2; simp [h1, h2] at h
    · rfl

/-- Whatever arrives, in whatever order, what is accepted forms one unbroken chain. -/
theorem accepted_linked (hash : Msg H B → H) :
    ∀ (ms : List (Msg H B)) (st : ChainState H), Linked hash st.head (accepted hash st ms)
  | [], st => .nil _
  | m :: ms, st => by
    unfold accepted
    split
    · rename_i h
      obtain ⟨hp, hs⟩ := admit_accepted h
      have ih := accepted_linked hash ms (admit hash st m).1
      rw [hs] at ih ⊢
      exact .cons hp ih
    · rename_i h
      have ih := accepted_linked hash ms (admit hash st m).1
      rw [admit_not_accepted h] at ih ⊢
      exact ih

theorem seen_admit {hash : Msg H B → H} {st : ChainState H} (m : Msg H B) {h : H}
    (hm : h ∈ st.seen) : h ∈ (admit hash st m).1.seen := by
  unfold admit
  split
  · exact hm
  · split
    · exact List.mem_cons_of_mem _ hm
    · exact hm

theorem seen_run {hash : Msg H B → H} {h : H} :
    ∀ (ms : List (Msg H B)) (st : ChainState H), h ∈ st.seen → h ∈ (run hash st ms).seen
  | [], _, hm => hm
  | m :: ms, _, hm => seen_run ms _ (seen_admit m hm)

/-- Sending the same message twice changes nothing the second time. -/
theorem admit_idempotent (hash : Msg H B → H) (st : ChainState H) (m : Msg H B) :
    (admit hash (admit hash st m).1 m).1 = (admit hash st m).1 := by
  by_cases h : (admit hash st m).2 = .accepted
  · obtain ⟨_, hs⟩ := admit_accepted h
    rw [hs]
    simp [admit]
  · rw [admit_not_accepted h, admit_not_accepted h]

theorem accepted_seen {hash : Msg H B → H} :
    ∀ (ms : List (Msg H B)) (st : ChainState H),
      ∀ m ∈ accepted hash st ms, hash m ∈ (run hash st ms).seen
  | [], _, _, hm => by cases hm
  | m :: ms, st, x, hx => by
    unfold accepted at hx
    unfold run
    split at hx
    · rename_i h
      cases hx with
      | head =>
        apply seen_run
        rw [(admit_accepted h).2]
        exact List.mem_cons_self
      | tail _ hx => exact accepted_seen ms _ x hx
    · exact accepted_seen ms _ x hx

theorem run_absorbs {hash : Msg H B → H} :
    ∀ (ms : List (Msg H B)) (st : ChainState H),
      (∀ m ∈ ms, hash m ∈ st.seen) → run hash st ms = st
  | [], _, _ => rfl
  | m :: ms, st, h => by
    have hm : admit hash st m = (st, .duplicate) := by
      simp [admit, h m List.mem_cons_self]
    unfold run
    rw [hm]
    exact run_absorbs ms st (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Reconnect resync: replaying everything already accepted leaves the receiver where it was. -/
theorem replay_absorbed (hash : Msg H B → H) (st : ChainState H) (ms : List (Msg H B)) :
    run hash (run hash st ms) (accepted hash st ms) = run hash st ms :=
  run_absorbs _ _ (accepted_seen ms st)

end Graphlang.Mesh
