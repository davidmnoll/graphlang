import Graphlang.Mesh.Module

/-!
# Reads by address, writes as marked effects

Requests are lazy, and state changes underneath them. Two rules keep that safe.

A read names what it computes and the commit it reads at, and is known by the content
address of that description. Two requests with one address are one request, so a value
computed once can be kept and handed to anyone who asks by the same address
(`Memo.force_eq`), and it stays right as the store grows (`Memo.Sound.grow`).

A change to state is a signed submission. It is an effect: it carries a mark
(`Request.effect`), a handler takes it, and it is refused if the signature does not hold.
A request without the mark changes nothing (`unmarked_pure`); the state changes only for a
marked request whose signature holds (`change_is_signed_effect`); and it only ever grows
(`handle_grows`). So a read made before any number of submissions gives the same answer
after them (`read_after_requests`).

Addresses are taken to be free of collisions (`Addressed.inj`), as the store's proofs take
hashes to be.
-/

namespace Graphlang.Mesh

/-- A description of a read: which query, at which commit. -/
structure Read (Q : Type) where
  query : Q
  base : Nat
  deriving DecidableEq

/-- Content addresses for reads, with no two reads sharing one. -/
structure Addressed (Q H : Type) where
  addr : Read Q → H
  inj : ∀ r r', addr r = addr r' → r = r'

/-- What a described read computes. -/
def Read.force {Q α β : Type} (eval : Q → List α → β) (r : Read Q) (log : List α) : β :=
  eval r.query (log.take r.base)

theorem Read.force_stable {Q α β : Type} (eval : Q → List α → β) (r : Read Q)
    (log new : List α) (h : r.base ≤ log.length) :
    r.force eval (log ++ new) = r.force eval log := by
  simp [Read.force, List.take_append_of_le_length h]

/-- Values already computed, by address. -/
def Memo (H β : Type) := H → Option β

namespace Memo
variable {Q H α β : Type}

/-- Every kept value is what its read computes, at a commit the store has. -/
def Sound (A : Addressed Q H) (eval : Q → List α → β) (memo : Memo H β) (log : List α) : Prop :=
  ∀ r v, memo (A.addr r) = some v → r.base ≤ log.length ∧ v = r.force eval log

/-- Use the kept value if there is one. -/
def force (A : Addressed Q H) (eval : Q → List α → β) (memo : Memo H β) (r : Read Q)
    (log : List α) : β :=
  (memo (A.addr r)).getD (r.force eval log)

/-- A kept value is the value: sharing by address changes no answer. -/
theorem force_eq (A : Addressed Q H) (eval : Q → List α → β) {memo : Memo H β} {log : List α}
    (h : Sound A eval memo log) (r : Read Q) : force A eval memo r log = r.force eval log := by
  unfold force
  cases hm : memo (A.addr r) with
  | none => rfl
  | some v => simpa using (h r v hm).2

/-- Kept values stay right as the store grows. -/
theorem Sound.grow (A : Addressed Q H) (eval : Q → List α → β) {memo : Memo H β} {log : List α}
    (h : Sound A eval memo log) (new : List α) : Sound A eval memo (log ++ new) := by
  intro r v hm
  obtain ⟨hb, hv⟩ := h r v hm
  refine ⟨by simp; omega, ?_⟩
  rw [Read.force_stable eval r log new hb]
  exact hv

/-- Keep the value of a read that has just been forced. -/
def record [DecidableEq H] (A : Addressed Q H) (memo : Memo H β) (r : Read Q) (v : β) : Memo H β :=
  fun h => if h = A.addr r then some v else memo h

theorem Sound.record [DecidableEq H] (A : Addressed Q H) (eval : Q → List α → β)
    {memo : Memo H β} {log : List α} (h : Sound A eval memo log) (r : Read Q)
    (hb : r.base ≤ log.length) : Sound A eval (record A memo r (r.force eval log)) log := by
  intro r' v hm
  unfold Memo.record at hm
  by_cases heq : A.addr r' = A.addr r
  · have := A.inj _ _ heq
    subst this
    simp at hm
    exact ⟨hb, hm.symm⟩
  · simp [heq] at hm
    exact h r' v hm

end Memo

/-! ## Submissions -/

/-- A request is a read, or a signed submission of something to append. -/
inductive Request (Q S α : Type) where
  | read (r : Read Q)
  | submit (signer : S) (payload : α)

/-- The mark: this request is an effect. -/
def Request.effect {Q S α : Type} : Request Q S α → Bool
  | .read _ => false
  | .submit _ _ => true

inductive Reply (β : Type) where
  | value (v : β)
  | accepted
  | refused
  deriving DecidableEq

section
variable {Q S α β : Type}

/-- The handler: a read computes; a submission is appended when its signature holds. -/
def handle (eval : Q → List α → β) (valid : S → α → Bool) (log : List α) :
    Request Q S α → List α × Reply β
  | .read r => (log, .value (r.force eval log))
  | .submit signer payload =>
    if valid signer payload then (log ++ [payload], .accepted) else (log, .refused)

/-- A request without the mark changes nothing. -/
theorem unmarked_pure (eval : Q → List α → β) (valid : S → α → Bool) (log : List α)
    (r : Request Q S α) (h : r.effect = false) : (handle eval valid log r).1 = log := by
  cases r with
  | read _ => rfl
  | submit _ _ => simp [Request.effect] at h

/-- A submission whose signature does not hold is refused, and nothing changes. -/
theorem unsigned_refused (eval : Q → List α → β) (valid : S → α → Bool) (log : List α)
    (signer : S) (payload : α) (h : valid signer payload = false) :
    handle eval valid log (.submit signer payload) = (log, .refused) := by
  simp [handle, h]

/-- If the state changed, the request was marked and its signature held. -/
theorem change_is_signed_effect (eval : Q → List α → β) (valid : S → α → Bool) (log : List α)
    (r : Request Q S α) (h : (handle eval valid log r).1 ≠ log) :
    r.effect = true ∧ ∃ signer payload, r = .submit signer payload ∧ valid signer payload = true := by
  cases r with
  | read _ => exact absurd rfl h
  | submit signer payload =>
    refine ⟨rfl, signer, payload, rfl, ?_⟩
    cases hv : valid signer payload with
    | true => rfl
    | false => simp [handle, hv] at h

/-- The state only grows. -/
theorem handle_grows (eval : Q → List α → β) (valid : S → α → Bool) (log : List α)
    (r : Request Q S α) : ∃ new, (handle eval valid log r).1 = log ++ new := by
  cases r with
  | read _ => exact ⟨[], by simp [handle]⟩
  | submit signer payload =>
    cases hv : valid signer payload with
    | true => exact ⟨[payload], by simp [handle, hv]⟩
    | false => exact ⟨[], by simp [handle, hv]⟩

/-- Handle requests one after another. -/
def handleAll (eval : Q → List α → β) (valid : S → α → Bool) : List α → List (Request Q S α) → List α
  | log, [] => log
  | log, r :: rs => handleAll eval valid (handle eval valid log r).1 rs

theorem handleAll_grows (eval : Q → List α → β) (valid : S → α → Bool) :
    ∀ (rs : List (Request Q S α)) (log : List α), ∃ new, handleAll eval valid log rs = log ++ new
  | [], log => ⟨[], by simp [handleAll]⟩
  | r :: rs, log => by
    obtain ⟨new, h⟩ := handle_grows eval valid log r
    obtain ⟨new', h'⟩ := handleAll_grows eval valid rs (handle eval valid log r).1
    refine ⟨new ++ new', ?_⟩
    show handleAll eval valid (handle eval valid log r).1 rs = _
    rw [h', h, List.append_assoc]

/-- A read made before any number of requests, effects among them, gives the same answer
after them. This is what lets a read be passed around unforced. -/
theorem read_after_requests (eval : Q → List α → β) (valid : S → α → Bool) (log : List α)
    (rs : List (Request Q S α)) (r : Read Q) (h : r.base ≤ log.length) :
    r.force eval (handleAll eval valid log rs) = r.force eval log := by
  obtain ⟨new, hn⟩ := handleAll_grows eval valid rs log
  rw [hn]
  exact Read.force_stable eval r log new h

end

end Graphlang.Mesh
