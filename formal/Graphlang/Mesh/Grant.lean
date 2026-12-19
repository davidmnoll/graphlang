/-!
# Grants

A token names the principal whose rights back it, carries the id of every delegation step
that produced it, and a list of caveats. Delegating adds a caveat and an id; nothing else
can be done to a token. So a token can only ever narrow, and revoking any step ends
everything delegated from it.

Sources: pudding `Limits.narrow` / `Grant {id, limits, parent}` (checked against the
account's current rights at each request), robo1 role grant globs and rotated bearer grants,
fos persistence grants ("knowing an address is not enough"). Quota-carrying delegation is
`AuthTree` in `Graphlang.Kernel.Distributed`.
-/

namespace Graphlang.Mesh

structure Token (R : Type) where
  root : Nat
  chain : List Nat
  caveats : List (R → Bool)

namespace Token
variable {R : Type}

def permits (t : Token R) (r : R) : Bool := t.caveats.all (· r)

def attenuate (t : Token R) (id : Nat) (c : R → Bool) : Token R :=
  { t with chain := id :: t.chain, caveats := c :: t.caveats }

def live (revoked : Nat → Bool) (t : Token R) : Bool := t.chain.all (fun id => !revoked id)

/-- A request is honoured only if the backing principal holds the right now, no delegation
step has been revoked, and every caveat admits it. -/
def authorized (base : Nat → R → Bool) (revoked : Nat → Bool) (t : Token R) (r : R) : Bool :=
  base t.root r && t.live revoked && t.permits r

@[simp] theorem permits_attenuate (t : Token R) (id : Nat) (c : R → Bool) (r : R) :
    (t.attenuate id c).permits r = (c r && t.permits r) := by
  simp [permits, attenuate]

@[simp] theorem live_attenuate (revoked : Nat → Bool) (t : Token R) (id : Nat) (c : R → Bool) :
    (t.attenuate id c).live revoked = (!revoked id && t.live revoked) := by
  simp [live, attenuate]

@[simp] theorem root_attenuate (t : Token R) (id : Nat) (c : R → Bool) :
    (t.attenuate id c).root = t.root := rfl

/-- Delegation never adds a right. -/
theorem attenuate_le {base : Nat → R → Bool} {revoked : Nat → Bool} {t : Token R}
    {id : Nat} {c : R → Bool} {r : R}
    (h : authorized base revoked (t.attenuate id c) r = true) :
    authorized base revoked t r = true := by
  simp [authorized] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.2⟩, h.2.2⟩

/-- A token is never worth more than its principal's current rights. -/
theorem authorized_le_base {base : Nat → R → Bool} {revoked : Nat → Bool} {t : Token R} {r : R}
    (h : authorized base revoked t r = true) : base t.root r = true := by
  simp [authorized] at h
  exact h.1.1

/-- Revoking a step ends the token made by that step. -/
theorem revoke_self {revoked : Nat → Bool} (t : Token R) {id : Nat} (c : R → Bool)
    (h : revoked id = true) : (t.attenuate id c).live revoked = false := by
  simp [h]

/-- A dead token stays dead however it is delegated onward. -/
theorem revoke_cascades {revoked : Nat → Bool} {t : Token R} (id : Nat) (c : R → Bool)
    (h : t.live revoked = false) : (t.attenuate id c).live revoked = false := by
  simp [h]

/-- Revoking more never authorizes more. -/
theorem revocation_monotone {base : Nat → R → Bool} {revoked revoked' : Nat → Bool}
    (hsub : ∀ id, revoked id = true → revoked' id = true) {t : Token R} {r : R}
    (h : authorized base revoked' t r = true) : authorized base revoked t r = true := by
  simp [authorized, live] at h ⊢
  refine ⟨⟨h.1.1, fun id hid => ?_⟩, h.2⟩
  have := h.1.2 id hid
  cases hr : revoked id
  · rfl
  · rw [hsub id hr] at this; cases this

/-- The order in which caveats were added does not matter. -/
theorem attenuate_comm (t : Token R) (i j : Nat) (c d : R → Bool) (r : R) :
    ((t.attenuate i c).attenuate j d).permits r = ((t.attenuate j d).attenuate i c).permits r := by
  simp [Bool.and_left_comm]

/-- Passing a token along a path of peers, each adding its own caveat. -/
def relay (t : Token R) : List (Nat × (R → Bool)) → Token R
  | [] => t
  | (id, c) :: path => relay (t.attenuate id c) path

/-- Whatever a request can do at the far end of a relay path, the original holder could do. -/
theorem relay_le {base : Nat → R → Bool} {revoked : Nat → Bool} {r : R} :
    ∀ (path : List (Nat × (R → Bool))) (t : Token R),
      authorized base revoked (t.relay path) r = true → authorized base revoked t r = true
  | [], _, h => h
  | (id, c) :: path, t, h => attenuate_le (relay_le path (t.attenuate id c) h)

end Token

end Graphlang.Mesh
