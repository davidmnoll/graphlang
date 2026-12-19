import Graphlang.Mesh.Protocol

/-!
# Handles

There is one kind of handle. A handle is a position together with the grant that reached
it, and every handle has the same operations:

- `step`: move to a position below this one;
- `narrow`: the same position with less authority;
- `read`: send a goal here;
- `write`: send a proof here;
- dropping it, which is revoking the step that made it.

A connection, a store, a capability, a pending request and a stream of answers are not
different kinds of handle. They are handles at different positions: querying is reading
under `store`, declaring a handler is writing under `manifest`, answering a request is
writing at the position the request named, and closing a connection is dropping its handle.

Requests are issued only through handles. What is proved: a handle never reaches above the
root it was opened at, never carries more authority than that root, issues every protocol
operation by walking and then reading or writing, and stops working, together with
everything derived from it, when it is dropped.

Sources: fos `Handle = { context, at, up }` ("nothing outside these steps is reached") and
`receive(query: Handle K)`, pudding `Current σ` and `Context grants`, robo1 connection,
subscription and grant ids.
-/

namespace Graphlang.Mesh

structure Handle (K : Type) where
  token : Token (Right K)
  pos : Path K

namespace Handle

set_option linter.unusedSectionVars false

variable {K : Type} [DecidableEq K]

/-- A handle on everything at or below `root`, backed by `t`. -/
def «open» (t : Token (Right K)) (id : Nat) (root : Path K) : Handle K :=
  ⟨t.attenuate id (fun r => root.isPrefixOf r.1), root⟩

def step (h : Handle K) (key : Seg K) : Handle K := { h with pos := h.pos ++ [key] }

def narrow (h : Handle K) (id : Nat) (c : Right K → Bool) : Handle K :=
  { h with token := h.token.attenuate id c }

def walk (h : Handle K) : Path K → Handle K
  | [] => h
  | key :: rest => (h.step key).walk rest

/-- The only way a handle produces a message. -/
def send {H N : Type} (h : Handle K) (verb : Verb) (body : N) (prev : H) : Envelope K H N :=
  ⟨h.pos, verb, body, prev, h.token⟩

def read {H N : Type} (h : Handle K) (body : N) (prev : H) : Envelope K H N := h.send .goal body prev
def write {H N : Type} (h : Handle K) (body : N) (prev : H) : Envelope K H N := h.send .proof body prev

/-- Everything obtainable from a handle by its own operations. -/
inductive Derived (r : Handle K) : Handle K → Prop where
  | refl : Derived r r
  | step {h : Handle K} (key : Seg K) : Derived r h → Derived r (h.step key)
  | narrow {h : Handle K} (id : Nat) (c : Right K → Bool) : Derived r h → Derived r (h.narrow id c)

theorem Derived.walk {r h : Handle K} (d : Derived r h) : ∀ p : Path K, Derived r (h.walk p)
  | [] => d
  | key :: rest => Derived.walk (d.step key) rest

@[simp] theorem pos_walk (h : Handle K) : ∀ p : Path K, (h.walk p).pos = h.pos ++ p
  | [] => by simp [Handle.walk]
  | key :: rest => by rw [Handle.walk, pos_walk (h.step key) rest]; simp [step]

/-- A derived handle stands at or below the one it came from. -/
theorem Derived.under {r h : Handle K} (d : Derived r h) : r.pos <+: h.pos := by
  induction d with
  | refl => exact List.prefix_refl _
  | step key _ ih => exact ih.trans (List.prefix_append _ _)
  | narrow _ _ _ ih => exact ih

/-- A derived handle never has more authority than the one it came from. -/
theorem Derived.le {r h : Handle K} (d : Derived r h) {base : Nat → Right K → Bool}
    {revoked : Nat → Bool} {x : Right K}
    (ha : Token.authorized base revoked h.token x = true) :
    Token.authorized base revoked r.token x = true := by
  induction d with
  | refl => exact ha
  | step _ _ ih => exact ih ha
  | narrow _ _ _ ih => exact ih (Token.attenuate_le ha)

/-- Once dead, a handle and everything derived from it stay dead. -/
theorem Derived.dead {r h : Handle K} (d : Derived r h) {revoked : Nat → Bool}
    (hr : r.token.live revoked = false) : h.token.live revoked = false := by
  induction d with
  | refl => exact hr
  | step _ _ ih => exact ih
  | narrow id c _ ih => exact Token.revoke_cascades id c ih

/-- Reach: whatever is derived from a handle opened at `root`, and whatever path it claims,
it is authorized only at or below `root`. -/
theorem confined {t : Token (Right K)} {id : Nat} {root : Path K} {h : Handle K}
    (d : Derived (Handle.open t id root) h) {base : Nat → Right K → Bool} {revoked : Nat → Bool}
    {p : Path K} {v : Verb} (ha : Token.authorized base revoked h.token (p, v) = true) :
    root.isPrefixOf p = true := by
  have := d.le ha
  simp [Handle.open, Token.authorized] at this
  exact List.isPrefixOf_iff_prefix.2 this.2.1

section
variable {H N : Type} [DecidableEq H]
variable {base : Nat → Right K → Bool} {revoked : Nat → Bool} {hash : Envelope K H N → H}

/-- Any message from a derived handle that a receiver does not refuse is at or below the
root the handle was opened at. -/
theorem sent_within {t : Token (Right K)} {id : Nat} {root : Path K} {h : Handle K}
    (d : Derived (Handle.open t id root) h) (rc : Receiver K H) (verb : Verb) (body : N) (prev : H)
    (hr : (receive base revoked hash rc (h.send verb body prev)).2 ≠ .refused) :
    root.isPrefixOf (h.send verb body prev : Envelope K H N).path = true := by
  cases ha : Token.authorized base revoked h.token (h.pos, verb)
  · exact absurd (by rw [receive_unauthorized (by exact ha)]) hr
  · exact confined d ha

/-- Dropping a handle: once the step that made it is revoked, every message from it, and
from anything derived from it, is refused. -/
theorem dropped {g h : Handle K} {id : Nat} {c : Right K → Bool} (d : Derived (g.narrow id c) h)
    (hrev : revoked id = true) (rc : Receiver K H) (verb : Verb) (body : N) (prev : H) :
    receive base revoked hash rc (h.send verb body prev) = (rc, .refused) := by
  apply receive_unauthorized
  have hd : h.token.live revoked = false := d.dead (Token.revoke_self g.token c hrev)
  simp [Token.authorized, send, hd]

end

/-- Every protocol operation is a walk from a handle followed by one read or one write. -/
theorem op_by_walking {H N : Type} (h : Handle K) (op : Op K N) (prev : H) :
    ∃ g, Derived h g ∧
      (g.send op.encode.2.1 op.encode.2.2 prev : Envelope K H N).path = h.pos ++ op.encode.1 ∧
      ((g.send op.encode.2.1 op.encode.2.2 prev : Envelope K H N) = g.read op.encode.2.2 prev ∨
       (g.send op.encode.2.1 op.encode.2.2 prev : Envelope K H N) = g.write op.encode.2.2 prev) := by
  refine ⟨h.walk op.encode.1, Derived.refl.walk _, by simp [send], ?_⟩
  cases hv : op.encode.2.1
  · exact .inl rfl
  · exact .inr rfl

end Handle

end Graphlang.Mesh
