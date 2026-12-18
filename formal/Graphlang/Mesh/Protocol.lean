import Graphlang.Mesh.Chain
import Graphlang.Mesh.Grant

/-!
# The shared protocol

One message type. A message says what it is about (`path`), whether it wants something or
offers evidence (`verb`), carries a node (`body`), names its writer's previous message on
that path (`prev`), and presents a grant (`auth`). Every operation an application performs
is a convention on the path; see `Op`. A path is a reserved tag followed by keys, and the
keys are the keys of the data (`K`), so walking a path and walking the graph are one thing.

A receiver does two things with a message, in this order: checks the grant, then admits it
to the writer's chain for that path. What is proved here is that this pipeline inherits the
guarantees of `Grant` and `Chain`, and that the path conventions can be told apart.

Not modelled: signatures (a token's `root` is taken to be authenticated), the byte encoding,
and what a handler does with a delivered message. The wire format is `docs/protocol.md`.
-/

namespace Graphlang.Mesh

/-- The reserved first segments. Each names one convention; see `Op`. -/
inductive Tag where
  | store | sub | commit | node | cap | manifest | grant | revoke | answer | finish | refuse
  deriving DecidableEq, Repr

/-- One segment of a path: a reserved tag, or a key. Keys are whatever the data uses as keys
(`K`), so a path below a tag is a path of keys in a `Source` (`Mesh/View`). On the wire a
key is a node; a string is one kind of node. -/
inductive Seg (K : Type) where
  | tag (t : Tag)
  | key (k : K)
  deriving DecidableEq, Repr

abbrev Path (K : Type) := List (Seg K)

inductive Verb where
  | goal | proof
  deriving DecidableEq, Repr

/-- A right is the ability to send one verb on one path. -/
abbrev Right (K : Type) := Path K × Verb

structure Envelope (K H N : Type) where
  path : Path K
  verb : Verb
  body : N
  prev : H
  auth : Token (Right K)

inductive Result where
  | delivered | duplicate | diverged | refused
  deriving DecidableEq, Repr

def Result.ofVerdict : Verdict → Result
  | .accepted => .delivered
  | .duplicate => .duplicate
  | .diverged => .diverged

/-- One chain per path and writer. -/
structure Receiver (K H : Type) where
  chains : Path K × Nat → ChainState H

variable {K H N : Type} [DecidableEq K] [DecidableEq H]

def Envelope.key (e : Envelope K H N) : Path K × Nat := (e.path, e.auth.root)

def Envelope.asMsg (e : Envelope K H N) : Msg H (Envelope K H N) := ⟨e.prev, e⟩

def receive (base : Nat → Right K → Bool) (revoked : Nat → Bool) (hash : Envelope K H N → H)
    (rc : Receiver K H) (e : Envelope K H N) : Receiver K H × Result :=
  if Token.authorized base revoked e.auth (e.path, e.verb) then
    let r := admit (fun m => hash m.body) (rc.chains e.key) e.asMsg
    (⟨fun k => if k = e.key then r.1 else rc.chains k⟩, .ofVerdict r.2)
  else (rc, .refused)

section
variable {base : Nat → Right K → Bool} {revoked : Nat → Bool} {hash : Envelope K H N → H}

/-- A message whose grant does not cover it changes nothing. -/
theorem receive_unauthorized {rc : Receiver K H} {e : Envelope K H N}
    (h : Token.authorized base revoked e.auth (e.path, e.verb) = false) :
    receive base revoked hash rc e = (rc, .refused) := by
  simp [receive, h]

/-- Anything delivered was sent under a right its principal holds now. -/
theorem delivered_authorized {rc : Receiver K H} {e : Envelope K H N}
    (h : (receive base revoked hash rc e).2 = .delivered) :
    base e.auth.root (e.path, e.verb) = true := by
  unfold receive at h
  split at h
  · rename_i ha; exact Token.authorized_le_base ha
  · cases h

/-- Anything delivered extends its writer's chain on that path, and becomes the new head. -/
theorem delivered_extends {rc : Receiver K H} {e : Envelope K H N}
    (h : (receive base revoked hash rc e).2 = .delivered) :
    e.prev = (rc.chains e.key).head ∧
      ((receive base revoked hash rc e).1.chains e.key).head = hash e := by
  unfold receive at h ⊢
  split at h
  · rename_i ha
    simp only [ha, ↓reduceIte] at h ⊢
    have hv : (admit (fun m => hash m.body) (rc.chains e.key) e.asMsg).2 = .accepted := by
      generalize (admit (fun m => hash m.body) (rc.chains e.key) e.asMsg).2 = v at h
      cases v <;> simp [Result.ofVerdict] at h ⊢
    obtain ⟨hp, hs⟩ := admit_accepted hv
    exact ⟨hp, by rw [hs]; rfl⟩
  · cases h

/-- A message never disturbs another path, or another writer on the same path. -/
theorem receive_frame (rc : Receiver K H) (e : Envelope K H N) {k : Path K × Nat} (hk : k ≠ e.key) :
    (receive base revoked hash rc e).1.chains k = rc.chains k := by
  unfold receive
  split
  · simp [hk]
  · rfl

/-- Sending a message again, as a reconnecting peer does, changes nothing. -/
theorem receive_idempotent (rc : Receiver K H) (e : Envelope K H N) :
    (receive base revoked hash (receive base revoked hash rc e).1 e).1 =
      (receive base revoked hash rc e).1 := by
  by_cases h : Token.authorized base revoked e.auth (e.path, e.verb) = true
  · simp only [receive, h, ↓reduceIte, Receiver.mk.injEq]
    funext k
    by_cases hk : k = e.key
    · simp [hk, admit_idempotent]
    · simp [hk]
  · simp [receive, h]

end

/-! ## Path conventions

Everything an application does is one of these. The first segment of the path and the verb
say which. -/

inductive Op (K N : Type) where
  /-- Ask a store. Goal on `store/…`. -/
  | query (scope : Path K) (q : N)
  /-- Ask for a stream, replayed from a cursor then live. Goal on `sub/…`. -/
  | subscribe (pre : Path K) (cursor : N)
  /-- Ask for a change to be applied. Goal on `commit/…`. -/
  | commit (scope : Path K) (diff : N)
  /-- Ask for the rows of the node at the end of a path down from a granted root. An address
  alone is not enough. Goal on `node/…`. -/
  | fetch (down : Path K) (from_ : N)
  /-- Call a capability. Goal on `cap/…`. -/
  | invoke (cap : Path K) (args : N)
  /-- Declare a handler by its manifest. Proof on `manifest/…`. -/
  | declare (cap : Path K) (manifest : N)
  /-- Delegate. Proof on `grant/…`. -/
  | grant (cap : Path K) (token : N)
  /-- Proof on `revoke/…`. -/
  | revoke (cap : Path K) (id : N)
  /-- One answer to the goal sent on path `to`. Proof on `answer/…`. -/
  | answer (to : Path K) (value : N)
  /-- No more answers will follow. Proof on `end/…`. -/
  | finish (to : Path K) (summary : N)
  /-- The goal will not be served. Proof on `refuse/…`. -/
  | refuse (to : Path K) (reason : N)

def Op.encode : Op K N → Path K × Verb × N
  | .query p n => (.tag .store :: p, .goal, n)
  | .subscribe p n => (.tag .sub :: p, .goal, n)
  | .commit p n => (.tag .commit :: p, .goal, n)
  | .fetch p n => (.tag .node :: p, .goal, n)
  | .invoke p n => (.tag .cap :: p, .goal, n)
  | .declare p n => (.tag .manifest :: p, .proof, n)
  | .grant p n => (.tag .grant :: p, .proof, n)
  | .revoke p n => (.tag .revoke :: p, .proof, n)
  | .answer p n => (.tag .answer :: p, .proof, n)
  | .finish p n => (.tag .finish :: p, .proof, n)
  | .refuse p n => (.tag .refuse :: p, .proof, n)

def Op.decode : Path K × Verb × N → Option (Op K N)
  | (.tag .store :: p, .goal, n) => some (.query p n)
  | (.tag .sub :: p, .goal, n) => some (.subscribe p n)
  | (.tag .commit :: p, .goal, n) => some (.commit p n)
  | (.tag .node :: p, .goal, n) => some (.fetch p n)
  | (.tag .cap :: p, .goal, n) => some (.invoke p n)
  | (.tag .manifest :: p, .proof, n) => some (.declare p n)
  | (.tag .grant :: p, .proof, n) => some (.grant p n)
  | (.tag .revoke :: p, .proof, n) => some (.revoke p n)
  | (.tag .answer :: p, .proof, n) => some (.answer p n)
  | (.tag .finish :: p, .proof, n) => some (.finish p n)
  | (.tag .refuse :: p, .proof, n) => some (.refuse p n)
  | _ => none

/-- Every operation can be read back from its path, verb and body. -/
theorem Op.decode_encode (op : Op K N) : Op.decode op.encode = some op := by
  cases op <;> simp [Op.encode, Op.decode]

/-- So no two operations share a wire form. -/
theorem Op.encode_injective {a b : Op K N} (h : a.encode = b.encode) : a = b := by
  have := congrArg Op.decode h
  rw [Op.decode_encode, Op.decode_encode] at this
  exact Option.some.inj this

/-- Requests are goals; declarations and replies are proofs. -/
def Op.isRequest : Op K N → Bool
  | .query .. | .subscribe .. | .commit .. | .fetch .. | .invoke .. => true
  | _ => false

theorem Op.isRequest_iff_goal (op : Op K N) : op.isRequest = true ↔ op.encode.2.1 = .goal := by
  cases op <;> simp [Op.isRequest, Op.encode]

/-! ## An application that only asks

The first integration mode is a token narrowed to goals. Such a peer can query, subscribe,
commit and invoke, and cannot declare a handler, grant, or answer on anyone's behalf. -/

def Token.goalsOnly (t : Token (Right K)) (id : Nat) : Token (Right K) :=
  t.attenuate id (fun r => decide (r.2 = .goal))

theorem goalsOnly_refuses_proofs {base : Nat → Right K → Bool} {revoked : Nat → Bool}
    {hash : Envelope K H N → H} (rc : Receiver K H) (e : Envelope K H N) (t : Token (Right K)) (id : Nat)
    (hauth : e.auth = t.goalsOnly id) (hverb : e.verb = .proof) :
    receive base revoked hash rc e = (rc, .refused) := by
  apply receive_unauthorized
  simp [Token.authorized, hauth, Token.goalsOnly, hverb]

end Graphlang.Mesh
