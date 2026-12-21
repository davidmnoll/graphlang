/-!
# Streams

A stream is a state machine that either emits a value and moves on, or ends. This is the
coinductive reading used by every layer above: a handler's answers, a subscription to a log,
and a sensor feed are all `Producer`s. Two streams are the same when no finite observation
tells them apart (`bisim_iff_take`), so a consumer that pulls on demand needs nothing else.

Sources: robo1 `subscribe(prefix, replay=True)`, fos "zero, one or many submissions",
pudding `Room.events` read from a per-reader position.
-/

namespace Graphlang.Mesh

structure Producer (α : Type) where
  State : Type
  next : State → Option (α × State)

namespace Producer
variable {α : Type}

/-- Pull at most `n` values. Demand is the only way a stream advances. -/
def take (p : Producer α) : Nat → p.State → List α
  | 0, _ => []
  | n + 1, s =>
    match p.next s with
    | none => []
    | some (a, s') => a :: p.take n s'

def Related (p q : Producer α) (R : p.State → q.State → Prop) :
    Option (α × p.State) → Option (α × q.State) → Prop
  | none, none => True
  | some (a, s), some (b, t) => a = b ∧ R s t
  | _, _ => False

def IsBisim (p q : Producer α) (R : p.State → q.State → Prop) : Prop :=
  ∀ s t, R s t → Related p q R (p.next s) (q.next t)

def Bisim (p q : Producer α) (s : p.State) (t : q.State) : Prop :=
  ∃ R, IsBisim p q R ∧ R s t

theorem take_eq_of_bisim {p q : Producer α} {R : p.State → q.State → Prop}
    (hR : IsBisim p q R) : ∀ n s t, R s t → p.take n s = q.take n t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s t hst
    have h := hR s t hst
    unfold take
    generalize p.next s = x at h
    generalize q.next t = y at h
    match x, y, h with
    | none, none, _ => rfl
    | some (a, s'), some (b, t'), ⟨hab, hr⟩ => simp [hab, ih s' t' hr]
    | none, some _, h => exact False.elim h
    | some _, none, h => exact False.elim h

theorem bisim_of_take_eq {p q : Producer α} {s : p.State} {t : q.State}
    (h : ∀ n, p.take n s = q.take n t) : Bisim p q s t := by
  refine ⟨fun s t => ∀ n, p.take n s = q.take n t, ?_, h⟩
  intro s t h
  have h1 := h 1
  have hs := fun n => h (n + 1)
  simp only [take] at h1 hs
  generalize p.next s = x at h1 hs
  generalize q.next t = y at h1 hs
  match x, y with
  | none, none => trivial
  | some (a, s'), some (b, t') =>
    simp at h1 hs
    exact ⟨h1, fun n => (hs n).2⟩
  | none, some (b, t') => simp at h1
  | some (a, s'), none => simp at h1

/-- Coinduction principle: streams are equal exactly when all finite observations agree. -/
theorem bisim_iff_take {p q : Producer α} {s : p.State} {t : q.State} :
    Bisim p q s t ↔ ∀ n, p.take n s = q.take n t :=
  ⟨fun ⟨_, hR, hst⟩ n => take_eq_of_bisim hR n s t hst, bisim_of_take_eq⟩

/-- A finite list as a stream. -/
def ofList (α : Type) : Producer α where
  State := List α
  next
    | [] => none
    | a :: l => some (a, l)

theorem take_ofList (n : Nat) (l : List α) : (ofList α).take n l = l.take n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => exact congrArg (a :: ·) (ih l)

/-- A stream that never ends: the reason streams cannot be lists. -/
def forever (a : α) : Producer α where
  State := Unit
  next _ := some (a, ())

theorem take_forever (a : α) (n : Nat) : ((forever a).take n ()).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [take, forever] at ih ⊢; exact ih

end Producer

/-- A stream together with where it currently is. This is what a handler hands back. -/
structure Running (α : Type) where
  producer : Producer α
  state : producer.State

namespace Running
variable {α : Type}

def take (r : Running α) (n : Nat) : List α := r.producer.take n r.state

def ofList (l : List α) : Running α := ⟨Producer.ofList α, l⟩

/-- No answer, one answer, and many answers are the same kind of thing. -/
def none : Running α := ofList []
def once (a : α) : Running α := ofList [a]

@[simp] theorem take_ofList (l : List α) (n : Nat) : (ofList l).take n = l.take n :=
  Producer.take_ofList n l

theorem take_once (a : α) (n : Nat) : (once a).take (n + 1) = [a] := by
  simp [once]

end Running

/-! ## Subscribing to a log with replay -/

namespace Log
variable {α : Type}

/-- What a subscriber that has consumed `cursor` entries still has to receive. -/
def pending (log : List α) (cursor : Nat) : List α := log.drop cursor

theorem replay_all (log : List α) : pending log 0 = log := rfl

theorem caught_up (log : List α) : pending log log.length = [] := by
  simp [pending]

/-- Replay then live: entries appended after subscribing arrive after the replayed ones,
with nothing lost or repeated. -/
theorem pending_append (log new : List α) {k : Nat} (hk : k ≤ log.length) :
    pending (log ++ new) k = pending log k ++ new :=
  List.drop_append_of_le_length hk

/-- Two readers of one log never disagree: the slower has seen a prefix of the faster. -/
theorem observed_prefix (log : List α) {i j : Nat} (h : i ≤ j) :
    log.take i <+: log.take j := by
  refine ⟨(log.take j).drop i, ?_⟩
  have := List.take_append_drop i (log.take j)
  rwa [List.take_take, Nat.min_eq_left h] at this

end Log

/-! ## Streaming writes to a querier & continuation streams

A query or continuation runs as a writer pushing proofs to the querier node over time:
each produced witness is written as `.value a`, and exhaustive completion is signaled by
writing the empty marker `.exhausted` (the empty node `0 = ∅`, serialized as `end` on the
wire). A linear continuation (`linear = true`) consumes at most one streamed answer before
closing; a persistent continuation resumes on every streamed answer until exhaustion. -/

/-- One message written by a streaming query or continuation to the querier node. -/
inductive StreamWrite (α : Type) where
  | value (a : α)
  | exhausted
  deriving DecidableEq, Repr

namespace Producer
variable {α β : Type}

/-- Emit up to `n` steps of `p` as writes to the querier, emitting `.exhausted` (`0`)
if and only if the stream reaches `none` within `n` steps. -/
def emitWrites (p : Producer α) : Nat → p.State → List (StreamWrite α)
  | 0, _ => []
  | n + 1, s =>
    match p.next s with
    | none => [.exhausted]
    | some (a, s') => .value a :: p.emitWrites n s'

/-- Whether `p` reaches exhaustive completion (`none`) within `n` steps. -/
def ExhaustsWithin (p : Producer α) : Nat → p.State → Prop
  | 0, _ => False
  | n + 1, s =>
    match p.next s with
    | none => True
    | some (_, s') => p.ExhaustsWithin n s'

/-- The exhaustive marker `.exhausted` (`0`) is written iff the stream actually exhausted. -/
theorem exhausted_mem_emitWrites_iff (p : Producer α) :
    ∀ (n : Nat) (s : p.State),
      StreamWrite.exhausted ∈ p.emitWrites n s ↔ p.ExhaustsWithin n s
  | 0, _ => by simp [emitWrites, ExhaustsWithin]
  | n + 1, s => by
    simp only [emitWrites, ExhaustsWithin]
    cases p.next s with
    | none => simp
    | some pair =>
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact exhausted_mem_emitWrites_iff p n pair.2

/-- The values written before exhaustion are exactly `p.take n s`. -/
theorem values_emitWrites (p : Producer α) :
    ∀ (n : Nat) (s : p.State),
      (p.emitWrites n s).filterMap (fun | .value a => some a | .exhausted => none) = p.take n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [emitWrites, take]
    cases p.next s with
    | none => rfl
    | some pair =>
      exact congrArg (pair.1 :: ·) (values_emitWrites p n pair.2)

/-- A continuation `k : α → β` fed by a streaming producer `p`:
- when `linear = true`, the linear modality enforces single-shot resumption (at most one
  answer resumes `k`, then the continuation closes immediately);
- when `linear = false`, every streamed answer resumes `k` and writes its result to the
  querier until `p` exhausts. -/
def contStream (p : Producer α) (linear : Bool) (k : α → β) : Producer β where
  State := Option p.State
  next
    | none => none
    | some s =>
      match p.next s with
      | none => none
      | some (a, s') => some (k a, if linear then none else some s')

/-- Linear modality theorem: a linear continuation resumes at most once regardless of how
many values the upstream handler can produce. -/
theorem linear_contStream_at_most_one (p : Producer α) (k : α → β) (n : Nat) (s : p.State) :
    ((p.contStream true k).take n (some s)).length ≤ 1 := by
  cases n with
  | zero => simp [take]
  | succ m =>
    simp only [take, contStream, ↓reduceIte]
    cases p.next s with
    | none => simp
    | some pair =>
      cases m <;> simp [take]

/-- Persistent continuation theorem: a non-linear continuation streams `k` over every
value produced by `p` in exact order. -/
theorem persistent_contStream_take (p : Producer α) (k : α → β) :
    ∀ (n : Nat) (s : p.State),
      (p.contStream false k).take n (some s) = (p.take n s).map k
  | 0, _ => rfl
  | n + 1, s => by
    simp only [take, contStream, Bool.false_eq_true, ↓reduceIte]
    cases p.next s with
    | none => rfl
    | some pair =>
      simp only [List.map_cons]
      exact congrArg (k pair.1 :: ·) (persistent_contStream_take p k n pair.2)

end Producer

end Graphlang.Mesh
