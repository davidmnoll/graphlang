import Graphlang.Mesh.Stream

/-!
# Modules

An instance, a capability module, a client and the store are one kind of thing: something
with private state that takes messages in and puts messages out. Wiring two of them gives
another (`seq`), so an instance can hold instances.

There is one operation, a stream of messages along a directed edge. A write is the client
feeding the subject and a read is the subject feeding the client; both are `seq`, with the
two ends exchanged. Nothing here distinguishes them.

The store is the module whose state is its input, word for word (`store`, `Verbatim`). That
is the whole of what makes a module database-like, and it is what replay rests on: a
consumer fed from the store can be rebuilt from the store's state (`series_rebuild`). A
module whose state is computed from its input but is not its input, such as an index, can
be rebuilt the same way but not from itself (`fold`, `fold_not_verbatim`).

Three ways to wire a store onto a path, and what each guarantees:

* in series (`seq (store α) n`): everything delivered is in the store (`store_delivers_pending`);
* beside (`beside`): delivery does not wait, so what is durable is a prefix of what was
  delivered (`beside_durable_prefix`) and the rest is lost if the process stops (`beside_loses`);
* none (`pass`): there is no state to replay from.

Demand is the only thing that moves a stream. A consumer's credit is how much of the
producer it forces (`pull`); no credit computes nothing (`pull_zero`), and forcing in
pieces is forcing at once (`pull_add`). A request that is passed around unforced is a
`Thunk`: a query together with the commit it reads at, so that forcing it later, or twice,
gives the same answer (`Thunk.force_stable`). On a path with no store there is no commit to
name, and a delayed read sees whatever has arrived by then (`forceLive_changes`).

Not modelled here: sharing a forced thunk by its content hash, and thunks that expire
(`Lease.lean`).
-/

namespace Graphlang.Mesh

/-- Private state, and for each input a new state and zero or more outputs. -/
structure Module (ι ο : Type) where
  State : Type
  step : State → ι → State × List ο

namespace Module
variable {α β γ δ : Type}

/-- Feed a module a list of inputs. -/
def run (m : Module α β) : m.State → List α → m.State × List β
  | s, [] => (s, [])
  | s, a :: as => ((m.run (m.step s a).1 as).1, (m.step s a).2 ++ (m.run (m.step s a).1 as).2)

@[simp] theorem run_nil (m : Module α β) (s : m.State) : m.run s [] = (s, []) := rfl

theorem run_append (m : Module α β) : ∀ (as bs : List α) (s : m.State),
    m.run s (as ++ bs) =
      ((m.run (m.run s as).1 bs).1, (m.run s as).2 ++ (m.run (m.run s as).1 bs).2)
  | [], _, _ => by simp [run]
  | a :: as, bs, s => by
    simp only [List.cons_append, run]
    rw [run_append m as bs]
    simp [List.append_assoc]

/-! ## Composition -/

/-- What the first module puts out, the second takes in. -/
@[reducible] def seq (m : Module α β) (n : Module β γ) : Module α γ where
  State := m.State × n.State
  step := fun st a =>
    (((m.step st.1 a).1, (n.run st.2 (m.step st.1 a).2).1), (n.run st.2 (m.step st.1 a).2).2)

/-- Running a composition is running the first, then running the second on what it put out. -/
theorem run_seq (m : Module α β) (n : Module β γ) : ∀ (as : List α) (s : m.State) (t : n.State),
    (seq m n).run (s, t) as =
      (((m.run s as).1, (n.run t (m.run s as).2).1), (n.run t (m.run s as).2).2)
  | [], _, _ => rfl
  | a :: as, s, t => by
    have ih := run_seq m n as (m.step s a).1 (n.run t (m.step s a).2).1
    show (((seq m n).run ((m.step s a).1, (n.run t (m.step s a).2).1) as).1,
      (n.run t (m.step s a).2).2 ++
        ((seq m n).run ((m.step s a).1, (n.run t (m.step s a).2).1) as).2) = _
    rw [ih]
    simp only [run]
    rw [run_append n]

/-- However three modules are grouped, they put out the same thing. -/
theorem seq_assoc_out (m : Module α β) (n : Module β γ) (k : Module γ δ)
    (s : m.State) (t : n.State) (u : k.State) (as : List α) :
    ((seq (seq m n) k).run ((s, t), u) as).2 = ((seq m (seq n k)).run (s, (t, u)) as).2 := by
  have h1 := run_seq (seq m n) k as (s, t) u
  have h2 := run_seq m (seq n k) as s (t, u)
  have h3 := run_seq m n as s t
  have h4 := run_seq n k (m.run s as).2 t u
  exact (congrArg Prod.snd h1).trans (by rw [h2, h4, h3])

/-- A module that keeps nothing and passes everything on: a path with no store. -/
@[reducible] def pass (α : Type) : Module α α where
  State := Unit
  step := fun _ a => ((), [a])

theorem run_pass : ∀ (as : List α), (pass α).run () as = ((), as)
  | [] => rfl
  | a :: as => by
    show (((pass α).run () as).1, [a] ++ ((pass α).run () as).2) = _
    rw [run_pass as]
    rfl

/-- A client that takes what it wants and discards the rest. -/
@[reducible] def keep (p : α → Bool) : Module α α where
  State := Unit
  step := fun _ a => ((), if p a then [a] else [])

theorem run_keep (p : α → Bool) : ∀ (as : List α), (keep p).run () as = ((), as.filter p)
  | [] => rfl
  | a :: as => by
    show (((keep p).run () as).1, (if p a then [a] else []) ++ ((keep p).run () as).2) = _
    rw [run_keep p as]
    cases h : p a <;> simp [h]

/-! ## The store -/

/-- The store: its state is what it was given, and it passes that on unchanged. -/
@[reducible] def store (α : Type) : Module α α where
  State := List α
  step := fun s a => (s ++ [a], [a])

theorem run_store : ∀ (as : List α) (s : List α), (store α).run s as = (s ++ as, as)
  | [], s => by simp [run]
  | a :: as, s => by
    show (((store α).run (s ++ [a]) as).1, [a] ++ ((store α).run (s ++ [a]) as).2) = _
    rw [run_store as]
    simp [List.append_assoc]

/-- A module is database-like when its state holds its input word for word. -/
structure Verbatim (m : Module α β) where
  read : m.State → List α
  keeps : ∀ s a, read (m.step s a).1 = read s ++ [a]

theorem Verbatim.run {m : Module α β} (v : Verbatim m) : ∀ (as : List α) (s : m.State),
    v.read (m.run s as).1 = v.read s ++ as
  | [], s => by simp
  | a :: as, s => by
    simp only [Module.run]
    rw [Verbatim.run v as, v.keeps]
    simp [List.append_assoc]

def store_verbatim (α : Type) : Verbatim (store α) := ⟨id, fun _ _ => rfl⟩

/-- In series, what the store delivers is exactly what a subscriber at the old end of the
log has still to receive. Anything delivered can be replayed. -/
theorem store_delivers_pending (log as : List α) :
    (store α).run log as = (log ++ as, Log.pending (log ++ as) log.length) := by
  rw [run_store]
  simp [Log.pending]

/-- Whatever the store has put out is in its state. -/
theorem store_delivered_durable (log as : List α) :
    ∀ a ∈ ((store α).run log as).2, a ∈ ((store α).run log as).1 := by
  intro a ha
  rw [run_store] at ha ⊢
  exact List.mem_append_right _ ha

/-- A consumer fed through the store is where it would be had it been fed the store's
state from the start. Its state can be thrown away and rebuilt. -/
theorem series_rebuild (n : Module α β) (t₀ : n.State) (log as : List α) :
    ((seq (store α) n).run (log, (n.run t₀ log).1) as).1.2 =
      (n.run t₀ ((seq (store α) n).run (log, (n.run t₀ log).1) as).1.1).1 := by
  rw [run_seq, run_store]
  simp only
  rw [run_append n]

/-- State computed from the input, passed on unchanged: an index, a count, a robot's pose. -/
@[reducible] def fold {σ : Type} (f : σ → α → σ) : Module α α where
  State := σ
  step := fun s a => (f s a, [a])

theorem run_fold {σ : Type} (f : σ → α → σ) : ∀ (as : List α) (s : σ),
    (fold f).run s as = (as.foldl f s, as)
  | [], _ => rfl
  | a :: as, s => by
    show (((fold f).run (f s a) as).1, [a] ++ ((fold f).run (f s a) as).2) = _
    rw [run_fold f as]
    rfl

/-- Computed state need not determine what was received: two histories, one count. -/
theorem fold_not_verbatim :
    ((fold (fun (n : Nat) (_ : Nat) => n + 1)).run 0 [1]).1 =
      ((fold (fun (n : Nat) (_ : Nat) => n + 1)).run 0 [2]).1 := rfl

/-! ## A store beside the path

Delivery does not wait for the store. A message is delivered and held; `inr ()` is the
moment the held messages reach the disk. -/

@[reducible] def beside (α : Type) : Module (α ⊕ Unit) α where
  State := List α × List α
  step
    | (durable, held), .inl a => ((durable, held ++ [a]), [a])
    | (durable, held), .inr () => ((durable ++ held, []), [])

/-- Nothing delivered is missing from what is durable and what is held together. -/
theorem beside_all : ∀ (is : List (α ⊕ Unit)) (durable held : List α),
    ((beside α).run (durable, held) is).1.1 ++ ((beside α).run (durable, held) is).1.2 =
      durable ++ held ++ ((beside α).run (durable, held) is).2
  | [], _, _ => by simp
  | .inl a :: is, durable, held => by
    simp only [run, beside]
    rw [beside_all is durable (held ++ [a])]
    simp [List.append_assoc]
  | .inr () :: is, durable, held => by
    simp only [run, beside]
    rw [beside_all is (durable ++ held) []]
    simp

/-- What is durable is a prefix of what was delivered. -/
theorem beside_durable_prefix (is : List (α ⊕ Unit)) :
    ((beside α).run ([], []) is).1.1 <+: ((beside α).run ([], []) is).2 :=
  ⟨((beside α).run ([], []) is).1.2, by simpa using beside_all is ([] : List α) []⟩

/-- And it can be a proper prefix: delivered, and not on disk. -/
theorem beside_loses : (beside Nat).run ([], []) [.inl 1] = (([], [1]), [1]) := rfl

end Module

/-! ## Demand -/

namespace Producer
variable {α : Type}

/-- Where a stream is after `n` values have been pulled. -/
def advance (p : Producer α) : Nat → p.State → p.State
  | 0, s => s
  | n + 1, s =>
    match p.next s with
    | none => s
    | some (_, s') => p.advance n s'

theorem take_succ_none (p : Producer α) {s : p.State} (h : p.next s = none) (n : Nat) :
    p.take (n + 1) s = [] := by simp [take, h]

theorem take_succ_some (p : Producer α) {s s' : p.State} {a : α} (h : p.next s = some (a, s'))
    (n : Nat) : p.take (n + 1) s = a :: p.take n s' := by simp [take, h]

theorem take_none (p : Producer α) {s : p.State} (h : p.next s = none) : ∀ n, p.take n s = []
  | 0 => rfl
  | n + 1 => take_succ_none p h n

theorem advance_none (p : Producer α) {s : p.State} (h : p.next s = none) :
    ∀ n, p.advance n s = s
  | 0 => rfl
  | n + 1 => by simp [advance, h]

theorem advance_succ_some (p : Producer α) {s s' : p.State} {a : α}
    (h : p.next s = some (a, s')) (n : Nat) : p.advance (n + 1) s = p.advance n s' := by
  simp [advance, h]

theorem take_add (p : Producer α) : ∀ (n k : Nat) (s : p.State),
    p.take (n + k) s = p.take n s ++ p.take k (p.advance n s)
  | 0, k, s => by simp [take, advance]
  | n + 1, k, s => by
    rw [Nat.add_right_comm]
    cases h : p.next s with
    | none => simp [take_succ_none p h, advance_none p h, take_none p h]
    | some x =>
      obtain ⟨a, s'⟩ := x
      simp [take_succ_some p h, advance_succ_some p h, take_add p n k s']

theorem advance_add (p : Producer α) : ∀ (n k : Nat) (s : p.State),
    p.advance (n + k) s = p.advance k (p.advance n s)
  | 0, k, s => by simp [advance]
  | n + 1, k, s => by
    rw [Nat.add_right_comm]
    cases h : p.next s with
    | none => simp [advance_none p h]
    | some x =>
      obtain ⟨a, s'⟩ := x
      simp [advance_succ_some p h, advance_add p n k s']

end Producer

namespace Module
variable {α β : Type}

/-- A consumer grants `credit`; that many values of the producer are forced and no more. -/
def pull (p : Producer α) (m : Module α β) (credit : Nat) (s : p.State) (t : m.State) :
    p.State × m.State × List β :=
  (p.advance credit s, (m.run t (p.take credit s)).1, (m.run t (p.take credit s)).2)

/-- With no credit nothing is computed and nothing changes. -/
theorem pull_zero (p : Producer α) (m : Module α β) (s : p.State) (t : m.State) :
    pull p m 0 s t = (s, t, []) := rfl

/-- Credit granted in two parts forces what the sum would. -/
theorem pull_add (p : Producer α) (m : Module α β) (n k : Nat) (s : p.State) (t : m.State) :
    pull p m (n + k) s t =
      ((pull p m k (pull p m n s t).1 (pull p m n s t).2.1).1,
       (pull p m k (pull p m n s t).1 (pull p m n s t).2.1).2.1,
       (pull p m n s t).2.2 ++ (pull p m k (pull p m n s t).1 (pull p m n s t).2.1).2.2) := by
  simp only [pull]
  rw [Producer.take_add, Producer.advance_add, run_append]

/-- A stream that never ends can be handed to a consumer: only what is asked for is made. -/
theorem pull_forever (a : α) (m : Module α β) (n : Nat) (t : m.State) :
    (pull (Producer.forever a) m n () t).2.2 = (m.run t ((Producer.forever a).take n ())).2 := rfl

end Module

/-! ## Thunks -/

/-- A request that has not been forced: what to compute, and the commit to read at. A commit
of an append-only store is a length of its log. -/
structure Thunk (α β : Type) where
  query : List α → β
  base : Nat

namespace Thunk
variable {α β : Type}

def force (t : Thunk α β) (log : List α) : β := t.query (log.take t.base)

/-- Forcing later, after the store has grown, gives what forcing now gives. -/
theorem force_stable (t : Thunk α β) (log new : List α) (h : t.base ≤ log.length) :
    t.force (log ++ new) = t.force log := by
  simp [force, List.take_append_of_le_length h]

/-- The same, stated for the store: whatever is written between making a thunk and forcing it. -/
theorem force_after_writes (t : Thunk α β) (log as : List α) (h : t.base ≤ log.length) :
    t.force ((Module.store α).run log as).1 = t.force log := by
  rw [Module.run_store]
  exact force_stable t log as h

/-- A delayed read with no commit to name. -/
def forceLive (query : List α → β) (seen : List α) : β := query seen

/-- It sees whatever has arrived by the time it is forced, so it cannot be shared. -/
theorem forceLive_changes :
    forceLive (α := Nat) List.length [1] ≠ forceLive (α := Nat) List.length [1, 2] := by decide

end Thunk

end Graphlang.Mesh
