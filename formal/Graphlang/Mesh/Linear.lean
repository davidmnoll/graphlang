import Graphlang.Kernel.Finite
import Graphlang.Mesh.Effect
import Graphlang.Mesh.Goal
import Graphlang.Mesh.Lease
import Graphlang.Mesh.Module

/-!
# The linear modality

A type is linear or it is not, and that is all that is said about how often its values may
be used. A name of a linear type must be referenced exactly once in a term that holds it;
any other name may be referenced as often as the term likes (`Expr.Linear`, and its check
`Expr.usesOnce`). Which names are linear is read off their types (`linearNames`). No
number is written anywhere.

A reference is a use of a capability, so this is a statement about what runs: whatever the
capabilities answer, a term's run uses exactly the names it refers to, in order
(`Expr.trace_denote`), and so the handler of a linear name it holds is called exactly once
(`Expr.Linear.run_once`). The two halves of an operation share no linear name
(`Expr.Linear.exclusive`).

Other disciplines are derived, or are given separately.

* A count is a number of linear things. A term that holds `n` linear tokens uses them `n`
  times between them (`Expr.Linear.tokens_spent`). Graded resources are built this way and
  need nothing more.
* A goal and what discharges it are the type and the term of one resource. A pool is linear
  resources in a context a group shares (`Shared`): a member takes one out, and uses it up
  or puts it back, and each resource is in one place only (`Shared.take_conserves`,
  `Shared.settle_conserves`). The counted pool of `Lease.lean` is this with the resources
  counted (`Shared.take_counts`).
* Credit on a stream is linear goals: each answer asked for is a goal, and an answer passed
  on discharges one with the same `discharge` as any linear goal. An answer is passed on
  exactly when a goal is pending (`Credit.pass_iff_left`); a discharged goal cannot be
  discharged again (`Credit.pass_once`); and what has been passed on and what is left add
  up to what was asked for (`Credit.run_bounded`). Seen as a pool, it would lease an answer
  exactly then too (`Credit.pass_iff_reserve`). Forcing a producer with a credit makes at
  most that many values (`take_length_le`).
* A linear goal is a goal held linearly: a run of discharges that succeeds discharges no
  goal twice (`goals_no_twice`), and one that leaves nothing pending has discharged each
  goal exactly once (`goals_once`).
* The kernel keeps a least and a greatest number of uses for a slot. Its bounds for exact
  linearity, least one and greatest one, say what is said here: each such slot is hit
  exactly once (`kernel_once`).

Not here: a use that may be dropped (affine), which needs a capability to discard with;
and linear types in `Dependent.lean`, whose readings do not yet carry the mark.
-/

namespace Graphlang.Mesh

/-! ## What a run uses -/

namespace Comp
variable {N V R S : Type}

/-- The result, when each capability used is answered by `ans`. -/
def eval (ans : N → V) : Comp N V R → R
  | .done r => r
  | .use n k => eval ans (k (ans n))

/-- The capabilities used, in order, when each is answered by `ans`. -/
def trace (ans : N → V) : Comp N V R → List N
  | .done _ => []
  | .use n k => n :: trace ans (k (ans n))

theorem eval_andThen (ans : N → V) : ∀ (c : Comp N V R) (k : R → Comp N V S),
    eval ans (c.andThen k) = eval ans (k (eval ans c))
  | .done _, _ => rfl
  | .use n c, k => eval_andThen ans (c (ans n)) k

theorem trace_andThen (ans : N → V) : ∀ (c : Comp N V R) (k : R → Comp N V S),
    trace ans (c.andThen k) = trace ans c ++ trace ans (k (eval ans c))
  | .done _, _ => rfl
  | .use n c, k => by
    simp only [andThen, trace, eval, List.cons_append]
    rw [trace_andThen ans (c (ans n)) k]

end Comp

namespace Expr
variable {N V : Type}

/-- A run uses exactly the names the term refers to, in order, whatever they answer. -/
theorem trace_denote (ans : N → V) : ∀ e : Expr N V, (denote e).trace ans = refs e
  | .val _ => rfl
  | .ref _ => rfl
  | .op f a b => by
    simp only [denote, refs]
    rw [Comp.trace_andThen, Comp.trace_andThen, trace_denote ans a, trace_denote ans b]
    simp [Comp.trace]

variable [DecidableEq N]

/-- A term holds the linear names in `held` and uses them linearly: each exactly once, and
no linear name that it does not hold. -/
def Linear (linear : N → Bool) (held : List N) (e : Expr N V) : Prop :=
  (∀ x ∈ held, (refs e).count x = 1) ∧ ∀ x ∈ refs e, linear x = true → x ∈ held

/-- The check. -/
def usesOnce (linear : N → Bool) (held : List N) (e : Expr N V) : Bool :=
  held.all (fun x => (refs e).count x == 1) && (refs e).all (fun x => !linear x || held.contains x)

theorem usesOnce_iff (linear : N → Bool) (held : List N) (e : Expr N V) :
    usesOnce linear held e = true ↔ Linear linear held e := by
  simp [usesOnce, Linear]
  intro _
  constructor
  · intro h x hx hl
    rcases h x hx with h | h
    · rw [hl] at h; cases h
    · exact h
  · intro h x hx
    cases hl : linear x
    · exact Or.inl rfl
    · exact Or.inr (h x hx hl)

/-- Whatever the capabilities answer, a linear name the term holds is used exactly once. -/
theorem Linear.run_once {linear : N → Bool} {held : List N} {e : Expr N V}
    (h : Linear linear held e) (ans : N → V) {x : N} (hx : x ∈ held) :
    ((denote e).trace ans).count x = 1 := by
  rw [trace_denote]
  exact h.1 x hx

/-- A linear name outside what the term holds is not used at all. -/
theorem Linear.unheld_unused {linear : N → Bool} {held : List N} {e : Expr N V}
    (h : Linear linear held e) (ans : N → V) {x : N} (hl : linear x = true) (hx : x ∉ held) :
    ((denote e).trace ans).count x = 0 := by
  rw [trace_denote]
  exact List.count_eq_zero_of_not_mem fun hm => hx (h.2 x hm hl)

/-- The two halves of an operation share no linear name the term holds. -/
theorem Linear.exclusive {linear : N → Bool} {held : List N} {f : V → V → V} {a b : Expr N V}
    (h : Linear linear held (.op f a b)) {x : N} (hx : x ∈ held) :
    ((refs a).count x = 1 ∧ (refs b).count x = 0) ∨ ((refs a).count x = 0 ∧ (refs b).count x = 1) := by
  have := h.1 x hx
  simp only [refs, List.count_append] at this
  omega

/-- A count is a number of linear things: a term holding `n` tokens uses them `n` times
between them. -/
theorem Linear.tokens_spent {linear : N → Bool} {held : List N} {e : Expr N V}
    (h : Linear linear held e) : ∀ (tokens : List N), (∀ t ∈ tokens, t ∈ held) →
      (tokens.map fun t => (refs e).count t).sum = tokens.length
  | [], _ => rfl
  | t :: ts, hsub => by
    have ht := h.1 t (hsub t (List.mem_cons_self))
    have := Linear.tokens_spent h ts fun u hu => hsub u (List.mem_cons_of_mem _ hu)
    simp [ht, this]
    omega

end Expr

/-- Which names are linear is read off their types. -/
def linearNames {N T : Type} (isLinear : T → Bool) (typeOf : N → T) : N → Bool :=
  fun x => isLinear (typeOf x)

/-! ## Linear goals -/

section Goals
variable {G P : Type} [DecidableEq G]

/-- Discharge linear goals one after another. -/
def dischargeAll (b : Board G P) : List (G × P) → Option (Board G P)
  | [] => some b
  | gp :: rest => (discharge .linear b gp.1 gp.2).bind (dischargeAll · rest)

theorem discharge_linear {b b' : Board G P} {g : G} {p : P}
    (h : discharge .linear b g p = some b') :
    g ∈ b.pending ∧ b'.pending = b.pending.filter (fun x => x ≠ g) := by
  simp only [discharge] at h
  split at h
  · cases h
    exact ⟨‹_›, rfl⟩
  · cases h

theorem dischargeAll_spec : ∀ (gps : List (G × P)) (b b' : Board G P),
    dischargeAll b gps = some b' →
      (∀ x, x ∈ b'.pending ↔ x ∈ b.pending ∧ x ∉ gps.map (·.1)) ∧
      (∀ g ∈ gps.map (·.1), g ∈ b.pending) ∧ (gps.map (·.1)).Nodup
  | [], b, b', h => by
    cases h
    simp
  | gp :: rest, b, b', h => by
    simp only [dischargeAll] at h
    cases h1 : discharge .linear b gp.1 gp.2 with
    | none => simp [h1] at h
    | some b1 =>
      rw [h1] at h
      obtain ⟨hg, hp⟩ := discharge_linear h1
      obtain ⟨hpend, hmem, hnd⟩ := dischargeAll_spec rest b1 b' h
      have hin : ∀ x, x ∈ b1.pending ↔ x ∈ b.pending ∧ x ≠ gp.1 := by
        intro x
        rw [hp]
        simp
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [hpend x, hin x]
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      · intro g hgm
        rcases List.mem_cons.mp hgm with rfl | hgm
        · exact hg
        · exact ((hin g).mp (hmem g hgm)).1
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hgm => ((hin gp.1).mp (hmem gp.1 hgm)).2 rfl, hnd⟩

/-- A run of discharges that succeeds discharges no goal twice. -/
theorem goals_no_twice {b b' : Board G P} {gps : List (G × P)}
    (h : dischargeAll b gps = some b') (g : G) : (gps.map (·.1)).count g ≤ 1 :=
  List.nodup_iff_count.mp (dischargeAll_spec gps b b' h).2.2 g

/-- And if it leaves nothing pending, it has discharged each goal exactly once. -/
theorem goals_once {b b' : Board G P} {gps : List (G × P)} (h : dischargeAll b gps = some b')
    (hdone : b'.pending = []) {g : G} (hg : g ∈ b.pending) : (gps.map (·.1)).count g = 1 := by
  have hpend := (dischargeAll_spec gps b b' h).1 g
  rw [hdone] at hpend
  have hin : g ∈ gps.map (·.1) := by
    by_cases hn : g ∈ gps.map (·.1)
    · exact hn
    · exact absurd (hpend.mpr ⟨hg, hn⟩) (by simp)
  have := goals_no_twice h g
  have := List.count_pos_iff.mpr hin
  omega

end Goals

/-! ## Pools

A goal and what discharges it are the two levels of one resource: the goal is its type, and
the thing that answers it is the term. A pool is linear resources held in a context that a
group shares. A member takes one out under a lease, and then uses it up or puts it back.
Nothing is copied: each resource is in the shared context, out with a member, or spent, and
in one of those only (`Shared.take_conserves`, `Shared.settle_conserves`).

`Pool` in `Lease.lean` is the same thing with the resources counted and not named
(`Shared.take_counts`). -/

/-- Linear resources in a shared context: those there, those a member has out, those spent. -/
structure Shared (R : Type) where
  here : List R := []
  out : List (Nat × R) := []
  spent : List R := []

namespace Shared
variable {R : Type}

/-- Every resource, wherever it is. -/
def everything (s : Shared R) : List R := s.here ++ s.out.map (·.2) ++ s.spent

/-- A member takes one resource out, under the lease `id`. -/
def take (id : Nat) (s : Shared R) : Option (Shared R) :=
  match s.here with
  | [] => none
  | r :: rest => some { s with here := rest, out := (id, r) :: s.out }

/-- Settle a lease: what it holds is used up, or goes back to the shared context. -/
def settle (consume : Bool) (id : Nat) (s : Shared R) : Shared R :=
  let mine := (s.out.filter fun p => p.1 == id).map (·.2)
  let others := s.out.filter fun p => !(p.1 == id)
  if consume then { s with out := others, spent := mine ++ s.spent }
  else { s with out := others, here := mine ++ s.here }

/-- The same pool with its resources counted. -/
def counts (s : Shared R) : Pool :=
  { balance := s.here.length, leases := s.out.map fun p => (p.1, 1), spent := s.spent.length }

/-- Taking a resource is reserving one from the counted pool. -/
theorem take_counts (id : Nat) (s : Shared R) :
    (s.take id).map counts = (s.counts.reserve id 1).toOption := by
  unfold take counts Pool.reserve
  cases h : s.here with
  | nil => simp [Except.toOption]
  | cons r rest => simp [Except.toOption]

variable [DecidableEq R]

/-- Taking a resource moves it and makes or loses nothing. -/
theorem take_conserves {id : Nat} {s s' : Shared R} (h : s.take id = some s') (r : R) :
    s'.everything.count r = s.everything.count r := by
  unfold take at h
  cases hh : s.here with
  | nil => simp [hh] at h
  | cons x rest =>
    simp [hh] at h
    subst h
    simp [everything, hh, List.count_append, List.count_cons]
    omega

/-- Settling a lease moves what it holds and makes or loses nothing. -/
theorem settle_conserves (consume : Bool) (id : Nat) (s : Shared R) (r : R) :
    (s.settle consume id).everything.count r = s.everything.count r := by
  have hperm := ((List.filter_append_perm (fun p : Nat × R => p.1 == id) s.out).map (·.2)).count_eq r
  simp only [List.map_append, List.count_append] at hperm
  cases consume <;> simp [settle, everything, List.count_append] <;> omega

end Shared

/-- A reservation from a counted pool succeeds exactly when enough is left. -/
theorem reserve_iff_fits (p : Pool) (id n : Nat) :
    (∃ p', p.reserve id n = .ok p') ↔ p.spent + p.held + n ≤ p.total := by
  unfold Pool.reserve Pool.total
  by_cases h : n ≤ p.balance
  · simp [h]
    omega
  · simp [h]
    omega

/-! ## Credit

Credit is linear goals and nothing else. Each answer asked for is a goal, pending until one
answer discharges it, by the same `discharge` that every linear goal goes through. -/

/-- The goals an asker has put on a stream: those still pending, and those discharged. -/
structure Credit where
  board : Board Nat Unit := ⟨[], []⟩
  /-- How many goals have been made; the next one's name. -/
  granted : Nat := 0

namespace Credit

/-- The goals still pending: what may yet be passed on. -/
def left (c : Credit) : Nat := c.board.pending.length

/-- The goals discharged: what has been passed on. -/
def passed (c : Credit) : Nat := c.board.facts.length

/-- Ask for `n` more answers: `n` new goals. -/
def grant (n : Nat) (c : Credit) : Credit :=
  { board := ⟨c.board.pending ++ List.range' c.granted n, c.board.facts⟩, granted := c.granted + n }

/-- Pass one answer on: it discharges the oldest pending goal. With none pending, nothing
is passed. -/
def pass (c : Credit) : Option Credit :=
  match c.board.pending with
  | [] => none
  | goal :: _ => (discharge .linear c.board goal ()).map fun b => { c with board := b }

theorem pass_iff_left (c : Credit) : c.pass.isSome ↔ 0 < c.left := by
  unfold pass left
  cases h : c.board.pending with
  | nil => simp
  | cons goal rest => simp [discharge, h]

/-- The goals are distinct and were all made here, and each is pending or discharged. -/
structure Sound (c : Credit) : Prop where
  distinct : c.board.pending.Nodup
  made : ∀ g ∈ c.board.pending, g < c.granted
  all : c.passed + c.left = c.granted

theorem sound_empty : Sound {} := ⟨List.nodup_nil, by simp, rfl⟩

theorem Sound.grant {c : Credit} (h : Sound c) (n : Nat) : Sound (c.grant n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Credit.grant]
    refine List.nodup_append.mpr ⟨h.distinct, List.nodup_range', ?_⟩
    intro a ha b hb
    have := h.made a ha
    have := (List.mem_range'_1.mp hb).1
    omega
  · intro g hg
    simp only [Credit.grant] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · have := h.made g hg
      omega
    · have := (List.mem_range'_1.mp hg).2
      omega
  · have := h.all
    simp only [Credit.grant, passed, left, List.length_append, List.length_range'] at this ⊢
    omega

/-- What passing does, spelled out: the oldest goal moves from pending to discharged. -/
theorem pass_cons {c : Credit} {goal : Nat} {rest : List Nat} (hp : c.board.pending = goal :: rest)
    (hd : c.board.pending.Nodup) :
    c.pass = some { c with board := ⟨rest, (goal, ()) :: c.board.facts⟩ } := by
  have hnot : goal ∉ rest := by
    rw [hp] at hd
    exact (List.nodup_cons.mp hd).1
  unfold pass
  simp [hp, discharge]
  intro a ha heq
  exact hnot (heq ▸ ha)

theorem Sound.pass {c c' : Credit} (h : Sound c) (hp : c.pass = some c') : Sound c' := by
  cases hpend : c.board.pending with
  | nil => simp [Credit.pass, hpend] at hp
  | cons goal rest =>
    rw [pass_cons hpend h.distinct] at hp
    cases hp
    have hd := h.distinct
    have hm := h.made
    have ha := h.all
    rw [hpend] at hd hm
    simp only [passed, left, hpend, List.length_cons] at ha
    refine ⟨(List.nodup_cons.mp hd).2, fun g hg => hm g (List.mem_cons_of_mem _ hg), ?_⟩
    simp only [passed, left, List.length_cons]
    omega

/-- A goal that an answer has discharged cannot be discharged again. -/
theorem pass_once {c c' : Credit} {goal : Nat} {rest : List Nat}
    (hpend : c.board.pending = goal :: rest) (hp : c.pass = some c') :
    discharge .linear c'.board goal () = none := by
  unfold pass at hp
  rw [hpend] at hp
  cases hd : discharge .linear c.board goal () with
  | none => simp [hd] at hp
  | some b =>
    simp [hd] at hp
    subst hp
    exact linear_once hd ()

/-- The pool of what is left: credit is a pool of answers. -/
def toPool (c : Credit) : Pool := { balance := c.left, spent := c.passed }

theorem pass_iff_reserve (c : Credit) (id : Nat) :
    c.pass.isSome ↔ ∃ p', c.toPool.reserve id 1 = .ok p' := by
  rw [pass_iff_left]
  unfold toPool Pool.reserve
  by_cases h : 1 ≤ c.left
  · simp [h]; omega
  · simp [h]; omega

/-- Asking for more, or passing an answer on. -/
inductive Move where
  | more (n : Nat)
  | answer

/-- Make the moves in turn. An answer that was not asked for is not passed on. -/
def run (c : Credit) : List Move → Credit
  | [] => c
  | .more n :: ms => run (c.grant n) ms
  | .answer :: ms => run (c.pass.getD c) ms

theorem Sound.run : ∀ (ms : List Move) {c : Credit}, Sound c → Sound (c.run ms)
  | [], _, h => h
  | .more n :: ms, _, h => Sound.run ms (h.grant n)
  | .answer :: ms, c, h => by
    simp only [Credit.run]
    cases hp : c.pass with
    | none => exact Sound.run ms h
    | some c' => exact Sound.run ms (h.pass hp)

/-- No more is ever passed on than was asked for, and what is left is the difference. -/
theorem run_bounded (ms : List Move) :
    ((({} : Credit).run ms).passed + (({} : Credit).run ms).left = (({} : Credit).run ms).granted) :=
  (Sound.run ms sound_empty).all

end Credit

/-- Forcing a producer with a credit makes at most that many values. -/
theorem Producer.take_length_le {α : Type} (p : Producer α) : ∀ (n : Nat) (s : p.State),
    (p.take n s).length ≤ n
  | 0, _ => by simp [Producer.take]
  | n + 1, s => by
    cases h : p.next s with
    | none => simp [Producer.take_succ_none p h]
    | some x =>
      obtain ⟨a, s'⟩ := x
      rw [Producer.take_succ_some p h]
      simp
      exact Producer.take_length_le p n s'

/-! ## The kernel's bounds for exact linearity -/

open Fos.Core.Finite (LinearPolicy SatisfiesUpper SatisfiesLower countEnvSlot FHitEvent FNode) in
/-- Where the kernel's policy gives a slot a least of one use and a greatest of one, a run
within its bounds hits that slot exactly once. -/
theorem kernel_once (pol : LinearPolicy) (owed : List (FNode × FNode)) (evs : List FHitEvent)
    (hpol : ∀ p ∈ owed, pol p.1 p.2 = some ⟨1, some 1⟩)
    (hup : SatisfiesUpper pol evs) (hlow : SatisfiesLower pol owed evs) :
    ∀ p ∈ owed, countEnvSlot evs p.1 p.2 = 1 := by
  intro p hp
  have h1 : 1 ≤ countEnvSlot evs p.1 p.2 := hlow p hp _ (hpol p hp)
  have hne : (evs.filter fun ev => ev.env == p.1 && ev.slot == p.2) ≠ [] := by
    intro hnil
    simp [countEnvSlot, hnil] at h1
  obtain ⟨ev, hev⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hmem, hmatch⟩ := List.mem_filter.mp hev
  have heq : ev.env = p.1 ∧ ev.slot = p.2 := by simpa using hmatch
  have h2 := hup ev hmem ⟨1, some 1⟩ 1 (by rw [heq.1, heq.2]; exact hpol p hp) rfl
  rw [heq.1, heq.2] at h2
  omega

end Graphlang.Mesh
