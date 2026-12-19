/-
  FosOrder.lean — Order-Theoretic Foundations for the Signed Dependency Calculus
  ==============================================================================
  Independent formalization (zero modifications to the production kernel).
  Reuses core Lean 4.36's `Lean.Order` infrastructure (`PartialOrder`, `CCPO`,
  `CompleteLattice`, `monotone`, `lfp`, `fix`, `fix_eq`).

  Established results (zero `sorry`s):
  1. Finite partial keyed nodes `FinPNode K` (finite-support `PNode K`, `bot` vs `zero = empty`):
     - Forms a `Lean.Order.PartialOrder` with strict `bot ⊑ zero` and `bot ≠ zero`.
     - Bounded-complete (`joinOfBound`): any two compatible `FinPNode`s have a unique LUB.
     - NEGATIVE THEOREM (`FinPNode.no_upper_bound_chainS`): Finite `FinPNode K` does NOT admit
       suprema of arbitrarily deep ascending chains (`⊥ ⊑ S(⊥) ⊑ S(S(⊥)) ⊑ …`).
  2. Semantic Domain via Ideal Completion `DNode K := Ideal (FinPNode K)`:
     - Forms a full `Lean.Order.CCPO` (reusing Lean's `CCPO.fix` and `fix_eq`).
     - Finite `FinPNode`s embed as compact principal ideals (`principal_le_iff`, `principal_compact`).
     - Infinite productive stream `omegaIdeal k = fix (stepS k)` exists in `DNode K`,
       satisfies `omegaIdeal k = stepS k (omegaIdeal k)`, dominates every finite `chainS k n`,
       and is provably NOT equal to any finite `principal p`.
  3. Monotonicity, Polarity (`μ`/`ν`), and Heyting Negation Kept Separate:
     - Explicit semantic `Polarity` (`mu` = `lfp`, `nu` = `gfp`) on any `CompleteLattice`,
       proving `gfp_fix`, `le_gfp`, `gfp_postfixed`, `gfp_prefixed`, and `mu_id_ne_nu_id`
       (`F(X) = X` collapses syntax `(X, X)` yet has distinct extremal solutions `⊥ ≠ ⊤`).
     - Three-element Heyting algebra `H3` (`0 < a < 1`) proved to be a `CompleteLattice`:
       * `X → 0` (`hNeg`) is antitone and NOT monotone (rank increase ≠ monotonicity),
       * `hNeg (hNeg a) ≠ a` (non-involutive Heyting negation),
       * `hNeg (lfp (fun _ => hNeg a)) ≠ gfp (fun _ => a)` (Heyting `¬` cannot drive `ν = ¬μ(¬F(¬-))`).
  4. Scott-Monotone Lookup & Reverse-Inclusion Solution Spaces:
     - `lookupMono` proven monotone in BOTH workspace extension (`Γ₁ ⊑ Γ₂`) and query refinement (`q₁ ⊑ q₂`).
     - `SolSpace W` forms a `CompleteLattice` under reverse inclusion (`Sol₂ ⊆ Sol₁`),
       formalizing monotone narrowing as constraints grow (`Γ₁ ⊑ Γ₂`).
-/

import Init.Internal.Order.Basic

namespace FosOrder

open Lean.Order

-- ============================================================================
-- 1. FINITE PARTIAL KEYED NODES `FinPNode K`
-- ============================================================================

-- Well-founded partial keyed nodes over key type `K` (non-nested mutual inductive):
-- - `PNode.bot` represents unknown/missing information `⊥`.
-- - `PNode.node f` represents a known map `K → PSlot K`.
-- - `PSlot.absent` means key not present; `PSlot.present v` maps key to `v`.
mutual
  /-- Partial keyed node over key type `K`. -/
  inductive PNode (K : Type) : Type where
    | bot  : PNode K
    | node : (K → PSlot K) → PNode K

  /-- Key slot in a known `PNode`: either absent or mapped to a child `PNode`. -/
  inductive PSlot (K : Type) : Type where
    | absent  : PSlot K
    | present : PNode K → PSlot K
end

namespace PNode

variable {K : Type}

/-- Finite-branching syntactic approximations: every node has a finite list of present keys. -/
inductive Finite : PNode K → Prop where
  | bot  : Finite .bot
  | node {f : K → PSlot K}
         (ks : List K)
         (hdom : ∀ k, f k ≠ .absent → k ∈ ks)
         (hsub : ∀ k v, f k = .present v → Finite v) :
         Finite (.node f)

/-- Known empty node `0 = KNOWN(∅)`, distinct from `⊥ = bot`. -/
def zero : PNode K := .node (fun _ => .absent)

theorem finite_zero : Finite (zero : PNode K) :=
  .node [] (fun _ h => (h rfl).elim) (fun _ _ h => by cases h)

/-- Singleton known node `{ key ↦ val }`. -/
def single [DecidableEq K] (key : K) (val : PNode K) : PNode K :=
  .node (fun k => if k = key then .present val else .absent)

theorem finite_single [DecidableEq K] (key : K) {val : PNode K} (hv : Finite val) :
    Finite (single key val) := by
  refine .node [key] ?_ ?_
  · intro k hk
    by_cases h : k = key
    · subst h; exact List.mem_cons_self
    · simp [h] at hk
  · intro k v h
    by_cases hk : k = key
    · subst hk; simp only [ite_true, PSlot.present.injEq] at h; subst h; exact hv
    · simp [hk] at h

-- Information ordering `a ⊑ b` on partial nodes and slots (structural recursion).
mutual
  /-- Information ordering `Le a b` on partial nodes. -/
  def Le : PNode K → PNode K → Prop
    | .bot, _ => True
    | .node _, .bot => False
    | .node f, .node g => ∀ k, LeSlot (f k) (g k)

  /-- Information ordering `LeSlot s t` on key slots. -/
  def LeSlot : PSlot K → PSlot K → Prop
    | .absent, _ => True
    | .present _, .absent => False
    | .present v, .present w => Le v w
end

mutual
  theorem le_refl : ∀ x : PNode K, Le x x
    | .bot => trivial
    | .node f => fun k => leSlot_refl (f k)

  theorem leSlot_refl : ∀ s : PSlot K, LeSlot s s
    | .absent => trivial
    | .present v => le_refl v
end

mutual
  theorem le_trans : ∀ {x y z : PNode K}, Le x y → Le y z → Le x z
    | .bot, _, _, _, _ => trivial
    | .node _, .bot, _, hxy, _ => False.elim hxy
    | .node _, .node _, .bot, _, hyz => False.elim hyz
    | .node _, .node _, .node _, hxy, hyz => fun k => leSlot_trans (hxy k) (hyz k)

  theorem leSlot_trans : ∀ {s t u : PSlot K}, LeSlot s t → LeSlot t u → LeSlot s u
    | .absent, _, _, _, _ => trivial
    | .present _, .absent, _, hst, _ => False.elim hst
    | .present _, .present _, .absent, _, htu => False.elim htu
    | .present _, .present _, .present _, hst, htu => le_trans hst htu
end

mutual
  theorem le_antisymm : ∀ {x y : PNode K}, Le x y → Le y x → x = y
    | .bot, .bot, _, _ => rfl
    | .bot, .node _, _, hyx => False.elim hyx
    | .node _, .bot, hxy, _ => False.elim hxy
    | .node _, .node _, hxy, hyx =>
        congrArg PNode.node (funext fun k => leSlot_antisymm (hxy k) (hyx k))

  theorem leSlot_antisymm : ∀ {s t : PSlot K}, LeSlot s t → LeSlot t s → s = t
    | .absent, .absent, _, _ => rfl
    | .absent, .present _, _, hts => False.elim hts
    | .present _, .absent, hst, _ => False.elim hst
    | .present _, .present _, hst, hts => congrArg PSlot.present (le_antisymm hst hts)
end

instance : PartialOrder (PNode K) where
  rel := Le
  rel_refl {x} := le_refl x
  rel_trans h1 h2 := le_trans h1 h2
  rel_antisymm h1 h2 := le_antisymm h1 h2

theorem bot_le (x : PNode K) : (PNode.bot : PNode K) ⊑ x := trivial

theorem bot_lt_zero : (PNode.bot : PNode K) ⊑ PNode.zero ∧ (PNode.bot : PNode K) ≠ PNode.zero :=
  ⟨trivial, fun h => by cases h⟩

theorem not_zero_le_bot : ¬ ((PNode.zero : PNode K) ⊑ PNode.bot) := fun h => h

theorem single_mono [DecidableEq K] (k : K) {a b : PNode K} (h : a ⊑ b) :
    single k a ⊑ single k b := by
  intro k'
  by_cases hk : k' = k
  · subst hk; simp only [ite_true, LeSlot]; exact h
  · simp [hk, LeSlot]

-- Bounded-completeness: any two `PNode`s (or `PSlot`s) admitting a common upper bound `u`
-- have a unique least upper bound, preserving finiteness.
mutual
  /-- Compute the LUB of two `PNode`s given a common upper bound `u`. -/
  def joinOfBound : ∀ {a b u : PNode K}, Le a u → Le b u →
      { c : PNode K // Le a c ∧ Le b c ∧ (∀ w, Le a w → Le b w → Le c w) ∧
                       (Finite a → Finite b → Finite c) }
    | .bot, b, _, _, _ =>
        ⟨b, trivial, le_refl b, fun _ _ hbw => hbw, fun _ hb => hb⟩
    | .node f, .bot, _, _, _ =>
        ⟨.node f, le_refl (.node f), trivial, fun _ haw _ => haw, fun ha _ => ha⟩
    | .node _, .node _, .bot, hau, _ => False.elim hau
    | .node f, .node g, .node h, hau, hbu =>
        let slot (k : K) := joinSlotOfBound (hau k) (hbu k)
        ⟨.node (fun k => (slot k).1),
          fun k => (slot k).2.1,
          fun k => (slot k).2.2.1,
          fun w haw hbw => by
            cases w with
            | bot => exact False.elim haw
            | node m => exact fun k => (slot k).2.2.2.1 (m k) (haw k) (hbw k),
          fun hff hfg => by
            cases hff with | node kf hkf hsf =>
            cases hfg with | node kg hkg hsg =>
            refine .node (kf ++ kg) ?_ ?_
            · intro k hk
              apply List.mem_append.mpr
              rcases (slot k).2.2.2.2.1 hk with h1 | h2
              · exact .inl (hkf k h1)
              · exact .inr (hkg k h2)
            · intro k c hc
              exact (slot k).2.2.2.2.2 c hc (hsf k) (hsg k)⟩

  def joinSlotOfBound : ∀ {s t u : PSlot K}, LeSlot s u → LeSlot t u →
      { c : PSlot K // LeSlot s c ∧ LeSlot t c ∧ (∀ w, LeSlot s w → LeSlot t w → LeSlot c w) ∧
                       (c ≠ .absent → s ≠ .absent ∨ t ≠ .absent) ∧
                       (∀ v, c = .present v →
                         (∀ x, s = .present x → Finite x) →
                         (∀ y, t = .present y → Finite y) → Finite v) }
    | .absent, .absent, _, _, _ =>
        ⟨.absent, trivial, trivial, fun _ _ _ => trivial, fun h => (h rfl).elim,
         fun _ h _ _ => by cases h⟩
    | .absent, .present w, _, _, _ =>
        ⟨.present w, trivial, le_refl w, fun _ _ htw => htw,
         fun _ => .inr (by intro h; cases h),
         fun _ hc _ hft => by cases hc; exact hft w rfl⟩
    | .present v, .absent, _, _, _ =>
        ⟨.present v, le_refl v, trivial, fun _ hsw _ => hsw,
         fun _ => .inl (by intro h; cases h),
         fun _ hc hfs _ => by cases hc; exact hfs v rfl⟩
    | .present _, .present _, .absent, hsu, _ => False.elim hsu
    | .present v, .present w, .present z, hsu, htu =>
        let sub := joinOfBound hsu htu
        ⟨.present sub.1, sub.2.1, sub.2.2.1,
         fun u' hsu' htu' => by
           cases u' with
           | absent => exact False.elim hsu'
           | present z' => exact sub.2.2.2.1 z' hsu' htu',
         fun _ => .inl (by intro h; cases h),
         fun _ hc hfs hft => by
           cases hc
           exact sub.2.2.2.2 (hfs v rfl) (hft w rfl)⟩
end

-- ----------------------------------------------------------------------------
-- Negative Theorem: Finite `FinPNode K` is NOT Chain-Complete (Not a CCPO!)
-- ----------------------------------------------------------------------------

/-- `DepthLe p n` holds iff every path in `p` has length at most `n`. -/
def DepthLe : PNode K → Nat → Prop
  | .bot, _ => True
  | .node f, 0 => ∀ k, f k = .absent
  | .node f, n + 1 => ∀ k v, f k = .present v → DepthLe v n

theorem depthLe_mono_n : ∀ {m n : Nat} {p : PNode K}, m ≤ n → DepthLe p m → DepthLe p n
  | _, n, .bot, _, _ => by cases n <;> trivial
  | 0, 0, .node _, _, hd => hd
  | 0, _ + 1, .node _, _, hd => fun k _ hv => by rw [hd k] at hv; cases hv
  | _ + 1, 0, .node _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | m + 1, n + 1, .node _, hle, hd => fun k v hv =>
      depthLe_mono_n (Nat.le_of_succ_le_succ hle) (hd k v hv)

theorem depthLe_downward : ∀ {n : Nat} {a b : PNode K}, Le a b → DepthLe b n → DepthLe a n
  | n, .bot, _, _, _ => by cases n <;> trivial
  | _, .node _, .bot, hab, _ => False.elim hab
  | 0, .node f, .node g, hab, hb => fun k => by
      have hk := hab k
      rw [hb k] at hk
      cases hfk : f k with
      | absent => rfl
      | present v => rw [hfk] at hk; exact False.elim hk
  | n + 1, .node f, .node g, hab, hb => fun k v hfk => by
      have hk := hab k
      rw [hfk] at hk
      cases hgk : g k with
      | absent => rw [hgk] at hk; exact False.elim hk
      | present w =>
        rw [hgk] at hk
        exact depthLe_downward hk (hb k w hgk)

/-- Every finite syntactic `PNode K` has a finite depth bound. -/
theorem exists_depthLe {p : PNode K} (hf : Finite p) : ∃ n, DepthLe p n := by
  induction hf with
  | bot => exact ⟨0, trivial⟩
  | @node f ks hdom _ ih =>
      have list_bound : ∀ (ls : List K), ∃ M, ∀ k ∈ ls, ∀ v, f k = .present v → DepthLe v M := by
        intro ls
        induction ls with
        | nil => exact ⟨0, fun _ h => nomatch h⟩
        | cons a tl iht =>
          obtain ⟨Mt, hMt⟩ := iht
          cases hfa : f a with
          | absent =>
            refine ⟨Mt, fun k hk v hv => ?_⟩
            rcases List.mem_cons.mp hk with rfl | hmem
            · rw [hfa] at hv; cases hv
            · exact hMt k hmem v hv
          | present va =>
            obtain ⟨Ma, hMa⟩ := ih a va hfa
            refine ⟨max Ma Mt, fun k hk v hv => ?_⟩
            rcases List.mem_cons.mp hk with rfl | hmem
            · rw [hfa] at hv; cases hv
              exact depthLe_mono_n (Nat.le_max_left Ma Mt) hMa
            · exact depthLe_mono_n (Nat.le_max_right Ma Mt) (hMt k hmem v hv)
      obtain ⟨M, hM⟩ := list_bound ks
      exact ⟨M + 1, fun k v hv => hM k (hdom k (by rw [hv]; intro h; cases h)) v hv⟩

/-- The strictly ascending chain `⊥ ⊏ S(⊥) ⊏ S(S(⊥)) ⊏ …` for any key `k : K`. -/
def chainS [DecidableEq K] (k : K) : Nat → PNode K
  | 0 => .bot
  | n + 1 => single k (chainS k n)

theorem finite_chainS [DecidableEq K] (k : K) : ∀ n, Finite (chainS k n)
  | 0 => .bot
  | n + 1 => finite_single k (finite_chainS k n)

theorem chainS_step [DecidableEq K] (k : K) : ∀ n, chainS k n ⊑ chainS k (n + 1)
  | 0 => trivial
  | n + 1 => single_mono k (chainS_step k n)

theorem chainS_mono [DecidableEq K] (k : K) {m n : Nat} (h : m ≤ n) :
    chainS k m ⊑ chainS k n := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (chainS_step k _)

theorem chainS_not_depthLe [DecidableEq K] (k : K) : ∀ n, ¬ DepthLe (chainS k (n + 1)) n
  | 0, hd => by
      have h := hd k
      simp [chainS] at h
  | n + 1, hd => by
      have h : DepthLe (chainS k (n + 1)) n := hd k (chainS k (n + 1)) (by simp [chainS, single])
      exact chainS_not_depthLe k n h

/-- **Main Negative Theorem:** No finite syntactic `PNode K` is an upper bound of `chainS k`.
    Hence finite `FinPNode K` does NOT form a CCPO. -/
theorem finPNode_no_upper_bound_chainS [DecidableEq K] (k : K) :
    ¬ ∃ u : PNode K, Finite u ∧ ∀ n, chainS k n ⊑ u := by
  rintro ⟨u, hfin, hu⟩
  obtain ⟨M, hM⟩ := exists_depthLe hfin
  exact chainS_not_depthLe k M (depthLe_downward (hu (M + 1)) hM)

end PNode

/-- Subtype of finite syntactic partial nodes `FinPNode K`. -/
abbrev FinPNode (K : Type) := { p : PNode K // PNode.Finite p }

namespace FinPNode

variable {K : Type}

instance : PartialOrder (FinPNode K) where
  rel a b := a.1 ⊑ b.1
  rel_refl {a} := PNode.le_refl a.1
  rel_trans h1 h2 := PNode.le_trans h1 h2
  rel_antisymm h1 h2 := Subtype.ext (PNode.le_antisymm h1 h2)

def bot : FinPNode K := ⟨.bot, .bot⟩
def zero : FinPNode K := ⟨PNode.zero, PNode.finite_zero⟩
def single [DecidableEq K] (k : K) (v : FinPNode K) : FinPNode K :=
  ⟨PNode.single k v.1, PNode.finite_single k v.2⟩

theorem bot_le (x : FinPNode K) : (bot : FinPNode K) ⊑ x := trivial

theorem bot_lt_zero : (bot : FinPNode K) ⊑ zero ∧ (bot : FinPNode K) ≠ zero :=
  ⟨trivial, fun h => PNode.bot_lt_zero.2 (congrArg Subtype.val h)⟩

theorem single_mono [DecidableEq K] (k : K) {a b : FinPNode K} (h : a ⊑ b) :
    single k a ⊑ single k b :=
  PNode.single_mono k h

def chainS [DecidableEq K] (k : K) (n : Nat) : FinPNode K :=
  ⟨PNode.chainS k n, PNode.finite_chainS k n⟩

theorem no_upper_bound_chainS [DecidableEq K] (k : K) :
    ¬ ∃ u : FinPNode K, ∀ n, chainS k n ⊑ u := by
  rintro ⟨⟨u, hu⟩, hle⟩
  exact PNode.finPNode_no_upper_bound_chainS k ⟨u, hu, hle⟩

/-- Bounded-completeness lifted to `FinPNode K` (computable, zero classical axioms!). -/
def joinOfBound {a b u : FinPNode K} (ha : a ⊑ u) (hb : b ⊑ u) :
    { c : FinPNode K // a ⊑ c ∧ b ⊑ c ∧ ∀ w, a ⊑ w → b ⊑ w → c ⊑ w } :=
  let j := PNode.joinOfBound ha hb
  ⟨⟨j.1, j.2.2.2.2 a.2 b.2⟩, j.2.1, j.2.2.1, fun w haw hbw => j.2.2.2.1 w.1 haw hbw⟩

end FinPNode

-- ============================================================================
-- 2. SEMANTIC DOMAIN VIA IDEAL COMPLETION `Ideal α` (FULL `Lean.Order.CCPO`!)
-- ============================================================================

/-- An order ideal (nonempty, downward-closed, directed subset) of a poset `α`. -/
structure Ideal (α : Type) [PartialOrder α] where
  mem      : α → Prop
  nonempty : ∃ x, mem x
  downward : ∀ {x y}, mem y → x ⊑ y → mem x
  directed : ∀ {x y}, mem x → mem y → ∃ z, mem z ∧ x ⊑ z ∧ y ⊑ z

namespace Ideal

variable {α : Type} [PartialOrder α]

@[ext] theorem ext {I J : Ideal α} (h : ∀ x, I.mem x ↔ J.mem x) : I = J := by
  cases I; cases J; simp only [mk.injEq]; funext x; exact propext (h x)

instance : PartialOrder (Ideal α) where
  rel I J := ∀ x, I.mem x → J.mem x
  rel_refl {_} _ h := h
  rel_trans h1 h2 x hx := h2 x (h1 x hx)
  rel_antisymm h1 h2 := ext fun x => ⟨h1 x, h2 x⟩

/-- Principal ideal `↓p = { x | x ⊑ p }` embedding finite elements into the semantic completion. -/
def principal (p : α) : Ideal α where
  mem x := x ⊑ p
  nonempty := ⟨p, PartialOrder.rel_refl⟩
  downward hy hxy := PartialOrder.rel_trans hxy hy
  directed hx hy := ⟨p, PartialOrder.rel_refl, hx, hy⟩

theorem principal_le_iff {a b : α} : principal a ⊑ principal b ↔ a ⊑ b :=
  ⟨fun h => h a PartialOrder.rel_refl, fun hab _ hxa => PartialOrder.rel_trans hxa hab⟩

theorem principal_inj {a b : α} (h : principal a = principal b) : a = b :=
  PartialOrder.rel_antisymm
    (principal_le_iff.mp (h ▸ PartialOrder.rel_refl))
    (principal_le_iff.mp (h.symm ▸ PartialOrder.rel_refl))

/-- Union of a nonempty chain of ideals is itself an ideal and is the exact supremum. -/
def chainUnion {c : Ideal α → Prop} (hc : chain c) (hne : ∃ I, c I) : Ideal α where
  mem x := ∃ I, c I ∧ I.mem x
  nonempty := by
    obtain ⟨I, hI⟩ := hne
    obtain ⟨x, hx⟩ := I.nonempty
    exact ⟨x, I, hI, hx⟩
  downward := fun ⟨I, hI, hy⟩ hxy => ⟨I, hI, I.downward hy hxy⟩
  directed := fun ⟨I, hI, hx⟩ ⟨J, hJ, hy⟩ => by
    rcases hc I J hI hJ with hIJ | hJI
    · obtain ⟨z, hz, hxz, hyz⟩ := J.directed (hIJ _ hx) hy
      exact ⟨z, ⟨J, hJ, hz⟩, hxz, hyz⟩
    · obtain ⟨z, hz, hxz, hyz⟩ := I.directed hx (hJI _ hy)
      exact ⟨z, ⟨I, hI, hz⟩, hxz, hyz⟩

theorem chainUnion_is_sup {c : Ideal α → Prop} (hc : chain c) (hne : ∃ I, c I) :
    is_sup c (chainUnion hc hne) := by
  intro J
  constructor
  · intro hsup I hI x hx
    exact hsup x ⟨I, hI, hx⟩
  · intro hall x ⟨I, hI, hx⟩
    exact hall I hI x hx

/-- Ideal completion of any poset with bottom `bot` forms a full `Lean.Order.CCPO`. -/
@[instance_reducible]
noncomputable def mkCCPO (bot : α) (hbot : ∀ x : α, bot ⊑ x) : CCPO (Ideal α) where
  has_csup {c} hc := by
    classical
    by_cases hne : ∃ I, c I
    · exact ⟨chainUnion hc hne, chainUnion_is_sup hc hne⟩
    · refine ⟨principal bot, fun J => ⟨?_, ?_⟩⟩
      · intro _ I hI; exact False.elim (hne ⟨I, hI⟩)
      · intro _ x hx
        obtain ⟨y, hy⟩ := J.nonempty
        exact J.downward hy (PartialOrder.rel_trans hx (hbot y))

/-- Compactness: every finite principal element `principal p` below a nonempty chain supremum
    is already below some single element of the chain. -/
theorem principal_compact (bot : α) (hbot : ∀ x : α, bot ⊑ x)
    {c : Ideal α → Prop} (hc : chain c) (hne : ∃ I, c I) (p : α) :
    letI : CCPO (Ideal α) := mkCCPO bot hbot
    principal p ⊑ CCPO.csup hc → ∃ I, c I ∧ principal p ⊑ I := by
  letI : CCPO (Ideal α) := mkCCPO bot hbot
  intro hle
  have heq : CCPO.csup hc = chainUnion hc hne :=
    is_sup_unique (CCPO.csup_spec hc) (chainUnion_is_sup hc hne)
  rw [heq] at hle
  obtain ⟨I, hI, hpI⟩ := hle p PartialOrder.rel_refl
  exact ⟨I, hI, fun x hxp => I.downward hpI hxp⟩

end Ideal

/-- Semantic domain `DNode K` = Ideal Completion of finite syntactic `FinPNode K`. -/
abbrev DNode (K : Type) := Ideal (FinPNode K)

noncomputable instance {K : Type} : CCPO (DNode K) :=
  Ideal.mkCCPO FinPNode.bot FinPNode.bot_le

/-- `⊥ <_info 0` is preserved in the semantic domain `DNode K`. -/
theorem dnode_bot_lt_zero {K : Type} :
    Ideal.principal (FinPNode.bot : FinPNode K) ⊑ Ideal.principal FinPNode.zero ∧
    Ideal.principal (FinPNode.bot : FinPNode K) ≠ Ideal.principal FinPNode.zero :=
  ⟨Ideal.principal_le_iff.mpr FinPNode.bot_lt_zero.1,
   fun h => FinPNode.bot_lt_zero.2 (Ideal.principal_inj h)⟩

/-- Lift constructor `FinPNode.single k` continuously to the semantic domain `DNode K`. -/
def stepS {K : Type} [DecidableEq K] (k : K) (I : DNode K) : DNode K where
  mem x := ∃ p, I.mem p ∧ x ⊑ FinPNode.single k p
  nonempty := ⟨FinPNode.bot, FinPNode.bot, by
    obtain ⟨y, hy⟩ := I.nonempty
    exact I.downward hy (FinPNode.bot_le y), FinPNode.bot_le _⟩
  downward := fun ⟨p, hp, hxp⟩ hyx => ⟨p, hp, PartialOrder.rel_trans hyx hxp⟩
  directed := fun ⟨p, hp, hxp⟩ ⟨q, hq, hyq⟩ => by
    obtain ⟨r, hr, hpr, hqr⟩ := I.directed hp hq
    exact ⟨FinPNode.single k r, ⟨r, hr, PartialOrder.rel_refl⟩,
      PartialOrder.rel_trans hxp (FinPNode.single_mono k hpr),
      PartialOrder.rel_trans hyq (FinPNode.single_mono k hqr)⟩

theorem stepS_mono {K : Type} [DecidableEq K] (k : K) : monotone (stepS k) :=
  fun _ _ hIJ _ ⟨p, hp, hxp⟩ => ⟨p, hIJ p hp, hxp⟩

/-- The infinite productive element `ω = S(S(S(…)))` constructed via Lean's `CCPO.fix`. -/
noncomputable def omegaIdeal {K : Type} [DecidableEq K] (k : K) : DNode K :=
  fix (stepS k) (stepS_mono k)

/-- Exact fixed-point equation `ω = S(ω)` from `Lean.Order.fix_eq`. -/
theorem omegaIdeal_eq {K : Type} [DecidableEq K] (k : K) :
    omegaIdeal k = stepS k (omegaIdeal k) :=
  fix_eq (stepS_mono k)

/-- Every finite approximation `FinPNode.chainS k n` sits below `omegaIdeal k`. -/
theorem chainS_le_omega {K : Type} [DecidableEq K] (k : K) :
    ∀ n, Ideal.principal (FinPNode.chainS k n) ⊑ omegaIdeal k
  | 0 => fun x hx => by
      obtain ⟨y, hy⟩ := (omegaIdeal k).nonempty
      exact (omegaIdeal k).downward hy (PartialOrder.rel_trans hx (FinPNode.bot_le y))
  | n + 1 => by
      rw [omegaIdeal_eq k]
      intro x hx
      refine ⟨FinPNode.chainS k n, ?_, hx⟩
      exact chainS_le_omega k n (FinPNode.chainS k n) PartialOrder.rel_refl

/-- `omegaIdeal k` is strictly infinite: it is NOT equal to any finite syntactic `FinPNode K`. -/
theorem omegaIdeal_not_finite {K : Type} [DecidableEq K] (k : K) :
    ¬ ∃ p : FinPNode K, omegaIdeal k = Ideal.principal p := by
  rintro ⟨p, hp⟩
  apply FinPNode.no_upper_bound_chainS k
  refine ⟨p, fun n => ?_⟩
  have h := chainS_le_omega k n
  rw [hp] at h
  exact Ideal.principal_le_iff.mp h

-- ============================================================================
-- 3. EXPLICIT SEMANTIC POLARITY (`μ` vs `ν`) & SEPARATION FROM MONOTONICITY
-- ============================================================================

/-- Explicit semantic polarity selecting least (`mu`) vs greatest (`nu`) fixed point,
    retained at the semantic/scope level without committing to a primitive syntax tag. -/
inductive Polarity : Type where
  | mu : Polarity
  | nu : Polarity
  deriving DecidableEq

/-- Greatest fixed point (`ν`) on any `Lean.Order.CompleteLattice`, dual to `Lean.Order.lfp`. -/
noncomputable def gfp {α : Type} [CompleteLattice α] (f : α → α) : α :=
  CompleteLattice.sup (fun x => x ⊑ f x)

theorem le_gfp {α : Type} [CompleteLattice α] {f : α → α} {x : α} (h : x ⊑ f x) :
    x ⊑ gfp f :=
  le_sup _ h

theorem gfp_postfixed {α : Type} [CompleteLattice α] {f : α → α} (hm : monotone f) :
    gfp f ⊑ f (gfp f) := by
  apply sup_le
  intro y hy
  exact PartialOrder.rel_trans hy (hm _ _ (le_gfp hy))

theorem gfp_prefixed {α : Type} [CompleteLattice α] {f : α → α} (hm : monotone f) :
    f (gfp f) ⊑ gfp f :=
  le_gfp (hm _ _ (gfp_postfixed hm))

theorem gfp_fix {α : Type} [CompleteLattice α] {f : α → α} (hm : monotone f) :
    gfp f = f (gfp f) :=
  PartialOrder.rel_antisymm (gfp_postfixed hm) (gfp_prefixed hm)

/-- Semantic fixed-point operator parameterized by explicit `Polarity`. -/
noncomputable def semFix {α : Type} [CompleteLattice α] (pol : Polarity) (f : α → α) : α :=
  match pol with
  | .mu => lfp f
  | .nu => gfp f

theorem semFix_eq {α : Type} [CompleteLattice α] (pol : Polarity) {f : α → α} (hm : monotone f) :
    semFix pol f = f (semFix pol f) := by
  cases pol with
  | mu => exact lfp_fix hm
  | nu => exact gfp_fix hm

/-- **Polarity Separation Theorem (`F(X) = X`):**
    On any nontrivial `CompleteLattice` (`⊥ ≠ ⊤`), `id` has distinct `mu` and `nu` fixed points,
    even though the raw constraint syntax `(X, X)` cannot distinguish them by orientation alone. -/
theorem mu_id_ne_nu_id {α : Type} [CompleteLattice α]
    (hnt : CompleteLattice.sup (fun (_ : α) => False) ≠ CompleteLattice.sup (fun (_ : α) => True)) :
    semFix .mu (id : α → α) ≠ semFix .nu (id : α → α) := by
  have hmu : semFix .mu (id : α → α) = CompleteLattice.sup (fun (_ : α) => False) := by
    apply PartialOrder.rel_antisymm
    · apply lfp_le_of_le
      exact PartialOrder.rel_refl
    · apply sup_le; intro _ h; exact False.elim h
  have hnu : semFix .nu (id : α → α) = CompleteLattice.sup (fun (_ : α) => True) := by
    apply PartialOrder.rel_antisymm
    · apply sup_le; intro y _; exact le_sup _ trivial
    · apply sup_le; intro y _; exact le_gfp PartialOrder.rel_refl
  rw [hmu, hnu]
  exact hnt

-- ----------------------------------------------------------------------------
-- Three-Element Heyting Algebra `H3 = {0 < a < 1}`:
-- Proves `X → 0` is antitone (not monotone), non-involutive, and fails `ν = ¬μ(¬F(¬-))`.
-- ----------------------------------------------------------------------------

inductive H3 : Type where
  | zero : H3
  | mid  : H3
  | one  : H3
  deriving DecidableEq

namespace H3

def toNat : H3 → Nat
  | .zero => 0
  | .mid  => 1
  | .one  => 2

instance : PartialOrder H3 where
  rel x y := x.toNat ≤ y.toNat
  rel_refl {_} := Nat.le_refl _
  rel_trans := Nat.le_trans
  rel_antisymm {x y} h1 h2 := by
    cases x <;> cases y <;> simp [toNat] at h1 h2 ⊢

theorem rel_iff (x y : H3) : (x ⊑ y) ↔ x.toNat ≤ y.toNat := Iff.rfl

noncomputable instance : CompleteLattice H3 where
  has_sup P := by
    classical
    refine ⟨if P .one then .one else if P .mid then .mid else .zero, fun x => ⟨?_, ?_⟩⟩
    · intro hle y hy
      change y.toNat ≤ x.toNat
      change (if P .one then H3.one else if P .mid then H3.mid else H3.zero).toNat ≤ x.toNat at hle
      cases y
      · exact Nat.zero_le _
      · by_cases h1 : P .one
        · simp [h1, toNat] at hle; exact Nat.le_trans (by decide : 1 ≤ 2) hle
        · simp [h1, hy, toNat] at hle; exact hle
      · simp [hy, toNat] at hle; exact hle
    · intro hall
      change (if P .one then H3.one else if P .mid then H3.mid else H3.zero).toNat ≤ x.toNat
      by_cases h1 : P .one
      · simp only [h1, ite_true]; exact hall .one h1
      · simp only [h1, ite_false]
        by_cases h2 : P .mid
        · simp only [h2, ite_true]; exact hall .mid h2
        · simp only [h2, ite_false]; exact Nat.zero_le _

/-- Heyting implication `x ⇒ y` in `H3`. -/
def hImp : H3 → H3 → H3
  | .zero, _     => .one
  | .mid,  .zero => .zero
  | .mid,  .mid  => .one
  | .mid,  .one  => .one
  | .one,  y     => y

/-- Heyting negation `¬x := x ⇒ 0` (corresponds to `X → 0 = {(0, X)}`). -/
def hNeg (x : H3) : H3 := hImp x .zero

/-- Heyting residuation adjunction holds for ALL 27 triples in `H3`. -/
theorem hImp_adj (c a b : H3) :
    ((if c.toNat ≤ a.toNat then c else a) ⊑ b) ↔ (c ⊑ hImp a b) := by
  rw [rel_iff, rel_iff]
  cases c <;> cases a <;> cases b <;> decide

/-- `X → 0` is antitone, NOT monotone (proving rank increase does not imply monotonicity). -/
theorem hNeg_antitone {x y : H3} (h : x ⊑ y) : hNeg y ⊑ hNeg x := by
  rw [rel_iff] at h ⊢
  cases x <;> cases y <;> simp [toNat, hNeg, hImp] at h ⊢

theorem hNeg_not_monotone : ¬ monotone hNeg := by
  intro hm
  have hle : (H3.zero : H3) ⊑ H3.one := Nat.zero_le 2
  have h : hNeg H3.zero ⊑ hNeg H3.one := hm _ _ hle
  rw [rel_iff] at h
  simp [toNat, hNeg, hImp] at h

/-- Strict double-negation progression `a < ¬¬a = 1`, and triple-negation collapse `¬¬¬x = ¬x`. -/
theorem mid_lt_neg_neg_mid : H3.mid ⊑ hNeg (hNeg .mid) ∧ hNeg (hNeg .mid) ≠ H3.mid := by
  constructor
  · rw [rel_iff]; decide
  · decide

theorem triple_neg (x : H3) : hNeg (hNeg (hNeg x)) = hNeg x := by
  cases x <;> rfl

/-- **Counterexample:** Heyting negation `¬` FAILS `ν F = ¬(μ Y. ¬F(¬Y))` on constant `F(X) = a`. -/
theorem heyting_neg_fails_nu_duality :
    hNeg (lfp (fun _ => hNeg H3.mid)) ≠ gfp (fun _ => H3.mid) := by
  have hlfp : lfp (fun _ => hNeg H3.mid) = H3.zero := by
    apply PartialOrder.rel_antisymm
    · apply lfp_le_of_le
      change (hNeg H3.mid).toNat ≤ H3.zero.toNat
      decide
    · change H3.zero.toNat ≤ (lfp (fun _ => hNeg H3.mid)).toNat
      exact Nat.zero_le _
  have hgfp : gfp (fun _ => H3.mid) = H3.mid := by
    apply PartialOrder.rel_antisymm
    · apply sup_le; intro y hy; exact hy
    · exact le_gfp PartialOrder.rel_refl
  rw [hlfp, hgfp]
  decide

/-- Concrete instantiation of `mu_id_ne_nu_id` on `H3`: `μ X. X = 0 ≠ 1 = ν X. X`. -/
theorem mu_id_ne_nu_id_H3 : semFix .mu (id : H3 → H3) ≠ semFix .nu (id : H3 → H3) := by
  apply mu_id_ne_nu_id
  intro heq
  have h1 : H3.one ⊑ CompleteLattice.sup (fun (_ : H3) => True) := le_sup _ trivial
  rw [← heq] at h1
  have h0 : CompleteLattice.sup (fun (_ : H3) => False) ⊑ H3.zero :=
    sup_le _ (fun _ hf => False.elim hf)
  have hle : H3.one ⊑ H3.zero := PartialOrder.rel_trans h1 h0
  rw [rel_iff] at hle
  simp [toNat] at hle

end H3

-- ============================================================================
-- 4. SCOTT-MONOTONE LOOKUP & REVERSE-INCLUSION SOLUTION SPACES
-- ============================================================================

/-- Scott-monotone lookup `Γ_mono(q) = ⊔ { Γ(q') | q' ⊑ q }` over any `CompleteLattice` `V`. -/
noncomputable def lookupMono {Q V : Type} [PartialOrder Q] [CompleteLattice V]
    (Γ : Q → V) (q : Q) : V :=
  CompleteLattice.sup (fun v => ∃ q', q' ⊑ q ∧ v = Γ q')

/-- `lookupMono` is monotone in query refinement `q₁ ⊑ q₂`. -/
theorem lookupMono_mono_query {Q V : Type} [PartialOrder Q] [CompleteLattice V]
    (Γ : Q → V) : monotone (lookupMono Γ) := by
  intro q1 q2 hq
  apply sup_le
  rintro v ⟨q', hq'1, rfl⟩
  exact le_sup _ ⟨q', PartialOrder.rel_trans hq'1 hq, rfl⟩

/-- `lookupMono` is monotone in workspace extension `Γ₁ ⊑ Γ₂`: extending an active workspace
    can NEVER invalidate previously established information. -/
theorem lookupMono_mono_env {Q V : Type} [PartialOrder Q] [CompleteLattice V]
    (q : Q) {Γ1 Γ2 : Q → V} (hΓ : ∀ x, Γ1 x ⊑ Γ2 x) :
    lookupMono Γ1 q ⊑ lookupMono Γ2 q := by
  apply sup_le
  rintro v ⟨q', hq', rfl⟩
  exact PartialOrder.rel_trans (hΓ q') (le_sup _ ⟨q', hq', rfl⟩)

/-- Solution spaces `SolSpace W` ordered by reverse inclusion (`S₁ ⊑ S₂ ↔ ∀ w, S₂ w → S₁ w`):
    refining constraints (`Γ₁ ⊑ Γ₂`) shrinks the solution set (`Sol(Γ₂) ⊆ Sol(Γ₁)`),
    with join = intersection `∩`, bottom = all witnesses, and top = empty/unsatisfiable. -/
structure SolSpace (W : Type) where
  mem : W → Prop

namespace SolSpace

variable {W : Type}

@[ext] theorem ext {S T : SolSpace W} (h : ∀ w, S.mem w ↔ T.mem w) : S = T := by
  cases S; cases T; simp only [mk.injEq]; funext w; exact propext (h w)

instance : PartialOrder (SolSpace W) where
  rel S T := ∀ w, T.mem w → S.mem w
  rel_refl {_} _ h := h
  rel_trans h1 h2 w hw := h1 w (h2 w hw)
  rel_antisymm h1 h2 := ext fun w => ⟨h2 w, h1 w⟩

instance : CompleteLattice (SolSpace W) where
  has_sup C :=
    ⟨⟨fun w => ∀ S, C S → S.mem w⟩, fun _ =>
      ⟨fun hsup S hCS w hw => hsup w hw S hCS,
       fun hall w hw S hCS => hall S hCS w hw⟩⟩

/-- Refining a witness constraint `c₁ ⊑ c₂` (e.g. `⊥ ⊑ True`) yields a monotone map into `SolSpace`. -/
theorem narrow_mono [PartialOrder W] (P : W → Prop) :
    monotone (fun c : W => (⟨fun w => P w ∧ c ⊑ w⟩ : SolSpace W)) := by
  intro c1 c2 hc w ⟨hPw, hc2w⟩
  exact ⟨hPw, PartialOrder.rel_trans hc hc2w⟩

end SolSpace

end FosOrder
