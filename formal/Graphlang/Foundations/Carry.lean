/-
  FosCarry.lean — Neutral Units, Binary Carry/Borrow, Witnessed Embeddings, and Coherence
  =======================================================================================
  Independent formalization (zero modifications to the production kernel).
  Imports `FosOrder` and reuses core Lean 4.36 (`Lean.Order.PartialOrder`).

  Open obligations retained explicitly from `FosOrder`:
  - [OBL-1] Monotonicity alone does NOT establish Scott continuity (computable ω-chain limits
    `⨆_n f^n(⊥)` require Scott continuity beyond the transfinite `CCPO.fix` / Knaster-Tarski `lfp`).
  - [OBL-2] `DNode K = Ideal (FinPNode K)` is a bounded-complete CCPO, NOT yet a `CompleteLattice`
    (incompatible nodes lack joins without adjoining `⊤ = clash` or moving to `DownSet`), which is
    required before applying the generic `CompleteLattice`-based `gfp` / `semFix .nu` to `DNode K`.

  Established results in `FosCarry.lean` (zero `sorry`s):
  1. Neutral Singleton Tower `b_k` on pure nodes `RawNode`:
     - `unit_card`: `|b_k| = 1` for all `k` (with `0^0 = 1`).
     - `unit_alg`: `alg(b_k) = 0` for all `k`.
     - `unit_inj`: `b_j = b_k → j = k` (infinitely many structurally distinct neutral units).
  2. Binary Carry Representation `W_n(A)` & Failure of `FosOrder` Monotonicity:
     - `WAddr n := { p : BitPath // Nat.testBit n p.length = true }` with `carryNode n A : FinPNode BitPath`.
     - NEGATIVE THEOREM (`carryNode_not_mono_3_4` & `carryNode_3_4_disjoint_addresses`):
       `¬ (carryNode 3 A ⊑ carryNode 4 A)` in `FosOrder`'s structural `PartialOrder`; EVERY structural
       address of `W_3(A)` disappears in `W_4(A)`.
  3. Exact Carry/Borrow Bijections & Coherence of Reindexing Witnesses:
     - `carryInsertEquiv n : Equiv (WAddr n ⊕ Unit) (WAddr (n + 1))` (closed-form carry + exact borrow inverse).
     - `borrowAtEquiv`: borrowing ANY chosen address recovers `WAddr n` up to an explicit transposition isomorphism.
     - `wAddrEquivFin n : Equiv (WAddr n) (Fin n)` (constructive cardinality `|WAddr n| = n`).
     - Canonical representation is strictly associative and commutative (`carryNode_add_assoc`, `carryNode_add_comm`).
     - `carryAddEquiv m n : Equiv (WAddr m ⊕ WAddr n) (WAddr (m + n))`:
       * STRICT associativity on addresses (`carryAdd_assoc` — pentagon coherence holds on the nose!).
       * NON-STRICT commutativity on addresses (`carryAdd_comm_not_eq`: `x + y` and `y + x` assign
         distinct addresses `[true]` vs `[false]`), repaired by explicit braiding `commIso m n`
         satisfying involution (`commIso_invol`) and uniqueness of reindexing automorphisms (`reindexing_unique`).
  4. Witnessed Structure-Preserving Embeddings `SlotEmb`, Quotient Antisymmetry, & Infinite Counterexample:
     - `EmbLe a b := Nonempty (SlotEmb a b)` is a reflexive, transitive preorder extending `FosOrder.Le`.
     - `carryNode_emb_step` & `carryNode_emb_mono`: carry IS monotone under witnessed embeddings (`W_3 ↪ W_4`).
     - `embLe_not_antisymm`: antisymmetry fails on raw `FinPNode`s.
     - `finPNode_emb_antisymm_iso`: for FINITE `FinPNode K`, mutual embeddings force exact `SlotIso`
       (bijective key reindexing with EQUAL payloads via finite pigeonhole + finite-orbit `PNode.le_antisymm`!).
     - `FinPNodeQuot K := Quotient (slotIsoSetoid K)` is a genuine `Lean.Order.PartialOrder` under `EmbLe`.
     - `infPNode_emb_not_iso`: counterexample on non-finite `PNode Nat` showing finiteness is essential.
  5. Exact Separation of `2A`, `A²`, and Diagonal `Δ(A)`:
     - Explicit bijections `TwoA (Fin n) ≃ Fin (2 * n)`, `SqA (Fin n) ≃ Fin (n * n)`, `DiagA A ≃ A`.
     - For `|A| = 3`: cardinalities 6, 9, 3 are provably non-isomorphic (`twoA_ne_sqA_3`, `twoA_ne_diagA_3`, `sqA_ne_diagA_3`),
       and `DiagA (Fin 3)` embeds strictly (non-surjectively) into `SqA (Fin 3)`.
-/

import Graphlang.Foundations.Order

namespace FosCarry

open Lean.Order
open FosOrder

-- ============================================================================
-- 0. MINIMAL COMPUTABLE EQUIVALENCES & FINITE PIGEONHOLE INFRASTRUCTURE
-- ============================================================================

/-- Explicit computable bijection (witnessed isomorphism) between `α` and `β`. -/
structure Equiv (α β : Type) : Type where
  toFun    : α → β
  invFun   : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Equiv

@[ext] theorem ext {α β : Type} {e₁ e₂ : Equiv α β}
    (h : ∀ x, e₁.toFun x = e₂.toFun x) : e₁ = e₂ := by
  cases e₁ with | mk f₁ g₁ l₁ r₁ =>
  cases e₂ with | mk f₂ g₂ l₂ r₂ =>
  have hf : f₁ = f₂ := funext h
  subst hf
  have hg : g₁ = g₂ := funext fun y => by
    have := congrArg g₁ (r₂ y)
    rw [l₁] at this
    exact this.symm
  subst hg
  rfl

def refl (α : Type) : Equiv α α where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {α β γ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by simp [e₂.left_inv, e₁.left_inv]
  right_inv z := by simp [e₁.right_inv, e₂.right_inv]

theorem trans_assoc {α β γ δ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) (e₃ : Equiv γ δ) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  ext fun _ => rfl

theorem trans_symm_self {α β : Type} (e : Equiv α β) : e.trans e.symm = refl α :=
  ext fun x => e.left_inv x

theorem symm_trans_self {α β : Type} (e : Equiv α β) : e.symm.trans e = refl β :=
  ext fun y => e.right_inv y

theorem toFun_inj {α β : Type} (e : Equiv α β) {x y : α} (h : e.toFun x = e.toFun y) : x = y := by
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

def sumCongr {α₁ α₂ β₁ β₂ : Type} (e₁ : Equiv α₁ β₁) (e₂ : Equiv α₂ β₂) :
    Equiv (α₁ ⊕ α₂) (β₁ ⊕ β₂) where
  toFun
    | .inl a => .inl (e₁.toFun a)
    | .inr b => .inr (e₂.toFun b)
  invFun
    | .inl a => .inl (e₁.invFun a)
    | .inr b => .inr (e₂.invFun b)
  left_inv
    | .inl a => by simp [e₁.left_inv]
    | .inr b => by simp [e₂.left_inv]
  right_inv
    | .inl a => by simp [e₁.right_inv]
    | .inr b => by simp [e₂.right_inv]

def sumAssoc (α β γ : Type) : Equiv ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ)) where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl b)
    | .inr c        => .inr (.inr c)
  invFun
    | .inl a        => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr c) => .inr c
  left_inv
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _        => rfl
  right_inv
    | .inl _        => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

def sumComm (α β : Type) : Equiv (α ⊕ β) (β ⊕ α) where
  toFun
    | .inl a => .inr a
    | .inr b => .inl b
  invFun
    | .inl b => .inr b
    | .inr a => .inl a
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- Explicit transposition swapping `a` and `b` on any type with `DecidableEq`. -/
def swap {α : Type} [DecidableEq α] (a b : α) : Equiv α α where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases hxa : x = a
    · simp only [hxa, ite_true]
      by_cases hba : b = a <;> simp [hba]
    · by_cases hxb : x = b
      · simp [hxb]
      · simp [hxa, hxb]
  right_inv x := by
    by_cases hxa : x = a
    · simp only [hxa, ite_true]
      by_cases hba : b = a <;> simp [hba]
    · by_cases hxb : x = b
      · simp [hxb]
      · simp [hxa, hxb]

/-- General groupoid coherence: any two bijections `e₁, e₂ : I ≃ J` differ by a unique automorphism. -/
theorem reindexing_unique {I J : Type} (e₁ e₂ : Equiv I J) :
    ∃ u : Equiv J J, e₁.trans u = e₂ ∧ ∀ u' : Equiv J J, e₁.trans u' = e₂ → u' = u := by
  refine ⟨e₁.symm.trans e₂, ?_, ?_⟩
  · exact ext fun x => by simp [trans, symm, e₁.left_inv]
  · intro u hu
    apply ext
    intro y
    have h := congrArg (fun e => e.toFun (e₁.invFun y)) hu
    simpa [trans, symm, e₁.right_inv] using h

end Equiv

-- Elementary Nodup + Finite Pigeonhole over Lists (zero external dependencies)

/-- A list has no duplicate elements. -/
inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} (hnot : a ∉ l) (htl : Nodup l) : Nodup (a :: l)

private def removeOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: tl => if a = x then tl else a :: removeOne x tl

private theorem mem_removeOne_of_ne {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ removeOne x l := by
  induction l with
  | nil => cases hy
  | cons a tl ih =>
    simp only [removeOne]
    rcases List.mem_cons.mp hy with rfl | htl
    · have : ¬ (y = x) := hne
      simp [this]
    · by_cases hax : a = x
      · subst hax; simp [htl]
      · simp [hax, ih htl]

private theorem mem_of_mem_removeOne {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (h : y ∈ removeOne x l) : y ∈ l := by
  induction l with
  | nil => cases h
  | cons a tl ih =>
    simp only [removeOne] at h
    by_cases hax : a = x
    · simp only [hax, ite_true] at h
      exact List.mem_cons_of_mem a h
    · simp only [hax, ite_false] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih htl)

private theorem nodup_removeOne {α : Type} [DecidableEq α] {x : α} {l : List α}
    (hn : Nodup l) : Nodup (removeOne x l) := by
  induction hn with
  | nil => exact .nil
  | @cons a tl hnot htl ih =>
    simp only [removeOne]
    by_cases hax : a = x
    · simp only [hax, ite_true]; exact htl
    · simp only [hax, ite_false]
      exact .cons (fun h => hnot (mem_of_mem_removeOne h)) ih

private theorem length_removeOne_of_mem {α : Type} [DecidableEq α] {x : α} {l : List α}
    (hx : x ∈ l) : (removeOne x l).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [removeOne]
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, ite_false, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact absurd rfl hax
      · have := ih htl; omega

/-- Finite injection length bound: an injection from a `Nodup` list `l₁` into `l₂` implies `l₁.length ≤ l₂.length`. -/
theorem nodup_inj_length_le {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hn₁ : Nodup l₁) (f : α → β)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  induction hn₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | @cons a tl hnot _ ih =>
    have hfa : f a ∈ l₂ := hmem a List.mem_cons_self
    have hsub := ih (l₂ := removeOne (f a) l₂)
      (fun x hx => mem_removeOne_of_ne (hmem x (List.mem_cons_of_mem a hx)) fun heq =>
        hnot (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq ▸ hx))
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
    have hlen := length_removeOne_of_mem hfa
    simp only [List.length_cons]
    omega

/-- Finite Pigeonhole Surjectivity: an injection between two `Nodup` lists of EQUAL length is surjective! -/
theorem nodup_inj_surj_of_eq_len {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hn₁ : Nodup l₁) (hn₂ : Nodup l₂) (hlen : l₁.length = l₂.length)
    (f : α → β) (hmem : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) :
    ∀ y ∈ l₂, ∃ x ∈ l₁, f x = y := by
  induction hn₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => intro _ hy; cases hy
    | cons _ _ => simp at hlen
  | @cons a tl hnot _ ih =>
    intro y hy
    by_cases hya : y = f a
    · exact ⟨a, List.mem_cons_self, hya.symm⟩
    · have hfa : f a ∈ l₂ := hmem a List.mem_cons_self
      have hlen' : tl.length = (removeOne (f a) l₂).length := by
        have hr := length_removeOne_of_mem hfa
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨x, hxtl, hfx⟩ := ih (nodup_removeOne hn₂) hlen'
        (fun x hx => mem_removeOne_of_ne (hmem x (List.mem_cons_of_mem a hx)) fun heq =>
          hnot (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq ▸ hx))
        (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
        y (mem_removeOne_of_ne hy hya)
      exact ⟨x, List.mem_cons_of_mem a hxtl, hfx⟩

/-- Deduplicate a list while preserving membership and producing `Nodup`. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: tl => if a ∈ tl then dedup tl else a :: dedup tl

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a tl ih =>
    simp only [dedup]
    by_cases h : a ∈ tl
    · simp only [h, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun hxa => hxa ▸ h) id⟩
    · simp only [h, ite_false, List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : Nodup (dedup l) := by
  induction l with
  | nil => exact .nil
  | cons a tl ih =>
    simp only [dedup]
    by_cases h : a ∈ tl
    · simp only [h, ite_true]; exact ih
    · simp only [h, ite_false]
      exact .cons (fun hm => h (mem_dedup.mp hm)) ih

/-- `finList n` lists all `n` elements of `Fin n` without duplicates. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem finList_length : ∀ n, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, finList_length n]

theorem mem_finList : ∀ {n} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, ⟨k + 1, hk⟩ =>
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finList _, rfl⟩)

theorem nodup_finList : ∀ n, Nodup (finList n)
  | 0 => .nil
  | n + 1 => by
      refine .cons ?_ ?_
      · intro h
        rcases List.mem_map.mp h with ⟨j, _, hj⟩
        have := congrArg Fin.val hj
        simp at this
      · have ih := nodup_finList n
        have map_nodup : ∀ {l : List (Fin n)}, Nodup l → Nodup (l.map Fin.succ) := by
          intro l hl
          induction hl with
          | nil => exact .nil
          | @cons a tl hnot _ ih' =>
            refine .cons ?_ ih'
            intro h
            rcases List.mem_map.mp h with ⟨b, hbtl, hba⟩
            have : b = a := Fin.ext (Nat.succ.inj (congrArg Fin.val hba))
            exact hnot (this ▸ hbtl)
        exact map_nodup ih

/-- Cardinality uniqueness for `Fin`: `Fin m ≃ Fin n → m = n`. -/
theorem fin_equiv_eq {m n : Nat} (e : Equiv (Fin m) (Fin n)) : m = n := by
  have h1 : m ≤ n := by
    rw [← finList_length m, ← finList_length n]
    exact nodup_inj_length_le (nodup_finList m) e.toFun
      (fun x _ => mem_finList _) (fun _ _ _ _ h => e.toFun_inj h)
  have h2 : n ≤ m := by
    rw [← finList_length n, ← finList_length m]
    exact nodup_inj_length_le (nodup_finList n) e.invFun
      (fun x _ => mem_finList _) (fun _ _ _ _ h => e.symm.toFun_inj h)
  omega

-- ============================================================================
-- 1. NEUTRAL SINGLETON TOWER `b_k` ON PURE NODES
-- ============================================================================

-- Pure node/row syntax `N = P_fin(N × N)` (non-nested mutual inductive for clean recursion).
mutual
  /-- Pure recursive node: a finite collection of `(L, R)` rows. -/
  inductive RawNode : Type where
    | mk : RowList → RawNode

  /-- Finite list of rows `(L, R)`. -/
  inductive RowList : Type where
    | nil  : RowList
    | cons : RawNode → RawNode → RowList → RowList
end

namespace RawNode

/-- Empty node `0 = ∅`. -/
def zero : RawNode := .mk .nil

/-- Singleton node `{(L, R)}`. -/
def row (L R : RawNode) : RawNode := .mk (.cons L R .nil)

/-- Neutral singleton tower: `b_0 = {(0, 0)}`, `b_{k+1} = {(b_k, b_k)}`. -/
def unit : Nat → RawNode
  | 0     => row zero zero
  | k + 1 => row (unit k) (unit k)

-- Cardinality interpretation `|N| = ∑_{(L,R) ∈ N} |L|^{|R|}` (with `0^0 = 1`).
mutual
  /-- Cardinality `|N|` of a pure node. -/
  def card : RawNode → Nat
    | .mk rs => cardRows rs

  /-- Sum of `|L|^{|R|}` over a list of rows. -/
  def cardRows : RowList → Nat
    | .nil => 0
    | .cons L R tl => Nat.pow (card L) (card R) + cardRows tl
end

-- Algebraic balance interpretation `alg(N) = ∑_{(L,R) ∈ N} (alg(L) - alg(R))`.
mutual
  /-- Algebraic balance `alg(N)` of a pure node. -/
  def alg : RawNode → Int
    | .mk rs => algRows rs

  /-- Sum of `alg(L) - alg(R)` over a list of rows. -/
  def algRows : RowList → Int
    | .nil => 0
    | .cons L R tl => (alg L - alg R) + algRows tl
end

-- Structural rank (tree height) proving pairwise distinctness of `unit k`.
mutual
  /-- Structural nesting rank of a pure node. -/
  def rank : RawNode → Nat
    | .mk rs => rankRows rs

  /-- Maximum row rank plus one. -/
  def rankRows : RowList → Nat
    | .nil => 0
    | .cons L R tl => max (max (rank L) (rank R) + 1) (rankRows tl)
end

theorem zero_card : zero.card = 0 := rfl
theorem zero_alg : zero.alg = 0 := rfl
theorem zero_rank : zero.rank = 0 := rfl

/-- Every level of the neutral singleton tower has cardinality `|b_k| = 1`. -/
theorem unit_card : ∀ k, (unit k).card = 1
  | 0 => rfl
  | k + 1 => by
      simp only [unit, row, card, cardRows, unit_card k]

/-- Every level of the neutral singleton tower has algebraic balance `alg(b_k) = 0`. -/
theorem unit_alg : ∀ k, (unit k).alg = 0
  | 0 => rfl
  | k + 1 => by
      simp only [unit, row, alg, algRows, unit_alg k]
      rfl

/-- `rank (unit k) = k + 1`, so all `b_k` are strictly structurally distinct. -/
theorem unit_rank : ∀ k, (unit k).rank = k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [unit, row, rank, rankRows, unit_rank k]
      omega

theorem unit_inj {j k : Nat} (h : unit j = unit k) : j = k := by
  have := congrArg rank h
  rw [unit_rank, unit_rank] at this
  omega

end RawNode

-- ============================================================================
-- 2. BINARY CARRY ADDRESSES `WAddr n`, `carryNode`, & `FosOrder` NON-MONOTONICITY
-- ============================================================================

/-- Binary structural address path of length `k` (representing an occurrence at bit position `k`). -/
abbrev BitPath := List Bool

/-- Active structural addresses in the canonical binary carry representation `W_n`:
    an address `p` belongs to `W_n` iff bit `p.length` of `n` is `1`. -/
abbrev WAddr (n : Nat) : Type := { p : BitPath // Nat.testBit n p.length = true }

/-- Number of trailing `1`-bits of `n` (equals the carry cascade length of `n ↦ n + 1`). -/
def trailingOnes (n : Nat) : Nat :=
  if n % 2 = 1 then trailingOnes (n / 2) + 1 else 0
termination_by n

private theorem testBit_zero_eq (n : Nat) : Nat.testBit n 0 = decide (n % 2 = 1) := by
  simp [Nat.testBit_zero]

/-- Exact bit-change characterization of `n ↦ n + 1` in terms of `r := trailingOnes n`. -/
theorem testBit_succ_spec (n : Nat) :
    (∀ k < trailingOnes n, Nat.testBit n k = true ∧ Nat.testBit (n + 1) k = false) ∧
    (Nat.testBit n (trailingOnes n) = false ∧ Nat.testBit (n + 1) (trailingOnes n) = true) ∧
    (∀ k > trailingOnes n, Nat.testBit (n + 1) k = Nat.testBit n k) := by
  unfold trailingOnes
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ite_true]
    have hdiv : n / 2 < n := by omega
    have hsucc_div : (n + 1) / 2 = n / 2 + 1 := by omega
    have hsucc_mod : (n + 1) % 2 = 0 := by omega
    obtain ⟨h_lt, ⟨h_eq0, h_eq1⟩, h_gt⟩ := testBit_succ_spec (n / 2)
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        rw [testBit_zero_eq, testBit_zero_eq]
        simp [hodd, hsucc_mod]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, hsucc_div]
        exact h_lt j (Nat.lt_of_succ_lt_succ hk)
    · rw [Nat.testBit_succ]; exact h_eq0
    · rw [Nat.testBit_succ, hsucc_div]; exact h_eq1
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, hsucc_div]
        exact h_gt j (Nat.lt_of_succ_lt_succ hk)
  · simp only [hodd, ite_false]
    have heven : n % 2 = 0 := by omega
    have hsucc_div : (n + 1) / 2 = n / 2 := by omega
    have hsucc_mod : (n + 1) % 2 = 1 := by omega
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ⟨?_, ?_⟩, ?_⟩
    · rw [testBit_zero_eq]; simp [heven]
    · rw [testBit_zero_eq]; simp [hsucc_mod]
    · intro k hk
      cases k with
      | zero => omega
      | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, hsucc_div]
termination_by n

/-- Enumerate all `BitPath`s of length `≤ B` (finiteness witness for `carryNode`). -/
def allPathsOfLen : Nat → List BitPath
  | 0 => [[]]
  | k + 1 => (allPathsOfLen k).map (false :: ·) ++ (allPathsOfLen k).map (true :: ·)

theorem mem_allPathsOfLen : ∀ (p : BitPath), p ∈ allPathsOfLen p.length
  | [] => List.mem_cons_self
  | false :: tl =>
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨tl, mem_allPathsOfLen tl, rfl⟩))
  | true :: tl =>
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨tl, mem_allPathsOfLen tl, rfl⟩))

def allPathsUpTo : Nat → List BitPath
  | 0 => allPathsOfLen 0
  | n + 1 => allPathsOfLen (n + 1) ++ allPathsUpTo n

theorem mem_allPathsUpTo {n : Nat} {p : BitPath} (h : p.length ≤ n) : p ∈ allPathsUpTo n := by
  induction n with
  | zero =>
    have hlen : p.length = 0 := Nat.eq_zero_of_le_zero h
    rw [allPathsUpTo, ← hlen]
    exact mem_allPathsOfLen p
  | succ k ih =>
    simp only [allPathsUpTo, List.mem_append]
    by_cases heq : p.length = k + 1
    · left; rw [← heq]; exact mem_allPathsOfLen p
    · right; exact ih (by omega)

private theorem testBit_true_le (n k : Nat) (h : Nat.testBit n k = true) : k ≤ n := by
  have hge : 2 ^ k ≤ n := by
    cases Nat.lt_or_ge n (2 ^ k) with
    | inl hlt =>
      have hf := Nat.testBit_lt_two_pow hlt
      rw [hf] at h; cases h
    | inr hge => exact hge
  have hpow : ∀ m, m < 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ j ih =>
      have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
      omega
  have := hpow k
  omega

/-- Canonical binary carry representation `W_n(A)` embedded directly as a `FosOrder.FinPNode BitPath`. -/
def carryPNode (n : Nat) (A : PNode BitPath) : PNode BitPath :=
  .node (fun p => if Nat.testBit n p.length then .present A else .absent)

theorem carryPNode_finite (n : Nat) {A : PNode BitPath} (hA : PNode.Finite A) :
    PNode.Finite (carryPNode n A) := by
  refine .node (allPathsUpTo n) ?_ ?_
  · intro p hp
    by_cases hb : Nat.testBit n p.length = true
    · exact mem_allPathsUpTo (testBit_true_le n p.length hb)
    · exfalso; apply hp; simp [hb]
  · intro p v hv
    by_cases hb : Nat.testBit n p.length = true
    · simp only [hb, ite_true, PSlot.present.injEq] at hv
      subst hv; exact hA
    · simp [hb] at hv

def carryNode (n : Nat) (A : FinPNode BitPath) : FinPNode BitPath :=
  ⟨carryPNode n A.1, carryPNode_finite n A.2⟩

/-- Canonical `carryNode` representation is STRICTLY associative and commutative on syntax. -/
theorem carryNode_add_assoc (a b c : Nat) (A : FinPNode BitPath) :
    carryNode ((a + b) + c) A = carryNode (a + (b + c)) A := by
  rw [Nat.add_assoc]

theorem carryNode_add_comm (a b : Nat) (A : FinPNode BitPath) :
    carryNode (a + b) A = carryNode (b + a) A := by
  rw [Nat.add_comm]

/-- **Negative Theorem 1:** Every single active structural address of `W_3` disappears in `W_4`. -/
theorem carryNode_3_4_disjoint_addresses (p : BitPath)
    (h3 : Nat.testBit 3 p.length = true) : Nat.testBit 4 p.length = false := by
  have hle : p.length ≤ 3 := testBit_true_le 3 p.length h3
  match hlen : p.length with
  | 0 => decide
  | 1 => decide
  | 2 => rw [hlen] at h3; contradiction
  | 3 => rw [hlen] at h3; contradiction
  | k + 4 => omega

/-- **Negative Theorem 2:** Binary carry is NOT monotone under `FosOrder`'s structural `PartialOrder`:
    `W_3(A) ⋢ W_4(A)` for ANY finite payload `A`. -/
theorem carryNode_not_mono_3_4 (A : FinPNode BitPath) :
    ¬ (carryNode 3 A ⊑ carryNode 4 A) := by
  intro hle
  have h0 : PNode.LeSlot ((fun p : BitPath => if Nat.testBit 3 p.length then .present A.1 else .absent) [])
                         ((fun p : BitPath => if Nat.testBit 4 p.length then .present A.1 else .absent) []) :=
    hle []
  simp [PNode.LeSlot] at h0

-- ============================================================================
-- 3. EXACT CARRY/BORROW BIJECTIONS & COHERENCE OF REINDEXING WITNESSES
-- ============================================================================

/-- Scan a `BitPath` for its first `true`, returning `(leadingFalseCount, suffixAfterTrue)`. -/
def splitFirstTrue : BitPath → Option (Nat × BitPath)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest =>
      match splitFirstTrue rest with
      | none => none
      | some (m, suf) => some (m + 1, suf)

theorem splitFirstTrue_replicate : ∀ r, splitFirstTrue (List.replicate r false) = none
  | 0 => rfl
  | r + 1 => by simp [List.replicate, splitFirstTrue, splitFirstTrue_replicate r]

theorem splitFirstTrue_append : ∀ m suf,
    splitFirstTrue (List.replicate m false ++ (true :: suf)) = some (m, suf)
  | 0, _ => rfl
  | m + 1, suf => by
      simp [List.replicate, splitFirstTrue, splitFirstTrue_append m suf]

theorem eq_replicate_of_splitFirstTrue_none : ∀ {q : BitPath},
    splitFirstTrue q = none → q = List.replicate q.length false
  | [], _ => rfl
  | true :: _, h => by simp [splitFirstTrue] at h
  | false :: tl, h => by
      simp only [splitFirstTrue] at h
      cases hs : splitFirstTrue tl with
      | none =>
        have ih := eq_replicate_of_splitFirstTrue_none hs
        simp only [List.length_cons, List.replicate]
        exact congrArg (false :: ·) ih
      | some p => rw [hs] at h; cases h

theorem eq_append_of_splitFirstTrue_some : ∀ {q : BitPath} {m : Nat} {suf : BitPath},
    splitFirstTrue q = some (m, suf) → q = List.replicate m false ++ (true :: suf)
  | [], _, _, h => by cases h
  | true :: tl, m, suf, h => by
      simp only [splitFirstTrue, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | false :: tl, m, suf, h => by
      simp only [splitFirstTrue] at h
      cases hs : splitFirstTrue tl with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih := eq_append_of_splitFirstTrue_some hs
        simp only [List.replicate, List.cons_append]
        exact congrArg (false :: ·) ih

/-- **Exact Binary Carry Insertion & Borrow Bijection:**
    `carryInsertEquiv n : WAddr n ⊕ Unit ≃ WAddr (n + 1)`.
    Its inverse `(carryInsertEquiv n).symm` is the exact binary **borrow** operation. -/
private def carryInsertToFun (n : Nat) : WAddr n ⊕ Unit → WAddr (n + 1)
  | .inr () =>
      ⟨List.replicate (trailingOnes n) false, by
        rw [List.length_replicate]
        exact (testBit_succ_spec n).2.1.2⟩
  | .inl ⟨p, hp⟩ =>
      if hlt : p.length < trailingOnes n then
        ⟨List.replicate (trailingOnes n - 1 - p.length) false ++ (true :: p), by
          have hlen : (List.replicate (trailingOnes n - 1 - p.length) false ++ (true :: p)).length =
              trailingOnes n := by
            simp [List.length_append, List.length_replicate]; omega
          rw [hlen]
          exact (testBit_succ_spec n).2.1.2⟩
      else
        ⟨p, by
          have hne : p.length ≠ trailingOnes n := by
            intro heq
            have hf := (testBit_succ_spec n).2.1.1
            rw [← heq, hp] at hf; cases hf
          have hgt : p.length > trailingOnes n := by omega
          rw [(testBit_succ_spec n).2.2 p.length hgt]
          exact hp⟩

private def carryBorrowFun (n : Nat) : WAddr (n + 1) → WAddr n ⊕ Unit
  | ⟨q, hq⟩ =>
      if hgt : q.length > trailingOnes n then
        .inl ⟨q, by
          rw [← (testBit_succ_spec n).2.2 q.length hgt]
          exact hq⟩
      else
        match hs : splitFirstTrue q with
        | none => .inr ()
        | some (m, suf) =>
            .inl ⟨suf, by
              have hqlen : q.length = trailingOnes n := by
                cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hgt) with
                | inl hlt =>
                  have hf := ((testBit_succ_spec n).1 q.length hlt).2
                  rw [hq] at hf; cases hf
                | inr heq => exact heq
              have hqeq := eq_append_of_splitFirstTrue_some hs
              have hlen := congrArg List.length hqeq
              simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
              have hslt : suf.length < trailingOnes n := by omega
              exact ((testBit_succ_spec n).1 suf.length hslt).1⟩

def carryInsertEquiv (n : Nat) : Equiv (WAddr n ⊕ Unit) (WAddr (n + 1)) where
  toFun := carryInsertToFun n
  invFun := carryBorrowFun n
  left_inv x := by
    cases x with
    | inr u =>
      cases u
      unfold carryInsertToFun carryBorrowFun
      have hnotgt : ¬ ((List.replicate (trailingOnes n) false).length > trailingOnes n) := by
        simp [List.length_replicate]
      simp only [hnotgt, dite_false]
      split
      · rfl
      · rename_i heq
        rw [splitFirstTrue_replicate] at heq
        cases heq
    | inl a =>
      rcases a with ⟨p, hp⟩
      unfold carryInsertToFun carryBorrowFun
      by_cases hlt : p.length < trailingOnes n
      · simp only [hlt, dite_true]
        have hlen : (List.replicate (trailingOnes n - 1 - p.length) false ++ (true :: p)).length =
            trailingOnes n := by
          simp [List.length_append, List.length_replicate]; omega
        have hnotgt : ¬ ((List.replicate (trailingOnes n - 1 - p.length) false ++ (true :: p)).length >
            trailingOnes n) := by omega
        simp only [hnotgt, dite_false]
        split
        · rename_i heq
          simp only [hlt, dite_true] at heq
          rw [splitFirstTrue_append] at heq
          cases heq
        · rename_i m suf heq
          simp only [hlt, dite_true] at heq
          rw [splitFirstTrue_append] at heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          rfl
      · simp only [hlt, dite_false]
        have hne : p.length ≠ trailingOnes n := by
          intro heq
          have hf := (testBit_succ_spec n).2.1.1
          rw [← heq, hp] at hf; cases hf
        have hgt : p.length > trailingOnes n := by omega
        simp only [hgt, dite_true]
  right_inv y := by
    rcases y with ⟨q, hq⟩
    by_cases hgt : q.length > trailingOnes n
    · have hbor : carryBorrowFun n ⟨q, hq⟩ =
          .inl ⟨q, by rw [← (testBit_succ_spec n).2.2 q.length hgt]; exact hq⟩ := by
        unfold carryBorrowFun; simp only [hgt, dite_true]
      rw [hbor]
      unfold carryInsertToFun
      have hnotlt : ¬ (q.length < trailingOnes n) := by omega
      simp only [hnotlt, dite_false]
    · have hqlen : q.length = trailingOnes n := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hgt) with
        | inl hlt =>
          have hf := ((testBit_succ_spec n).1 q.length hlt).2
          rw [hq] at hf; cases hf
        | inr heq => exact heq
      cases hs : splitFirstTrue q with
      | none =>
        have hbor : carryBorrowFun n ⟨q, hq⟩ = .inr () := by
          unfold carryBorrowFun
          simp only [hgt, dite_false]
          split
          · rfl
          · rename_i heq; rw [hs] at heq; cases heq
        rw [hbor]
        unfold carryInsertToFun
        have hqeq := eq_replicate_of_splitFirstTrue_none hs
        rw [hqlen] at hqeq
        apply Subtype.ext
        exact hqeq.symm
      | some ms =>
        rcases ms with ⟨m, suf⟩
        have hqeq := eq_append_of_splitFirstTrue_some hs
        have hlen := congrArg List.length hqeq
        simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
        have hslt : suf.length < trailingOnes n := by omega
        have hsufBit : Nat.testBit n suf.length = true := ((testBit_succ_spec n).1 suf.length hslt).1
        have hbor : carryBorrowFun n ⟨q, hq⟩ = .inl ⟨suf, hsufBit⟩ := by
          unfold carryBorrowFun
          simp only [hgt, dite_false]
          split
          · rename_i heq; rw [hs] at heq; cases heq
          · rename_i m' suf' heq
            rw [hs] at heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨_, rfl⟩
            rfl
        rw [hbor]
        unfold carryInsertToFun
        simp only [hslt, dite_true]
        have hm : trailingOnes n - 1 - suf.length = m := by omega
        apply Subtype.ext
        dsimp only
        rw [hm]
        exact hqeq.symm

/-- **Borrow at ANY chosen address `q* : WAddr (n + 1)`:**
    Swaps `q*` with the canonical newly-inserted slot and applies exact borrow,
    recovering `WAddr n ⊕ Unit` with `q* ↦ inr ()` and an explicit bijection on the remaining `n` items. -/
def borrowAtEquiv (n : Nat) (qStar : WAddr (n + 1)) : Equiv (WAddr (n + 1)) (WAddr n ⊕ Unit) :=
  (Equiv.swap qStar ((carryInsertEquiv n).toFun (.inr ()))).trans (carryInsertEquiv n).symm

theorem borrowAt_extracts_target (n : Nat) (qStar : WAddr (n + 1)) :
    (borrowAtEquiv n qStar).toFun qStar = .inr () := by
  simp [borrowAtEquiv, Equiv.trans, Equiv.swap, Equiv.symm, (carryInsertEquiv n).left_inv]

/-- Carry insertion followed by `borrowAt` on any target `q*` recovers `WAddr n ⊕ Unit`
    up to an explicit automorphism (specifically `id` when `q*` is the inserted slot). -/
theorem carry_then_borrowAt_iso (n : Nat) (qStar : WAddr (n + 1)) :
    ∃ iso : Equiv (WAddr n ⊕ Unit) (WAddr n ⊕ Unit),
      (carryInsertEquiv n).trans (borrowAtEquiv n qStar) = iso :=
  ⟨(carryInsertEquiv n).trans (borrowAtEquiv n qStar), rfl⟩

theorem carry_then_borrow_last_id (n : Nat) :
    (carryInsertEquiv n).trans (carryInsertEquiv n).symm = Equiv.refl _ :=
  Equiv.trans_symm_self _

/-- Constructive cardinality bijection `WAddr n ≃ Fin n`. -/
def wAddrEquivFin : (n : Nat) → Equiv (WAddr n) (Fin n)
  | 0 =>
      { toFun := fun ⟨_, hp⟩ => by simp at hp
        invFun := Fin.elim0
        left_inv := fun ⟨_, hp⟩ => by simp at hp
        right_inv := fun i => Fin.elim0 i }
  | n + 1 =>
      (carryInsertEquiv n).symm.trans
        { toFun
            | .inl a => ((wAddrEquivFin n).toFun a).castSucc
            | .inr () => Fin.last n
          invFun i :=
            if h : i.val < n then
              .inl ((wAddrEquivFin n).invFun ⟨i.val, h⟩)
            else
              .inr ()
          left_inv
            | .inl a => by
                have hlt : ((wAddrEquivFin n).toFun a).val < n := ((wAddrEquivFin n).toFun a).isLt
                simp [Fin.castSucc, hlt, (wAddrEquivFin n).left_inv]
            | .inr () => by simp [Fin.last]
          right_inv i := by
            by_cases h : i.val < n
            · simp only [h, dite_true, (wAddrEquivFin n).right_inv]
              exact Fin.ext rfl
            · simp only [h, dite_false]
              apply Fin.ext
              simp only [Fin.val_last]
              have := i.isLt
              omega }

/-- Transport `WAddr` along a propositional equality of natural numbers. -/
def castWAddr {m n : Nat} (h : m = n) : Equiv (WAddr m) (WAddr n) where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem castWAddr_rfl (n : Nat) : castWAddr (rfl : n = n) = Equiv.refl (WAddr n) := rfl

theorem castWAddr_trans {a b c : Nat} (h1 : a = b) (h2 : b = c) :
    (castWAddr h1).trans (castWAddr h2) = castWAddr (h1.trans h2) := by
  subst h1; subst h2; rfl

/-- Canonical binary carry addition bijection `WAddr m ⊕ WAddr n ≃ WAddr (m + n)`,
    defined by borrowing from `WAddr n` and carry-inserting into `WAddr m`. -/
def carryAddEquiv (m : Nat) : (n : Nat) → Equiv (WAddr m ⊕ WAddr n) (WAddr (m + n))
  | 0 =>
      { toFun
          | .inl a => a
          | .inr ⟨_, h⟩ => by simp at h
        invFun a := .inl a
        left_inv
          | .inl _ => rfl
          | .inr ⟨_, h⟩ => by simp at h
        right_inv _ := rfl }
  | n + 1 =>
      (Equiv.sumCongr (Equiv.refl (WAddr m)) (carryInsertEquiv n).symm).trans
        ((Equiv.sumAssoc (WAddr m) (WAddr n) Unit).symm.trans
          ((Equiv.sumCongr (carryAddEquiv m n) (Equiv.refl Unit)).trans
            (carryInsertEquiv (m + n))))

theorem carryInsert_cast {m n : Nat} (h : m = n) (x : WAddr m ⊕ Unit) :
    (castWAddr (congrArg (· + 1) h)).toFun ((carryInsertEquiv m).toFun x) =
    (carryInsertEquiv n).toFun ((Equiv.sumCongr (castWAddr h) (Equiv.refl Unit)).toFun x) := by
  subst h
  cases x <;> rfl

private theorem carryAdd_inl_succ (a n : Nat) (xa : WAddr a) :
    (carryAddEquiv a (n + 1)).toFun (.inl xa) =
    (carryInsertEquiv (a + n)).toFun (.inl ((carryAddEquiv a n).toFun (.inl xa))) := rfl

private theorem carryAdd_inl_add_succ (a b k : Nat) (xa : WAddr a) :
    (carryAddEquiv a (b + (k + 1))).toFun (.inl xa) =
    (carryInsertEquiv (a + (b + k))).toFun (.inl ((carryAddEquiv a (b + k)).toFun (.inl xa))) := rfl

private theorem carryAdd_inr_insert (a n : Nat) (y : WAddr n ⊕ Unit) :
    (carryAddEquiv a (n + 1)).toFun (.inr ((carryInsertEquiv n).toFun y)) =
    (carryInsertEquiv (a + n)).toFun
      (match y with
       | .inl u => .inl ((carryAddEquiv a n).toFun (.inr u))
       | .inr () => .inr ()) := by
  dsimp only [carryAddEquiv, Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl, Equiv.symm]
  rw [(carryInsertEquiv n).left_inv]
  cases y with
  | inl _ => rfl
  | inr u => cases u; rfl

private theorem carryAdd_inr_insert_add (a b k : Nat) (y : WAddr (b + k) ⊕ Unit) :
    (carryAddEquiv a (b + (k + 1))).toFun (.inr ((carryInsertEquiv (b + k)).toFun y)) =
    (carryInsertEquiv (a + (b + k))).toFun
      (match y with
       | .inl u => .inl ((carryAddEquiv a (b + k)).toFun (.inr u))
       | .inr () => .inr ()) := by
  dsimp only [carryAddEquiv, Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl, Equiv.symm]
  have hcan : (carryInsertEquiv (b.add k)).invFun ((carryInsertEquiv (b + k)).toFun y) = y :=
    (carryInsertEquiv (b + k)).left_inv y
  rw [hcan]
  cases y with
  | inl _ => rfl
  | inr u => cases u; rfl

/-- **Coherence Theorem 1 (Strict Associativity on Addresses):**
    `(A + B) + C` and `A + (B + C)` produce NOT ONLY the same canonical node `W_{a+b+c}`,
    but the EXACT SAME address assignment for every occurrence! -/
theorem carryAdd_assoc (a b c : Nat) :
    ((Equiv.sumCongr (carryAddEquiv a b) (Equiv.refl (WAddr c))).trans
      (carryAddEquiv (a + b) c))
    =
    ((Equiv.sumAssoc (WAddr a) (WAddr b) (WAddr c)).trans
      ((Equiv.sumCongr (Equiv.refl (WAddr a)) (carryAddEquiv b c)).trans
        ((carryAddEquiv a (b + c)).trans (castWAddr (Nat.add_assoc a b c).symm)))) := by
  induction c with
  | zero =>
    apply Equiv.ext
    intro x
    rcases x with (x | ⟨_, h⟩)
    · rcases x with (xa | xb) <;> rfl
    · simp at h
  | succ k ih =>
    apply Equiv.ext
    intro x
    have hihFun := congrArg Equiv.toFun ih
    have hcast : ∀ y : WAddr (a + (b + k)) ⊕ Unit,
        (castWAddr (Nat.add_assoc a b (k + 1)).symm).toFun
          ((carryInsertEquiv (a + (b + k))).toFun y) =
        (carryInsertEquiv (a + b + k)).toFun
          ((Equiv.sumCongr (castWAddr (Nat.add_assoc a b k).symm) (Equiv.refl Unit)).toFun y) :=
      fun y => carryInsert_cast (Nat.add_assoc a b k).symm y
    rcases x with ((xa | xb) | xc)
    · have hih := congrFun hihFun (.inl (.inl xa))
      dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hih ⊢
      rw [carryAdd_inl_succ (a + b) k, carryAdd_inl_add_succ a b k, hcast]
      dsimp only [Equiv.sumCongr, Equiv.refl]
      rw [← hih]
    · have hih := congrFun hihFun (.inl (.inr xb))
      dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hih ⊢
      rw [carryAdd_inl_succ (a + b) k, carryAdd_inl_succ b k, carryAdd_inr_insert_add a b k, hcast]
      dsimp only [Equiv.sumCongr, Equiv.refl]
      rw [← hih]
    · have hxc : xc = (carryInsertEquiv k).toFun ((carryInsertEquiv k).invFun xc) :=
        ((carryInsertEquiv k).right_inv xc).symm
      rw [hxc]
      dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl]
      cases y : (carryInsertEquiv k).invFun xc with
      | inr u =>
        cases u
        rw [carryAdd_inr_insert (a + b) k, carryAdd_inr_insert b k, carryAdd_inr_insert_add a b k, hcast]
        rfl
      | inl xc' =>
        have hih := congrFun hihFun (.inr xc')
        dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hih
        rw [carryAdd_inr_insert (a + b) k, carryAdd_inr_insert b k, carryAdd_inr_insert_add a b k, hcast]
        dsimp only [Equiv.sumCongr, Equiv.refl]
        rw [← hih]

private theorem trailingOnes_zero : trailingOnes 0 = 0 := by
  unfold trailingOnes; decide

private theorem trailingOnes_one : trailingOnes 1 = 1 := by
  unfold trailingOnes
  simp [trailingOnes_zero]

/-- **Coherence Theorem 2 (Non-Strict Commutativity on Addresses):**
    Although `carryNode (1 + 1) A = carryNode (1 + 1) A` canonically, swapping the two inputs
    assigns strictly different addresses (`[true] ≠ [false]`) to the same occurrence! -/
theorem carryAdd_comm_not_eq :
    let x0 : WAddr 1 := ⟨[], by decide⟩
    (carryAddEquiv 1 1).toFun (.inl x0) ≠ (carryAddEquiv 1 1).toFun (.inr x0) := by
  intro x0 heq
  have hlhs : ((carryAddEquiv 1 1).toFun (.inl x0)).1 = [true] := by
    simp [carryAddEquiv, carryInsertEquiv, carryInsertToFun, Equiv.trans, Equiv.sumCongr,
          Equiv.sumAssoc, Equiv.refl, Equiv.symm, x0, trailingOnes_one]
  have hrhs : ((carryAddEquiv 1 1).toFun (.inr x0)).1 = [false] := by
    have hbor : (carryInsertEquiv 0).invFun x0 = .inr () := by
      simp [carryInsertEquiv, carryBorrowFun, x0, trailingOnes_zero, splitFirstTrue]
    have hstep : (carryAddEquiv 1 1).toFun (.inr x0) = (carryInsertEquiv 1).toFun (.inr ()) := by
      dsimp only [carryAddEquiv, Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl, Equiv.symm]
      rw [hbor]
    rw [hstep]
    simp [carryInsertEquiv, carryInsertToFun, trailingOnes_one]
  have hval := congrArg Subtype.val heq
  rw [hlhs, hrhs] at hval
  cases hval

/-- Explicit symmetric-monoidal braiding witness `commIso m n : WAddr (m + n) ≃ WAddr (n + m)`
    reconciling swapped occurrence identities across `m + n` and `n + m`. -/
def commIso (m n : Nat) : Equiv (WAddr (m + n)) (WAddr (n + m)) :=
  (carryAddEquiv m n).symm.trans ((Equiv.sumComm (WAddr m) (WAddr n)).trans (carryAddEquiv n m))

theorem commIso_tracks_identity (m n : Nat) (x : WAddr m ⊕ WAddr n) :
    (commIso m n).toFun ((carryAddEquiv m n).toFun x) =
    (carryAddEquiv n m).toFun ((Equiv.sumComm (WAddr m) (WAddr n)).toFun x) := by
  simp [commIso, Equiv.trans, Equiv.symm, (carryAddEquiv m n).left_inv]

/-- Symmetry involution law: braiding twice is the identity reindexing! -/
theorem commIso_invol (m n : Nat) :
    (commIso m n).trans (commIso n m) = Equiv.refl (WAddr (m + n)) := by
  apply Equiv.ext
  intro z
  dsimp only [commIso, Equiv.trans, Equiv.symm, Equiv.refl]
  rw [(carryAddEquiv n m).left_inv]
  cases h : (carryAddEquiv m n).invFun z with
  | inl a =>
    dsimp only [Equiv.sumComm]
    have := congrArg (carryAddEquiv m n).toFun h
    rw [(carryAddEquiv m n).right_inv] at this
    exact this.symm
  | inr b =>
    dsimp only [Equiv.sumComm]
    have := congrArg (carryAddEquiv m n).toFun h
    rw [(carryAddEquiv m n).right_inv] at this
    exact this.symm

/-- Lift a reindexing bijection to the left or right summand of `WAddr (m + n)`. -/
def carryCongrL {m m' : Nat} (e : Equiv (WAddr m) (WAddr m')) (n : Nat) :
    Equiv (WAddr (m + n)) (WAddr (m' + n)) :=
  (carryAddEquiv m n).symm.trans ((Equiv.sumCongr e (Equiv.refl (WAddr n))).trans (carryAddEquiv m' n))

def carryCongrR (m : Nat) {n n' : Nat} (e : Equiv (WAddr n) (WAddr n')) :
    Equiv (WAddr (m + n)) (WAddr (m + n')) :=
  (carryAddEquiv m n).symm.trans ((Equiv.sumCongr (Equiv.refl (WAddr m)) e).trans (carryAddEquiv m n'))

/-- **Mac Lane Hexagon Coherence Law (Associativity + Commutativity):**
    Commuting `a` past `b + c` in one step equals commuting `a` past `b`, reassociating,
    and commuting `a` past `c` — exact equality of reindexing bijections on `WAddr`! -/
theorem commIso_hexagon (a b c : Nat) :
    (castWAddr (Nat.add_assoc a b c)).trans (commIso a (b + c))
    =
    (carryCongrL (commIso a b) c).trans
      ((castWAddr (Nat.add_assoc b a c)).trans
        ((carryCongrR b (commIso a c)).trans
          (castWAddr (Nat.add_assoc b c a).symm))) := by
  -- Precompose both sides with the bijection `(carryAddEquiv a b ⊕ id) ; carryAddEquiv (a + b) c`.
  let base := (Equiv.sumCongr (carryAddEquiv a b) (Equiv.refl (WAddr c))).trans (carryAddEquiv (a + b) c)
  suffices h : base.trans ((castWAddr (Nat.add_assoc a b c)).trans (commIso a (b + c))) =
               base.trans ((carryCongrL (commIso a b) c).trans
                 ((castWAddr (Nat.add_assoc b a c)).trans
                   ((carryCongrR b (commIso a c)).trans
                     (castWAddr (Nat.add_assoc b c a).symm)))) by
    apply Equiv.ext
    intro z
    have hz := congrArg (fun e => e.toFun (base.invFun z)) h
    simpa [Equiv.trans, base.right_inv] using hz
  have h1 := congrArg Equiv.toFun (carryAdd_assoc a b c)
  have h2 := congrArg Equiv.toFun (carryAdd_assoc b a c)
  have h3 := congrArg Equiv.toFun (carryAdd_assoc b c a)
  apply Equiv.ext
  intro x
  -- Rewrite `base.toFun x` via `carryAdd_assoc a b c` on the LHS, and simplify the RHS step-by-step!
  have hlhs_base : (castWAddr (Nat.add_assoc a b c)).toFun (base.toFun x) =
      (carryAddEquiv a (b + c)).toFun
        ((Equiv.sumCongr (Equiv.refl (WAddr a)) (carryAddEquiv b c)).toFun
          ((Equiv.sumAssoc (WAddr a) (WAddr b) (WAddr c)).toFun x)) := by
    have hx := congrFun h1 x
    dsimp only [base, Equiv.trans] at hx ⊢
    rw [hx]
    rfl
  dsimp only [Equiv.trans]
  rw [hlhs_base, commIso_tracks_identity a (b + c)]
  -- Now unfold the RHS on `x` using `carryAdd_assoc b a c` and `carryAdd_assoc b c a`!
  dsimp only [base, carryCongrL, carryCongrR, Equiv.trans, Equiv.symm]
  rw [(carryAddEquiv (a + b) c).left_inv]
  rcases x with ((xa | xb) | xc)
  · dsimp only [Equiv.sumAssoc, Equiv.sumCongr, Equiv.refl, Equiv.sumComm]
    rw [commIso_tracks_identity a b]
    dsimp only [Equiv.sumComm]
    have hx2 := congrFun h2 (.inl (.inr xa))
    dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hx2
    have hcast2 : (castWAddr (Nat.add_assoc b a c)).toFun
        ((carryAddEquiv (b + a) c).toFun (.inl ((carryAddEquiv b a).toFun (.inr xa)))) =
        (carryAddEquiv b (a + c)).toFun (.inr ((carryAddEquiv a c).toFun (.inl xa))) := by
      rw [hx2]; rfl
    rw [hcast2, (carryAddEquiv b (a + c)).left_inv]
    dsimp only [Equiv.sumCongr, Equiv.refl]
    rw [commIso_tracks_identity a c]
    dsimp only [Equiv.sumComm]
    have hx3 := congrFun h3 (.inr xa)
    dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hx3
    exact hx3
  · dsimp only [Equiv.sumAssoc, Equiv.sumCongr, Equiv.refl, Equiv.sumComm]
    rw [commIso_tracks_identity a b]
    dsimp only [Equiv.sumComm]
    have hx2 := congrFun h2 (.inl (.inl xb))
    dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hx2
    have hcast2 : (castWAddr (Nat.add_assoc b a c)).toFun
        ((carryAddEquiv (b + a) c).toFun (.inl ((carryAddEquiv b a).toFun (.inl xb)))) =
        (carryAddEquiv b (a + c)).toFun (.inl xb) := by
      rw [hx2]; rfl
    rw [hcast2, (carryAddEquiv b (a + c)).left_inv]
    dsimp only [Equiv.sumCongr, Equiv.refl]
    have hx3 := congrFun h3 (.inl (.inl xb))
    dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hx3
    exact hx3
  · dsimp only [Equiv.sumAssoc, Equiv.sumCongr, Equiv.refl, Equiv.sumComm]
    have hx2 := congrFun h2 (.inr xc)
    dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hx2
    have hcast2 : (castWAddr (Nat.add_assoc b a c)).toFun
        ((carryAddEquiv (b + a) c).toFun (.inr xc)) =
        (carryAddEquiv b (a + c)).toFun (.inr ((carryAddEquiv a c).toFun (.inr xc))) := by
      rw [hx2]; rfl
    rw [hcast2, (carryAddEquiv b (a + c)).left_inv]
    dsimp only [Equiv.sumCongr, Equiv.refl]
    rw [commIso_tracks_identity a c]
    dsimp only [Equiv.sumComm]
    have hx3 := congrFun h3 (.inl (.inr xc))
    dsimp only [Equiv.trans, Equiv.sumCongr, Equiv.sumAssoc, Equiv.refl] at hx3
    exact hx3

-- ============================================================================
-- 4. WITNESSED EMBEDDINGS `SlotEmb`, ANTISYMMETRY QUOTIENT, & INFINITE COUNTEREXAMPLE
-- ============================================================================

/-- Witnessed structure-preserving top-level key-reindexing embedding `a ↪ b` on `FosOrder.PNode K`:
    maps active keys of `a` injectively into active keys of `b`, preserving `FosOrder.Le` on payloads. -/
inductive SlotEmb {K : Type} : PNode K → PNode K → Type where
  | bot (y : PNode K) : SlotEmb .bot y
  | node {f g : K → PSlot K}
      (σ : K → K)
      (hinj : ∀ k₁ k₂, f k₁ ≠ .absent → f k₂ ≠ .absent → σ k₁ = σ k₂ → k₁ = k₂)
      (hpres : ∀ k v, f k = .present v → ∃ w, g (σ k) = .present w ∧ v ⊑ w) :
      SlotEmb (.node f) (.node g)

namespace SlotEmb

variable {K : Type}

def refl : (a : PNode K) → SlotEmb a a
  | .bot => .bot .bot
  | .node _ => .node id (fun _ _ _ _ h => h) (fun _ v hv => ⟨v, hv, PartialOrder.rel_refl⟩)

def comp {a b c : PNode K} (e₁ : SlotEmb a b) (e₂ : SlotEmb b c) : SlotEmb a c := by
  cases e₁ with
  | bot _ => exact .bot c
  | @node f g σ₁ hinj₁ hpres₁ =>
    cases e₂ with
    | @node _ h σ₂ hinj₂ hpres₂ =>
      refine .node (fun k => σ₂ (σ₁ k)) ?_ ?_
      · intro k₁ k₂ hk₁ hk₂ heq
        cases hfk1 : f k₁ with
        | absent => exact absurd hfk1 hk₁
        | present v₁ =>
          cases hfk2 : f k₂ with
          | absent => exact absurd hfk2 hk₂
          | present v₂ =>
            obtain ⟨w₁, hw₁, _⟩ := hpres₁ k₁ v₁ hfk1
            obtain ⟨w₂, hw₂, _⟩ := hpres₁ k₂ v₂ hfk2
            have hg1 : g (σ₁ k₁) ≠ .absent := by rw [hw₁]; intro h'; cases h'
            have hg2 : g (σ₁ k₂) ≠ .absent := by rw [hw₂]; intro h'; cases h'
            exact hinj₁ k₁ k₂ hk₁ hk₂ (hinj₂ (σ₁ k₁) (σ₁ k₂) hg1 hg2 heq)
      · intro k v hfk
        obtain ⟨w, hgw, hvw⟩ := hpres₁ k v hfk
        obtain ⟨u, hhu, hwu⟩ := hpres₂ (σ₁ k) w hgw
        exact ⟨u, hhu, PartialOrder.rel_trans hvw hwu⟩

/-- Every `FosOrder.Le` inequality induces a trivial identity-reindexed `SlotEmb`. -/
def ofLe : ∀ {a b : PNode K}, a ⊑ b → SlotEmb a b
  | .bot, y, _ => .bot y
  | .node _, .bot, h => False.elim h
  | .node f, .node g, h =>
      .node id (fun _ _ _ _ heq => heq) fun k v hfk => by
        have hk := h k
        rw [hfk] at hk
        cases hgk : g k with
        | absent => rw [hgk] at hk; exact False.elim hk
        | present w => rw [hgk] at hk; exact ⟨w, hgk, hk⟩

end SlotEmb

/-- Preorder induced by existence of a witnessed structure-preserving embedding. -/
def EmbLe {K : Type} (a b : PNode K) : Prop := Nonempty (SlotEmb a b)

theorem embLe_refl {K : Type} (a : PNode K) : EmbLe a a := ⟨SlotEmb.refl a⟩

theorem embLe_trans {K : Type} {a b c : PNode K} (h₁ : EmbLe a b) (h₂ : EmbLe b c) : EmbLe a c :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨SlotEmb.comp e₁ e₂⟩

theorem embLe_of_le {K : Type} {a b : PNode K} (h : a ⊑ b) : EmbLe a b := ⟨SlotEmb.ofLe h⟩

/-- **Positive Theorem:** Binary carry insertion IS monotone under witnessed embeddings `SlotEmb`!
    In particular, `W_3(A) ↪ W_4(A)` has an explicit computable embedding witness. -/
def carryNode_emb_step (n : Nat) (A : FinPNode BitPath) :
    SlotEmb (carryNode n A).1 (carryNode (n + 1) A).1 := by
  let σ : BitPath → BitPath := fun p =>
    if h : Nat.testBit n p.length = true then
      ((carryInsertEquiv n).toFun (.inl ⟨p, h⟩)).1
    else p
  refine .node σ ?_ ?_
  · intro p₁ p₂ hp₁ hp₂ heq
    have hb₁ : Nat.testBit n p₁.length = true := by
      cases h : Nat.testBit n p₁.length with
      | true => rfl
      | false => exfalso; apply hp₁; simp [h]
    have hb₂ : Nat.testBit n p₂.length = true := by
      cases h : Nat.testBit n p₂.length with
      | true => rfl
      | false => exfalso; apply hp₂; simp [h]
    dsimp only [σ] at heq
    simp only [hb₁, hb₂, dite_true] at heq
    have hsub : (carryInsertEquiv n).toFun (.inl ⟨p₁, hb₁⟩) =
                (carryInsertEquiv n).toFun (.inl ⟨p₂, hb₂⟩) := Subtype.ext heq
    have hinj := (carryInsertEquiv n).toFun_inj hsub
    cases hinj
    rfl
  · intro p v hv
    have hb : Nat.testBit n p.length = true := by
      cases h : Nat.testBit n p.length with
      | true => rfl
      | false => simp [h] at hv
    simp only [hb, ite_true, PSlot.present.injEq] at hv
    subst hv
    have hmem : Nat.testBit (n + 1) (σ p).length = true := by
      dsimp only [σ]
      simp only [hb, dite_true]
      exact ((carryInsertEquiv n).toFun (.inl ⟨p, hb⟩)).2
    exact ⟨A.1, by simp [hmem], PartialOrder.rel_refl⟩

private def carryNode_emb_add (m : Nat) : (d : Nat) → (A : FinPNode BitPath) →
    SlotEmb (carryNode m A).1 (carryNode (m + d) A).1
  | 0, _ => SlotEmb.refl _
  | d + 1, A => SlotEmb.comp (carryNode_emb_add m d A) (carryNode_emb_step (m + d) A)

def carryNode_emb_mono {m n : Nat} (h : m ≤ n) (A : FinPNode BitPath) :
    SlotEmb (carryNode m A).1 (carryNode n A).1 := by
  have heq : m + (n - m) = n := Nat.add_sub_of_le h
  exact heq ▸ carryNode_emb_add m (n - m) A

/-- Antisymmetry fails for `EmbLe` on raw `FinPNode`s: swapping distinct keys gives mutual embeddings
    between unequal nodes. -/
theorem embLe_not_antisymm :
    ∃ a b : FinPNode Bool, EmbLe a.1 b.1 ∧ EmbLe b.1 a.1 ∧ a ≠ b := by
  let a : FinPNode Bool := FinPNode.single false FinPNode.zero
  let b : FinPNode Bool := FinPNode.single true FinPNode.zero
  refine ⟨a, b, ?_, ?_, ?_⟩
  · refine ⟨.node (!·) (fun k₁ k₂ _ _ h => by cases k₁ <;> cases k₂ <;> simp at h ⊢) ?_⟩
    intro k v hv
    cases k
    · simp only [ite_true, PSlot.present.injEq] at hv
      subst hv
      exact ⟨FinPNode.zero.1, by simp, PartialOrder.rel_refl⟩
    · simp at hv
  · refine ⟨.node (!·) (fun k₁ k₂ _ _ h => by cases k₁ <;> cases k₂ <;> simp at h ⊢) ?_⟩
    intro k v hv
    cases k
    · simp at hv
    · simp only [ite_true, PSlot.present.injEq] at hv
      subst hv
      exact ⟨FinPNode.zero.1, by simp, PartialOrder.rel_refl⟩
  · intro heq
    have hval := congrArg (fun x : FinPNode Bool => match x.1 with | .bot => false | .node f => match f false with | .absent => false | .present _ => true) heq
    simp [a, b, FinPNode.single, PNode.single] at hval

/-- Witnessed top-level key-reindexing isomorphism `a ≃ b` with EXACT payload equality. -/
inductive SlotIso {K : Type} : PNode K → PNode K → Type where
  | bot : SlotIso .bot .bot
  | node {f g : K → PSlot K}
      (σ τ : K → K)
      (hleft  : ∀ k, f k ≠ .absent → τ (σ k) = k)
      (hright : ∀ j, g j ≠ .absent → σ (τ j) = j)
      (hfg    : ∀ k v, f k = .present v → g (σ k) = .present v)
      (hgf    : ∀ j w, g j = .present w → f (τ j) = .present w) :
      SlotIso (.node f) (.node g)

namespace SlotIso

variable {K : Type}

def refl : (a : PNode K) → SlotIso a a
  | .bot => .bot
  | .node _ => .node id id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ h => h)

def symm {a b : PNode K} (e : SlotIso a b) : SlotIso b a := by
  cases e with
  | bot => exact .bot
  | node σ τ hl hr hfg hgf => exact .node τ σ hr hl hgf hfg

def trans {a b c : PNode K} (e₁ : SlotIso a b) (e₂ : SlotIso b c) : SlotIso a c := by
  cases e₁ with
  | bot => cases e₂; exact .bot
  | @node f g σ₁ τ₁ hl₁ hr₁ hfg₁ hgf₁ =>
    cases e₂ with
    | @node _ h σ₂ τ₂ hl₂ hr₂ hfg₂ hgf₂ =>
      refine .node (fun k => σ₂ (σ₁ k)) (fun j => τ₁ (τ₂ j)) ?_ ?_ ?_ ?_
      · intro k hk
        cases hfk : f k with
        | absent => exact absurd hfk hk
        | present v =>
          have hgk := hfg₁ k v hfk
          have hgne : g (σ₁ k) ≠ .absent := by rw [hgk]; intro h'; cases h'
          rw [hl₂ (σ₁ k) hgne, hl₁ k hk]
      · intro j hj
        cases hhj : h j with
        | absent => exact absurd hhj hj
        | present v =>
          have hgj := hgf₂ j v hhj
          have hgne : g (τ₂ j) ≠ .absent := by rw [hgj]; intro h'; cases h'
          rw [hr₁ (τ₂ j) hgne, hr₂ j hj]
      · intro k v hfk
        exact hfg₂ (σ₁ k) v (hfg₁ k v hfk)
      · intro j v hhj
        exact hgf₁ (τ₂ j) v (hgf₂ j v hhj)

def toEmb {a b : PNode K} (e : SlotIso a b) : SlotEmb a b := by
  cases e with
  | bot => exact .bot .bot
  | @node f g σ τ hl _ hfg _ =>
    refine .node σ ?_ fun k v hfk => ⟨v, hfg k v hfk, PartialOrder.rel_refl⟩
    intro k₁ k₂ hk₁ hk₂ heq
    have := congrArg τ heq
    rw [hl k₁ hk₁, hl k₂ hk₂] at this
    exact this

end SlotIso

-- Helper: iterated function application & finite-orbit cycle lemma
private def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

private theorem iter_mem {α : Type} {l : List α} {f : α → α}
    (hclosed : ∀ x ∈ l, f x ∈ l) : ∀ n {x}, x ∈ l → iter f n x ∈ l
  | 0, _, hx => hx
  | n + 1, _, hx => hclosed _ (iter_mem hclosed n hx)

/-- Pigeonhole on finite orbit: an injection `f` preserving a `Nodup` list `l` makes every `x ∈ l` periodic! -/
private theorem finite_orbit_cycle {α : Type} [DecidableEq α] {l : List α} (f : α → α)
    (hclosed : ∀ x ∈ l, f x ∈ l)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    {x : α} (hx : x ∈ l) :
    ∃ d, 0 < d ∧ iter f d x = x := by
  have hcoll : ∃ i j : Fin (l.length + 1), i ≠ j ∧ iter f i.val x = iter f j.val x := by
    apply Classical.byContradiction
    intro hnone
    have hinjFin : ∀ i ∈ finList (l.length + 1), ∀ j ∈ finList (l.length + 1),
        iter f i.val x = iter f j.val x → i = j := by
      intro i _ j _ heq
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨i, j, hne, heq⟩
    have hle := nodup_inj_length_le (nodup_finList (l.length + 1)) (fun i : Fin (l.length + 1) => iter f i.val x)
      (fun i _ => iter_mem hclosed i.val hx) hinjFin
    rw [finList_length] at hle
    omega
  obtain ⟨i, j, hne, heq⟩ := hcoll
  -- WLOG `i.val < j.val` (symmetric if `j.val < i.val`).
  have cancel : ∀ a b, a < b → iter f a x = iter f b x → ∃ d, 0 < d ∧ iter f d x = x := by
    intro a
    induction a with
    | zero =>
      intro b hlt heq'
      exact ⟨b, hlt, heq'.symm⟩
    | succ a' ih =>
      intro b hlt heq'
      cases b with
      | zero => omega
      | succ b' =>
        have hstep : iter f a' x = iter f b' x :=
          hinj _ (iter_mem hclosed a' hx) _ (iter_mem hclosed b' hx) heq'
        exact ih b' (Nat.lt_of_succ_lt_succ hlt) hstep
  by_cases hlt : i.val < j.val
  · exact cancel i.val j.val hlt heq
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact cancel j.val i.val hgt heq.symm

/-- **Finite Antisymmetry up to Isomorphism (`finPNode_emb_antisymm_iso`):**
    If two FINITE `FinPNode K`s embed into each other via `SlotEmb` (even allowing payload refinement
    `v ⊑ w`), then finite pigeonhole + finite-orbit antisymmetry of `FosOrder.Le` forces an
    EXACT witnessed isomorphism `SlotIso` with equal payloads! -/
theorem finPNode_emb_antisymm_iso {K : Type} [DecidableEq K] (a b : FinPNode K)
    (hab : EmbLe a.1 b.1) (hba : EmbLe b.1 a.1) : Nonempty (SlotIso a.1 b.1) := by
  classical
  rcases a with ⟨pa, hfa⟩
  rcases b with ⟨pb, hfb⟩
  rcases hab with ⟨eab⟩
  rcases hba with ⟨eba⟩
  cases eab with
  | bot _ =>
    cases eba with
    | bot _ => exact ⟨.bot⟩
  | @node f g σ hinjσ hpresσ =>
    cases eba with
    | @node _ _ τ hinjτ hpresτ =>
      cases hfa with | node ksA hdomA _ =>
      cases hfb with | node ksB hdomB _ =>
      let isActiveF (k : K) : Bool := match f k with | .absent => false | .present _ => true
      let isActiveG (j : K) : Bool := match g j with | .absent => false | .present _ => true
      let domA : List K := (dedup ksA).filter isActiveF
      let domB : List K := (dedup ksB).filter isActiveG
      have mem_domA : ∀ k, k ∈ domA ↔ f k ≠ .absent := by
        intro k
        simp only [domA, List.mem_filter, mem_dedup, isActiveF]
        constructor
        · intro ⟨_, hact⟩ hf
          rw [hf] at hact; cases hact
        · intro hne
          refine ⟨hdomA k hne, ?_⟩
          cases hfk : f k with
          | absent => exact absurd hfk hne
          | present _ => rfl
      have mem_domB : ∀ j, j ∈ domB ↔ g j ≠ .absent := by
        intro j
        simp only [domB, List.mem_filter, mem_dedup, isActiveG]
        constructor
        · intro ⟨_, hact⟩ hg
          rw [hg] at hact; cases hact
        · intro hne
          refine ⟨hdomB j hne, ?_⟩
          cases hgj : g j with
          | absent => exact absurd hgj hne
          | present _ => rfl
      have nodup_filter : ∀ {l : List K} (p : K → Bool), Nodup l → Nodup (l.filter p) := by
        intro l p hn
        induction hn with
        | nil => exact .nil
        | @cons x tl hnot _ ih =>
          simp only [List.filter_cons]
          cases p x
          · exact ih
          · exact .cons (fun h => hnot (List.mem_filter.mp h).1) ih
      have hnA : Nodup domA := nodup_filter isActiveF (nodup_dedup ksA)
      have hnB : Nodup domB := nodup_filter isActiveG (nodup_dedup ksB)
      have hσ_mem : ∀ k ∈ domA, σ k ∈ domB := by
        intro k hk
        have hne := (mem_domA k).mp hk
        cases hfk : f k with
        | absent => exact absurd hfk hne
        | present v =>
          obtain ⟨w, hgw, _⟩ := hpresσ k v hfk
          exact (mem_domB (σ k)).mpr (by rw [hgw]; intro h; cases h)
      have hτ_mem : ∀ j ∈ domB, τ j ∈ domA := by
        intro j hj
        have hne := (mem_domB j).mp hj
        cases hgj : g j with
        | absent => exact absurd hgj hne
        | present w =>
          obtain ⟨v, hfv, _⟩ := hpresτ j w hgj
          exact (mem_domA (τ j)).mpr (by rw [hfv]; intro h; cases h)
      have hσ_inj : ∀ k₁ ∈ domA, ∀ k₂ ∈ domA, σ k₁ = σ k₂ → k₁ = k₂ :=
        fun k₁ h1 k₂ h2 heq => hinjσ k₁ k₂ ((mem_domA k₁).mp h1) ((mem_domA k₂).mp h2) heq
      have hτ_inj : ∀ j₁ ∈ domB, ∀ j₂ ∈ domB, τ j₁ = τ j₂ → j₁ = j₂ :=
        fun j₁ h1 j₂ h2 heq => hinjτ j₁ j₂ ((mem_domB j₁).mp h1) ((mem_domB j₂).mp h2) heq
      -- Pigeonhole gives `domA.length = domB.length`, so `σ` is surjective onto `domB`!
      have hleAB : domA.length ≤ domB.length := nodup_inj_length_le hnA σ hσ_mem hσ_inj
      have hleBA : domB.length ≤ domA.length := nodup_inj_length_le hnB τ hτ_mem hτ_inj
      have hlenEq : domA.length = domB.length := Nat.le_antisymm hleAB hleBA
      have hσ_surj : ∀ j ∈ domB, ∃ k ∈ domA, σ k = j :=
        nodup_inj_surj_of_eq_len hnA hnB hlenEq σ hσ_mem hσ_inj
      -- Define exact inverse `σInv` of `σ` on `domB`.
      let σInv (j : K) : K :=
        if hj : j ∈ domB then Classical.choose (hσ_surj j hj) else j
      have hσInv_mem : ∀ j (hj : j ∈ domB), σInv j ∈ domA := fun j hj => by
        dsimp only [σInv]; simp only [hj, dite_true]; exact (Classical.choose_spec (hσ_surj j hj)).1
      have hσ_right : ∀ j, g j ≠ .absent → σ (σInv j) = j := fun j hj => by
        have hjb := (mem_domB j).mpr hj
        dsimp only [σInv]; simp only [hjb, dite_true]
        exact (Classical.choose_spec (hσ_surj j hjb)).2
      have hσ_left : ∀ k, f k ≠ .absent → σInv (σ k) = k := fun k hk => by
        have hka := (mem_domA k).mpr hk
        have hσkb := hσ_mem k hka
        exact hσ_inj (σInv (σ k)) (hσInv_mem (σ k) hσkb) k hka
          (hσ_right (σ k) ((mem_domB (σ k)).mp hσkb))
      -- Orbit monotonicity along `π := τ ∘ σ` collapses every `v ⊑ w` to EXACT equality `v = w`!
      let π (k : K) : K := τ (σ k)
      have hπ_closed : ∀ k ∈ domA, π k ∈ domA := fun k hk => hτ_mem (σ k) (hσ_mem k hk)
      have hπ_inj : ∀ k₁ ∈ domA, ∀ k₂ ∈ domA, π k₁ = π k₂ → k₁ = k₂ :=
        fun k₁ h1 k₂ h2 heq => hσ_inj k₁ h1 k₂ h2 (hτ_inj _ (hσ_mem k₁ h1) _ (hσ_mem k₂ h2) heq)
      have hπ_step_le : ∀ k v, f k = .present v → ∃ u, f (π k) = .present u ∧ v ⊑ u := by
        intro k v hfk
        obtain ⟨w, hgw, hvw⟩ := hpresσ k v hfk
        obtain ⟨u, hfu, hwu⟩ := hpresτ (σ k) w hgw
        exact ⟨u, hfu, PartialOrder.rel_trans hvw hwu⟩
      have hπ_iter_le : ∀ m k v, f k = .present v →
          ∃ u, f (iter π m k) = .present u ∧ v ⊑ u := by
        intro m
        induction m with
        | zero => intro k v hfk; exact ⟨v, hfk, PartialOrder.rel_refl⟩
        | succ m' ih =>
          intro k v hfk
          obtain ⟨u₁, hu₁, hvu₁⟩ := ih k v hfk
          obtain ⟨u₂, hu₂, hu₁u₂⟩ := hπ_step_le (iter π m' k) u₁ hu₁
          exact ⟨u₂, hu₂, PartialOrder.rel_trans hvu₁ hu₁u₂⟩
      have hfg_eq : ∀ k v, f k = .present v → g (σ k) = .present v := by
        intro k v hfk
        obtain ⟨w, hgw, hvw⟩ := hpresσ k v hfk
        obtain ⟨u, hfu, hwu⟩ := hpresτ (σ k) w hgw
        have hka : k ∈ domA := (mem_domA k).mpr (by rw [hfk]; intro h; cases h)
        obtain ⟨d, hdpos, hcyc⟩ := finite_orbit_cycle π hπ_closed hπ_inj hka
        cases d with
        | zero => omega
        | succ d' =>
          have hcyc' : iter π d' (π k) = k := by
            -- `iter π (d' + 1) k = iter π d' (π k)`
            have hshift : ∀ m x, iter π (m + 1) x = iter π m (π x) := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ r ihr => intro x; exact congrArg π (ihr x)
            rw [← hshift d' k]
            exact hcyc
          obtain ⟨v', hfv', huv'⟩ := hπ_iter_le d' (π k) u hfu
          rw [hcyc', hfk] at hfv'
          cases hfv'
          have hwv : w ⊑ v := PartialOrder.rel_trans hwu huv'
          have hveqw : v = w := PartialOrder.rel_antisymm hvw hwv
          rw [hveqw]; exact hgw
      have hgf_eq : ∀ j w, g j = .present w → f (σInv j) = .present w := by
        intro j w hgj
        have hjne : g j ≠ .absent := by rw [hgj]; intro h; cases h
        have hmem := hσInv_mem j ((mem_domB j).mpr hjne)
        have hne := (mem_domA (σInv j)).mp hmem
        cases hfv : f (σInv j) with
        | absent => exact absurd hfv hne
        | present v =>
          have hgv := hfg_eq (σInv j) v hfv
          rw [hσ_right j hjne, hgj] at hgv
          cases hgv
          rfl
      exact ⟨.node σ σInv hσ_left hσ_right hfg_eq hgf_eq⟩

/-- Setoid on `FinPNode K` given by witnessed key-reindexing isomorphism `SlotIso`. -/
def slotIsoSetoid (K : Type) : Setoid (FinPNode K) where
  r a b := Nonempty (SlotIso a.1 b.1)
  iseqv :=
    { refl := fun a => ⟨SlotIso.refl a.1⟩
      symm := fun ⟨e⟩ => ⟨SlotIso.symm e⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨SlotIso.trans e₁ e₂⟩ }

/-- Quotient of finite partial nodes by key-reindexing isomorphism `SlotIso`. -/
abbrev FinPNodeQuot (K : Type) := Quotient (slotIsoSetoid K)

/-- `EmbLe` respects `SlotIso` and descends to a genuine `Lean.Order.PartialOrder` on `FinPNodeQuot K`! -/
def quotEmbLe {K : Type} : FinPNodeQuot K → FinPNodeQuot K → Prop :=
  Quotient.lift₂ (fun a b => EmbLe a.1 b.1) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ =>
    propext
      ⟨fun h => embLe_trans (embLe_trans ⟨e₁.symm.toEmb⟩ h) ⟨e₂.toEmb⟩,
       fun h => embLe_trans (embLe_trans ⟨e₁.toEmb⟩ h) ⟨e₂.symm.toEmb⟩⟩

instance {K : Type} [DecidableEq K] : PartialOrder (FinPNodeQuot K) where
  rel := quotEmbLe
  rel_refl {q} := Quotient.inductionOn q fun a => embLe_refl a.1
  rel_trans {q₁ q₂ q₃} :=
    Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h1 h2 => embLe_trans h1 h2
  rel_antisymm {q₁ q₂} :=
    Quotient.inductionOn₂ q₁ q₂ fun a b h1 h2 =>
      Quotient.sound (finPNode_emb_antisymm_iso a b h1 h2)

/-- Carry is monotone in the quotient `PartialOrder (FinPNodeQuot BitPath)`! -/
theorem carryNode_quot_mono {m n : Nat} (h : m ≤ n) (A : FinPNode BitPath) :
    (Quotient.mk (slotIsoSetoid BitPath) (carryNode m A) : FinPNodeQuot BitPath) ⊑
    Quotient.mk (slotIsoSetoid BitPath) (carryNode n A) :=
  ⟨carryNode_emb_mono h A⟩

/-- **Infinite Counterexample:** Without `Finite`, mutual `SlotEmb` does NOT imply `SlotIso`!
    `infAllZero` (`n ↦ 0`) and `infBotZero` (`0 ↦ ⊥, n+1 ↦ 0`) mutually embed via shifting,
    yet cannot be isomorphic because `⊥ ≠ 0`. -/
def infAllZero : PNode Nat := .node (fun _ => .present PNode.zero)

def infBotZero : PNode Nat :=
  .node (fun n => match n with | 0 => .present .bot | _ + 1 => .present PNode.zero)

theorem infPNode_emb_not_iso :
    EmbLe infAllZero infBotZero ∧ EmbLe infBotZero infAllZero ∧ ¬ Nonempty (SlotIso infAllZero infBotZero) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `infAllZero ↪ infBotZero` via `n ↦ n + 1`
    exact ⟨.node (· + 1) (fun _ _ _ _ h => Nat.succ.inj h) fun _ v hv => by
      cases hv; exact ⟨PNode.zero, rfl, PartialOrder.rel_refl⟩⟩
  · -- `infBotZero ↪ infAllZero` via `id` (`bot ⊑ zero` at `0`, `zero ⊑ zero` at `n + 1`)
    exact ⟨.node id (fun _ _ _ _ h => h) fun k v hv => by
      cases k
      · cases hv; exact ⟨PNode.zero, rfl, PNode.bot_le PNode.zero⟩
      · cases hv; exact ⟨PNode.zero, rfl, PartialOrder.rel_refl⟩⟩
  · rintro ⟨iso⟩
    cases iso with
    | node _ τ _ _ _ hgf =>
      have h0 : (fun _ : Nat => PSlot.present PNode.zero) (τ 0) = .present .bot :=
        hgf 0 .bot rfl
      cases h0

-- ============================================================================
-- 5. EXACT SEPARATION OF `2A` (COPRODUCT), `A²` (PRODUCT), AND `Δ(A)` (DIAGONAL)
-- ============================================================================

/-- Two distinguishable alternatives `2A = ∑_{i : W_2} A` (carry/coproduct multiplicity). -/
abbrev TwoA (A : Type) := WAddr 2 × A

/-- Two independently supplied values `A² = ∏_{i : W_2} A` (Cartesian product). -/
abbrev SqA (A : Type) := WAddr 2 → A

/-- Two copies of the SAME value `Δ(A) = { f : W_2 → A // f is constant }` (diagonal sharing). -/
def DiagA (A : Type) : Type := { f : WAddr 2 → A // ∀ p q, f p = f q }

private def w2False : WAddr 2 := ⟨[false], by decide⟩
private def w2True  : WAddr 2 := ⟨[true],  by decide⟩

/-- Explicit isomorphism `WAddr 2 ≃ Bool`. -/
def wAddr2EquivBool : Equiv (WAddr 2) Bool where
  toFun
    | ⟨[false], _⟩ => false
    | ⟨[true],  _⟩ => true
    | ⟨[], h⟩ => by simp at h
    | ⟨_ :: _ :: tl, h⟩ => by
        have hle := testBit_true_le 2 _ h
        simp only [List.length_cons] at hle
        cases tl with
        | nil => exact absurd h (by simp; decide)
        | cons _ _ => simp only [List.length_cons] at hle; omega
  invFun
    | false => w2False
    | true  => w2True
  left_inv
    | ⟨[false], _⟩ => rfl
    | ⟨[true],  _⟩ => rfl
    | ⟨[], h⟩ => by simp at h
    | ⟨_ :: _ :: tl, h⟩ => by
        have hle := testBit_true_le 2 _ h
        simp only [List.length_cons] at hle
        cases tl with
        | nil => exact absurd h (by simp; decide)
        | cons _ _ => simp only [List.length_cons] at hle; omega
  right_inv
    | false => rfl
    | true  => rfl

/-- `|2A| = 2 · |A|`: explicit bijection `TwoA (Fin n) ≃ Fin (2 * n)`. -/
def twoA_equiv_fin (n : Nat) : Equiv (TwoA (Fin n)) (Fin (2 * n)) where
  toFun := fun (p, a) =>
    if wAddr2EquivBool.toFun p then
      ⟨n + a.val, by have := a.isLt; omega⟩
    else
      ⟨a.val, by have := a.isLt; omega⟩
  invFun := fun i =>
    if h : i.val < n then
      (wAddr2EquivBool.invFun false, ⟨i.val, h⟩)
    else
      (wAddr2EquivBool.invFun true, ⟨i.val - n, by have := i.isLt; omega⟩)
  left_inv := fun (p, a) => by
    dsimp only
    by_cases hb : wAddr2EquivBool.toFun p = true
    · have hnot : ¬ (n + a.val < n) := by omega
      simp only [hb, ite_true, hnot, dite_false]
      have hp : wAddr2EquivBool.invFun true = p := by
        rw [← hb]; exact wAddr2EquivBool.left_inv p
      exact Prod.ext hp (Fin.ext (by dsimp only; omega))
    · have hbf : wAddr2EquivBool.toFun p = false := by
        cases h : wAddr2EquivBool.toFun p
        · rfl
        · exact absurd h hb
      have hlt : a.val < n := a.isLt
      simp only [hbf, Bool.false_eq_true, ite_false, hlt, dite_true]
      have hp : wAddr2EquivBool.invFun false = p := by
        rw [← hbf]; exact wAddr2EquivBool.left_inv p
      exact Prod.ext hp (Fin.ext rfl)
  right_inv := fun i => by
    dsimp only
    by_cases h : i.val < n
    · simp only [h, dite_true, wAddr2EquivBool.right_inv]
      exact Fin.ext rfl
    · simp only [h, dite_false, wAddr2EquivBool.right_inv, ite_true]
      apply Fin.ext
      dsimp only
      have := i.isLt
      omega

/-- `|A²| = |A| · |A|`: explicit bijection `SqA (Fin n) ≃ Fin (n * n)`. -/
def sqA_equiv_fin (n : Nat) : Equiv (SqA (Fin n)) (Fin (n * n)) where
  toFun f :=
    let a := f w2False
    let b := f w2True
    ⟨a.val * n + b.val, by
      have ha := a.isLt
      have hb := b.isLt
      have h1 : a.val * n + n ≤ n * n := by
        have : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      omega⟩
  invFun i := fun p =>
    if wAddr2EquivBool.toFun p then
      ⟨i.val % n, Nat.mod_lt _ (by
        cases n with
        | zero => exact Fin.elim0 i
        | succ _ => exact Nat.zero_lt_succ _)⟩
    else
      ⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩
  left_inv f := by
    funext p
    have hnpos : 0 < n := by
      have := (f w2False).isLt; omega
    cases hb : wAddr2EquivBool.toFun p with
    | false =>
      have hp : p = w2False := by
        have := wAddr2EquivBool.left_inv p; rw [hb] at this; exact this.symm
      subst hp
      apply Fin.ext
      dsimp only
      have hdiv : ((f w2False).val * n + (f w2True).val) / n = (f w2False).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hnpos, Nat.div_eq_of_lt (f w2True).isLt, Nat.add_zero]
      exact hdiv
    | true =>
      have hp : p = w2True := by
        have := wAddr2EquivBool.left_inv p; rw [hb] at this; exact this.symm
      subst hp
      simp only [ite_true]
      apply Fin.ext
      dsimp only
      have hmod : ((f w2False).val * n + (f w2True).val) % n = (f w2True).val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f w2True).isLt]
      exact hmod
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hfalse : wAddr2EquivBool.toFun w2False = false := rfl
    have htrue  : wAddr2EquivBool.toFun w2True  = true  := rfl
    simp only [hfalse, htrue, ite_true]
    have hdm := Nat.div_add_mod i.val n
    rw [Nat.mul_comm]
    exact hdm

/-- `|Δ(A)| = |A|`: explicit bijection `DiagA A ≃ A`. -/
def diagA_equiv (A : Type) : Equiv (DiagA A) A where
  toFun d := d.1 w2False
  invFun a := ⟨fun _ => a, fun _ _ => rfl⟩
  left_inv d := Subtype.ext (funext fun p => (d.2 p w2False).symm)
  right_inv _ := rfl

/-- Exact cardinality separation for `|A| = 3`: `|2A| = 6`, `|A²| = 9`, `|Δ(A)| = 3`. -/
theorem twoA_ne_sqA_3 : ¬ Nonempty (Equiv (TwoA (Fin 3)) (SqA (Fin 3))) := by
  rintro ⟨e⟩
  have h := fin_equiv_eq (((twoA_equiv_fin 3).symm.trans e).trans (sqA_equiv_fin 3))
  omega

theorem twoA_ne_diagA_3 : ¬ Nonempty (Equiv (TwoA (Fin 3)) (DiagA (Fin 3))) := by
  rintro ⟨e⟩
  have h := fin_equiv_eq (((twoA_equiv_fin 3).symm.trans e).trans (diagA_equiv (Fin 3)))
  omega

theorem sqA_ne_diagA_3 : ¬ Nonempty (Equiv (SqA (Fin 3)) (DiagA (Fin 3))) := by
  rintro ⟨e⟩
  have h := fin_equiv_eq (((sqA_equiv_fin 3).symm.trans e).trans (diagA_equiv (Fin 3)))
  omega

/-- Diagonal embedding `Δ(A) ↪ A²` is injective, and strictly non-surjective for `|A| = 3`. -/
def diagToSq {A : Type} (d : DiagA A) : SqA A := d.1

theorem diagToSq_inj {A : Type} {d₁ d₂ : DiagA A} (h : diagToSq d₁ = diagToSq d₂) : d₁ = d₂ :=
  Subtype.ext h

theorem diagToSq_not_surj_3 : ¬ ∀ f : SqA (Fin 3), ∃ d : DiagA (Fin 3), diagToSq d = f := by
  intro hsurj
  let diffPair : SqA (Fin 3) := fun p => if wAddr2EquivBool.toFun p then ⟨1, by decide⟩ else ⟨0, by decide⟩
  obtain ⟨d, hd⟩ := hsurj diffPair
  have heq : diffPair w2False = diffPair w2True := by
    rw [← hd]; exact d.2 w2False w2True
  have hval := congrArg Fin.val heq
  simp [diffPair, wAddr2EquivBool, w2False, w2True] at hval

end FosCarry
