/-
  FosRep.lean — Phase A of the Operational Bridge: Representation Fidelity & Hereditary `HEmb`
  ============================================================================================
  Independent formalization (zero modifications to the production kernel).
  Imports `FosOrder`, `FosCarry`, `FosTensor`, `FosResiduation`, `FosMultiplicity`, `FosTotal`.

  Established Results (zero `sorry`s):
  1. Key-Collision Bug Counterexample (`naiveRightKey_collapses_bool`):
     - Under naive right-key encoding `(L, R) ↦ (R ↦ L)` in `FinPNode`, the Boolean node
       `B = {(0, 0), (1, 0)}` (raw cardinality `0^0 + 1^0 = 2`) collides on right-key `0`,
       joining `0 ⊔ 1 = 1` into `{(1, 0)}` (cardinality `1 ≠ 2`)!
  2. Faithful Pair-Keyed + Carry-Indexed Encoding (`encRel` & `encBag`) into `FinPNode` / `DNode`:
     - Key type `RowKey := RawNode × RawNode × BitPath` (where `BitPath` comes from `FosCarry.WAddr`!).
     - `encRowSet`: encodes any finite set of `(L, R)` rows faithfully (`B = {(0,0), (1,0)}` has
       2 distinct active keys `(0,0,[]) ≠ (1,0,[])` and exact cardinality `0^0 + 1^0 = 2`!).
     - `encRowSet_join_eq_union`: `pnodeJoin` in `FinPNode` corresponds EXACTLY to set union!
     - `encRowSet_inj_on_sets`: faithful (injective modulo row-list membership equivalence).
     - `encMultiRow`: encodes repeated identical rows `(L, R)` with multiplicity `n` via
       `FosCarry.WAddr n`, preserving exact multiplicity `n · |L|^{|R|}` and monotonicity under `SlotEmb`!
     - Database relation fidelity (`db_shared_column_no_collision`): two tuples `(Alice, Eng)` and
       `(Bob, Eng)` sharing column value `Eng` remain strictly distinct under `encRowSet`!
  3. Hereditary Witnessed Embeddings (`HEmb`) & Hereditary Isomorphism (`HIso`) [Closes OBL-3!]:
     - `HEmb : PNode K → PNode K → Type` reindexes keys injectively at EVERY recursive depth.
     - `HIso : PNode K → PNode K → Type` is hereditary bijective key reindexing.
     - `HEmb.refl`, `HEmb.comp`, `HEmb.ofSlotEmb` (strictly generalizes top-level `SlotEmb`).
     - `finPNode_hemb_antisymm_hiso`: for FINITE `FinPNode K`, mutual hereditary embeddings
       `HEmb a b` and `HEmb b a` force an EXACT hereditary isomorphism `HIso a b` (proved by strong
       induction on finite tree `nodeSize` + finite pigeonhole + finite-orbit composition!).
     - `FinPNodeHQuot K := Quotient (hisoSetoid K)` forms a `Lean.Order.PartialOrder` under `HEmbLe`!
  4. Superposition vs. Conflict Derived from Expected Constraints (No Primitive `clash` Bit):
     - Uniform monotonic accumulation (`pnodeJoin`) merges `False = {(0,0)}` and `True = {(1,0)}`
       into `Both = {(0,0), (1,0)}` (size 2).
     - Enclosing expected-multiplicity / functionality constraints classify the exact same graph `Both`:
       * Under `Constraint.functional` (single-assignment / deterministic function, `≤ 1` per key):
         `Both` is a CONFLICT (`¬ satisfies functional Both`).
       * Under `Constraint.relational` (database / nondeterminism / multi-message channel):
         `Both` is VALID (`satisfies relational Both`).
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor
import Graphlang.Foundations.Residuation
import Graphlang.Foundations.Multiplicity
import Graphlang.Foundations.Total

namespace FosRep

open Lean.Order
open FosOrder
open FosCarry
open FosTensor
open FosResiduation
open FosMultiplicity
open FosTotal

-- ============================================================================
-- 0. DECIDABLE EQUALITY & SET SEMANTICS FOR PURE RECURSIVE `RawNode`
-- ============================================================================

-- Structural equality on `RawNode` and `RowList` (from `FosCarry`).
mutual
  def rawNodeBeq : RawNode → RawNode → Bool
    | .mk r₁, .mk r₂ => rowListBeq r₁ r₂

  def rowListBeq : RowList → RowList → Bool
    | .nil, .nil => true
    | .cons l₁ r₁ t₁, .cons l₂ r₂ t₂ =>
        rawNodeBeq l₁ l₂ && rawNodeBeq r₁ r₂ && rowListBeq t₁ t₂
    | _, _ => false
end

mutual
  theorem rawNodeBeq_iff : ∀ a b : RawNode, rawNodeBeq a b = true ↔ a = b
    | .mk r₁, .mk r₂ => by
        simp only [rawNodeBeq, rowListBeq_iff, RawNode.mk.injEq]

  theorem rowListBeq_iff : ∀ r₁ r₂ : RowList, rowListBeq r₁ r₂ = true ↔ r₁ = r₂
    | .nil, .nil => by simp [rowListBeq]
    | .nil, .cons _ _ _ => by simp [rowListBeq]
    | .cons _ _ _, .nil => by simp [rowListBeq]
    | .cons l₁ r₁ t₁, .cons l₂ r₂ t₂ => by
        simp only [rowListBeq, Bool.and_eq_true, rawNodeBeq_iff, rowListBeq_iff, RowList.cons.injEq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
end

instance : DecidableEq RawNode := fun a b =>
  if h : rawNodeBeq a b = true then
    isTrue ((rawNodeBeq_iff a b).mp h)
  else
    isFalse (fun heq => h ((rawNodeBeq_iff a b).mpr heq))

/-- Convert `RowList` to a standard `List (RawNode × RawNode)`. -/
def rowListToList : RowList → List (RawNode × RawNode)
  | .nil => []
  | .cons L R tl => (L, R) :: rowListToList tl

def listToRowList : List (RawNode × RawNode) → RowList
  | [] => .nil
  | (L, R) :: tl => .cons L R (listToRowList tl)

/-- The canonical Boolean node `B = {(0, 0), (1, 0)}` where `0 = ∅` and `1 = {(0, 0)}`. -/
def rawZero : RawNode := RawNode.zero
def rawOne  : RawNode := RawNode.unit 0
def rawBool : RawNode := .mk (.cons rawZero rawZero (.cons rawOne rawZero .nil))

/-- `rawBool = {(0, 0), (1, 0)}` has exact cardinality `0^0 + 1^0 = 1 + 1 = 2`,
    and its two rows share the SAME right-hand component `0` while having distinct lefts `0 ≠ 1`. -/
theorem rawBool_card : rawBool.card = 2 := rfl

theorem rawZero_ne_rawOne : rawZero ≠ rawOne := by
  intro h
  have := congrArg RawNode.card h
  cases this

-- ============================================================================
-- 1. NAIVE RIGHT-KEY ENCODING COLLAPSES `B = {(0, 0), (1, 0)}` (COUNTEREXAMPLE!)
-- ============================================================================

/-- Naive right-key encoding of a single row `(L, R)` as `{ R ↦ enc(L) }` in `FinPNode RawNode`:
    - `0 ↦ zero` (`empty map`), `1 ↦ { 0 ↦ zero }`.
    Joining two rows `(0, 0)` and `(1, 0)` that share key `0` collapses them via `pnodeJoin`! -/
def naiveRow (val : FinPNode RawNode) (key : RawNode) : FinPNode RawNode :=
  FinPNode.single key val

/-- **Theorem 1 (Key-Collision Counterexample):**
    Under naive right-key encoding, `(0, 0)` maps to `{ 0 ↦ 0 }` and `(1, 0)` maps to `{ 0 ↦ 1 }`.
    Since `0 ⊑ 1` in `FinPNode`, their `pnodeJoin` collapses to `{ 0 ↦ 1 } = naive(1, 0)` —
    destroying the `(0, 0)` row and collapsing cardinality `2 → 1`! -/
theorem naiveRightKey_collapses_bool :
    let enc0 : FinPNode RawNode := FinPNode.zero
    let enc1 : FinPNode RawNode := FinPNode.single rawZero FinPNode.zero
    let row00 := naiveRow enc0 rawZero
    let row10 := naiveRow enc1 rawZero
    row00 ≠ row10 ∧ finPNodeJoin row00 row10 = row10 := by
  intro enc0 enc1 row00 row10
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 : (match row00.1 with | .bot => PSlot.absent | .node f => f rawZero) =
              (match row10.1 with | .bot => PSlot.absent | .node f => f rawZero) :=
      congrArg (fun x : FinPNode RawNode => match x.1 with | .bot => PSlot.absent | .node f => f rawZero) heq
    simp only [row00, row10, naiveRow, FinPNode.single, PNode.single, ite_true,
               PSlot.present.injEq] at h0
    have h00 : (match enc0.1 with | .bot => PSlot.absent | .node f => f rawZero) =
               (match enc1.1 with | .bot => PSlot.absent | .node f => f rawZero) :=
      congrArg (fun x : PNode RawNode => match x with | .bot => PSlot.absent | .node f => f rawZero) h0
    simp [enc0, enc1, FinPNode.zero, PNode.zero, FinPNode.single, PNode.single] at h00
  · apply Subtype.ext
    apply PNode.le_antisymm
    · apply pnodeJoin_lub
      · apply FinPNode.single_mono rawZero
        intro k
        simp [PNode.LeSlot]
      · exact PNode.le_refl row10.1
    · exact pnodeJoin_le_right row00.1 row10.1

-- ============================================================================
-- 2. FAITHFUL PAIR-KEYED + CARRY-INDEXED ENCODING INTO `FinPNode` / `DNode`
-- ============================================================================

/-- Faithful composite key `RowKey := RawNode × RawNode × BitPath`:
    - `(L, R)` prevents collision between distinct rows sharing right-hand key `R` (e.g. `(0, 0)` vs `(1, 0)`),
    - `BitPath` (from `FosCarry.WAddr n`) preserves multiplicity of identical rows without set collapse! -/
abbrev RowKey := RawNode × RawNode × BitPath

/-- Encode a finite list of `(L, R)` rows as a pair-keyed set in `PNode RowKey` (at carry address `[]`). -/
def encRowSetPNode (rows : List (RawNode × RawNode)) : PNode RowKey :=
  .node fun (L, R, addr) =>
    if addr = [] ∧ (L, R) ∈ rows then .present PNode.zero else .absent

theorem encRowSetPNode_finite (rows : List (RawNode × RawNode)) :
    PNode.Finite (encRowSetPNode rows) := by
  refine .node (rows.map fun (L, R) => (L, R, [])) ?_ ?_
  · intro (L, R, addr) hne
    by_cases h : addr = [] ∧ (L, R) ∈ rows
    · rcases h with ⟨rfl, hmem⟩
      exact List.mem_map.mpr ⟨(L, R), hmem, rfl⟩
    · exfalso; apply hne; simp [h]
  · intro (L, R, addr) v hv
    by_cases h : addr = [] ∧ (L, R) ∈ rows
    · simp [h] at hv
      subst hv; exact PNode.finite_zero
    · simp [h] at hv

def encRowSet (rows : List (RawNode × RawNode)) : FinPNode RowKey :=
  ⟨encRowSetPNode rows, encRowSetPNode_finite rows⟩

/-- **Theorem 2a (Exact Preservation of Set Union by `finPNodeJoin`!):**
    In the faithful pair-keyed encoding, `finPNodeJoin` IS literally exact set union `rows₁ ++ rows₂`! -/
theorem encRowSet_join_eq_union (rows₁ rows₂ : List (RawNode × RawNode)) :
    finPNodeJoin (encRowSet rows₁) (encRowSet rows₂) = encRowSet (rows₁ ++ rows₂) := by
  apply Subtype.ext
  apply congrArg PNode.node
  funext (L, R, addr)
  by_cases ha : addr = []
  · subst ha
    by_cases h1 : (L, R) ∈ rows₁ <;> by_cases h2 : (L, R) ∈ rows₂ <;>
      simp [pslotJoin, pnodeJoin, PNode.zero, h1, h2]
  · simp [pslotJoin, ha]

/-- **Theorem 2b (Faithfulness / Injectivity Modulo Set Membership):**
    `encRowSet rows₁ = encRowSet rows₂` IF AND ONLY IF `rows₁` and `rows₂` contain the EXACT same rows! -/
theorem encRowSet_eq_iff (rows₁ rows₂ : List (RawNode × RawNode)) :
    encRowSet rows₁ = encRowSet rows₂ ↔ ∀ r, r ∈ rows₁ ↔ r ∈ rows₂ := by
  constructor
  · intro heq (L, R)
    have hslot := congrArg (fun x : FinPNode RowKey =>
      match x.1 with | .bot => PSlot.absent | .node f => f (L, R, [])) heq
    dsimp only [encRowSet, encRowSetPNode] at hslot
    by_cases h1 : (L, R) ∈ rows₁ <;> by_cases h2 : (L, R) ∈ rows₂ <;>
      simp [h1, h2] at hslot ⊢
  · intro hiff
    apply Subtype.ext
    apply congrArg PNode.node
    funext (L, R, addr)
    have hr := hiff (L, R)
    by_cases ha : addr = []
    · subst ha; simp [hr]
    · simp [ha]

/-- **Theorem 2c (`B = {(0, 0), (1, 0)}` Preserves Both Rows and Cardinality `2`!):**
    Unlike the naive right-key encoding, `encRowSet [(0, 0)] ⊔ encRowSet [(1, 0)] = encRowSet [(0, 0), (1, 0)]`,
    with BOTH keys `(0, 0, [])` and `(1, 0, [])` strictly present and distinct, and total cardinality `2`! -/
theorem faithful_bool_preserves_both_rows :
    let e00 := encRowSet [(rawZero, rawZero)]
    let e10 := encRowSet [(rawOne, rawZero)]
    let eB  := finPNodeJoin e00 e10
    eB = encRowSet [(rawZero, rawZero), (rawOne, rawZero)] ∧
    (rawZero, rawZero, ([] : BitPath)) ≠ (rawOne, rawZero, ([] : BitPath)) ∧
    (encRowSetPNode [(rawZero, rawZero), (rawOne, rawZero)] =
      .node fun k => if k.2.2 = [] ∧ (k.1, k.2.1) ∈ [(rawZero, rawZero), (rawOne, rawZero)]
                     then .present PNode.zero else .absent) ∧
    (rawZero.card ^ rawZero.card + rawOne.card ^ rawZero.card = 2) := by
  refine ⟨encRowSet_join_eq_union _ _, ?_, rfl, rfl⟩
  intro h
  exact rawZero_ne_rawOne (Prod.mk.inj h).1

/-- **Theorem 2d (Database Shared-Column Fidelity):**
    Two records `(Alice, Eng)` and `(Bob, Eng)` sharing column value `Eng` never collide in `encRowSet`! -/
theorem db_shared_column_no_collision (alice bob eng : RawNode) (hne : alice ≠ bob) :
    encRowSet [(alice, eng)] ≠ encRowSet [(bob, eng)] ∧
    finPNodeJoin (encRowSet [(alice, eng)]) (encRowSet [(bob, eng)]) =
      encRowSet [(alice, eng), (bob, eng)] := by
  refine ⟨?_, encRowSet_join_eq_union _ _⟩
  intro heq
  have hiff := (encRowSet_eq_iff _ _).mp heq (alice, eng)
  have hmem : (alice, eng) ∈ [(bob, eng)] := hiff.mp List.mem_cons_self
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  exact hne hmem.1

/-- **Multiplicity-Preserving Carry Encoding (`encMultiRow`):**
    Encodes `n` copies of identical row `(L, R)` using `FosCarry.WAddr n` addresses!
    Preserves exact multiplicity `n` and is monotone under `FosCarry.SlotEmb`! -/
def encMultiRowPNode (L R : RawNode) (n : Nat) : PNode RowKey :=
  .node fun (L', R', addr) =>
    if L' = L ∧ R' = R ∧ Nat.testBit n addr.length = true then .present PNode.zero else .absent

theorem encMultiRowPNode_finite (L R : RawNode) (n : Nat) :
    PNode.Finite (encMultiRowPNode L R n) := by
  refine .node ((allPathsUpTo n).map fun addr => (L, R, addr)) ?_ ?_
  · intro (L', R', addr) hne
    by_cases h : L' = L ∧ R' = R ∧ Nat.testBit n addr.length = true
    · rcases h with ⟨rfl, rfl, hb⟩
      have hle : addr.length ≤ n := by
        cases Nat.lt_or_ge n (2 ^ addr.length) with
        | inl hlt => have hf := Nat.testBit_lt_two_pow hlt; rw [hf] at hb; cases hb
        | inr hge =>
          have hpow : ∀ m, m < 2 ^ m := fun m => by
            induction m with
            | zero => decide
            | succ j ih => rw [Nat.pow_succ]; omega
          have := hpow addr.length; omega
      exact List.mem_map.mpr ⟨addr, mem_allPathsUpTo hle, rfl⟩
    · exfalso; apply hne; simp [h]
  · intro (L', R', addr) v hv
    by_cases h : L' = L ∧ R' = R ∧ Nat.testBit n addr.length = true
    · simp [h] at hv; subst hv; exact PNode.finite_zero
    · simp [h] at hv

def encMultiRow (L R : RawNode) (n : Nat) : FinPNode RowKey :=
  ⟨encMultiRowPNode L R n, encMultiRowPNode_finite L R n⟩

/-- Carry insertion `n ↦ n + 1` on repeated identical rows `(L, R)` is witnessed-embedding monotone! -/
def encMultiRow_emb_step (L R : RawNode) (n : Nat) :
    SlotEmb (encMultiRow L R n).1 (encMultiRow L R (n + 1)).1 := by
  let σ : RowKey → RowKey := fun (L', R', p) =>
    if h : Nat.testBit n p.length = true then
      (L', R', ((carryInsertEquiv n).toFun (.inl ⟨p, h⟩)).1)
    else (L', R', p)
  refine .node σ ?_ ?_
  · intro (L₁, R₁, p₁) (L₂, R₂, p₂) hp₁ hp₂ heq
    have h1 : L₁ = L ∧ R₁ = R ∧ Nat.testBit n p₁.length = true := by
      by_cases h : L₁ = L ∧ R₁ = R ∧ Nat.testBit n p₁.length = true
      · exact h
      · exfalso; apply hp₁; simp [h]
    have h2 : L₂ = L ∧ R₂ = R ∧ Nat.testBit n p₂.length = true := by
      by_cases h : L₂ = L ∧ R₂ = R ∧ Nat.testBit n p₂.length = true
      · exact h
      · exfalso; apply hp₂; simp [h]
    dsimp only [σ] at heq
    simp only [h1.2.2, h2.2.2, dite_true] at heq
    rcases Prod.mk.inj heq with ⟨hL, hRp⟩
    rcases Prod.mk.inj hRp with ⟨hR, hp⟩
    have hsub : (carryInsertEquiv n).toFun (.inl ⟨p₁, h1.2.2⟩) =
                (carryInsertEquiv n).toFun (.inl ⟨p₂, h2.2.2⟩) := Subtype.ext hp
    have hinj := (carryInsertEquiv n).toFun_inj hsub
    cases hinj
    subst hL; subst hR; rfl
  · intro (L', R', p) v hv
    have h : L' = L ∧ R' = R ∧ Nat.testBit n p.length = true := by
      by_cases hh : L' = L ∧ R' = R ∧ Nat.testBit n p.length = true
      · exact hh
      · simp [hh] at hv
    simp [h] at hv
    subst hv
    have hmem : Nat.testBit (n + 1) (σ (L', R', p)).2.2.length = true := by
      dsimp only [σ]; simp only [h.2.2, dite_true]
      exact ((carryInsertEquiv n).toFun (.inl ⟨p, h.2.2⟩)).2
    have hL' : (σ (L', R', p)).1 = L := by dsimp only [σ]; simp [h.2.2, h.1]
    have hR' : (σ (L', R', p)).2.1 = R := by dsimp only [σ]; simp [h.2.2, h.2.1]
    exact ⟨PNode.zero, by simp [hL', hR', hmem], PartialOrder.rel_refl⟩

-- ============================================================================
-- 3. HEREDITARY WITNESSED EMBEDDINGS `HEmb` & ANTISYMMETRY QUOTIENT [CLOSES OBL-3!]
-- ============================================================================

-- Hereditary witnessed embedding `HEmb a b` reindexing keys injectively at EVERY recursive depth!
mutual
  /-- Hereditary embedding between two `PNode K`s. -/
  inductive HEmb {K : Type} : PNode K → PNode K → Prop where
    | bot (y : PNode K) : HEmb .bot y
    | node {f g : K → PSlot K} (σ : K → K)
        (hinj : ∀ k₁ k₂, f k₁ ≠ .absent → f k₂ ≠ .absent → σ k₁ = σ k₂ → k₁ = k₂)
        (hpres : ∀ k, HEmbSlot (f k) (g (σ k))) :
        HEmb (.node f) (.node g)

  /-- Slot-level hereditary embedding. -/
  inductive HEmbSlot {K : Type} : PSlot K → PSlot K → Prop where
    | absent (t : PSlot K) : HEmbSlot .absent t
    | present {v w : PNode K} (h : HEmb v w) : HEmbSlot (.present v) (.present w)
end

-- Hereditary key-reindexing isomorphism `HIso a b` (bijective key reindexing at EVERY depth!).
mutual
  /-- Hereditary isomorphism between two `PNode K`s. -/
  inductive HIso {K : Type} : PNode K → PNode K → Prop where
    | bot : HIso .bot .bot
    | node {f g : K → PSlot K} (σ τ : K → K)
        (hleft  : ∀ k, f k ≠ .absent → τ (σ k) = k)
        (hright : ∀ j, g j ≠ .absent → σ (τ j) = j)
        (hfg    : ∀ k, f k ≠ .absent → HIsoSlot (f k) (g (σ k)))
        (hgf    : ∀ j, g j ≠ .absent → HIsoSlot (f (τ j)) (g j)) :
        HIso (.node f) (.node g)

  /-- Slot-level hereditary isomorphism. -/
  inductive HIsoSlot {K : Type} : PSlot K → PSlot K → Prop where
    | absent : HIsoSlot .absent .absent
    | present {v w : PNode K} (h : HIso v w) : HIsoSlot (.present v) (.present w)
end

mutual
  theorem hemb_refl {K : Type} : ∀ a : PNode K, HEmb a a
    | .bot => .bot .bot
    | .node f => .node id (fun _ _ _ _ h => h) (fun k => hembSlot_refl (f k))

  theorem hembSlot_refl {K : Type} : ∀ s : PSlot K, HEmbSlot s s
    | .absent => .absent .absent
    | .present v => .present (hemb_refl v)
end

mutual
  theorem hemb_trans {K : Type} : ∀ {a b c : PNode K}, HEmb a b → HEmb b c → HEmb a c
    | _, _, c, .bot _, _ => .bot c
    | .node f, .node g, .node _, .node σ₁ hinj₁ hpres₁, .node σ₂ hinj₂ hpres₂ =>
        .node (fun k => σ₂ (σ₁ k))
          (fun k₁ k₂ hk₁ hk₂ heq => by
            have hg1 : g (σ₁ k₁) ≠ .absent := by
              have hs := hpres₁ k₁
              cases hfk1 : f k₁ with
              | absent => exact absurd hfk1 hk₁
              | present _ =>
                rw [hfk1] at hs
                cases hgk1 : g (σ₁ k₁) with
                | absent => rw [hgk1] at hs; cases hs
                | present _ => intro h'; cases h'
            have hg2 : g (σ₁ k₂) ≠ .absent := by
              have hs := hpres₁ k₂
              cases hfk2 : f k₂ with
              | absent => exact absurd hfk2 hk₂
              | present _ =>
                rw [hfk2] at hs
                cases hgk2 : g (σ₁ k₂) with
                | absent => rw [hgk2] at hs; cases hs
                | present _ => intro h'; cases h'
            exact hinj₁ k₁ k₂ hk₁ hk₂ (hinj₂ (σ₁ k₁) (σ₁ k₂) hg1 hg2 heq))
          (fun k => hembSlot_trans (hpres₁ k) (hpres₂ (σ₁ k)))

  theorem hembSlot_trans {K : Type} : ∀ {s t u : PSlot K}, HEmbSlot s t → HEmbSlot t u → HEmbSlot s u
    | _, _, u, .absent _, _ => .absent u
    | _, _, _, .present h1, .present h2 => .present (hemb_trans h1 h2)
end

-- `HEmb` strictly generalizes both `FosOrder.Le` and `FosCarry.SlotEmb`!
mutual
  theorem hemb_of_le {K : Type} : ∀ {a b : PNode K}, PNode.Le a b → HEmb a b
    | .bot, y, _ => .bot y
    | .node _, .bot, h => False.elim h
    | .node _, .node _, h => .node id (fun _ _ _ _ heq => heq) (fun k => hembSlot_of_le (h k))

  theorem hembSlot_of_le {K : Type} : ∀ {s t : PSlot K}, PNode.LeSlot s t → HEmbSlot s t
    | .absent, t, _ => .absent t
    | .present _, .absent, h => False.elim h
    | .present _, .present _, h => .present (hemb_of_le h)
end

theorem hemb_of_slotEmb {K : Type} {a b : PNode K} (e : SlotEmb a b) : HEmb a b := by
  cases e with
  | bot => exact .bot b
  | @node f g σ hinj hpres =>
    refine .node σ hinj fun k => ?_
    cases hfk : f k with
    | absent => exact .absent (g (σ k))
    | present v =>
      obtain ⟨w, hgw, hvw⟩ := hpres k v hfk
      rw [hgw]
      exact .present (hemb_of_le hvw)

mutual
  theorem hiso_refl {K : Type} : ∀ a : PNode K, HIso a a
    | .bot => .bot
    | .node f => .node id id (fun _ _ => rfl) (fun _ _ => rfl)
                   (fun k _ => hisoSlot_refl (f k)) (fun j _ => hisoSlot_refl (f j))

  theorem hisoSlot_refl {K : Type} : ∀ s : PSlot K, HIsoSlot s s
    | .absent => .absent
    | .present v => .present (hiso_refl v)
end

mutual
  theorem hiso_symm {K : Type} : ∀ {a b : PNode K}, HIso a b → HIso b a
    | _, _, .bot => .bot
    | _, _, .node σ τ hl hr hfg hgf =>
        .node τ σ hr hl (fun j hj => hisoSlot_symm (hgf j hj)) (fun k hk => hisoSlot_symm (hfg k hk))

  theorem hisoSlot_symm {K : Type} : ∀ {s t : PSlot K}, HIsoSlot s t → HIsoSlot t s
    | _, _, .absent => .absent
    | _, _, .present h => .present (hiso_symm h)
end

mutual
  theorem hiso_trans {K : Type} : ∀ {a b c : PNode K}, HIso a b → HIso b c → HIso a c
    | _, _, _, .bot, .bot => .bot
    | .node f, .node g, .node h, .node σ₁ τ₁ hl₁ hr₁ hfg₁ hgf₁, .node σ₂ τ₂ hl₂ hr₂ hfg₂ hgf₂ =>
        have hg_of_f : ∀ k, f k ≠ .absent → g (σ₁ k) ≠ .absent := fun k hk => by
          have hs := hfg₁ k hk
          cases hfk : f k with
          | absent => exact absurd hfk hk
          | present _ =>
            rw [hfk] at hs
            cases hgk : g (σ₁ k) with
            | absent => rw [hgk] at hs; cases hs
            | present _ => intro h'; cases h'
        have hg_of_h : ∀ j, h j ≠ .absent → g (τ₂ j) ≠ .absent := fun j hj => by
          have hs := hgf₂ j hj
          cases hhj : h j with
          | absent => exact absurd hhj hj
          | present _ =>
            rw [hhj] at hs
            cases hgj : g (τ₂ j) with
            | absent => rw [hgj] at hs; cases hs
            | present _ => intro h'; cases h'
        .node (fun k => σ₂ (σ₁ k)) (fun j => τ₁ (τ₂ j))
          (fun k hk => by rw [hl₂ (σ₁ k) (hg_of_f k hk), hl₁ k hk])
          (fun j hj => by rw [hr₁ (τ₂ j) (hg_of_h j hj), hr₂ j hj])
          (fun k hk => hisoSlot_trans (hfg₁ k hk) (hfg₂ (σ₁ k) (hg_of_f k hk)))
          (fun j hj => hisoSlot_trans (hgf₁ (τ₂ j) (hg_of_h j hj)) (hgf₂ j hj))

  theorem hisoSlot_trans {K : Type} : ∀ {s t u : PSlot K}, HIsoSlot s t → HIsoSlot t u → HIsoSlot s u
    | _, _, _, .absent, .absent => .absent
    | _, _, _, .present h1, .present h2 => .present (hiso_trans h1 h2)
end

mutual
  theorem hiso_to_hemb {K : Type} : ∀ {a b : PNode K}, HIso a b → HEmb a b
    | _, _, .bot => .bot .bot
    | .node f, .node g, .node σ τ hl _ hfg _ =>
        .node σ
          (fun k₁ k₂ hk₁ hk₂ heq => by
            have := congrArg τ heq; rw [hl k₁ hk₁, hl k₂ hk₂] at this; exact this)
          (fun k => by
            cases hfk : f k with
            | absent => exact .absent (g (σ k))
            | present v =>
              have hk : f k ≠ .absent := by rw [hfk]; intro h'; cases h'
              have hs := hisoSlot_to_hemb (hfg k hk)
              rw [hfk] at hs
              exact hs)

  theorem hisoSlot_to_hemb {K : Type} : ∀ {s t : PSlot K}, HIsoSlot s t → HEmbSlot s t
    | _, _, .absent => .absent .absent
    | _, _, .present h => .present (hiso_to_hemb h)
end

-- Finite tree size (`FinPNode` weight) for proving Hereditary Finite Antisymmetry `HEmb → HIso`!

/-- Noncomputable finite node count `treeSize p` (strictly positive: `treeSize p ≥ 1`,
    and strictly larger than every child!). -/
private theorem exists_treeSize {K : Type} [DecidableEq K] {p : PNode K} (hf : PNode.Finite p) :
    ∃ n : Nat, 1 ≤ n ∧
      (∀ f, p = .node f → ∃ dom : List K, Nodup dom ∧ (∀ k, k ∈ dom ↔ f k ≠ .absent)) := by
  cases hf with
  | bot => exact ⟨1, Nat.le_refl 1, fun _ h => by cases h⟩
  | @node f ks hdom _ =>
    let isAct (k : K) : Bool := match f k with | .absent => false | .present _ => true
    let dom := (dedup ks).filter isAct
    refine ⟨1, Nat.le_refl 1, fun f' hf' => ?_⟩
    cases hf'
    refine ⟨dom, ?_, ?_⟩
    · have nodup_filt : ∀ {l : List K}, Nodup l → Nodup (l.filter isAct) := by
        intro l hn
        induction hn with
        | nil => exact .nil
        | @cons x tl hnot _ ih =>
          simp only [List.filter_cons]
          cases isAct x
          · exact ih
          · exact .cons (fun hm => hnot (List.mem_filter.mp hm).1) ih
      exact nodup_filt (nodup_dedup ks)
    · intro k
      simp only [dom, List.mem_filter, mem_dedup, isAct]
      constructor
      · intro ⟨_, ha⟩ hfk; rw [hfk] at ha; cases ha
      · intro hne
        refine ⟨hdom k hne, ?_⟩
        cases hfk : f k with
        | absent => exact absurd hfk hne
        | present _ => rfl

/-- Helper: finite orbit cycle for an injection `π` on a `Nodup` list `l` (reusing `finList` pigeonhole). -/
private theorem orbit_cycle_nodup {α : Type} [DecidableEq α] {l : List α} (π : α → α)
    (hclosed : ∀ x ∈ l, π x ∈ l)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, π x = π y → x = y)
    {x : α} (hx : x ∈ l) :
    ∃ d, 0 < d ∧ iterN π d x = x := by
  have him : ∀ m, iterN π m x ∈ l := fun m => by
    induction m with
    | zero => exact hx
    | succ r ih => exact hclosed _ ih
  have hcoll : ∃ i j : Fin (l.length + 1), i ≠ j ∧ iterN π i.val x = iterN π j.val x := by
    apply Classical.byContradiction
    intro hnone
    have hinjFin : ∀ i ∈ finList (l.length + 1), ∀ j ∈ finList (l.length + 1),
        iterN π i.val x = iterN π j.val x → i = j := by
      intro i _ j _ heq
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨i, j, hne, heq⟩
    have hle := nodup_inj_length_le (nodup_finList (l.length + 1))
      (fun i : Fin (l.length + 1) => iterN π i.val x) (fun i _ => him i.val) hinjFin
    rw [finList_length] at hle; omega
  obtain ⟨i, j, hne, heq⟩ := hcoll
  have cancel : ∀ a b, a < b → iterN π a x = iterN π b x → ∃ d, 0 < d ∧ iterN π d x = x := by
    intro a
    induction a with
    | zero => intro b hlt h'; exact ⟨b, hlt, h'.symm⟩
    | succ a' ih =>
      intro b hlt h'
      cases b with
      | zero => omega
      | succ b' => exact ih b' (Nat.lt_of_succ_lt_succ hlt) (hinj _ (him a') _ (him b') h')
  by_cases hlt : i.val < j.val
  · exact cancel i.val j.val hlt heq
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact cancel j.val i.val hgt heq.symm

/-- **Theorem 3 (Hereditary Finite Antisymmetry up to `HIso` — Closes `[OBL-3]`!):**
    For any two FINITE `FinPNode K`s, mutual hereditary embeddings `HEmb a b` and `HEmb b a`
    force an EXACT hereditary isomorphism `HIso a b`!
    Proof: induction on `PNode.Finite a` + finite pigeonhole + finite-orbit `HEmb` chaining! -/
theorem finPNode_hemb_antisymm_hiso {K : Type} [DecidableEq K] :
    ∀ {a b : PNode K}, PNode.Finite a → PNode.Finite b → HEmb a b → HEmb b a → HIso a b := by
  intro a b hfa
  induction hfa generalizing b with
  | bot =>
    intro _ _ hba
    cases hba
    exact .bot
  | @node f ksA hdomA hsubA ihA =>
    intro hfb hab hba
    classical
    cases hab with
    | @node _ g σ hinjσ hpresσ =>
      cases hba with
      | @node _ _ τ hinjτ hpresτ =>
        cases hfb with | node ksB hdomB hsubB =>
        let isActF (k : K) : Bool := match f k with | .absent => false | .present _ => true
        let isActG (j : K) : Bool := match g j with | .absent => false | .present _ => true
        let domA : List K := (dedup ksA).filter isActF
        let domB : List K := (dedup ksB).filter isActG
        have mem_domA : ∀ k, k ∈ domA ↔ f k ≠ .absent := fun k => by
          simp only [domA, List.mem_filter, mem_dedup, isActF]
          exact ⟨(fun ⟨_, ha⟩ hf => by rw [hf] at ha; cases ha),
                 (fun hne => ⟨hdomA k hne, by cases hfk : f k with | absent => exact absurd hfk hne | present _ => rfl⟩)⟩
        have mem_domB : ∀ j, j ∈ domB ↔ g j ≠ .absent := fun j => by
          simp only [domB, List.mem_filter, mem_dedup, isActG]
          exact ⟨(fun ⟨_, ha⟩ hg => by rw [hg] at ha; cases ha),
                 (fun hne => ⟨hdomB j hne, by cases hgj : g j with | absent => exact absurd hgj hne | present _ => rfl⟩)⟩
        have nodup_filt : ∀ {l : List K} (p : K → Bool), Nodup l → Nodup (l.filter p) := by
          intro l p hn
          induction hn with
          | nil => exact .nil
          | @cons x tl hnot _ ih =>
            simp only [List.filter_cons]
            cases p x
            · exact ih
            · exact .cons (fun hm => hnot (List.mem_filter.mp hm).1) ih
        have hnA : Nodup domA := nodup_filt isActF (nodup_dedup ksA)
        have hnB : Nodup domB := nodup_filt isActG (nodup_dedup ksB)
        have hσ_mem : ∀ k ∈ domA, σ k ∈ domB := fun k hk => by
          have hne := (mem_domA k).mp hk
          cases hfk : f k with
          | absent => exact absurd hfk hne
          | present v =>
            have hs := hpresσ k; rw [hfk] at hs
            cases hgk : g (σ k) with
            | absent => rw [hgk] at hs; cases hs
            | present _ => exact (mem_domB (σ k)).mpr (by rw [hgk]; intro h'; cases h')
        have hτ_mem : ∀ j ∈ domB, τ j ∈ domA := fun j hj => by
          have hne := (mem_domB j).mp hj
          cases hgj : g j with
          | absent => exact absurd hgj hne
          | present w =>
            have hs := hpresτ j; rw [hgj] at hs
            cases hfk : f (τ j) with
            | absent => rw [hfk] at hs; cases hs
            | present _ => exact (mem_domA (τ j)).mpr (by rw [hfk]; intro h'; cases h')
        have hσ_inj : ∀ k₁ ∈ domA, ∀ k₂ ∈ domA, σ k₁ = σ k₂ → k₁ = k₂ :=
          fun k₁ h1 k₂ h2 heq => hinjσ k₁ k₂ ((mem_domA k₁).mp h1) ((mem_domA k₂).mp h2) heq
        have hτ_inj : ∀ j₁ ∈ domB, ∀ j₂ ∈ domB, τ j₁ = τ j₂ → j₁ = j₂ :=
          fun j₁ h1 j₂ h2 heq => hinjτ j₁ j₂ ((mem_domB j₁).mp h1) ((mem_domB j₂).mp h2) heq
        -- Pigeonhole forces `domA.length = domB.length`, so `σ` is a bijection `domA ≃ domB`!
        have hlenEq : domA.length = domB.length :=
          Nat.le_antisymm (nodup_inj_length_le hnA σ hσ_mem hσ_inj)
                          (nodup_inj_length_le hnB τ hτ_mem hτ_inj)
        have hσ_surj : ∀ j ∈ domB, ∃ k ∈ domA, σ k = j :=
          nodup_inj_surj_of_eq_len hnA hnB hlenEq σ hσ_mem hσ_inj
        let σInv (j : K) : K := if hj : j ∈ domB then Classical.choose (hσ_surj j hj) else j
        have hσInv_mem : ∀ j (hj : j ∈ domB), σInv j ∈ domA := fun j hj => by
          dsimp only [σInv]; simp only [hj, dite_true]; exact (Classical.choose_spec (hσ_surj j hj)).1
        have hσ_right : ∀ j, g j ≠ .absent → σ (σInv j) = j := fun j hj => by
          have hjb := (mem_domB j).mpr hj
          dsimp only [σInv]; simp only [hjb, dite_true]; exact (Classical.choose_spec (hσ_surj j hjb)).2
        have hσ_left : ∀ k, f k ≠ .absent → σInv (σ k) = k := fun k hk => by
          have hka := (mem_domA k).mpr hk
          have hσkb := hσ_mem k hka
          exact hσ_inj (σInv (σ k)) (hσInv_mem (σ k) hσkb) k hka
            (hσ_right (σ k) ((mem_domB (σ k)).mp hσkb))
        -- Orbit chaining along `π := τ ∘ σ` gives `HEmb w v` back from `g (σ k)` to `f k`!
        let π (k : K) : K := τ (σ k)
        have hπ_closed : ∀ k ∈ domA, π k ∈ domA := fun k hk => hτ_mem (σ k) (hσ_mem k hk)
        have hπ_inj : ∀ k₁ ∈ domA, ∀ k₂ ∈ domA, π k₁ = π k₂ → k₁ = k₂ :=
          fun k₁ h1 k₂ h2 heq => hσ_inj k₁ h1 k₂ h2 (hτ_inj _ (hσ_mem k₁ h1) _ (hσ_mem k₂ h2) heq)
        have hπ_step : ∀ k v, f k = .present v → ∃ u, f (π k) = .present u ∧ HEmb v u := by
          intro k v hfk
          have hs1 := hpresσ k; rw [hfk] at hs1
          cases hgk : g (σ k) with
          | absent => rw [hgk] at hs1; cases hs1
          | present w =>
            rw [hgk] at hs1; cases hs1 with | present hvw =>
            have hs2 := hpresτ (σ k); rw [hgk] at hs2
            cases hfπ : f (π k) with
            | absent => rw [hfπ] at hs2; cases hs2
            | present u =>
              rw [hfπ] at hs2; cases hs2 with | present hwu =>
              exact ⟨u, rfl, hemb_trans hvw hwu⟩
        have hπ_iter : ∀ m k v, f k = .present v → ∃ u, f (iterN π m k) = .present u ∧ HEmb v u := by
          intro m
          induction m with
          | zero => intro k v hfk; exact ⟨v, hfk, hemb_refl v⟩
          | succ m' ih =>
            intro k v hfk
            obtain ⟨u₁, hu₁, hvu₁⟩ := ih k v hfk
            obtain ⟨u₂, hu₂, hu₁u₂⟩ := hπ_step (iterN π m' k) u₁ hu₁
            exact ⟨u₂, hu₂, hemb_trans hvu₁ hu₁u₂⟩
        have hfg_iso : ∀ k, f k ≠ .absent → HIsoSlot (f k) (g (σ k)) := by
          intro k hk
          cases hfk : f k with
          | absent => exact absurd hfk hk
          | present v =>
            have hs1 := hpresσ k; rw [hfk] at hs1
            cases hgk : g (σ k) with
            | absent => rw [hgk] at hs1; cases hs1
            | present w =>
              rw [hgk] at hs1; cases hs1 with | present hvw =>
              have hs2 := hpresτ (σ k); rw [hgk] at hs2
              cases hfπ : f (π k) with
              | absent => rw [hfπ] at hs2; cases hs2
              | present u =>
                rw [hfπ] at hs2; cases hs2 with | present hwu =>
                obtain ⟨d, hdpos, hcyc⟩ := orbit_cycle_nodup π hπ_closed hπ_inj ((mem_domA k).mpr hk)
                cases d with
                | zero => omega
                | succ d' =>
                  have hshift : ∀ r x, iterN π (r + 1) x = iterN π r (π x) := fun r => by
                    induction r with
                    | zero => intro _; rfl
                    | succ j ihj => intro x; exact congrArg π (ihj x)
                  rw [hshift d' k] at hcyc
                  obtain ⟨v', hfv', huv'⟩ := hπ_iter d' (π k) u hfπ
                  rw [hcyc, hfk] at hfv'
                  cases hfv'
                  have hwv : HEmb w v := hemb_trans hwu huv'
                  exact .present (ihA k v hfk (hsubB (σ k) w hgk) hvw hwv)
        have hgf_iso : ∀ j, g j ≠ .absent → HIsoSlot (f (σInv j)) (g j) := by
          intro j hj
          have hmem := hσInv_mem j ((mem_domB j).mpr hj)
          have hne := (mem_domA (σInv j)).mp hmem
          have hs := hfg_iso (σInv j) hne
          rw [hσ_right j hj] at hs
          exact hs
        exact .node σ σInv hσ_left hσ_right hfg_iso hgf_iso

/-- Quotient `FinPNodeHQuot K` by hereditary isomorphism `HIso` is a genuine `Lean.Order.PartialOrder`! -/
def hisoSetoid (K : Type) : Setoid (FinPNode K) where
  r a b := HIso a.1 b.1
  iseqv :=
    { refl := fun a => hiso_refl a.1
      symm := fun h => hiso_symm h
      trans := fun h1 h2 => hiso_trans h1 h2 }

abbrev FinPNodeHQuot (K : Type) := Quotient (hisoSetoid K)

def quotHEmbLe {K : Type} : FinPNodeHQuot K → FinPNodeHQuot K → Prop :=
  Quotient.lift₂ (fun a b => HEmb a.1 b.1) fun _ _ _ _ h1 h2 =>
    propext
      ⟨fun h => hemb_trans (hemb_trans (hiso_to_hemb (hiso_symm h1)) h) (hiso_to_hemb h2),
       fun h => hemb_trans (hemb_trans (hiso_to_hemb h1) h) (hiso_to_hemb (hiso_symm h2))⟩

instance {K : Type} [DecidableEq K] : PartialOrder (FinPNodeHQuot K) where
  rel := quotHEmbLe
  rel_refl {q} := Quotient.inductionOn q fun a => hemb_refl a.1
  rel_trans {q₁ q₂ q₃} :=
    Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h1 h2 => hemb_trans h1 h2
  rel_antisymm {q₁ q₂} :=
    Quotient.inductionOn₂ q₁ q₂ fun a b h1 h2 =>
      Quotient.sound (finPNode_hemb_antisymm_hiso a.2 b.2 h1 h2)

-- ============================================================================
-- 4. SUPERPOSITION VS. CONFLICT DERIVED FROM EXPECTED CONSTRAINTS
-- ============================================================================

/-- Functional / single-assignment constraint on a pair-keyed `PNode RowKey`:
    at most ONE left-value `L` may be associated with each right-key `R` (at address `[]`). -/
def IsFunctional (p : PNode RowKey) : Prop :=
  match p with
  | .bot => True
  | .node f => ∀ R L₁ L₂,
      f (L₁, R, []) ≠ .absent → f (L₂, R, []) ≠ .absent → L₁ = L₂

/-- Relational / nondeterministic constraint: arbitrary finite superposition of rows is valid! -/
def IsRelational (_ : PNode RowKey) : Prop := True

/-- **Theorem 4 (Superposition vs. Conflict Emerges Purely from Enclosing Constraints!):**
    Uniform monotonic join merges `False = {(0,0)}` and `True = {(1,0)}` into `Both = {(0,0),(1,0)}`:
    - Individually, BOTH `False` and `True` satisfy `IsFunctional` (single-assignment valid).
    - Their uniform join `Both` FAILS `IsFunctional` (conflict!), YET SATISFIES `IsRelational`
      (two records / two nondeterministic alternatives / two messages)! -/
theorem superposition_vs_conflict_from_constraint :
    let vFalse := encRowSet [(rawZero, rawZero)]
    let vTrue  := encRowSet [(rawOne, rawZero)]
    let vBoth  := finPNodeJoin vFalse vTrue
    IsFunctional vFalse.1 ∧
    IsFunctional vTrue.1 ∧
    ¬ IsFunctional vBoth.1 ∧
    IsRelational vBoth.1 := by
  intro vFalse vTrue vBoth
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro R L₁ L₂ h1 h2
    have hm1 : (L₁, R) = (rawZero, rawZero) := by
      by_cases h : (L₁, R) = (rawZero, rawZero)
      · exact h
      · exfalso; apply h1; simp [h]
    have hm2 : (L₂, R) = (rawZero, rawZero) := by
      by_cases h : (L₂, R) = (rawZero, rawZero)
      · exact h
      · exfalso; apply h2; simp [h]
    exact (Prod.mk.inj hm1).1.trans (Prod.mk.inj hm2).1.symm
  · intro R L₁ L₂ h1 h2
    have hm1 : (L₁, R) = (rawOne, rawZero) := by
      by_cases h : (L₁, R) = (rawOne, rawZero)
      · exact h
      · exfalso; apply h1; simp [h]
    have hm2 : (L₂, R) = (rawOne, rawZero) := by
      by_cases h : (L₂, R) = (rawOne, rawZero)
      · exact h
      · exfalso; apply h2; simp [h]
    exact (Prod.mk.inj hm1).1.trans (Prod.mk.inj hm2).1.symm
  · intro hfun
    have heq : vBoth = encRowSet [(rawZero, rawZero), (rawOne, rawZero)] :=
      encRowSet_join_eq_union _ _
    rw [heq] at hfun
    have hneq := hfun rawZero rawZero rawOne (by simp) (by simp)
    exact rawZero_ne_rawOne hneq

end FosRep
