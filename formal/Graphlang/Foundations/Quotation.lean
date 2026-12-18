/-
  FosQuotation.lean — Contextual Quotation, General Data Isolation, &
                      Five-Rule Compositional Sibling-Blindness / Lockstep Boundary
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Investigates two foundational questions on the unmodified 5-rule `HStep` core:

    1. Contextual Quotation vs. Activation & General Data-Isolation Theorem:
       - `data_isolation_empty`: Under `env = rawZero` (pure quotation context `Γ ⊢ d : Data`),
         NO `RawNode` `d` of ANY structural shape (even containing `one`, `chain`, or handlers)
         can take ANY `HStep` (`HStep rawZero d y → False`) or change under `HReach` (`y = d`).
       - `data_isolation_unit`: Under `env = rawOne` (`{(0,0)}`), EVERY `d : RawNode` is strictly
         preserved (`HStep rawOne d y → y = d` and `HReach rawOne d y → y = d`) across ALL 5 rules!
       - `contextual_activation_iff`: The EXACT SAME `d : RawNode` becomes an active workspace
         when placed in an activating scope `RawNode.row d rawOne` (context, not shape/tag,
         governs quotation vs. activation!).

    2. Sibling Blindness Under ARBITRARY 5-Rule Compositions (Exact Separation!):
       - **PART A (1-Step Arbitrary-Depth Rectangularity — NEGATIVE for universal diagonal!):**
         Every `HStep e (RawNode.row a b) z` (of ANY depth!) induces a finite skeleton `RowSkel e`.
         * `hstep_five_rule_crossover`: Any two derivations `HStep e (RawNode.row a₁ b₁) z` and
           `HStep e (RawNode.row a₂ b₂) z` (with `z = rawZero`) sharing the same `RowSkel e`
           cross over to `HStep e (RawNode.row a₁ b₂) rawZero`!
         * `hstep_five_rule_no_universal_diagonal`: Because `RowSkel e` is FINITE (`rowSkelEnum e`),
           NO finite `env : RawNode` can decide `A = B` on infinitely many pairs in a single `HStep`
           of ANY nesting depth!
       - **PART B (Unbounded Multi-Step `HReach` — POSITIVE Surprise via `HStep.chain` Lockstep!):**
         * `hreach_lockstep_decides_nat_eq`: With UNBOUNDED steps `HReach`, a 2-row finite workspace
           `envLockstep` CAN synchronize two tagged unary counters `(L, m)` and `(R, n)` in exact
           lockstep via `HStep.chain`, reaching `rawZero` IF AND ONLY IF `m = n` for ALL `m, n : Nat`!
         * Thus sibling blindness is a strict theorem for arbitrary-depth 1-step `HStep` (and any
           bounded step count `k`), while unbounded `HReach` breaks it ONLY via destructive
           lockstep traversal — still unable to copy or unify arbitrary unknown `RawNode`s!
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor
import Graphlang.Foundations.Residuation
import Graphlang.Foundations.Multiplicity
import Graphlang.Foundations.Total
import Graphlang.Foundations.Rep
import Graphlang.Foundations.Core
import Graphlang.Foundations.Bridge
import Graphlang.Foundations.Apps
import Graphlang.Foundations.Audit
import Graphlang.Foundations.HStep
import Graphlang.Foundations.Resource
import Graphlang.Foundations.SynthProbe

namespace FosQuotation

open FosOrder
open FosCarry
open FosTensor
open FosResiduation
open FosMultiplicity
open FosTotal
open FosRep
open FosCore
open FosBridge
open FosApps
open FosAudit
open FosHStep
open FosResource
open FosSynthProbe

-- ============================================================================
-- 1. CONTEXTUAL QUOTATION, ACTIVATION, & GENERAL DATA-ISOLATION THEOREM
-- ============================================================================

/-- **Theorem 1a (General Data Isolation in Empty Quotation Context `env = rawZero`):**
    No `RawNode` `d` — regardless of its internal shape (even containing `one` or executable rows) —
    can take ANY `HStep` in `rawZero`! -/
theorem data_isolation_empty_step {d y : RawNode} (s : HStep rawZero d y) : False := by
  generalize he : rawZero = env at s
  induction s with
  | hit i _ => subst he; exact Fin.elim0 i
  | id i _ => subst he; exact Fin.elim0 i
  | chain i _ _ _ _ _ => subst he; exact Fin.elim0 i
  | rowLeft _ _ _ ih => exact ih he
  | rowRight _ _ _ ih => exact ih he

theorem data_isolation_empty_reach {d y : RawNode} (r : HReach rawZero d y) : y = d := by
  cases r with
  | refl _ => rfl
  | step s _ => exact False.elim (data_isolation_empty_step s)

/-- Helper: replacing row `k` with its own existing value `(l, r)` leaves `rs` unchanged. -/
private theorem replaceAt_self (rs : List (RawNode × RawNode)) (k : Nat) (hk : k < rs.length) :
    replaceAt rs k rs[k] = rs := by
  induction rs generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [replaceAt, List.getElem_cons_succ]
      exact congrArg (hd :: ·) (ih k' (Nat.lt_of_succ_lt_succ hk))

/-- **Theorem 1b (General Data Isolation in Identity Context `env = rawOne`):**
    Even with `HStep.id`, `HStep.chain`, `HStep.rowLeft`, and `HStep.rowRight` ALL active,
    evaluating ANY `d : RawNode` in `env = rawOne` (`{(0, 0)}`) ALWAYS leaves `d` completely unchanged! -/
theorem data_isolation_unit_step {d y : RawNode} (s : HStep rawOne d y) : y = d := by
  generalize he : rawOne = env at s
  induction s with
  | @hit env x out i hrow =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
    subst hi
    simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hrow
    exact hrow.1.symm.trans hrow.2
  | id _ _ => rfl
  | @chain env head proj x v out i hrow s₁ _ _ _ =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
    subst hi
    simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hrow
    rcases hrow with ⟨_, hproj⟩
    rw [← hproj] at s₁
    exact False.elim (data_isolation_empty_step s₁)
  | @rowLeft env body l r l' k hget _ ih =>
    have hll : l' = l := ih he
    subst hll
    have hrep : replaceAt (nodeRows body) k.val (l', r) = nodeRows body := by
      rw [← hget]; exact replaceAt_self (nodeRows body) k.val k.isLt
    rw [hrep, ofRowList_nodeRows]
  | @rowRight env body l r r' k hget _ ih =>
    have hrr : r' = r := ih he
    subst hrr
    have hrep : replaceAt (nodeRows body) k.val (l, r') = nodeRows body := by
      rw [← hget]; exact replaceAt_self (nodeRows body) k.val k.isLt
    rw [hrep, ofRowList_nodeRows]

theorem data_isolation_unit_reach {d y : RawNode} (r : HReach rawOne d y) : y = d := by
  induction r with
  | refl _ => rfl
  | step s _ ih => exact ih.trans (data_isolation_unit_step s)

/-- **Theorem 1c (Contextual Activation — Same `d : RawNode`, Two Roles Without Reserved Tags!):**
    - In quotation context `env = rawZero` (or `rawOne`), `d` is strictly passive (`y = d`).
    - In activating context `activate d := RawNode.row d rawOne`, `HStep (activate d) x y`
      executes `d` on `x` (`HStep d x y → HStep (activate d) x y`)! -/
def activate (d : RawNode) : RawNode := RawNode.row d rawOne

def contextual_activate {d x y : RawNode} (s : HStep d x y) : HStep (activate d) x y :=
  HStep.chain (env := activate d)
    ⟨0, by simp [activate, RawNode.row, nodeRows, rowListToList]⟩
    (by simp [activate, RawNode.row, nodeRows, rowListToList])
    (HStep.id (env := rawOne) ⟨0, by decide⟩ rfl)
    s

-- ============================================================================
-- 2. PART A: 5-RULE 1-STEP RECTANGULARITY (ARBITRARY DEPTH, ZERO RESTRICTIONS ON `env`!)
-- ============================================================================

-- Well-founded structural size of a `RawNode` (strictly decreases from `e` to every `head`/`proj` in `e`!).
mutual
  def nodeSize : RawNode → Nat
    | .mk rs => rowListSize rs + 1
  def rowListSize : RowList → Nat
    | .nil => 0
    | .cons L R tl => nodeSize L + nodeSize R + rowListSize tl + 1
end

private theorem getElem_size_lt :
    ∀ (rs : RowList) (k : Nat) (hk : k < (rowListToList rs).length),
      nodeSize ((rowListToList rs)[k]'hk).1 < rowListSize rs + 1 ∧
      nodeSize ((rowListToList rs)[k]'hk).2 < rowListSize rs + 1
  | .nil, _, hk => by cases hk
  | .cons L R tl, 0, _ => by
      simp only [rowListToList, List.getElem_cons_zero, rowListSize]
      omega
  | .cons L R tl, k + 1, hk => by
      have hk' : k < (rowListToList tl).length := Nat.lt_of_succ_lt_succ hk
      have ⟨h1, h2⟩ := getElem_size_lt tl k hk'
      simp only [rowListToList, List.getElem_cons_succ, rowListSize]
      omega

theorem nodeRows_elem_size_lt (e : RawNode) (i : Fin (nodeRows e).length) :
    nodeSize ((nodeRows e)[i]).1 < nodeSize e ∧ nodeSize ((nodeRows e)[i]).2 < nodeSize e := by
  rcases e with ⟨rs⟩
  exact getElem_size_lt rs i.val i.isLt

/-- **Finite 1-Step Skeleton `RowSkel e`** capturing the rule structure of ANY `HStep e (RawNode.row a b) z`
    (of arbitrary nesting depth!) WITHOUT recording the input values `a, b`!
    Crucially, `chain` ONLY recurses on strict subnodes `proj` and `head` of `e`, so `RowSkel e`
    is **STRICTLY FINITE** for every finite `e : RawNode`! -/
inductive RowSkel : RawNode → Type where
  | hit      {e : RawNode} (i : Fin (nodeRows e).length) : RowSkel e
  | id       {e : RawNode} (i : Fin (nodeRows e).length) : RowSkel e
  | rowLeft  {e : RawNode} : RowSkel e
  | rowRight {e : RawNode} : RowSkel e
  | chainPP  {e : RawNode} (i : Fin (nodeRows e).length)
      (sk₁ : RowSkel ((nodeRows e)[i]).2) (sk₂ : RowSkel ((nodeRows e)[i]).1) : RowSkel e
  | chainPL  {e : RawNode} (i : Fin (nodeRows e).length)
      (sk₁ : RowSkel ((nodeRows e)[i]).2) (sk₂ : RowSkel ((nodeRows e)[i]).1) : RowSkel e
  | chainL   {e : RawNode} (i : Fin (nodeRows e).length)
      (sk₁ : RowSkel ((nodeRows e)[i]).2) : RowSkel e

/-- Does a `RowSkel e` preserve 1-row shape (`Preserves`) or collapse/fix the output (`Leaves`)? -/
def RowSkel.isPreserving : {e : RawNode} → RowSkel e → Bool
  | _, .hit _ => false
  | _, .id _ => true
  | _, .rowLeft => true
  | _, .rowRight => true
  | _, .chainPP _ _ _ => true
  | _, .chainPL _ _ _ => false
  | _, .chainL _ _ => false

/-- Finite enumeration of ALL inhabitants of `RowSkel e` (proves `RowSkel e` is strictly finite!). -/
def enumRowSkel (e : RawNode) : List (RowSkel e) :=
  let n := (nodeRows e).length
  let hits : List (RowSkel e) := (finList n).map RowSkel.hit
  let ids  : List (RowSkel e) := (finList n).map RowSkel.id
  let chs  : List (RowSkel e) := (finList n).flatMap fun i =>
    have hlt := nodeRows_elem_size_lt e i
    let l1 := enumRowSkel ((nodeRows e)[i]).2
    let l2 := enumRowSkel ((nodeRows e)[i]).1
    let pps := l1.flatMap fun s1 => l2.map fun s2 => RowSkel.chainPP i s1 s2
    let pls := l1.flatMap fun s1 => l2.map fun s2 => RowSkel.chainPL i s1 s2
    let ls  := l1.map fun s1 => RowSkel.chainL i s1
    pps ++ pls ++ ls
  hits ++ ids ++ [RowSkel.rowLeft, RowSkel.rowRight] ++ chs
termination_by nodeSize e
decreasing_by
  · exact hlt.2
  · exact hlt.1

theorem mem_enumRowSkel : ∀ {e : RawNode} (sk : RowSkel e), sk ∈ enumRowSkel e := by
  intro e sk
  induction sk with
  | @hit e i =>
    unfold enumRowSkel
    simp only [List.mem_append]
    left; left; left
    exact List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
  | @id e i =>
    unfold enumRowSkel
    simp only [List.mem_append]
    left; left; right
    exact List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
  | @rowLeft e =>
    unfold enumRowSkel
    simp only [List.mem_append, List.mem_cons]
    left; right; exact .inl trivial
  | @rowRight e =>
    unfold enumRowSkel
    simp only [List.mem_append, List.mem_cons]
    left; right; exact .inr (.inl trivial)
  | @chainPP e i s₁ s₂ ih1 ih2 =>
    unfold enumRowSkel
    simp only [List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨i, mem_finList i, ?_⟩
    simp only [List.mem_append]
    left; left
    rw [List.mem_flatMap]
    exact ⟨s₁, ih1, List.mem_map.mpr ⟨s₂, ih2, rfl⟩⟩
  | @chainPL e i s₁ s₂ ih1 ih2 =>
    unfold enumRowSkel
    simp only [List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨i, mem_finList i, ?_⟩
    simp only [List.mem_append]
    left; right
    rw [List.mem_flatMap]
    exact ⟨s₁, ih1, List.mem_map.mpr ⟨s₂, ih2, rfl⟩⟩
  | @chainL e i s₁ ih1 =>
    unfold enumRowSkel
    simp only [List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨i, mem_finList i, ?_⟩
    simp only [List.mem_append]
    right
    exact List.mem_map.mpr ⟨s₁, ih1, rfl⟩

/-- Every `HStep e (RawNode.row a b) z` satisfies a **rectangular cross-over invariant** indexed
    by a skeleton `sk : RowSkel e`:
    - If `sk.isPreserving = true`, `z = RawNode.row a' b'` and `MatchesSkel e sk a b z` means
      any TWO pairs `(a₁, b₁) ↦ (a₁', b₁')` and `(a₂, b₂) ↦ (a₂', b₂')` with the SAME `sk`
      cross over to `(a₁, b₂) ↦ (a₁', b₂')`!
    - If `sk.isPreserving = false`, any TWO pairs `(a₁, b₁) ↦ z` and `(a₂, b₂) ↦ z` with the SAME
      `sk` cross over to `(a₁, b₂) ↦ z`! -/
inductive HasSkel : {e : RawNode} → RowSkel e → RawNode → RawNode → RawNode → Prop where
  | hit {e a b z : RawNode} (i : Fin (nodeRows e).length)
      (hrow : (nodeRows e)[i] = (z, RawNode.row a b)) :
      HasSkel (.hit i) a b z
  | id {e a b : RawNode} (i : Fin (nodeRows e).length)
      (hunit : (nodeRows e)[i] = (rawZero, rawZero)) :
      HasSkel (.id i) a b (RawNode.row a b)
  | rowLeft {e a b a' : RawNode} (s : HStep e a a') :
      HasSkel (e := e) .rowLeft a b (RawNode.row a' b)
  | rowRight {e a b b' : RawNode} (s : HStep e b b') :
      HasSkel (e := e) .rowRight a b (RawNode.row a b')
  | chainPP {e a b am bm a' b' : RawNode} (i : Fin (nodeRows e).length)
      {sk₁ : RowSkel ((nodeRows e)[i]).2} {sk₂ : RowSkel ((nodeRows e)[i]).1}
      (hp1 : sk₁.isPreserving = true) (hp2 : sk₂.isPreserving = true)
      (h1 : HasSkel sk₁ a b (RawNode.row am bm))
      (h2 : HasSkel sk₂ am bm (RawNode.row a' b')) :
      HasSkel (.chainPP i sk₁ sk₂) a b (RawNode.row a' b')
  | chainPL {e a b am bm z : RawNode} (i : Fin (nodeRows e).length)
      {sk₁ : RowSkel ((nodeRows e)[i]).2} {sk₂ : RowSkel ((nodeRows e)[i]).1}
      (hp1 : sk₁.isPreserving = true) (hp2 : sk₂.isPreserving = false)
      (h1 : HasSkel sk₁ a b (RawNode.row am bm))
      (h2 : HasSkel sk₂ am bm z) :
      HasSkel (.chainPL i sk₁ sk₂) a b z
  | chainL {e a b v z : RawNode} (i : Fin (nodeRows e).length)
      {sk₁ : RowSkel ((nodeRows e)[i]).2}
      (hp1 : sk₁.isPreserving = false)
      (h1 : HasSkel sk₁ a b v)
      (s2 : HStep ((nodeRows e)[i]).1 v z) :
      HasSkel (.chainL i sk₁) a b z

/-- Helper: every `HasSkel` back-compiles to a real `HStep`! -/
theorem hasSkel_sound {e : RawNode} {sk : RowSkel e} {a b z : RawNode}
    (h : HasSkel sk a b z) : Nonempty (HStep e (RawNode.row a b) z) := by
  induction h with
  | hit i hrow => exact ⟨HStep.hit i hrow⟩
  | id i hunit => exact ⟨HStep.id i hunit⟩
  | @rowLeft e a b a' s =>
    exact ⟨HStep.rowLeft (env := e) (body := RawNode.row a b)
      ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl s⟩
  | @rowRight e a b b' s =>
    exact ⟨HStep.rowRight (env := e) (body := RawNode.row a b)
      ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl s⟩
  | chainPP i _ _ _ _ ih1 ih2 =>
    obtain ⟨s1⟩ := ih1; obtain ⟨s2⟩ := ih2
    exact ⟨HStep.chain i rfl s1 s2⟩
  | chainPL i _ _ _ _ ih1 ih2 =>
    obtain ⟨s1⟩ := ih1; obtain ⟨s2⟩ := ih2
    exact ⟨HStep.chain i rfl s1 s2⟩
  | chainL i _ _ s2 ih1 =>
    obtain ⟨s1⟩ := ih1
    exact ⟨HStep.chain i rfl s1 s2⟩

/-- Helper: a preserving `HasSkel` ALWAYS outputs a 1-row node `RawNode.row a' b'`. -/
private theorem hasSkel_preserving_shape {e : RawNode} {sk : RowSkel e} {a b z : RawNode}
    (h : HasSkel sk a b z) (hp : sk.isPreserving = true) :
    ∃ a' b', z = RawNode.row a' b' := by
  cases h with
  | hit => cases hp
  | id => exact ⟨_, _, rfl⟩
  | rowLeft => exact ⟨_, _, rfl⟩
  | rowRight => exact ⟨_, _, rfl⟩
  | chainPP => exact ⟨_, _, rfl⟩
  | chainPL => cases hp
  | chainL => cases hp

/-- Every `HStep e (RawNode.row a b) z` (of ANY depth!) is captured by some `sk : RowSkel e`! -/
theorem hstep_has_skel {e a b z : RawNode} (s : HStep e (RawNode.row a b) z) :
    ∃ sk : RowSkel e, HasSkel sk a b z := by
  generalize hx : RawNode.row a b = x at s
  induction s generalizing a b with
  | hit i hrow => subst hx; exact ⟨.hit i, .hit i hrow⟩
  | id i hunit => subst hx; exact ⟨.id i, .id i hunit⟩
  | @chain env head proj x v out i hrow s₁ s₂ ih1 ih2 =>
    subst hx
    obtain ⟨sk₁, hsk1⟩ := ih1 rfl
    have hproj : ((nodeRows env)[i]).2 = proj := congrArg Prod.snd hrow
    have hhead : ((nodeRows env)[i]).1 = head := congrArg Prod.fst hrow
    cases hp1 : sk₁.isPreserving with
    | false =>
      subst hproj; subst hhead
      exact ⟨.chainL i sk₁, .chainL i hp1 hsk1 s₂⟩
    | true =>
      obtain ⟨am, bm, hv⟩ := hasSkel_preserving_shape hsk1 hp1
      obtain ⟨sk₂, hsk2⟩ := ih2 hv.symm
      cases hp2 : sk₂.isPreserving with
      | true =>
        obtain ⟨a', b', hout⟩ := hasSkel_preserving_shape hsk2 hp2
        subst hproj; subst hhead; subst hv; subst hout
        exact ⟨.chainPP i sk₁ sk₂, .chainPP i hp1 hp2 hsk1 hsk2⟩
      | false =>
        subst hproj; subst hhead; subst hv
        exact ⟨.chainPL i sk₁ sk₂, .chainPL i hp1 hp2 hsk1 hsk2⟩
  | @rowLeft env body l r l' k hget s _ =>
    subst hx
    have hk0 : k = ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ :=
      Fin.ext (by have := k.isLt; simp [RawNode.row, nodeRows, rowListToList] at this; omega)
    subst hk0
    simp [RawNode.row, nodeRows, rowListToList] at hget
    rcases hget with ⟨rfl, rfl⟩
    exact ⟨.rowLeft, .rowLeft s⟩
  | @rowRight env body l r r' k hget s _ =>
    subst hx
    have hk0 : k = ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ :=
      Fin.ext (by have := k.isLt; simp [RawNode.row, nodeRows, rowListToList] at this; omega)
    subst hk0
    simp [RawNode.row, nodeRows, rowListToList] at hget
    rcases hget with ⟨rfl, rfl⟩
    exact ⟨.rowRight, .rowRight s⟩

private theorem rawRow_inj {a₁ b₁ a₂ b₂ : RawNode} (h : RawNode.row a₁ b₁ = RawNode.row a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold RawNode.row at h
  rcases RowList.cons.inj (RawNode.mk.inj h) with ⟨ha, hb, _⟩
  exact ⟨ha, hb⟩

/-- **Theorem 2a (THE 5-RULE CROSS-OVER THEOREM — Arbitrary Nesting Depth!):**
    - For any preserving `sk : RowSkel e`: `(a₁, b₁) ↦ (a₁', b₁')` and `(a₂, b₂) ↦ (a₂', b₂')`
      cross over to `(a₁, b₂) ↦ (a₁', b₂')`!
    - For any non-preserving `sk : RowSkel e`: `(a₁, b₁) ↦ z` and `(a₂, b₂) ↦ z`
      cross over to `(a₁, b₂) ↦ z`! -/
theorem hasSkel_crossover :
    ∀ {e : RawNode} (sk : RowSkel e),
      (sk.isPreserving = true →
        ∀ a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂',
          HasSkel sk a₁ b₁ (RawNode.row a₁' b₁') →
          HasSkel sk a₂ b₂ (RawNode.row a₂' b₂') →
          HasSkel sk a₁ b₂ (RawNode.row a₁' b₂')) ∧
      (sk.isPreserving = false →
        ∀ a₁ b₁ a₂ b₂ z₁ z₂,
          HasSkel sk a₁ b₁ z₁ →
          HasSkel sk a₂ b₂ z₂ →
          HasSkel sk a₁ b₂ z₁) := by
  intro e sk
  induction sk with
  | hit i =>
    refine ⟨fun hp => (by cases hp), fun _ a₁ b₁ a₂ b₂ z₁ z₂ h1 h2 => ?_⟩
    cases h1 with | hit _ hr1 =>
    cases h2 with | hit _ hr2 =>
    have heq := hr1.symm.trans hr2
    rcases Prod.mk.inj heq with ⟨_, hrow⟩
    rcases rawRow_inj hrow with ⟨_, rfl⟩
    exact .hit i hr1
  | id i =>
    refine ⟨fun _ a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' h1 h2 => ?_, fun hp => (by cases hp)⟩
    cases h1 with | id _ hu1 =>
    cases h2 with | id _ _ =>
    exact .id i hu1
  | rowLeft =>
    refine ⟨fun _ a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' h1 h2 => ?_, fun hp => (by cases hp)⟩
    cases h1 with | rowLeft s1 =>
    cases h2 with | rowLeft _ =>
    exact .rowLeft s1
  | rowRight =>
    refine ⟨fun _ a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' h1 h2 => ?_, fun hp => (by cases hp)⟩
    cases h1 with | rowRight _ =>
    cases h2 with | rowRight s2 =>
    exact .rowRight s2
  | chainPP i sk₁ sk₂ ih1 ih2 =>
    refine ⟨fun _ a₁ b₁ a₁' b₁' a₂ b₂ a₂' b₂' h1 h2 => ?_, fun hp => (by cases hp)⟩
    cases h1 with | chainPP _ hp1 hp2 h1a h1b =>
    cases h2 with | chainPP _ _ _ h2a h2b =>
    exact .chainPP i hp1 hp2
      (ih1.1 hp1 _ _ _ _ _ _ _ _ h1a h2a)
      (ih2.1 hp2 _ _ _ _ _ _ _ _ h1b h2b)
  | chainPL i sk₁ sk₂ ih1 ih2 =>
    refine ⟨fun hp => (by cases hp), fun _ a₁ b₁ a₂ b₂ z₁ z₂ h1 h2 => ?_⟩
    cases h1 with | chainPL _ hp1 hp2 h1a h1b =>
    cases h2 with | chainPL _ _ _ h2a h2b =>
    exact .chainPL i hp1 hp2
      (ih1.1 hp1 _ _ _ _ _ _ _ _ h1a h2a)
      (ih2.2 hp2 _ _ _ _ _ _ h1b h2b)
  | chainL i sk₁ ih1 =>
    refine ⟨fun hp => (by cases hp), fun _ a₁ b₁ a₂ b₂ z₁ z₂ h1 h2 => ?_⟩
    cases h1 with | chainL _ hp1 h1a s1b =>
    cases h2 with | chainL _ _ h2a _ =>
    exact .chainL i hp1 (ih1.2 hp1 _ _ _ _ _ _ h1a h2a) s1b

/-- Helper: finite pigeonhole into any finite `List α`! -/
private theorem list_pigeonhole {α : Type} (L : List α) (g : Fin (L.length + 1) → α)
    (hmem : ∀ k, g k ∈ L) :
    ∃ a b : Fin (L.length + 1), a ≠ b ∧ g a = g b := by
  classical
  have hidx : ∀ k : Fin (L.length + 1), ∃ i : Fin L.length, L[i] = g k := fun k => by
    obtain ⟨n, hlt, hget⟩ := List.getElem_of_mem (hmem k)
    exact ⟨⟨n, hlt⟩, hget⟩
  let idx : Fin (L.length + 1) → Fin L.length := fun k => Classical.choose (hidx k)
  -- Reuse a clean local pigeonhole on `Fin (N + 1) → Fin N`:
  have hfin : ∀ (N : Nat) (f : Fin (N + 1) → Fin N), ∃ a b : Fin (N + 1), a ≠ b ∧ f a = f b := by
    intro N
    induction N with
    | zero => intro f; exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
    | succ N ih =>
      intro f
      by_cases hl : ∃ a : Fin (N + 2), (f a).val = N
      · rcases hl with ⟨a, ha⟩
        by_cases h2 : ∃ b : Fin (N + 2), b ≠ a ∧ (f b).val = N
        · rcases h2 with ⟨b, hne, hb⟩
          exact ⟨a, b, hne.symm, Fin.ext (ha.trans hb.symm)⟩
        · let skip : Fin (N + 1) → Fin (N + 2) := fun x =>
            if x.val < a.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩
          have hskip_ne : ∀ x, skip x ≠ a := fun x heq => by
            dsimp only [skip] at heq
            by_cases hlt : x.val < a.val <;>
              (simp only [hlt, ↓reduceIte] at heq; have := congrArg Fin.val heq; simp at this; omega)
          have hskip_inj : ∀ x y, skip x = skip y → x = y := fun x y heq => by
            dsimp only [skip] at heq
            by_cases hx : x.val < a.val <;> by_cases hy : y.val < a.val <;>
              simp only [hx, hy, ↓reduceIte] at heq
            · exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
            · have := congrArg Fin.val heq; simp at this; omega
            · have := congrArg Fin.val heq; simp at this; omega
            · exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
          let f' : Fin (N + 1) → Fin N := fun x =>
            ⟨(f (skip x)).val, by
              have hlt := (f (skip x)).isLt
              have hneN : (f (skip x)).val ≠ N := fun h => h2 ⟨skip x, hskip_ne x, h⟩
              omega⟩
          obtain ⟨x, y, hxy, hfg⟩ := ih f'
          exact ⟨skip x, skip y, fun h => hxy (hskip_inj x y h),
                 Fin.ext (congrArg (Fin.val (n := N)) hfg)⟩
      · let f' : Fin (N + 1) → Fin N := fun x =>
          ⟨(f ⟨x.val, by omega⟩).val, by
            have hlt := (f ⟨x.val, by omega⟩).isLt
            have hneN : (f ⟨x.val, by omega⟩).val ≠ N := fun h => hl ⟨⟨x.val, by omega⟩, h⟩
            omega⟩
        obtain ⟨x, y, hxy, hfg⟩ := ih f'
        exact ⟨⟨x.val, by omega⟩, ⟨y.val, by omega⟩,
               fun h => hxy (Fin.ext (by have := congrArg Fin.val h; simpa using this)),
               Fin.ext (congrArg (Fin.val (n := N)) hfg)⟩
  obtain ⟨a, b, hab, heq⟩ := hfin L.length idx
  have ha : L[idx a] = g a := Classical.choose_spec (hidx a)
  have hb : L[idx b] = g b := Classical.choose_spec (hidx b)
  simp only [heq] at ha
  exact ⟨a, b, hab, ha.symm.trans hb⟩

/-- **Theorem 2b (IMPOSSIBILITY OF UNIVERSAL 1-STEP DIAGONAL UNDER ALL 5 RULES OF `HStep`!):**
    For ANY finite workspace `env : RawNode` (using ALL 5 rules: `hit`, `id`, `chain`, `rowLeft`,
    `rowRight` to ANY nesting depth!) and ANY infinite injective family `f : Nat → RawNode`:
    if `env` accepts EVERY diagonal `(f n, f n) ──▸ rawZero` in one `HStep`, then there exist
    **STRICTLY DISTINCT** `m ≠ n` such that `env` ALSO accepts the off-diagonal `(f m, f n) ──▸ rawZero`! -/
theorem hstep_five_rule_no_universal_diagonal (env : RawNode) (f : Nat → RawNode)
    (hdiag : ∀ n : Nat, Nonempty (HStep env (RawNode.row (f n) (f n)) rawZero)) :
    ∃ m n : Nat, m ≠ n ∧ Nonempty (HStep env (RawNode.row (f m) (f n)) rawZero) := by
  classical
  let L := enumRowSkel env
  have hex : ∀ k : Fin (L.length + 1),
      ∃ sk : RowSkel env, HasSkel sk (f k.val) (f k.val) rawZero := fun k => by
    obtain ⟨s⟩ := hdiag k.val
    exact hstep_has_skel s
  let g : Fin (L.length + 1) → RowSkel env := fun k => Classical.choose (hex k)
  obtain ⟨a, b, hab, hgab⟩ := list_pigeonhole L g (fun k => mem_enumRowSkel (g k))
  have ha : HasSkel (g a) (f a.val) (f a.val) rawZero := Classical.choose_spec (hex a)
  have hb : HasSkel (g b) (f b.val) (f b.val) rawZero := Classical.choose_spec (hex b)
  rw [← hgab] at hb
  cases hp : (g a).isPreserving with
  | true =>
    obtain ⟨_, _, hbad⟩ := hasSkel_preserving_shape ha hp
    dsimp only [rawZero, RawNode.zero, RawNode.row] at hbad
    cases hbad
  | false =>
    have hcross := (hasSkel_crossover (g a)).2 hp _ _ _ _ _ _ ha hb
    exact ⟨a.val, b.val, fun h => hab (Fin.ext h), hasSkel_sound hcross⟩

-- ============================================================================
-- 3. PART B: UNBOUNDED `HReach` BREAKS SIBLING BLINDNESS VIA `HStep.chain` LOCKSTEP!
-- ============================================================================

/-- Tiny distinct non-empty tags containing ZERO `(0, 0)` rows and ZERO nested `tagL`/`tagR`:
    - `tagL = {(0, 1)}` (card `0^1 = 0`, 1 row `(rawZero, rawOne)`)
    - `tagR = {(1, 0)}` (card `1^0 = 1`, 1 row `(rawOne, rawZero)`) -/
def tagL : RawNode := RawNode.row rawZero rawOne
def tagR : RawNode := RawNode.row rawOne rawZero

theorem tagL_ne_tagR : tagL ≠ tagR := by
  intro h; have hc := congrArg RawNode.card h; cases hc

theorem tagL_ne_rawZero : tagL ≠ rawZero := by
  intro h; dsimp only [tagL, RawNode.row, rawZero, RawNode.zero] at h; cases h

theorem tagR_ne_rawZero : tagR ≠ rawZero := by
  intro h; dsimp only [tagR, RawNode.row, rawZero, RawNode.zero] at h; cases h

/-- Left- and right-tagged unary Peano counters built over `rawZero`:
    - `uNatL 0 = rawZero`, `uNatL (n + 1) = RawNode.row tagL (uNatL n)`
    - `uNatR 0 = rawZero`, `uNatR (n + 1) = RawNode.row tagR (uNatR n)` -/
def uNatL : Nat → RawNode
  | 0 => rawZero
  | n + 1 => RawNode.row tagL (uNatL n)

def uNatR : Nat → RawNode
  | 0 => rawZero
  | n + 1 => RawNode.row tagR (uNatR n)

/-- Left-only and right-only decrementers with `head = rawZero`!
    Because `head = rawZero`, `HStep.chain` inside `decL` or `decR` is IMPOSSIBLE by `data_isolation_empty_step`! -/
def decL : RawNode := ofRowList [(rawZero, RawNode.row tagL rawZero)]
def decR : RawNode := ofRowList [(rawZero, RawNode.row tagR rawZero)]

def step_decL : ∀ n : Nat, HStep decL (uNatL (n + 1)) (uNatL n)
  | 0 => HStep.hit (env := decL) ⟨0, by decide⟩ rfl
  | n + 1 =>
      HStep.rowRight (env := decL) (body := uNatL (n + 2))
        ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩
        (by simp [uNatL, RawNode.row, nodeRows, rowListToList])
        (step_decL n)

def step_decR : ∀ n : Nat, HStep decR (uNatR (n + 1)) (uNatR n)
  | 0 => HStep.hit (env := decR) ⟨0, by decide⟩ rfl
  | n + 1 =>
      HStep.rowRight (env := decR) (body := uNatR (n + 2))
        ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩
        (by simp [uNatR, RawNode.row, nodeRows, rowListToList])
        (step_decR n)

/-- Length-2 non-identity lockstep carrier `lockPair a b := [(a, tagL), (b, tagR)]`.
    Since `(nodeRows (lockPair a b)).length = 2`, it NEVER collides with length-0/1 counters! -/
def lockPair (a b : RawNode) : RawNode := ofRowList [(a, tagL), (b, tagR)]

theorem lockPair_inj {a₁ b₁ a₂ b₂ : RawNode} (h : lockPair a₁ b₁ = lockPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold lockPair ofRowList listToRowList at h
  cases h; exact ⟨rfl, rfl⟩

/-- **A 2-Row Finite Workspace `envLockstep`** synchronizing `uNatL m` and `uNatR n` via `HStep.chain`:
    - Row 0: `(decR, decL)` — MUST decrement `uNatL` (left) AND `uNatR` (right) in exact lockstep!
    - Row 1: `(rawZero, lockPair rawZero rawZero)` — fires `rawZero` when BOTH reach `0`! -/
def envLockstep : RawNode :=
  ofRowList
    [ (decR, decL),
      (rawZero, lockPair rawZero rawZero) ]

/-- **Theorem 3a (Positive Lockstep Synchronization on ALL `n : Nat`!):** -/
def hreach_lockstep_equal :
    ∀ n : Nat, HReach envLockstep (lockPair (uNatL n) (uNatR n)) rawZero
  | 0 =>
      HReach.step (HStep.hit (env := envLockstep) ⟨1, by decide⟩ rfl) (HReach.refl rawZero)
  | n + 1 =>
      let sL : HStep decL (lockPair (uNatL (n + 1)) (uNatR (n + 1)))
                          (lockPair (uNatL n) (uNatR (n + 1))) :=
        HStep.rowLeft (body := lockPair (uNatL (n + 1)) (uNatR (n + 1)))
          ⟨0, by simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList]⟩
          (by simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList]) (step_decL n)
      let sR : HStep decR (lockPair (uNatL n) (uNatR (n + 1)))
                          (lockPair (uNatL n) (uNatR n)) :=
        HStep.rowLeft (body := lockPair (uNatL n) (uNatR (n + 1)))
          ⟨1, by simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList]⟩
          (by simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList]) (step_decR n)
      let sLock : HStep envLockstep (lockPair (uNatL (n + 1)) (uNatR (n + 1)))
                                    (lockPair (uNatL n) (uNatR n)) :=
        HStep.chain (env := envLockstep) ⟨0, by decide⟩ rfl sL sR
      HReach.step sLock (hreach_lockstep_equal n)

/-- Structural characterization of `decL`: NEVER steps `rawZero`, `rawOne`, `tagL`, `tagR`, or `uNatR n`,
    and on `uNatL m` ONLY maps `uNatL (m' + 1) ↦ uNatL m'`! -/
private theorem decL_char :
    ∀ {x y : RawNode}, HStep decL x y →
      x ≠ rawZero ∧ x ≠ rawOne ∧ x ≠ tagL ∧ x ≠ tagR ∧
      (∀ n, x ≠ uNatR n) ∧
      (∀ m, x = uNatL m → ∃ m', m = m' + 1 ∧ y = uNatL m') := by
  intro x y s
  generalize he : decL = e at s
  induction s with
  | @hit e x out i hrow =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
    rcases hrow with ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, fun n hn => ?_, fun m hm => ?_⟩
    · intro h; dsimp only [RawNode.row, rawZero, RawNode.zero] at h; cases h
    · intro h; exact tagL_ne_rawZero (rawRow_inj h).1
    · intro h; exact tagL_ne_rawZero (rawRow_inj h).1
    · intro h; exact rawZero_ne_rawOne (rawRow_inj (rawRow_inj h).1).2.symm
    · cases n with
      | zero => dsimp only [uNatR, RawNode.row, rawZero, RawNode.zero] at hn; cases hn
      | succ n' => exact tagL_ne_tagR (rawRow_inj hn).1
    · cases m with
      | zero => dsimp only [uNatL, RawNode.row, rawZero, RawNode.zero] at hm; cases hm
      | succ m' =>
        cases m' with
        | zero => exact ⟨0, rfl, rfl⟩
        | succ m'' =>
          have h2 := (rawRow_inj hm).2
          dsimp only [uNatL, RawNode.row, rawZero, RawNode.zero] at h2; cases h2
  | @id e _ i hunit =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at hunit
    exact absurd hunit (by intro h; dsimp only [RawNode.row, rawZero, RawNode.zero] at h; cases h)
  | @chain e head proj x v out i hrow _ s₂ _ _ =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
    rcases hrow with ⟨hhead, _⟩
    rw [← hhead] at s₂
    exact False.elim (data_isolation_empty_step s₂)
  | @rowLeft e body l r l' k hget s ih =>
    obtain ⟨h0, h1, hL, hR, huR, _⟩ := ih he
    have hne0 : body ≠ rawZero := fun hb => by subst hb; exact Fin.elim0 k
    have hne1 : body ≠ rawOne := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.1.symm
    have hneL : body ≠ tagL := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagL, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagL, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.1.symm
    have hneR : body ≠ tagR := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagR, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagR, RawNode.row, nodeRows, rowListToList] at hget
      exact h1 hget.1.symm
    refine ⟨hne0, hne1, hneL, hneR, fun n hb => ?_, fun m hb => ?_⟩
    · cases n with
      | zero => exact hne0 hb
      | succ n' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatR, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatR, RawNode.row, nodeRows, rowListToList] at hget
        exact hR hget.1.symm
    · cases m with
      | zero => exact False.elim (hne0 hb)
      | succ m' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatL, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatL, RawNode.row, nodeRows, rowListToList] at hget
        exact False.elim (hL hget.1.symm)
  | @rowRight e body l r r' k hget s ih =>
    obtain ⟨h0, h1, hL, hR, huR, huL⟩ := ih he
    have hne0 : body ≠ rawZero := fun hb => by subst hb; exact Fin.elim0 k
    have hne1 : body ≠ rawOne := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.2.symm
    have hneL : body ≠ tagL := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagL, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagL, RawNode.row, nodeRows, rowListToList] at hget
      exact h1 hget.2.symm
    have hneR : body ≠ tagR := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagR, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagR, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.2.symm
    refine ⟨hne0, hne1, hneL, hneR, fun n hb => ?_, fun m hb => ?_⟩
    · cases n with
      | zero => exact hne0 hb
      | succ n' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatR, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatR, RawNode.row, nodeRows, rowListToList] at hget
        exact huR n' hget.2.symm
    · cases m with
      | zero => exact False.elim (hne0 hb)
      | succ m' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatL, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0
        simp [uNatL, RawNode.row, nodeRows, rowListToList] at hget
        rcases hget with ⟨rfl, rfl⟩
        obtain ⟨m'', hm'', hr'⟩ := huL m' rfl
        subst hm''; subst hr'
        exact ⟨m'' + 1, rfl, rfl⟩

/-- Symmetric structural characterization of `decR`! -/
private theorem decR_char :
    ∀ {x y : RawNode}, HStep decR x y →
      x ≠ rawZero ∧ x ≠ rawOne ∧ x ≠ tagL ∧ x ≠ tagR ∧
      (∀ m, x ≠ uNatL m) ∧
      (∀ n, x = uNatR n → ∃ n', n = n' + 1 ∧ y = uNatR n') := by
  intro x y s
  generalize he : decR = e at s
  induction s with
  | @hit e x out i hrow =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
    rcases hrow with ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, fun m hm => ?_, fun n hn => ?_⟩
    · intro h; dsimp only [RawNode.row, rawZero, RawNode.zero] at h; cases h
    · intro h; exact tagR_ne_rawZero (rawRow_inj h).1
    · intro h; exact tagR_ne_rawZero (rawRow_inj h).1
    · intro h; exact rawZero_ne_rawOne (rawRow_inj (rawRow_inj h).1).1.symm
    · cases m with
      | zero => dsimp only [uNatL, RawNode.row, rawZero, RawNode.zero] at hm; cases hm
      | succ m' => exact tagL_ne_tagR (rawRow_inj hm).1.symm
    · cases n with
      | zero => dsimp only [uNatR, RawNode.row, rawZero, RawNode.zero] at hn; cases hn
      | succ n' =>
        cases n' with
        | zero => exact ⟨0, rfl, rfl⟩
        | succ n'' =>
          have h2 := (rawRow_inj hn).2
          dsimp only [uNatR, RawNode.row, rawZero, RawNode.zero] at h2; cases h2
  | @id e _ i hunit =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at hunit
    exact absurd hunit (by intro h; dsimp only [RawNode.row, rawZero, RawNode.zero] at h; cases h)
  | @chain e head proj x v out i hrow _ s₂ _ _ =>
    subst he
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
    subst hi
    simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
    rcases hrow with ⟨hhead, _⟩
    rw [← hhead] at s₂
    exact False.elim (data_isolation_empty_step s₂)
  | @rowLeft e body l r l' k hget s ih =>
    obtain ⟨h0, h1, hL, hR, _, _⟩ := ih he
    have hne0 : body ≠ rawZero := fun hb => by subst hb; exact Fin.elim0 k
    have hne1 : body ≠ rawOne := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.1.symm
    have hneL : body ≠ tagL := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagL, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagL, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.1.symm
    have hneR : body ≠ tagR := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagR, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagR, RawNode.row, nodeRows, rowListToList] at hget
      exact h1 hget.1.symm
    refine ⟨hne0, hne1, hneL, hneR, fun m hb => ?_, fun n hb => ?_⟩
    · cases m with
      | zero => exact hne0 hb
      | succ m' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatL, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatL, RawNode.row, nodeRows, rowListToList] at hget
        exact hL hget.1.symm
    · cases n with
      | zero => exact False.elim (hne0 hb)
      | succ n' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatR, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatR, RawNode.row, nodeRows, rowListToList] at hget
        exact False.elim (hR hget.1.symm)
  | @rowRight e body l r r' k hget s ih =>
    obtain ⟨h0, h1, hL, hR, huL, huR⟩ := ih he
    have hne0 : body ≠ rawZero := fun hb => by subst hb; exact Fin.elim0 k
    have hne1 : body ≠ rawOne := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.2.symm
    have hneL : body ≠ tagL := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagL, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagL, RawNode.row, nodeRows, rowListToList] at hget
      exact h1 hget.2.symm
    have hneR : body ≠ tagR := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagR, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagR, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.2.symm
    refine ⟨hne0, hne1, hneL, hneR, fun m hb => ?_, fun n hb => ?_⟩
    · cases m with
      | zero => exact hne0 hb
      | succ m' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatL, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatL, RawNode.row, nodeRows, rowListToList] at hget
        exact huL m' hget.2.symm
    · cases n with
      | zero => exact False.elim (hne0 hb)
      | succ n' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatR, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0
        simp [uNatR, RawNode.row, nodeRows, rowListToList] at hget
        rcases hget with ⟨rfl, rfl⟩
        obtain ⟨n'', hn'', hr'⟩ := huR n' rfl
        subst hn''; subst hr'
        exact ⟨n'' + 1, rfl, rfl⟩

/-- Neither `uNatL m` nor `uNatR n` (nor `tagL`/`tagR`/`rawZero`) can EVER take an `HStep` in `envLockstep`! -/
private theorem envLockstep_inert_single :
    ∀ {x y : RawNode}, HStep envLockstep x y →
      x ≠ rawZero ∧ x ≠ rawOne ∧ x ≠ tagL ∧ x ≠ tagR ∧
      (∀ m, x ≠ uNatL m) ∧ (∀ n, x ≠ uNatR n) := by
  intro x y s
  generalize he : envLockstep = e at s
  induction s with
  | @hit e x out i hrow =>
    subst he
    rcases i with ⟨v, hv⟩
    simp only [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hv
    match v with
    | 0 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rcases hrow with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, fun m hm => ?_, fun n hn => ?_⟩
      · intro h; dsimp only [decL, ofRowList, listToRowList, rawZero, RawNode.zero] at h; cases h
      · intro h; exact absurd (rawRow_inj h).2 (by intro h0; dsimp only [RawNode.row, rawZero, RawNode.zero] at h0; cases h0)
      · intro h
        have h2 := (rawRow_inj h).2
        exact tagL_ne_rawZero (rawRow_inj h2).1
      · intro h; exact rawZero_ne_rawOne (rawRow_inj h).1
      · cases m with
        | zero => dsimp only [decL, ofRowList, listToRowList, uNatL, rawZero, RawNode.zero] at hm; cases hm
        | succ m' => exact tagL_ne_rawZero (rawRow_inj hm).1.symm
      · cases n with
        | zero => dsimp only [decL, ofRowList, listToRowList, uNatR, rawZero, RawNode.zero] at hn; cases hn
        | succ n' => exact tagR_ne_rawZero (rawRow_inj hn).1.symm
    | 1 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rcases hrow with ⟨rfl, rfl⟩
      have hlen2 : (nodeRows (lockPair rawZero rawZero)).length = 2 := rfl
      refine ⟨?_, ?_, ?_, ?_, fun m hm => ?_, fun n hn => ?_⟩
      · intro h; have := congrArg (fun a => (nodeRows a).length) h; cases this
      · intro h; have := congrArg (fun a => (nodeRows a).length) h; cases this
      · intro h; have := congrArg (fun a => (nodeRows a).length) h; cases this
      · intro h; have := congrArg (fun a => (nodeRows a).length) h; cases this
      · cases m <;> (have := congrArg (fun a => (nodeRows a).length) hm; cases this)
      · cases n <;> (have := congrArg (fun a => (nodeRows a).length) hn; cases this)
  | @id e _ i hunit =>
    subst he
    rcases i with ⟨v, hv⟩
    simp only [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hv
    match v with
    | 0 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hunit
      have h := hunit.1; dsimp only [decR, ofRowList, listToRowList, rawZero, RawNode.zero] at h; cases h
    | 1 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hunit
      dsimp only [lockPair, ofRowList, listToRowList, rawZero, RawNode.zero] at hunit; cases hunit
  | @chain e head proj x v out i hrow s₁ s₂ _ _ =>
    subst he
    rcases i with ⟨idx, hv⟩
    simp only [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hv
    match idx with
    | 0 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rcases hrow with ⟨hhead, hproj⟩
      rw [← hproj] at s₁; rw [← hhead] at s₂
      obtain ⟨h0, h1, hL, hR, huR, huL⟩ := decL_char s₁
      obtain ⟨_, _, _, _, hrL, _⟩ := decR_char s₂
      refine ⟨h0, h1, hL, hR, fun m hm => ?_, huR⟩
      obtain ⟨m', _, hvm⟩ := huL m hm
      exact hrL m' hvm
    | 1 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rcases hrow with ⟨hhead, _⟩
      rw [← hhead] at s₂
      exact False.elim (data_isolation_empty_step s₂)
  | @rowLeft e body l r l' k hget s ih =>
    obtain ⟨h0, h1, hL, hR, _, _⟩ := ih he
    have hne0 : body ≠ rawZero := fun hb => by subst hb; exact Fin.elim0 k
    have hne1 : body ≠ rawOne := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.1.symm
    have hneL : body ≠ tagL := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagL, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagL, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.1.symm
    have hneR : body ≠ tagR := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagR, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagR, RawNode.row, nodeRows, rowListToList] at hget
      exact h1 hget.1.symm
    refine ⟨hne0, hne1, hneL, hneR, fun m hb => ?_, fun n hb => ?_⟩
    · cases m with
      | zero => exact hne0 hb
      | succ m' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatL, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatL, RawNode.row, nodeRows, rowListToList] at hget
        exact hL hget.1.symm
    · cases n with
      | zero => exact hne0 hb
      | succ n' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatR, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatR, RawNode.row, nodeRows, rowListToList] at hget
        exact hR hget.1.symm
  | @rowRight e body l r r' k hget s ih =>
    obtain ⟨h0, h1, hL, hR, huL, huR⟩ := ih he
    have hne0 : body ≠ rawZero := fun hb => by subst hb; exact Fin.elim0 k
    have hne1 : body ≠ rawOne := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [rawOne, RawNode.unit, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.2.symm
    have hneL : body ≠ tagL := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagL, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagL, RawNode.row, nodeRows, rowListToList] at hget
      exact h1 hget.2.symm
    have hneR : body ≠ tagR := fun hb => by
      subst hb
      have hk0 : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [tagR, RawNode.row, nodeRows, rowListToList] at this; omega)
      subst hk0; simp [tagR, RawNode.row, nodeRows, rowListToList] at hget
      exact h0 hget.2.symm
    refine ⟨hne0, hne1, hneL, hneR, fun m hb => ?_, fun n hb => ?_⟩
    · cases m with
      | zero => exact hne0 hb
      | succ m' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatL, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatL, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatL, RawNode.row, nodeRows, rowListToList] at hget
        exact huL m' hget.2.symm
    · cases n with
      | zero => exact hne0 hb
      | succ n' =>
        subst hb
        have hk0 : k = ⟨0, by simp [uNatR, RawNode.row, nodeRows, rowListToList]⟩ :=
          Fin.ext (by have := k.isLt; simp [uNatR, RawNode.row, nodeRows, rowListToList] at this; omega)
        subst hk0; simp [uNatR, RawNode.row, nodeRows, rowListToList] at hget
        exact huR n' hget.2.symm

/-- Exact 1-step inversion on `lockPair (uNatL m) (uNatR n)` in `envLockstep`! -/
private theorem envLockstep_lockPair_step {m n : Nat} {y : RawNode}
    (s : HStep envLockstep (lockPair (uNatL m) (uNatR n)) y) :
    (m = 0 ∧ n = 0 ∧ y = rawZero) ∨
    (∃ m' n', m = m' + 1 ∧ n = n' + 1 ∧ y = lockPair (uNatL m') (uNatR n')) := by
  generalize he : envLockstep = e at s
  generalize hx : lockPair (uNatL m) (uNatR n) = x at s
  cases s with
  | hit i hrow =>
    subst he; subst hx
    rcases i with ⟨v, hv⟩
    simp only [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hv
    match v with
    | 0 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      have hlen := congrArg (fun a => (nodeRows a).length) hrow.2
      simp [decL, lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hlen
    | 1 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rcases hrow with ⟨rfl, hp⟩
      rcases lockPair_inj hp with ⟨hm, hn⟩
      have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => dsimp only [uNatL, RawNode.row, rawZero, RawNode.zero] at hm; cases hm
      have hn0 : n = 0 := by cases n with | zero => rfl | succ _ => dsimp only [uNatR, RawNode.row, rawZero, RawNode.zero] at hn; cases hn
      exact .inl ⟨hm0, hn0, rfl⟩
  | id i hunit =>
    subst he
    rcases i with ⟨v, hv⟩
    simp only [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hv
    match v with
    | 0 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hunit
      have h := hunit.1; dsimp only [decR, ofRowList, listToRowList, rawZero, RawNode.zero] at h; cases h
    | 1 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hunit
      dsimp only [lockPair, ofRowList, listToRowList, rawZero, RawNode.zero] at hunit; cases hunit
  | @chain e head proj x v out i hrow s₁ s₂ =>
    subst he; subst hx
    rcases i with ⟨idx, hv⟩
    simp only [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hv
    match idx with
    | 1 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rw [← hrow.1] at s₂
      exact False.elim (data_isolation_empty_step s₂)
    | 0 =>
      simp [envLockstep, ofRowList, nodeRows, rowListToList, listToRowList] at hrow
      rw [← hrow.2] at s₁; rw [← hrow.1] at s₂
      -- Invert `s₁ : HStep decL (lockPair (uNatL m) (uNatR n)) v`:
      have hs1 : ∃ m', m = m' + 1 ∧ v = lockPair (uNatL m') (uNatR n) := by
        generalize hd : decL = ed at s₁
        generalize hb : lockPair (uNatL m) (uNatR n) = b at s₁
        cases s₁ with
        | hit j hr =>
          subst hd; subst hb
          have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
          subst hj0
          simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at hr
          have hlen := congrArg (fun a => (nodeRows a).length) hr.2
          simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, RawNode.row] at hlen
        | id j hu =>
          subst hd
          have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
          subst hj0
          simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at hu
          dsimp only [RawNode.row, rawZero, RawNode.zero] at hu; cases hu
        | chain j hr _ sb =>
          subst hd
          have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
          subst hj0
          simp [decL, ofRowList, nodeRows, rowListToList, listToRowList] at hr
          rw [← hr.1] at sb; exact False.elim (data_isolation_empty_step sb)
        | rowLeft k hg sl =>
          subst hd; subst hb
          rcases k with ⟨kv, hkv⟩
          simp only [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hkv
          match kv with
          | 0 =>
            simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
            rcases hg with ⟨rfl, rfl⟩
            obtain ⟨m', hm', hl'⟩ := (decL_char sl).2.2.2.2.2 m rfl
            subst hm'; subst hl'
            exact ⟨m', rfl, rfl⟩
          | 1 =>
            simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
            exact False.elim ((decL_char sl).2.2.2.2.1 n hg.1.symm)
        | rowRight k hg sr =>
          subst hd; subst hb
          rcases k with ⟨kv, hkv⟩
          simp only [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hkv
          match kv with
          | 0 =>
            simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
            exact False.elim ((decL_char sr).2.2.1 hg.2.symm)
          | 1 =>
            simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
            exact False.elim ((decL_char sr).2.2.2.1 hg.2.symm)
      obtain ⟨m', hm', hv'⟩ := hs1
      subst hm'; subst hv'
      -- Now invert `s₂ : HStep decR (lockPair (uNatL m') (uNatR n)) out`:
      generalize hd : decR = ed at s₂
      generalize hb : lockPair (uNatL m') (uNatR n) = b at s₂
      cases s₂ with
      | hit j hr =>
        subst hd; subst hb
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
        subst hj0
        simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at hr
        have hlen := congrArg (fun a => (nodeRows a).length) hr.2
        simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, RawNode.row] at hlen
      | id j hu =>
        subst hd
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
        subst hj0
        simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at hu
        dsimp only [RawNode.row, rawZero, RawNode.zero] at hu; cases hu
      | chain j hr _ sb =>
        subst hd
        have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at this; omega)
        subst hj0
        simp [decR, ofRowList, nodeRows, rowListToList, listToRowList] at hr
        rw [← hr.1] at sb; exact False.elim (data_isolation_empty_step sb)
      | rowLeft k hg sl =>
        subst hd; subst hb
        rcases k with ⟨kv, hkv⟩
        simp only [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hkv
        match kv with
        | 0 =>
          simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
          exact False.elim ((decR_char sl).2.2.2.2.1 m' hg.1.symm)
        | 1 =>
          simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
          rcases hg with ⟨rfl, rfl⟩
          obtain ⟨n', hn', hl'⟩ := (decR_char sl).2.2.2.2.2 n rfl
          subst hn'; subst hl'
          exact .inr ⟨m', n', rfl, rfl, rfl⟩
      | rowRight k hg sr =>
        subst hd; subst hb
        rcases k with ⟨kv, hkv⟩
        simp only [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hkv
        match kv with
        | 0 =>
          simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
          exact False.elim ((decR_char sr).2.2.1 hg.2.symm)
        | 1 =>
          simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
          exact False.elim ((decR_char sr).2.2.2.1 hg.2.symm)
  | rowLeft k hg sl =>
    subst he; subst hx
    rcases k with ⟨kv, hkv⟩
    simp only [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hkv
    match kv with
    | 0 =>
      simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
      exact False.elim ((envLockstep_inert_single sl).2.2.2.2.1 m hg.1.symm)
    | 1 =>
      simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
      exact False.elim ((envLockstep_inert_single sl).2.2.2.2.2 n hg.1.symm)
  | rowRight k hg sr =>
    subst he; subst hx
    rcases k with ⟨kv, hkv⟩
    simp only [lockPair, ofRowList, nodeRows, rowListToList, listToRowList, List.length_cons, List.length_nil] at hkv
    match kv with
    | 0 =>
      simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
      exact False.elim ((envLockstep_inert_single sr).2.2.1 hg.2.symm)
    | 1 =>
      simp [lockPair, ofRowList, nodeRows, rowListToList, listToRowList] at hg
      exact False.elim ((envLockstep_inert_single sr).2.2.2.1 hg.2.symm)

/-- **Theorem 3b (EXACT BICONDITIONAL: Unbounded 5-Rule `HReach` Decides `m = n` for ALL `m, n : Nat`!):**
    Proves that while single-step (arbitrary-depth) `HStep` is strictly sibling-blind (`Theorem 2b`),
    unbounded multi-step `HReach` CAN synchronize two siblings in exact lockstep via `HStep.chain`! -/
theorem hreach_lockstep_iff_eq (m n : Nat) :
    Nonempty (HReach envLockstep (lockPair (uNatL m) (uNatR n)) rawZero) ↔ m = n := by
  constructor
  · rintro ⟨r⟩
    have hgo : ∀ {a b : RawNode} (r : HReach envLockstep a b),
        b = rawZero → ∀ m n, a = lockPair (uNatL m) (uNatR n) → m = n := by
      intro a b r
      induction r with
      | refl x =>
        intro hb m n ha
        subst hb; have := congrArg (fun z => (nodeRows z).length) ha; cases this
      | step s rest ih =>
        intro hb m n ha
        subst ha
        rcases envLockstep_lockPair_step s with ⟨rfl, rfl, rfl⟩ | ⟨m', n', rfl, rfl, rfl⟩
        · rfl
        · exact congrArg Nat.succ (ih hb m' n' rfl)
    exact hgo r rfl m n rfl
  · rintro rfl
    exact ⟨hreach_lockstep_equal m⟩

end FosQuotation

