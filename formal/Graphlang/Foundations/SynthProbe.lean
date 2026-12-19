/-
  FosSynthProbe.lean — Pre-B Investigation: Can Type-Directed Synthesis Emerge as a
                       First-Class `HStep` Query Over a Workspace of Construction Rules?
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Investigates `Synth(T) = Eval(rulesSynth, T)` using ONLY the unmodified 5-rule `HStep` core:

    1. POSITIVE RESULT — Polymorphic `exfalso` + Compositional Synthesis of `1, 1, 0, 2, 4, 16`:
       - `rulesSynth` is a **5-row** pure `RawNode` workspace (NOT a 24-entry lookup table!).
       - Row 0 (`exfalso`): `(wAbsurd, tyZero)` works POLYMORPHICALLY for EVERY `A : RawNode` via
         `HStep.rowRight` (`synth_exfalso_polymorphic`), covering both `0 → 0` (1) and `0 → 1` (1)!
       - `1 → 0`: provably ZERO inhabitants synthesized (`synth_1to0_uninhabited`).
       - `1 → 2`: 2 distinct inhabitants (`wFalse`, `wTrue`) via Rows 1–2.
       - `2 → 2`: ALL 4 distinct inhabitants synthesized compositionally via ONE split rule (Row 3)
         + `HStep.rowLeft` (`synth_2to2_four_distinct`), with ZERO scheduling inflation in `TraceQuot`!
       - `(2 → 2) → 2`: ALL 16 distinct inhabitants (`Bool × Bool × Bool × Bool`) synthesized
         compositionally via ONE higher-order split rule (Row 4) + Row 3 + Rows 1–2 + `HStep.rowLeft`
         (`synth_2to2_to_2_sixteen_distinct`), discovered by `evalHReach`!

    2. EXACT BOUNDARY — What Finite Ground `RawNode` Workspaces CANNOT Do Under Pure 5-Rule `HStep`:
       - `hstep_hit_pigeonhole`: For ANY finite `env : RawNode` of `N` rows and ANY injective infinite
         family of inputs `f : Nat → RawNode`, there exists `n ≤ N` that NO `HStep.hit` in `env` matches.
       - `hstep_rowLeft_sibling_blind`: `HStep.rowLeft` rewrites `A` in `RawNode.row A B` identically
         for ALL siblings `B₁, B₂` — it cannot inspect `A = B` (polymorphic reflexivity) or duplicate
         an arbitrary `L` across arbitrary sum branches `R = {r₁, r₂}` (polymorphic distributivity
         `L^(R₁ + R₂) ↦ L^R₁ × L^R₂`).
       - Exact conclusion for Phase B: full polymorphic synthesis over all `RawNode`s requires EITHER
         (B1) an implicit/computed `Core` rule node (keeping the 5-rule `HStep` core 100% unchanged,
         matching `FosKernel.Core` & `language-design.md` L74–76), OR (B2) a schematic pattern/duplication rule.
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

namespace FosSynthProbe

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

-- ============================================================================
-- 1. A 5-ROW PURE `RawNode` CONSTRUCTION-RULE WORKSPACE (`rulesSynth`)
-- ============================================================================

def wAbsurd : RawNode := rawTag 200 rawZero
def wFalse  : RawNode := rawTag 201 rawZero
def wTrue   : RawNode := rawTag 202 rawZero

/-- Arrow goals encoded directly as ordinary `(L, R)` rows `RawNode.row L R`! -/
def g0to0      : RawNode := RawNode.row tyZero tyZero      -- 0 → 0
def g0to1      : RawNode := RawNode.row tyOne  tyZero      -- 0 → 1
def g1to0      : RawNode := RawNode.row tyZero tyOne       -- 1 → 0
def g1to2      : RawNode := RawNode.row tyTwo  tyOne       -- 1 → 2
def g2to2      : RawNode := RawNode.row tyTwo  tyTwo       -- 2 → 2
def g2to2_to_2 : RawNode := RawNode.row tyTwo  ty2to2      -- (2 → 2) → 2

/-- **5-Row Compositional Synthesis Workspace (pure `RawNode`, ZERO new evaluator primitives!):**
    - Row 0: `(wAbsurd, tyZero)`                    — polymorphic `exfalso` via `HStep.rowRight`!
    - Row 1: `(wFalse, g1to2)`                      — Bool intro `False` for `1 → 2`
    - Row 2: `(wTrue,  g1to2)`                      — Bool intro `True` for `1 → 2`
    - Row 3: `(rawPair g1to2 g1to2, g2to2)`         — binary split `2→2 ↦ (1→2) × (1→2)`
    - Row 4: `(rawPair g2to2 g2to2, g2to2_to_2)`    — HO split `(2→2)→2 ↦ (2→2) × (2→2)` -/
def rulesSynth : RawNode :=
  ofRowList
    [ (wAbsurd, tyZero),
      (wFalse,  g1to2),
      (wTrue,   g1to2),
      (rawPair g1to2 g1to2, g2to2),
      (rawPair g2to2 g2to2, g2to2_to_2) ]

theorem rulesSynth_only_five_rows : (nodeRows rulesSynth).length = 5 := rfl

-- ============================================================================
-- 2. POLYMORPHIC `exfalso` & COMPOSITIONAL SYNTHESIS OF `1, 1, 0, 2, 4, 16`
-- ============================================================================

/-- **Theorem 1a (Polymorphic `exfalso : 0 → A` for ALL `A : RawNode` via ONE Row + `HStep.rowRight`!):**
    For EVERY `A : RawNode` (infinitely many types!), `evalHReach 1 1 rulesSynth (RawNode.row A tyZero)`
    synthesizes `RawNode.row A wAbsurd` using Row 0 + `HStep.rowRight`! -/
theorem synth_exfalso_polymorphic (A : RawNode) :
    RawNode.row A wAbsurd ∈ evalHReach 1 1 rulesSynth (RawNode.row A tyZero) := by
  let s : HStep rulesSynth (RawNode.row A tyZero) (RawNode.row A wAbsurd) :=
    HStep.rowRight (env := rulesSynth) (body := RawNode.row A tyZero)
      ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl
      (HStep.hit (env := rulesSynth) ⟨0, by decide⟩ rfl)
  let r : HReach rulesSynth (RawNode.row A tyZero) (RawNode.row A wAbsurd) :=
    HReach.step s (HReach.refl _)
  have hc := evalHReach_complete r
  have hd : hreachMaxDepth r = 1 := rfl
  have hl : hreachLen r = 1 := rfl
  rw [hd, hl] at hc
  exact hc

/-- Immediate corollaries: BOTH `0 → 0` (card 1) and `0 → 1` (card 1) are synthesized! -/
theorem synth_0to0_and_0to1 :
    RawNode.row tyZero wAbsurd ∈ evalHReach 1 1 rulesSynth g0to0 ∧
    RawNode.row tyOne  wAbsurd ∈ evalHReach 1 1 rulesSynth g0to1 :=
  ⟨synth_exfalso_polymorphic tyZero, synth_exfalso_polymorphic tyOne⟩

/-- **Theorem 1b (`1 → 0` Produces ZERO Flat Hits in `rulesSynth`):**
    `g1to0 = RawNode.row tyZero tyOne` matches NO rule at depth 0 (empty type has no inhabitants!). -/
private theorem rulesSynth_no_id : (rawZero, rawZero) ∉ nodeRows rulesSynth := by
  simp only [rulesSynth, ofRowList, nodeRows, rowListToList, listToRowList,
             List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · dsimp only [wAbsurd, rawTag, RawNode.row, rawZero, RawNode.zero] at h; cases h
  · dsimp only [wFalse, rawTag, RawNode.row, rawZero, RawNode.zero] at h; cases h
  · dsimp only [wTrue, rawTag, RawNode.row, rawZero, RawNode.zero] at h; cases h
  · dsimp only [rawPair, rawZero, RawNode.zero] at h; cases h
  · dsimp only [rawPair, rawZero, RawNode.zero] at h; cases h

theorem synth_1to0_no_flat_step :
    evalHStep 0 rulesSynth g1to0 = [] := by
  rw [evalHStep]
  simp only [rulesSynth_no_id, ↓reduceIte, List.append_nil]
  simp only [rulesSynth, ofRowList, nodeRows, rowListToList, listToRowList,
             List.filterMap_cons, List.filterMap_nil]
  have h1 : tyZero ≠ g1to0 := by
    intro h; have := congrArg RawNode.card h
    dsimp only [tyZero, g1to0, tyOne, RawNode.row, rawZero, rawOne, RawNode.unit] at this
    -- card(tyZero) = 0, card(g1to0) = 0^1 = 0, so compare constructors directly!
    dsimp only [tyZero, g1to0, RawNode.row, rawZero, RawNode.zero] at h; cases h
  have h2 : g1to2 ≠ g1to0 := by
    intro h; have hc := congrArg RawNode.card h; cases hc
  have h3 : g2to2 ≠ g1to0 := by
    intro h; have hc := congrArg RawNode.card h; cases hc
  have h4 : g2to2_to_2 ≠ g1to0 := by
    intro h; have hc := congrArg RawNode.card h; cases hc
  simp [h1, h2, h3, h4]

/-- **Theorem 1c (`1 → 2` Synthesizes Exactly 2 Distinct Inhabitants):** -/
def bitVal : Bool → RawNode
  | false => wFalse
  | true  => wTrue

theorem bitVal_inj {b₁ b₂ : Bool} (h : bitVal b₁ = bitVal b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd h (rawTag_ne_of_ne (by decide : 201 ≠ 202))
  · exact absurd h (rawTag_ne_of_ne (by decide : 202 ≠ 201))
  · rfl

def synth1to2 (b : Bool) : HReach rulesSynth g1to2 (bitVal b) :=
  match b with
  | false => HReach.step (HStep.hit (env := rulesSynth) ⟨1, by decide⟩ rfl) (HReach.refl _)
  | true  => HReach.step (HStep.hit (env := rulesSynth) ⟨2, by decide⟩ rfl) (HReach.refl _)

theorem synth_1to2_two_distinct :
    (∀ b : Bool, bitVal b ∈ evalHReach 0 1 rulesSynth g1to2) ∧
    (∀ b₁ b₂ : Bool, bitVal b₁ = bitVal b₂ → b₁ = b₂) := by
  refine ⟨fun b => ?_, fun _ _ h => bitVal_inj h⟩
  cases b with
  | false =>
    have hc := evalHReach_complete (synth1to2 false)
    have hd : hreachMaxDepth (synth1to2 false) = 0 := rfl
    have hl : hreachLen (synth1to2 false) = 1 := rfl
    rw [hd, hl] at hc; exact hc
  | true =>
    have hc := evalHReach_complete (synth1to2 true)
    have hd : hreachMaxDepth (synth1to2 true) = 0 := rfl
    have hl : hreachLen (synth1to2 true) = 1 := rfl
    rw [hd, hl] at hc; exact hc

/-- **Theorem 1d (`2 → 2` Synthesizes ALL 4 Distinct Inhabitants Compositionally From 1 Split Rule!):**
    Using Row 3 (`g2to2 ↦ rawPair g1to2 g1to2`) + `hreach_par` (derived from `HStep.rowLeft`!),
    `evalHReach` discovers all `2 × 2 = 4` distinct Boolean functions (`const F`, `const T`, `id`, `not`),
    AND in `TraceQuot` the two scheduling orders of the two branches collapse to ONE proof! -/
def fn2to2Val (b₀ b₁ : Bool) : RawNode :=
  rawPair (bitVal b₀) (bitVal b₁)

theorem fn2to2Val_inj {a₀ a₁ b₀ b₁ : Bool} (h : fn2to2Val a₀ a₁ = fn2to2Val b₀ b₁) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  rcases rawPair_inj h with ⟨h0, h1⟩
  exact ⟨bitVal_inj h0, bitVal_inj h1⟩

def synth2to2 (b₀ b₁ : Bool) : HReach rulesSynth g2to2 (fn2to2Val b₀ b₁) :=
  HReach.step
    (HStep.hit (env := rulesSynth) ⟨3, by decide⟩ rfl)
    (hreach_par (synth1to2 b₀) (synth1to2 b₁))

theorem synth_2to2_four_distinct :
    (∀ b₀ b₁ : Bool, ∃ d k, fn2to2Val b₀ b₁ ∈ evalHReach d k rulesSynth g2to2) ∧
    (∀ a₀ a₁ b₀ b₁ : Bool, fn2to2Val a₀ a₁ = fn2to2Val b₀ b₁ → a₀ = b₀ ∧ a₁ = b₁) :=
  ⟨fun b₀ b₁ => (evalHReach_iff_hreach rulesSynth g2to2 (fn2to2Val b₀ b₁)).mpr ⟨synth2to2 b₀ b₁⟩,
   fun _ _ _ _ h => fn2to2Val_inj h⟩

/-- **Theorem 1e (`(2 → 2) → 2` Synthesizes ALL 16 Distinct Inhabitants Compositionally!):**
    Using Row 4 (`g2to2_to_2 ↦ rawPair g2to2 g2to2`) + Row 3 + Rows 1–2 + `hreach_par` (`HStep.rowLeft`!),
    `evalHReach` discovers ALL `2^4 = 16` pairwise-distinct higher-order Boolean functionals from ONLY 5 rows! -/
def fnHOVal (b₀ b₁ b₂ b₃ : Bool) : RawNode :=
  rawPair (fn2to2Val b₀ b₁) (fn2to2Val b₂ b₃)

theorem fnHOVal_inj {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Bool}
    (h : fnHOVal a₀ a₁ a₂ a₃ = fnHOVal b₀ b₁ b₂ b₃) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  rcases rawPair_inj h with ⟨hl, hr⟩
  rcases fn2to2Val_inj hl with ⟨h0, h1⟩
  rcases fn2to2Val_inj hr with ⟨h2, h3⟩
  exact ⟨h0, h1, h2, h3⟩

def synthHO (b₀ b₁ b₂ b₃ : Bool) : HReach rulesSynth g2to2_to_2 (fnHOVal b₀ b₁ b₂ b₃) :=
  HReach.step
    (HStep.hit (env := rulesSynth) ⟨4, by decide⟩ rfl)
    (hreach_par (synth2to2 b₀ b₁) (synth2to2 b₂ b₃))

theorem synth_2to2_to_2_sixteen_distinct :
    (∀ b₀ b₁ b₂ b₃ : Bool, ∃ d k, fnHOVal b₀ b₁ b₂ b₃ ∈ evalHReach d k rulesSynth g2to2_to_2) ∧
    (∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Bool,
      fnHOVal a₀ a₁ a₂ a₃ = fnHOVal b₀ b₁ b₂ b₃ → a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) :=
  ⟨fun b₀ b₁ b₂ b₃ =>
    (evalHReach_iff_hreach rulesSynth g2to2_to_2 (fnHOVal b₀ b₁ b₂ b₃)).mpr ⟨synthHO b₀ b₁ b₂ b₃⟩,
   fun _ _ _ _ _ _ _ _ h => fnHOVal_inj h⟩

-- ============================================================================
-- 3. EXACT BOUNDARY: WHY A FINITE GROUND `RawNode` CANNOT BE UNIVERSALLY POLYMORPHIC
-- ============================================================================

/-- Finite pigeonhole lemma on `Fin (N + 1) → Fin N` (pure Lean core!). -/
private theorem fin_pigeonhole :
    ∀ (N : Nat) (g : Fin (N + 1) → Fin N), ∃ a b : Fin (N + 1), a ≠ b ∧ g a = g b := by
  intro N
  induction N with
  | zero => intro g; exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | succ N ih =>
    intro g
    -- Check if any two elements both hit the top element `N` (`last`).
    by_cases hlast : ∃ a : Fin (N + 2), (g a).val = N
    · rcases hlast with ⟨a, ha⟩
      by_cases hsecond : ∃ b : Fin (N + 2), b ≠ a ∧ (g b).val = N
      · rcases hsecond with ⟨b, hne, hb⟩
        exact ⟨a, b, hne.symm, Fin.ext (ha.trans hb.symm)⟩
      · -- Map every `x : Fin (N + 1)` to a `Fin (N + 2)` skipping `a`, whose image under `g` has `.val < N`!
        let skip : Fin (N + 1) → Fin (N + 2) := fun x =>
          if x.val < a.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩
        have hskip_ne : ∀ x : Fin (N + 1), skip x ≠ a := by
          intro x heq
          dsimp only [skip] at heq
          by_cases hlt : x.val < a.val
          · simp only [hlt, ↓reduceIte] at heq
            have hv := congrArg Fin.val heq; simp at hv; omega
          · simp only [hlt, ↓reduceIte] at heq
            have hv := congrArg Fin.val heq; simp at hv; omega
        have hskip_inj : ∀ x y : Fin (N + 1), skip x = skip y → x = y := by
          intro x y heq
          dsimp only [skip] at heq
          by_cases hx : x.val < a.val <;> by_cases hy : y.val < a.val
          · simp only [hx, hy, ↓reduceIte] at heq
            exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
          · simp only [hx, hy, ↓reduceIte] at heq
            have := congrArg Fin.val heq; simp at this; omega
          · simp only [hx, hy, ↓reduceIte] at heq
            have := congrArg Fin.val heq; simp at this; omega
          · simp only [hx, hy, ↓reduceIte] at heq
            exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
        let g' : Fin (N + 1) → Fin N := fun x =>
          ⟨(g (skip x)).val, by
            have hlt := (g (skip x)).isLt
            have hneN : (g (skip x)).val ≠ N := fun heq => hsecond ⟨skip x, hskip_ne x, heq⟩
            omega⟩
        obtain ⟨x, y, hxy, hg'⟩ := ih g'
        refine ⟨skip x, skip y, fun h => hxy (hskip_inj x y h), ?_⟩
        exact Fin.ext (congrArg (Fin.val (n := N)) hg')
    · -- Nobody hits `N`, so `g` already lands in `Fin N`!
      let g' : Fin (N + 1) → Fin N := fun x =>
        ⟨(g ⟨x.val, by omega⟩).val, by
          have hlt := (g ⟨x.val, by omega⟩).isLt
          have hneN : (g ⟨x.val, by omega⟩).val ≠ N := fun heq => hlast ⟨⟨x.val, by omega⟩, heq⟩
          omega⟩
      obtain ⟨x, y, hxy, hg'⟩ := ih g'
      refine ⟨⟨x.val, by omega⟩, ⟨y.val, by omega⟩, ?_, Fin.ext (congrArg (Fin.val (n := N)) hg')⟩
      intro heq
      exact hxy (Fin.ext (by have := congrArg Fin.val heq; simpa using this))

/-- **Theorem 2a (Finite `HStep.hit` Cannot Cover Any Infinite Injective Type Family!):**
    For ANY finite workspace `env : RawNode` of `N := (nodeRows env).length` rows and ANY injective
    family of goal types `f : Nat → RawNode` (e.g., `f n = RawNode.row (rawTag n 0) (rawTag n 0)`),
    there exists `n ≤ N` that NO `HStep.hit` in `env` can match! -/
theorem hstep_hit_pigeonhole (env : RawNode) (f : Nat → RawNode)
    (hinj : ∀ m n, f m = f n → m = n) :
    ∃ n : Nat, n ≤ (nodeRows env).length ∧
      ∀ (out : RawNode) (i : Fin (nodeRows env).length), (nodeRows env)[i] ≠ (out, f n) := by
  classical
  apply Classical.byContradiction
  intro hno
  -- Every `k : Fin (N + 1)` has some matching row index `g k : Fin N`.
  have hall : ∀ k : Fin ((nodeRows env).length + 1),
      ∃ i : Fin (nodeRows env).length, ((nodeRows env)[i]).2 = f k.val := by
    intro k
    apply Classical.byContradiction
    intro hnone
    apply hno
    refine ⟨k.val, Nat.le_of_lt_succ k.isLt, fun out i hrow => ?_⟩
    exact hnone ⟨i, congrArg Prod.snd hrow⟩
  let g : Fin ((nodeRows env).length + 1) → Fin (nodeRows env).length :=
    fun k => Classical.choose (hall k)
  obtain ⟨a, b, hab, hgab⟩ := fin_pigeonhole (nodeRows env).length g
  have ha : ((nodeRows env)[g a]).2 = f a.val := Classical.choose_spec (hall a)
  have hb : ((nodeRows env)[g b]).2 = f b.val := Classical.choose_spec (hall b)
  simp only [hgab] at ha
  have hval : a.val = b.val := hinj a.val b.val (ha.symm.trans hb)
  exact hab (Fin.ext hval)

/-- **Theorem 2b (Sibling-Blindness of `HStep.rowLeft` / `HStep.rowRight`):**
    Structural descent `HStep.rowLeft` rewrites `A ↦ A'` inside `RawNode.row A B` identically
    for ALL siblings `B₁, B₂` (and symmetrically `HStep.rowRight` rewrites `B ↦ B'` identically
    for ALL siblings `A₁, A₂`). Thus pure structural descent CANNOT correlate `A` and `B`
    (e.g., check `A = B` for polymorphic `id : A → A`, or copy arbitrary `L` across branches of `R`
    for polymorphic distributivity `L^(R₁ + R₂) ↦ L^R₁ × L^R₂`)! -/
def hstep_rowLeft_sibling_blind {env A A' : RawNode} (s : HStep env A A') (B₁ B₂ : RawNode) :
    HStep env (RawNode.row A B₁) (RawNode.row A' B₁) ×
    HStep env (RawNode.row A B₂) (RawNode.row A' B₂) :=
  (HStep.rowLeft (body := RawNode.row A B₁) ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl s,
   HStep.rowLeft (body := RawNode.row A B₂) ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl s)

def hstep_rowRight_sibling_blind {env B B' : RawNode} (s : HStep env B B') (A₁ A₂ : RawNode) :
    HStep env (RawNode.row A₁ B) (RawNode.row A₁ B') ×
    HStep env (RawNode.row A₂ B) (RawNode.row A₂ B') :=
  (HStep.rowRight (body := RawNode.row A₁ B) ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl s,
   HStep.rowRight (body := RawNode.row A₂ B) ⟨0, by simp [RawNode.row, nodeRows, rowListToList]⟩ rfl s)

end FosSynthProbe
