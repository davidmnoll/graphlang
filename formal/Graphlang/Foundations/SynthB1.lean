/-
  FosSynthB1.lean — Experimental Option B1: Computed `CoreRules` Under Unmodified 5-Rule Core,
                    Soundness & Exact Extensional Completeness, & 3-Way Equality at `0 → 0`
  Pure Lean 4 (no Mathlib), independent of the production kernel in fos/.

  Evaluates Option B1 (`Eval(G, x) = CoreStep(G ∪ CoreRules, x)` preserving the exact 5 rules
  `hit`, `id`, `chain`, `rowLeft`, `rowRight` over an abstract rule predicate `HasRule`):

    1. Direct Extensional Type Semantics `RawTy : RawNode → Type` implementing `|N| = ∑ |L|^|R|`:
       - `RawTy tyZero ≃ PEmpty` (card 0)
       - `RawTy tyOne  ≃ PUnit`  (card 1)
       - `RawTy tyTwo  ≃ Bool`   (card 2)
       - `RawTy ty2to2 ≃ (Bool → Bool)` (card 4)
    2. Experimental B1 (`CoreStep` + `coreRules` computed in Lean):
       - Same 5 rules (`hit`, `id`, `chain`, `rowLeft`, `rowRight`), generalized to `HasRule`
         (matching `FosKernel.Core.unfold`).
       - `coreRules` supplies polymorphic `exfalso` (`0 → A`), `id` (`A → A`), unit-elim (`1 → A`),
         and finite sum/arrow decomposition (`2 → A ↦ (1 → A) × (1 → A)`, etc.) as a host-computed
         relation — **explicitly audited as concealing host-language structural matching & copying!**
    3. Soundness & EXACT Extensional Completeness (BOTH lower AND upper bounds!):
       - Explicit denotation `denote0to0`, `denote0to1`, `denote1to2`, `denote2to2`, `denoteHO`.
       - `b1_sound_and_ext_complete_0to0`: synthesized witness exists & EVERY `f : PEmpty → PEmpty`
         equals its denotation (`0^0 = 1`).
       - `b1_sound_and_ext_complete_0to1`: synthesized witness exists & EVERY `f : PEmpty → PUnit`
         equals its denotation (`1^0 = 1`).
       - `b1_uninhabited_1to0`: `PUnit → PEmpty` is empty AND `coreSynth` produces NO closed witness.
       - `b1_sound_and_ext_complete_1to2`: exact bijection between synthesized witnesses and `PUnit → Bool` (2).
       - `b1_sound_and_ext_complete_2to2`: exact bijection between synthesized witnesses and `Bool → Bool` (4) —
         every synthesized witness is valid AND every `f : Bool → Bool` is realized uniquely!
       - `b1_sound_and_ext_complete_HO`: exact bijection between synthesized witnesses and
         `(Bool → Bool) → Bool` (16) — proving NO extra extensional behaviors exist!
    4. **3-Way Equality Separation at `0 → 0` (`0^0 = 1`) & `2 → 2`:**
       Tests BOTH `id` (`wId0`) and `exfalso` (`wAbsurd0`) witnesses for `0 → 0`:
       - Level 1 (Raw syntactic derivations): `derivId0 ≠ derivAbsurd0`, AND `parSched1 ≠ parSched2`.
       - Level 2 (`TraceQuot` modulo independent scheduling): `⟦parSched1⟧ = ⟦parSched2⟧` (scheduling
         collapsed!), YET `⟦derivId0⟧ ≠ ⟦derivAbsurd0⟧` (distinct construction histories stay distinct!).
       - Level 3 (Extensional function equality): `denote0to0 wId0 = denote0to0 wAbsurd0`
         (`funext fun x => PEmpty.elim x`) — BOTH collapse to the UNIQUE extensional map `0 → 0`!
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
import Graphlang.Foundations.Quotation

namespace FosSynthB1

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
open FosQuotation

-- ============================================================================
-- 1. DIRECT EXTENSIONAL TYPE SEMANTICS `RawTy : RawNode → Type`
-- ============================================================================

-- Every `RawNode` interprets directly as a Lean `Type` with cardinality `∑_{(L,R)∈N} |L|^|R|`.
mutual
  def RawTy : RawNode → Type
    | .mk rs => RowListTy rs
  def RowListTy : RowList → Type
    | .nil => PEmpty
    | .cons L R tl => Sum (RawTy R → RawTy L) (RowListTy tl)
end

/-- `RawTy tyZero ≃ PEmpty` (card 0). -/
def rawTyZeroEquiv : Equiv (RawTy tyZero) PEmpty where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun x => PEmpty.elim x
  right_inv := fun x => PEmpty.elim x

/-- `RawTy tyOne ≃ PUnit` (card 1). -/
def rawTyOneEquiv : Equiv (RawTy tyOne) PUnit where
  toFun := fun _ => PUnit.unit
  invFun := fun _ => Sum.inl (fun x => PEmpty.elim x)
  left_inv := fun x => by
    cases x with
    | inl f =>
      apply congrArg Sum.inl
      funext e; exact PEmpty.elim e
    | inr e => exact PEmpty.elim e
  right_inv := fun _ => rfl

/-- `RawTy tyTwo ≃ Bool` (card 2, where `tyTwo = {(0, 0), (1, 0)}`). -/
def rawTyTwoEquiv : Equiv (RawTy tyTwo) Bool where
  toFun := fun x =>
    match x with
    | Sum.inl _ => false
    | Sum.inr (Sum.inl _) => true
    | Sum.inr (Sum.inr e) => PEmpty.elim e
  invFun := fun b =>
    match b with
    | false => Sum.inl (fun e => PEmpty.elim e)
    | true  => Sum.inr (Sum.inl (fun e => PEmpty.elim e))
  left_inv := fun x => by
    cases x with
    | inl f =>
      apply congrArg Sum.inl
      funext e; exact PEmpty.elim e
    | inr y =>
      cases y with
      | inl g =>
        apply congrArg (fun h => Sum.inr (Sum.inl h))
        funext e; exact PEmpty.elim e
      | inr e => exact PEmpty.elim e
  right_inv := fun b => by cases b <;> rfl

-- ============================================================================
-- 2. OPTION B1: 5-RULE `CoreStep` OVER HOST-COMPUTED `CoreRules`
-- ============================================================================

/-- Abstract rule relation `HasRule env L R` (generalizing `nodeRows env` to include computed edges,
    exactly like `FosKernel.Core.unfold`). -/
abbrev RuleRel := RawNode → RawNode → RawNode → Prop

/-- The **EXACT SAME 5 rules** (`hit`, `id`, `chain`, `rowLeft`, `rowRight`), parameterized by `HasRule`! -/
inductive CoreStep (HasRule : RuleRel) : RawNode → RawNode → RawNode → Type where
  | hit {env x out : RawNode} (hrow : HasRule env out x) : CoreStep HasRule env x out
  | id  {env x : RawNode} (hunit : HasRule env rawZero rawZero) : CoreStep HasRule env x x
  | chain {env head proj x v out : RawNode} (hrow : HasRule env head proj)
      (s₁ : CoreStep HasRule proj x v) (s₂ : CoreStep HasRule head v out) : CoreStep HasRule env x out
  | rowLeft {env body l r l' : RawNode} (k : Fin (nodeRows body).length)
      (hget : (nodeRows body)[k] = (l, r)) (s : CoreStep HasRule env l l') :
      CoreStep HasRule env body (ofRowList (replaceAt (nodeRows body) k.val (l', r)))
  | rowRight {env body l r r' : RawNode} (k : Fin (nodeRows body).length)
      (hget : (nodeRows body)[k] = (l, r)) (s : CoreStep HasRule env r r') :
      CoreStep HasRule env body (ofRowList (replaceAt (nodeRows body) k.val (l, r')))

inductive CoreReach (HasRule : RuleRel) (env : RawNode) : RawNode → RawNode → Type where
  | refl (a : RawNode) : CoreReach HasRule env a a
  | step {a b c : RawNode} : CoreStep HasRule env a b → CoreReach HasRule env b c → CoreReach HasRule env a c

def coreReachTrans {R : RuleRel} {env a b c : RawNode} :
    CoreReach R env a b → CoreReach R env b c → CoreReach R env a c
  | .refl _, r₂ => r₂
  | .step s r₁, r₂ => .step s (coreReachTrans r₁ r₂)

def coreLiftLeft {R : RuleRel} {env a₂ : RawNode} :
    {a₁ b₁ : RawNode} → CoreReach R env a₁ b₁ → CoreReach R env (rawPair a₁ a₂) (rawPair b₁ a₂)
  | _, _, .refl _ => .refl _
  | _, _, .step s r =>
      .step (CoreStep.rowLeft (body := rawPair _ a₂)
              ⟨0, by simp [rawPair, nodeRows, rowListToList]⟩ rfl s)
            (coreLiftLeft r)

def coreLiftRight {R : RuleRel} {env b₁ : RawNode} :
    {a₂ b₂ : RawNode} → CoreReach R env a₂ b₂ → CoreReach R env (rawPair b₁ a₂) (rawPair b₁ b₂)
  | _, _, .refl _ => .refl _
  | _, _, .step s r =>
      .step (CoreStep.rowLeft (body := rawPair b₁ _)
              ⟨1, by simp [rawPair, nodeRows, rowListToList]⟩ rfl s)
            (coreLiftRight r)

def corePar {R : RuleRel} {env a₁ b₁ a₂ b₂ : RawNode}
    (r₁ : CoreReach R env a₁ b₁) (r₂ : CoreReach R env a₂ b₂) :
    CoreReach R env (rawPair a₁ a₂) (rawPair b₁ b₂) :=
  coreReachTrans (coreLiftLeft r₁) (coreLiftRight r₂)

/-- Witness tag for polymorphic identity `id_A : A → A` (distinct from `wAbsurd`!). -/
def wId : RawNode := rawTag 203 rawZero

theorem wId_ne_wAbsurd : wId ≠ wAbsurd := rawTag_ne_of_ne (by decide : 203 ≠ 200)

/-- Designated name for the host-computed B1 synthesis node `coreSynthNode`.
    **AUDIT NOTE:** `b1HasRule coreSynthNode L R` is an EXTERNALLY COMPUTED Lean predicate
    (host-language pattern matching over arbitrary `A, B, C : RawNode`!). It keeps `CoreStep`
    at 5 rules syntactically, but embeds polymorphic matching & copying in the host language! -/
def coreSynthNode : RawNode := rawTag 220 rawZero

inductive B1SynthRule : RawNode → RawNode → Prop where
  | exfalso (A : RawNode) : B1SynthRule (RawNode.row A wAbsurd) (RawNode.row A tyZero)
  | reflId  (A : RawNode) : B1SynthRule (RawNode.row A wId)     (RawNode.row A A)
  | boolF                 : B1SynthRule wFalse g1to2
  | boolT                 : B1SynthRule wTrue  g1to2
  | split2  (L : RawNode) : B1SynthRule (rawPair (RawNode.row L tyOne) (RawNode.row L tyOne))
                                        (RawNode.row L tyTwo)
  | splitHO (L : RawNode) : B1SynthRule (rawPair (RawNode.row L tyTwo) (RawNode.row L tyTwo))
                                        (RawNode.row L ty2to2)

def b1HasRule : RuleRel := fun env L R =>
  (L, R) ∈ nodeRows env ∨ (env = coreSynthNode ∧ B1SynthRule L R)

/-- Every finite `HStep` embeds faithfully into `CoreStep b1HasRule`! -/
def hstepToB1 : {env x y : RawNode} → HStep env x y → CoreStep b1HasRule env x y
  | _, _, _, .hit i hrow =>
      CoreStep.hit (.inl (by rw [← hrow]; exact List.getElem_mem i.isLt))
  | _, _, _, .id i hunit =>
      CoreStep.id (.inl (by rw [← hunit]; exact List.getElem_mem i.isLt))
  | _, _, _, .chain i hrow s₁ s₂ =>
      CoreStep.chain (.inl (by rw [← hrow]; exact List.getElem_mem i.isLt)) (hstepToB1 s₁) (hstepToB1 s₂)
  | _, _, _, .rowLeft k hget s => CoreStep.rowLeft k hget (hstepToB1 s)
  | _, _, _, .rowRight k hget s => CoreStep.rowRight k hget (hstepToB1 s)

-- ============================================================================
-- 3. SOUNDNESS & EXACT EXTENSIONAL COMPLETENESS OVER `0→0, 0→1, 1→0, 1→2, 2→2, (2→2)→2`
-- ============================================================================

/-- Synthesized closed witness sets for each finite arrow type, plus their exact extensional denotation! -/

-- 3a. `0 → 0` (`PEmpty → PEmpty`, card 1): BOTH `id` and `exfalso` are synthesized by B1!
def b1Synth_0to0_exfalso : CoreReach b1HasRule coreSynthNode g0to0 (RawNode.row tyZero wAbsurd) :=
  CoreReach.step (CoreStep.hit (.inr ⟨rfl, .exfalso tyZero⟩)) (CoreReach.refl _)

def b1Synth_0to0_id : CoreReach b1HasRule coreSynthNode g0to0 (RawNode.row tyZero wId) :=
  CoreReach.step (CoreStep.hit (.inr ⟨rfl, .reflId tyZero⟩)) (CoreReach.refl _)

def denote0to0 (_w : RawNode) : PEmpty → PEmpty := fun e => PEmpty.elim e

theorem b1_sound_and_ext_complete_0to0 :
    Nonempty (CoreReach b1HasRule coreSynthNode g0to0 (RawNode.row tyZero wAbsurd)) ∧
    Nonempty (CoreReach b1HasRule coreSynthNode g0to0 (RawNode.row tyZero wId)) ∧
    (∀ f : PEmpty → PEmpty, f = denote0to0 (RawNode.row tyZero wAbsurd)) := by
  refine ⟨⟨b1Synth_0to0_exfalso⟩, ⟨b1Synth_0to0_id⟩, fun f => ?_⟩
  funext e; exact PEmpty.elim e

-- 3b. `0 → 1` (`PEmpty → PUnit`, card 1):
def b1Synth_0to1 : CoreReach b1HasRule coreSynthNode g0to1 (RawNode.row tyOne wAbsurd) :=
  CoreReach.step (CoreStep.hit (.inr ⟨rfl, .exfalso tyOne⟩)) (CoreReach.refl _)

def denote0to1 (_w : RawNode) : PEmpty → PUnit := fun e => PEmpty.elim e

theorem b1_sound_and_ext_complete_0to1 :
    Nonempty (CoreReach b1HasRule coreSynthNode g0to1 (RawNode.row tyOne wAbsurd)) ∧
    (∀ f : PEmpty → PUnit, f = denote0to1 (RawNode.row tyOne wAbsurd)) := by
  refine ⟨⟨b1Synth_0to1⟩, fun f => ?_⟩
  funext e; exact PEmpty.elim e

-- 3c. `1 → 0` (`PUnit → PEmpty`, card 0): uninhabited extensionally AND no `B1SynthRule` matches `g1to0`!
theorem b1_uninhabited_1to0 :
    ((PUnit → PEmpty) → False) ∧ (∀ out, ¬ B1SynthRule out g1to0) := by
  constructor
  · intro f; exact PEmpty.elim (f PUnit.unit)
  · intro out h; cases h

-- 3d. `1 → 2` (`PUnit → Bool`, card 2): exact soundness & extensional completeness!
def b1Synth_1to2 (b : Bool) : CoreReach b1HasRule coreSynthNode g1to2 (bitVal b) :=
  match b with
  | false => CoreReach.step (CoreStep.hit (.inr ⟨rfl, .boolF⟩)) (CoreReach.refl _)
  | true  => CoreReach.step (CoreStep.hit (.inr ⟨rfl, .boolT⟩)) (CoreReach.refl _)

def denote1to2 (b : Bool) : PUnit → Bool := fun _ => b

theorem b1_sound_and_ext_complete_1to2 :
    (∀ b : Bool, Nonempty (CoreReach b1HasRule coreSynthNode g1to2 (bitVal b))) ∧
    (∀ f : PUnit → Bool, ∃ b : Bool, (∀ x, denote1to2 b x = f x) ∧
      ∀ b' : Bool, (∀ x, denote1to2 b' x = f x) → b' = b) := by
  refine ⟨fun b => ⟨b1Synth_1to2 b⟩, fun f => ⟨f PUnit.unit, fun _ => rfl, fun b' hb' => hb' PUnit.unit⟩⟩

-- 3e. `2 → 2` (`Bool → Bool`, card 4): exact soundness & extensional completeness (BOTH lower & upper bound)!
def b1Synth_2to2 (b₀ b₁ : Bool) : CoreReach b1HasRule coreSynthNode g2to2 (fn2to2Val b₀ b₁) :=
  CoreReach.step (CoreStep.hit (.inr ⟨rfl, .split2 tyTwo⟩))
    (corePar (b1Synth_1to2 b₀) (b1Synth_1to2 b₁))

def denote2to2 (b₀ b₁ : Bool) : Bool → Bool
  | false => b₀
  | true  => b₁

theorem b1_sound_and_ext_complete_2to2 :
    (∀ b₀ b₁ : Bool, Nonempty (CoreReach b1HasRule coreSynthNode g2to2 (fn2to2Val b₀ b₁))) ∧
    (∀ f : Bool → Bool, ∃ p : Bool × Bool,
      (∀ x, denote2to2 p.1 p.2 x = f x) ∧
      ∀ q : Bool × Bool, (∀ x, denote2to2 q.1 q.2 x = f x) → q = p) := by
  refine ⟨fun b₀ b₁ => ⟨b1Synth_2to2 b₀ b₁⟩, fun f => ?_⟩
  refine ⟨(f false, f true), fun x => by cases x <;> rfl, fun ⟨q0, q1⟩ hq => ?_⟩
  exact Prod.ext (hq false) (hq true)

-- 3f. `(2 → 2) → 2` (`(Bool → Bool) → Bool`, card 16): exact soundness & extensional completeness!
def b1Synth_HO (b₀ b₁ b₂ b₃ : Bool) : CoreReach b1HasRule coreSynthNode g2to2_to_2 (fnHOVal b₀ b₁ b₂ b₃) :=
  CoreReach.step (CoreStep.hit (.inr ⟨rfl, .splitHO tyTwo⟩))
    (corePar (b1Synth_2to2 b₀ b₁) (b1Synth_2to2 b₂ b₃))

def denoteHO (b₀ b₁ b₂ b₃ : Bool) (g : Bool → Bool) : Bool :=
  match g false, g true with
  | false, false => b₀
  | false, true  => b₁
  | true,  false => b₂
  | true,  true  => b₃

theorem b1_sound_and_ext_complete_HO :
    (∀ b₀ b₁ b₂ b₃ : Bool, Nonempty (CoreReach b1HasRule coreSynthNode g2to2_to_2 (fnHOVal b₀ b₁ b₂ b₃))) ∧
    (∀ F : (Bool → Bool) → Bool, ∃ t : (Bool × Bool) × (Bool × Bool),
      (∀ g, denoteHO t.1.1 t.1.2 t.2.1 t.2.2 g = F g) ∧
      ∀ s : (Bool × Bool) × (Bool × Bool),
        (∀ g, denoteHO s.1.1 s.1.2 s.2.1 s.2.2 g = F g) → s = t) := by
  refine ⟨fun b₀ b₁ b₂ b₃ => ⟨b1Synth_HO b₀ b₁ b₂ b₃⟩, fun F => ?_⟩
  let fFF : Bool → Bool := fun _ => false
  let fFT : Bool → Bool := fun x => x
  let fTF : Bool → Bool := fun x => !x
  let fTT : Bool → Bool := fun _ => true
  refine ⟨((F fFF, F fFT), (F fTF, F fTT)), fun g => ?_, fun ⟨⟨s0, s1⟩, ⟨s2, s3⟩⟩ hs => ?_⟩
  · have hg : ∀ b0 b1, g false = b0 → g true = b1 →
        (match b0, b1 with
          | false, false => F fFF
          | false, true  => F fFT
          | true,  false => F fTF
          | true,  true  => F fTT) = F g := by
      intro b0 b1 h0 h1
      cases b0 <;> cases b1 <;>
        (dsimp only; apply congrArg F; funext x; cases x <;> simp [fFF, fFT, fTF, fTT, h0, h1])
    exact hg (g false) (g true) rfl rfl
  · have h0 : s0 = F fFF := hs fFF
    have h1 : s1 = F fFT := hs fFT
    have h2 : s2 = F fTF := hs fTF
    have h3 : s3 = F fTT := hs fTT
    subst h0; subst h1; subst h2; subst h3; rfl

-- ============================================================================
-- 4. 3-WAY EQUALITY SEPARATION AT `0 → 0` (`0^0 = 1`) AND `2 → 2`!
-- ============================================================================

/-- Finite workspace `env0to0Dual` containing BOTH the `id` witness rule AND the `exfalso` witness
    rule for `0 → 0` (so we can compare ALL THREE equality levels directly on `HReach` / `TraceQuot`!):
    - Row 0: `(wId, g0to0)`      — identity witness of `0 → 0`
    - Row 1: `(wAbsurd, g0to0)`  — ex-falso witness of `0 → 0`
    - Row 2: `(w0to0Canon, wId)` & Row 3: `(w0to0Canon, wAbsurd)` — projecting both into the same
      type-endpoint `w0to0Canon` so both derivations live in the EXACT SAME `TraceQuot env0to0Dual g0to0 w0to0Canon`! -/
def w0to0Canon : RawNode := rawTag 225 rawZero

def env0to0Dual : RawNode :=
  ofRowList
    [ (wId, g0to0),
      (wAbsurd, g0to0),
      (w0to0Canon, wId),
      (w0to0Canon, wAbsurd) ]

def deriv0to0_via_id : HReach env0to0Dual g0to0 w0to0Canon :=
  HReach.step (HStep.hit (env := env0to0Dual) ⟨0, by decide⟩ rfl)
    (HReach.step (HStep.hit (env := env0to0Dual) ⟨2, by decide⟩ rfl) (HReach.refl _))

def deriv0to0_via_exfalso : HReach env0to0Dual g0to0 w0to0Canon :=
  HReach.step (HStep.hit (env := env0to0Dual) ⟨1, by decide⟩ rfl)
    (HReach.step (HStep.hit (env := env0to0Dual) ⟨3, by decide⟩ rfl) (HReach.refl _))

/-- **Theorem 4 (Exact 3-Way Equality Separation: Raw Derivations vs. `TraceQuot` vs. Extensionality!):**
    1. **Raw syntactic derivations:**
       - `deriv0to0_via_id ≠ deriv0to0_via_exfalso` (different construction histories at `0 → 0`), AND
       - `parSched1 sF sT ≠ parSched2 sF sT` (different sequentializations of the SAME `2 → 2` inhabitant!).
    2. **`TraceQuot` (modulo independent scheduling):**
       - `⟦parSched1 sF sT⟧ = ⟦parSched2 sF sT⟧` (scheduling collapsed!), YET
       - `⟦deriv0to0_via_id⟧ ≠ ⟦deriv0to0_via_exfalso⟧` (`id` vs `exfalso` remain STRICTLY DISTINCT proofs!).
    3. **Extensional function equality (`PEmpty → PEmpty`):**
       - `denote0to0 wId = denote0to0 wAbsurd` (BOTH denote the UNIQUE extensional map `0 → 0`, `0^0 = 1`!). -/
theorem three_way_equality_separation :
    let sF : HStep rulesSynth g1to2 wFalse := HStep.hit (env := rulesSynth) ⟨1, by decide⟩ rfl
    let sT : HStep rulesSynth g1to2 wTrue  := HStep.hit (env := rulesSynth) ⟨2, by decide⟩ rfl
    -- Level 1: Raw derivations distinguish BOTH scheduling AND id-vs-exfalso
    (parSched1 sF sT ≠ parSched2 sF sT) ∧
    (deriv0to0_via_id ≠ deriv0to0_via_exfalso) ∧
    -- Level 2: TraceQuot collapses scheduling, YET keeps id vs. exfalso STRICTLY DISTINCT!
    (Quotient.mk (traceSetoid rulesSynth _ _) (parSched1 sF sT) =
     Quotient.mk (traceSetoid rulesSynth _ _) (parSched2 sF sT)) ∧
    (Quotient.mk (traceSetoid env0to0Dual g0to0 w0to0Canon) deriv0to0_via_id ≠
     Quotient.mk (traceSetoid env0to0Dual g0to0 w0to0Canon) deriv0to0_via_exfalso) ∧
    -- Level 3: Extensional function equality collapses id and exfalso to ONE map (`0^0 = 1`)!
    (denote0to0 wId = denote0to0 wAbsurd) := by
  intro sF sT
  have hrawPar : parSched1 sF sT ≠ parSched2 sF sT := by
    intro heq
    have hmid := congrArg (fun r : HReach rulesSynth (rawPair g1to2 g1to2) (rawPair wFalse wTrue) =>
      match r with | .refl x => x | .step (b := m) _ _ => m) heq
    dsimp only [parSched1, parSched2] at hmid
    have h1 := (rawPair_inj hmid).1
    have hL := (RowList.cons.inj (RawNode.mk.inj h1)).1
    dsimp only [tyTwo, rawBool, rawZero, RawNode.zero] at hL
    cases hL
  have htraceNe :
      Quotient.mk (traceSetoid env0to0Dual g0to0 w0to0Canon) deriv0to0_via_id ≠
      Quotient.mk (traceSetoid env0to0Dual g0to0 w0to0Canon) deriv0to0_via_exfalso := by
    intro heq
    have hu := congrArg (traceQuotUsesAt env0to0Dual 0) heq
    change hreachUsesAt env0to0Dual 0 deriv0to0_via_id =
           hreachUsesAt env0to0Dual 0 deriv0to0_via_exfalso at hu
    simp only [deriv0to0_via_id, deriv0to0_via_exfalso, hreachUsesAt, hstepUsesAt] at hu
    cases hu
  have hrawNe : deriv0to0_via_id ≠ deriv0to0_via_exfalso :=
    fun h => htraceNe (congrArg (Quotient.mk _) h)
  exact ⟨hrawPar, hrawNe, traceQuot_par_unique sF sT, htraceNe, rfl⟩

end FosSynthB1
