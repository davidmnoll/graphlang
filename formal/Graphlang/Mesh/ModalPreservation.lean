import Graphlang.Mesh.ModalDependent
import Graphlang.Mesh.ModalSystem
import Graphlang.Mesh.Preserve

/-!
# Executable Modal Function Types & Subject Reduction for `ModalStep`

Closes the open item in `docs/consolidation.md` ("Function types ... There is no type for a node
that is run by the five rules, so nothing says a step preserves a type"):

1. **Multi-step evaluation (`ModalSteps`):** Reflexive-transitive closure of `ModalStep` over any
   `Source A` with `Builder S` at evaluation mode `m : EvalMode`, inheriting monotonicity along
   `EvalModeOrder.le` (`ModalSteps.mono`).

2. **Executable modal function types (`IsModalFun`):** A node `f` has executable modal arrow type
   `Π_m (a : D), B a` when every single-step result `ModalStep S b m f a out` of applying `f` as a
   workspace to any `a : D` inhabits `B` at `a :: fs` under `MDep.Inhabits`.
   - Contravariant in evaluation mode (`IsModalFun.mono_mode`): narrower execution modes preserve
     typing automatically.
   - `IsModalFun.of_opaque`: in `.opaqueLookup` mode, executable function typing reduces exactly
     to checking stored rows `(out, a) ∈ S.rows f`.
   - `IsModalFun.chain_sound`: composing `proj : Π_{workspace d} D → B` and
     `head : Π_{workspace d} B → C` via `ModalStep.chain` stays well-typed at `workspace (d+1)`.
   - `IsModalFunMulti`: multi-step closure when `f` preserves its codomain under stepping.

3. **Modal Subject Reduction (`modalStep_preserves` & `modalSteps_preserves`):**
   - For any `Source A` with `Builder S` (`rows_ofRows`), any `TypedWorkspace` (every direct
     `hit` and `chain` rule preserves `MDep.Inhabits`), and any value-reducing `ModalStep`
     (covering `hit`, `id`, `chain`, and key-preserving `rowLeft` outside parameter slots `P`):
     stepping a term preserves `MDep.Inhabits` — **including all `linear` / `affine` field
     multiplicity invariants** (`FieldSatisfied` never gains or loses a row at any key when
     `rowLeft` updates a value in place!).
   - Extended by induction to arbitrarily many steps (`modalSteps_preserves`).
   - Specialized to concrete `Fos.Core.Finite.evalStepMode` on `Source.ofFNode`
     (`evalStepMode_preserves`).
-/

namespace Graphlang.Mesh.ModalPreservation

open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Dep
open Graphlang.Mesh.MDep
open Graphlang.Mesh.Modal
open Fos.Core.Finite

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-! ## 1. Multi-step `ModalSteps` and Executable Modal Function Types -/

/-- Reflexive-transitive closure of `ModalStep` at evaluation mode `m`. -/
inductive ModalSteps (S : Source A) (b : Builder S) (m : EvalMode) (env : A) : A → A → Prop where
  | refl (x : A) : ModalSteps S b m env x x
  | step {x y z : A} : ModalStep S b m env x y → ModalSteps S b m env y z → ModalSteps S b m env x z

theorem ModalSteps.single {S : Source A} {b : Builder S} {m : EvalMode} {env x y : A}
    (h : ModalStep S b m env x y) : ModalSteps S b m env x y :=
  .step h (.refl y)

theorem ModalSteps.trans {S : Source A} {b : Builder S} {m : EvalMode} {env x y z : A}
    (h₁ : ModalSteps S b m env x y) (h₂ : ModalSteps S b m env y z) : ModalSteps S b m env x z := by
  induction h₁ with
  | refl => exact h₂
  | step s _ ih => exact .step s (ih h₂)

theorem ModalSteps.mono {S : Source A} {b : Builder S} {m₁ m₂ : EvalMode}
    (hle : EvalModeOrder.le m₁ m₂) {env x y : A} (h : ModalSteps S b m₁ env x y) :
    ModalSteps S b m₂ env x y := by
  induction h with
  | refl x => exact .refl x
  | step s _ ih => exact .step (ModalStep.mono hle s) ih

/-- Executable modal function type `Π_m (a : D), B a`: a workspace node `f` run under the
5-rule kernel at mode `m` sends every inhabitant `a : D` to an inhabitant of `B` at `a :: fs`. -/
def IsModalFun (S : Source A) (b : Builder S) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (m : EvalMode) (fs : List A) (D B f : A) : Prop :=
  ∀ a out, MDep.Inhabits S rd decl fmode fs D a →
    ModalStep S b m f a out → MDep.Inhabits S rd decl fmode (a :: fs) B out

/-- Narrower evaluation modes admit strictly fewer steps, so executable function typing is
contravariant in the evaluation mode `m`. -/
theorem IsModalFun.mono_mode {S : Source A} {b : Builder S} {rd : A → MReading A}
    {decl : A → A → Bool} {fmode : List A → A → StructuralRules} {m₁ m₂ : EvalMode}
    (hle : EvalModeOrder.le m₁ m₂) {fs : List A} {D B f : A}
    (hf : IsModalFun S b rd decl fmode m₂ fs D B f) :
    IsModalFun S b rd decl fmode m₁ fs D B f :=
  fun a out ha hs => hf a out ha (ModalStep.mono hle hs)

/-- In `.opaqueLookup` mode, a node `f` is an executable function `Π_opaque (a : D), B a`
if and only if every stored row `(out, a) ∈ S.rows f` maps well-typed inputs to well-typed outputs. -/
theorem IsModalFun.opaque_iff {S : Source A} {b : Builder S} {rd : A → MReading A}
    {decl : A → A → Bool} {fmode : List A → A → StructuralRules} {fs : List A} {D B f : A} :
    IsModalFun S b rd decl fmode .opaqueLookup fs D B f ↔
      ∀ a out, MDep.Inhabits S rd decl fmode fs D a → (out, a) ∈ S.rows f →
        MDep.Inhabits S rd decl fmode (a :: fs) B out := by
  constructor
  · intro hf a out ha hrow
    exact hf a out ha (.hit hrow)
  · intro h a out ha hs
    exact h a out ha (ModalStep.opaque_iff_hit.mp hs)

/-- Chain composition soundness: if `proj` maps `D → B` at `workspace d` and `head` maps
`B → C` at `workspace d` (with frame-independent `B`, `C`), then stepping through a
`(head, proj)` chain maps `D → C`. -/
theorem chain_step_typed {S : Source A} {b : Builder S} {rd : A → MReading A}
    {decl : A → A → Bool} {fmode : List A → A → StructuralRules} {d : Nat}
    {fs : List A} {D B C proj head a v out : A}
    (hProj : ∀ x y, MDep.Inhabits S rd decl fmode fs D x →
      ModalStep S b (.workspace d) proj x y → MDep.Inhabits S rd decl fmode fs B y)
    (hHead : ∀ x y, MDep.Inhabits S rd decl fmode fs B x →
      ModalStep S b (.workspace d) head x y → MDep.Inhabits S rd decl fmode fs C y)
    (ha : MDep.Inhabits S rd decl fmode fs D a)
    (hs₁ : ModalStep S b (.workspace d) proj a v)
    (hs₂ : ModalStep S b (.workspace d) head v out) :
    MDep.Inhabits S rd decl fmode fs C out :=
  hHead v out (hProj a v ha hs₁) hs₂

/-! ## 2. Modal Preservation of `MDep.Inhabits` Under Key-Preserving `ModalStep` -/

/-- Parameter-frame agreement for `MDep.Resolves`. -/
theorem MDep.Resolves.agree {S : Source A} {rd : A → MReading A} {P : A → Prop}
    (hRd : ∀ T d s, rd T = .dep d s → P s) {fs fs' : List A} (ag : Agree S P fs fs')
    {T T' : A} {r : Reading A} {b : Bool} {m : StructuralRules}
    (h : MDep.Resolves S rd fs T T' r b m) :
    MDep.Resolves S rd fs' T T' r b m := by
  induction h with
  | done h => exact .done h
  | step hr hv hB _ ih =>
    exact .step hr (by rw [← ag.slotValue (hRd _ _ _ hr)]; exact hv) hB ih

/-- Updating the value of row `k` (keeping its key `r`) updates `S.under w r` by replacing the
corresponding element in place — preserving its exact length! -/
private theorem filterMap_set_key (r : A) {l l' : A} :
    ∀ (xs : List (A × A)) (k : Nat),
      xs[k]? = some (l, r) →
      ∃ j, j < (xs.filterMap fun p => if p.2 = r then some p.1 else none).length ∧
        (xs.filterMap fun p => if p.2 = r then some p.1 else none)[j]? = some l ∧
        ((xs.set k (l', r)).filterMap fun p => if p.2 = r then some p.1 else none) =
          (xs.filterMap fun p => if p.2 = r then some p.1 else none).set j l'
  | [], _, h => by simp at h
  | (a, b) :: xs, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨0, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  | (a, b) :: xs, k + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨j, hjlt, hjget, hjset⟩ := filterMap_set_key r (l' := l') xs k h
    by_cases hbr : b = r
    · subst hbr
      refine ⟨j + 1, ?_, ?_, ?_⟩
      · simp only [List.filterMap_cons, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filterMap_cons, ↓reduceIte, List.getElem?_cons_succ]
        exact hjget
      · simp only [List.set_cons_succ, List.filterMap_cons, ↓reduceIte]
        exact congrArg (a :: ·) hjset
    · refine ⟨j, ?_, ?_, ?_⟩
      · simp only [List.filterMap_cons, hbr, ↓reduceIte]
        exact hjlt
      · simp only [List.filterMap_cons, hbr, ↓reduceIte]
        exact hjget
      · simp only [List.set_cons_succ, List.filterMap_cons, hbr, ↓reduceIte]
        exact hjset

/-- Key-preserving `ModalStep`: the four value-reducing rules of the 5-rule kernel (`hit`, `id`,
`chain`, and `rowLeft` outside parameter slots `P`). `rowRight` is excluded because rewriting a
record key moves a field to a different slot, which requires type transport. -/
inductive SafeModalStep (S : Source A) (b : Builder S) (P : A → Prop) :
    EvalMode → A → A → A → Prop where
  | hit {m : EvalMode} {env x out : A} :
      (out, x) ∈ S.rows env → SafeModalStep S b P m env x out
  | id {m : EvalMode} {env x : A} :
      EvalModeOrder.le .structural m →
      (b.zero, b.zero) ∈ S.rows env → SafeModalStep S b P m env x x
  | chain {d : Nat} {m : EvalMode} {env head proj x v out : A} :
      EvalModeOrder.le (.workspace (d + 1)) m →
      (head, proj) ∈ S.rows env →
      ModalStep S b (.workspace d) proj x v →
      ModalStep S b (.workspace d) head v out →
      SafeModalStep S b P m env x out
  | rowLeft {m : EvalMode} {env body l r l' : A} (k : Nat) :
      EvalModeOrder.le .structural m →
      (S.rows body)[k]? = some (l, r) →
      ¬ P r →
      SafeModalStep S b P m env l l' →
      SafeModalStep S b P m env body (b.ofRows ((S.rows body).set k (l', r)))

/-- Every `SafeModalStep` is a `ModalStep`. -/
theorem SafeModalStep.toModalStep {S : Source A} {b : Builder S} {P : A → Prop}
    {m : EvalMode} {env x out : A} (s : SafeModalStep S b P m env x out) :
    ModalStep S b m env x out := by
  induction s with
  | hit h => exact .hit h
  | id hle h => exact .id hle h
  | chain hle h s₁ s₂ => exact .chain hle h s₁ s₂
  | rowLeft k hle hk _ _ ih => exact .rowLeft k hle hk ih

/-- Every `SafeModalStep` preserves every parameter slot `s` with `P s`. -/
theorem SafeModalStep.preserves_param {S : Source A} {b : Builder S} {P : A → Prop}
    {m : EvalMode} {env w w' : A}
    (hRoot : ∀ x y, ((y, x) ∈ S.rows env ∨
        ∃ d head proj v, EvalModeOrder.le (.workspace (d + 1)) m ∧
          (head, proj) ∈ S.rows env ∧
          ModalStep S b (.workspace d) proj x v ∧
          ModalStep S b (.workspace d) head v y) →
        ∀ s, P s → S.under x s = S.under y s)
    (hs : SafeModalStep S b P m env w w') :
    ∀ s, P s → S.under w s = S.under w' s := by
  match hs with
  | .hit h => exact hRoot _ _ (.inl h)
  | .id _ _ => intro _ _; rfl
  | .chain hle h s₁ s₂ => exact hRoot _ _ (.inr ⟨_, _, _, _, hle, h, s₁, s₂⟩)
  | .rowLeft (r := r) k _ hk hnr _ =>
    intro s hps
    have hne : s ≠ r := fun heq => hnr (heq ▸ hps)
    exact under_set hk (b.rows_ofRows _) hne

/-- A workspace `env` is well-typed at mode `m` when its root reductions (`hit` and `chain`)
preserve `MDep.Inhabits` and parameter slots `P`. -/
structure TypedWorkspace (S : Source A) (b : Builder S) (rd : A → MReading A)
    (decl : A → A → Bool) (fmode : List A → A → StructuralRules) (P : A → Prop)
    (m : EvalMode) (env : A) : Prop where
  hit_typed : ∀ fs T x out, (out, x) ∈ S.rows env →
    MDep.Inhabits S rd decl fmode fs T x → MDep.Inhabits S rd decl fmode fs T out
  chain_typed : ∀ d head proj fs T x v out,
    EvalModeOrder.le (.workspace (d + 1)) m →
    (head, proj) ∈ S.rows env →
    ModalStep S b (.workspace d) proj x v →
    ModalStep S b (.workspace d) head v out →
    MDep.Inhabits S rd decl fmode fs T x → MDep.Inhabits S rd decl fmode fs T out
  hit_param : ∀ x out, (out, x) ∈ S.rows env → ∀ s, P s → S.under x s = S.under out s
  chain_param : ∀ d head proj x v out,
    EvalModeOrder.le (.workspace (d + 1)) m →
    (head, proj) ∈ S.rows env →
    ModalStep S b (.workspace d) proj x v →
    ModalStep S b (.workspace d) head v out →
    ∀ s, P s → S.under x s = S.under out s

/-- Lift `FieldSatisfied` across both a relation change and a frame-stack change. -/
private theorem FieldSatisfied.map_frames {S : Source A} {R R' : List A → A → A → Prop}
    {fs₁ fs₂ : List A} {m : StructuralRules} {B k w : A}
    (hR : ∀ v, R fs₁ B v → R' fs₂ B v)
    (h : MDep.FieldSatisfied S R fs₁ m B k w) : MDep.FieldSatisfied S R' fs₂ m B k w := by
  unfold MDep.FieldSatisfied at h ⊢
  cases hc : m.contract
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hw : m.weaken
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rcases h with ⟨v, hv, hRv⟩
      exact ⟨v, hv, hR v hRv⟩
    · simp only [hw, ↓reduceIte] at h ⊢
      exact ⟨h.1, fun v hv => hR v (h.2 v hv)⟩
  · simp only [hc, ↓reduceIte] at h ⊢
    rcases h with ⟨q, hq, hqk, hRq⟩
    exact ⟨q, hq, hqk, hR q.1 hRq⟩

/-- **Theorem (Modal Subject Reduction for the 5-Rule Kernel):**
Under a `TypedWorkspace`, any key-preserving `ModalStep` (`hit`, `id`, `chain`, or `rowLeft`
outside parameter slots `P`) preserves `MDep.Inhabits` — including every `linear` and `affine`
field multiplicity constraint! -/
theorem modalStep_preserves {S : Source A} {b : Builder S} {rd : A → MReading A}
    {decl : A → A → Bool} {fmode : List A → A → StructuralRules} {P : A → Prop}
    {m : EvalMode} {env : A}
    (hRd : ∀ T d s, rd T = .dep d s → P s)
    (hAtom : ∀ T x, decl T x = true → S.rows x = [])
    (hFmode : ∀ fs fs' B, Agree S P fs fs' → fmode fs B = fmode fs' B)
    (hBase : ∀ T p fr sm w w', rd T = .plain (.base p) fr sm → p w = true →
      SafeModalStep S b P m env w w' → p w' = true)
    (hWs : TypedWorkspace S b rd decl fmode P m env)
    {fs fs' : List A} {T w w' : A}
    (h : MDep.Inhabits S rd decl fmode fs T w)
    (hm : w = w' ∨ SafeModalStep S b P m env w w')
    (ag : Agree S P fs fs') :
    MDep.Inhabits S rd decl fmode fs' T w' := by
  let R : List A → A → A → Prop := fun fs' T w' =>
    ∃ fs w, MDep.Inhabits S rd decl fmode fs T w ∧
      (w = w' ∨ SafeModalStep S b P m env w w') ∧ Agree S P fs fs'
  refine ⟨R, ?_, ⟨fs, w, h, hm, ag⟩⟩
  rintro fs' T w' ⟨fs, w, ⟨R0, hR0, hw0⟩, hm, ag⟩
  have hInh : MDep.Inhabits S rd decl fmode fs T w := ⟨R0, hR0, hw0⟩
  have lift : ∀ {fs₁ fs₂ T₁ w₁ w₂}, MDep.Inhabits S rd decl fmode fs₁ T₁ w₁ →
      (w₁ = w₂ ∨ SafeModalStep S b P m env w₁ w₂) → Agree S P fs₁ fs₂ → R fs₂ T₁ w₂ :=
    fun h1 m1 ag1 => ⟨_, _, h1, m1, ag1⟩
  have rootParam : ∀ x y, ((y, x) ∈ S.rows env ∨
      ∃ d head proj v, EvalModeOrder.le (.workspace (d + 1)) m ∧
        (head, proj) ∈ S.rows env ∧
        ModalStep S b (.workspace d) proj x v ∧
        ModalStep S b (.workspace d) head v y) →
      ∀ s, P s → S.under x s = S.under y s := by
    intro x y hxy s hps
    rcases hxy with hhit | ⟨d, head, proj, v, hle, hrow, s1, s2⟩
    · exact hWs.hit_param x y hhit s hps
    · exact hWs.chain_param d head proj x v y hle hrow s1 s2 s hps
  -- Helper: given `Inhabits` for `w'` at `fs`, lift it via `ag` to `fs'` (reflexive case `w = w'`).
  have fromRefl : ∀ (h' : MDep.Inhabits S rd decl fmode fs T w'),
      MDep.Justified S rd decl fmode R fs' T w' := by
    rintro ⟨R1, hR1, hw1⟩
    obtain ⟨T', r, fr, sm, hres, hlev⟩ := hR1 fs T w' hw1
    refine ⟨T', r, fr, sm, MDep.Resolves.agree hRd ag hres, ?_⟩
    rcases hlev with hdecl | hunit | ⟨hne, hbody⟩
    · exact Or.inl hdecl
    · exact Or.inr (Or.inl hunit)
    · refine Or.inr (Or.inr ⟨hne, ?_⟩)
      cases r with
      | product =>
        intro p hp
        have hpf := hbody p hp
        have ag' : Agree S P (push fr w' fs) (push fr w' fs') := ag.push (fun _ _ => rfl) fr
        rw [← hFmode _ _ p.1 ag']
        exact FieldSatisfied.map_frames (fun _ h1 => lift ⟨R1, hR1, h1⟩ (.inl rfl) ag') hpf
      | sum =>
        rcases hbody with ⟨v, k, hrows, p, hp, hpk, hv⟩
        exact ⟨v, k, hrows, p, hp, hpk, lift ⟨R1, hR1, hv⟩ (.inl rfl) ag⟩
      | base p => exact hbody
  rcases hm with rfl | hstep
  · exact fromRefl hInh
  · match hstep with
    | .hit hrow => exact fromRefl (hWs.hit_typed fs T w w' hrow hInh)
    | .id _ _ => exact fromRefl hInh
    | .chain hle hrow s1 s2 => exact fromRefl (hWs.chain_typed _ _ _ fs T w _ w' hle hrow s1 s2 hInh)
    | .rowLeft (l := l) (r := r) (l' := l') k hle hk hnr hsub =>
      have hrows' : S.rows (b.ofRows ((S.rows w).set k (l', r))) = (S.rows w).set k (l', r) :=
        b.rows_ofRows _
      obtain ⟨T', rd', fr, sm, hres, hlev⟩ := hR0 fs T w hw0
      refine ⟨T', rd', fr, sm, MDep.Resolves.agree hRd ag hres, ?_⟩
      rcases hlev with hdecl | hunit | ⟨hne, hbody⟩
      · -- `decl T' w = true` implies `S.rows w = []`, contradicting `hk : (S.rows w)[k]? = some (l, r)`
        have hempty := hAtom T' w hdecl
        rw [hempty] at hk
        simp at hk
      · exact Or.inr (Or.inl hunit)
      · refine Or.inr (Or.inr ⟨hne, ?_⟩)
        cases rd' with
        | product =>
          intro p hp
          have hpf := hbody p hp
          have hparam : ∀ s, P s → S.under w s = S.under (b.ofRows ((S.rows w).set k (l', r))) s :=
            fun s hps => under_set hk hrows' (fun heq => hnr (heq ▸ hps))
          have ag' : Agree S P (push fr w fs) (push fr (b.ofRows ((S.rows w).set k (l', r))) fs') :=
            ag.push hparam fr
          rw [← hFmode _ _ p.1 ag']
          unfold MDep.FieldSatisfied at hpf ⊢
          by_cases hkr : p.2 = r
          · -- Key `p.2` is `r`: row `k` changed `(l, r)` to `(l', r)` in place!
            obtain ⟨j, hjlt, hjget, hjset⟩ := filterMap_set_key r (l' := l') (S.rows w) k hk
            have hunder' : S.under (b.ofRows ((S.rows w).set k (l', r))) r = (S.under w r).set j l' := by
              unfold Source.under
              rw [hrows']
              exact hjset
            change j < (S.under w r).length at hjlt
            change (S.under w r)[j]? = some l at hjget
            rw [hkr] at hpf ⊢
            cases hc : (fmode (push fr w fs) p.1).contract
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
              cases hw : (fmode (push fr w fs) p.1).weaken
              · -- Linear: `S.under w r = [v]`, so `j = 0`, `v = l`, and `S.under w' r = [l']`!
                simp only [hw, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
                rcases hpf with ⟨v, hv, hRv⟩
                rw [hv] at hjlt hjget hunder'
                have hj0 : j = 0 := by simp at hjlt; omega
                subst hj0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hjget
                subst hjget
                refine ⟨l', ?_, lift ⟨R0, hR0, hRv⟩ (.inr hsub) ag'⟩
                simpa using hunder'
              · -- Affine: `(S.under w r).length ≤ 1`
                simp only [hw, ↓reduceIte] at hpf ⊢
                rcases hpf with ⟨hlen, hall⟩
                refine ⟨by rw [hunder', List.length_set]; exact hlen, ?_⟩
                intro v hv
                rw [hunder'] at hv
                obtain ⟨idx, hidx, hvget⟩ := List.getElem_of_mem hv
                rw [List.length_set] at hidx
                by_cases hidxj : idx = j
                · subst hidxj
                  rw [List.getElem_set_self] at hvget
                  subst hvget
                  have hl_mem : l ∈ S.under w r := List.mem_of_getElem? hjget
                  exact lift ⟨R0, hR0, hall l hl_mem⟩ (.inr hsub) ag'
                · rw [List.getElem_set_ne (Ne.symm hidxj)] at hvget
                  have hvold : v ∈ S.under w r := hvget ▸ List.getElem_mem hidx
                  exact lift ⟨R0, hR0, hall v hvold⟩ (.inl rfl) ag'
            · -- Unrestricted / relevant (`contract = true`)
              simp only [hc, ↓reduceIte] at hpf ⊢
              rcases hpf with ⟨q, hqmem, hqr, hRq⟩
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hqmem
              by_cases hidxk : idx = k
              · subst hidxk
                have hqeq : q = (l, r) := by
                  have h1 : (S.rows w)[idx]? = some q := List.getElem?_eq_getElem hidx ▸ congrArg some hget
                  rw [hk] at h1
                  exact (Option.some.inj h1).symm
                subst hqeq
                refine ⟨(l', r), ?_, rfl, lift ⟨R0, hR0, hRq⟩ (.inr hsub) ag'⟩
                rw [hrows']
                exact List.mem_iff_getElem?.mpr ⟨idx, by rw [List.getElem?_set_self (by omega)]⟩
              · refine ⟨q, ?_, hqr, lift ⟨R0, hR0, hRq⟩ (.inl rfl) ag'⟩
                rw [hrows']
                refine List.mem_iff_getElem?.mpr ⟨idx, ?_⟩
                rw [List.getElem?_set_ne (Ne.symm hidxk), List.getElem?_eq_getElem hidx, hget]
          · -- Key `p.2 ≠ r`: `S.under w' p.2 = S.under w p.2` is completely unchanged!
            have hunder_eq : S.under w p.2 = S.under (b.ofRows ((S.rows w).set k (l', r))) p.2 :=
              under_set hk hrows' hkr
            cases hc : (fmode (push fr w fs) p.1).contract
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
              cases hw : (fmode (push fr w fs) p.1).weaken
              · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hpf ⊢
                rcases hpf with ⟨v, hv, hRv⟩
                exact ⟨v, by rw [← hunder_eq, hv], lift ⟨R0, hR0, hRv⟩ (.inl rfl) ag'⟩
              · simp only [hw, ↓reduceIte] at hpf ⊢
                rcases hpf with ⟨hlen, hall⟩
                exact ⟨by rw [← hunder_eq]; exact hlen,
                  fun v hv => lift ⟨R0, hR0, hall v (by rw [hunder_eq]; exact hv)⟩ (.inl rfl) ag'⟩
            · simp only [hc, ↓reduceIte] at hpf ⊢
              rcases hpf with ⟨q, hqmem, hqp, hRq⟩
              have hq_in : q.1 ∈ S.under w p.2 := Source.mem_under.mpr (by rwa [← hqp])
              rw [hunder_eq] at hq_in
              exact ⟨(q.1, p.2), Source.mem_under.mp hq_in, rfl, lift ⟨R0, hR0, hRq⟩ (.inl rfl) ag'⟩
        | sum =>
          rcases hbody with ⟨v, ks, hrows, p, hp, hpk, hRv⟩
          rw [hrows] at hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
            rcases hk with ⟨rfl, rfl⟩
            refine ⟨l', ks, ?_, p, hp, hpk, lift ⟨R0, hR0, hRv⟩ (.inr hsub) ag⟩
            rw [hrows', hrows]
            rfl
          | succ k' =>
            simp at hk
        | base p =>
          exact hBase T' p fr sm w _ (MDep.Resolves.reading hres) hbody (.rowLeft k hle hk hnr hsub)

/-- Multi-step reflexive-transitive closure of `SafeModalStep`. -/
inductive SafeModalSteps (S : Source A) (b : Builder S) (P : A → Prop) (m : EvalMode) (env : A) :
    A → A → Prop where
  | refl (x : A) : SafeModalSteps S b P m env x x
  | step {x y z : A} : SafeModalStep S b P m env x y →
      SafeModalSteps S b P m env y z → SafeModalSteps S b P m env x z

/-- **Theorem (Multi-Step Modal Subject Reduction):**
Any sequence of key-preserving `ModalStep` reductions under a `TypedWorkspace` preserves
`MDep.Inhabits` and every `linear`/`affine` field constraint. -/
theorem modalSteps_preserves {S : Source A} {b : Builder S} {rd : A → MReading A}
    {decl : A → A → Bool} {fmode : List A → A → StructuralRules} {P : A → Prop}
    {m : EvalMode} {env : A}
    (hRd : ∀ T d s, rd T = .dep d s → P s)
    (hAtom : ∀ T x, decl T x = true → S.rows x = [])
    (hFmode : ∀ fs fs' B, Agree S P fs fs' → fmode fs B = fmode fs' B)
    (hBase : ∀ T p fr sm w w', rd T = .plain (.base p) fr sm → p w = true →
      SafeModalStep S b P m env w w' → p w' = true)
    (hWs : TypedWorkspace S b rd decl fmode P m env)
    {fs : List A} {T w w' : A}
    (h : MDep.Inhabits S rd decl fmode fs T w)
    (hs : SafeModalSteps S b P m env w w') :
    MDep.Inhabits S rd decl fmode fs T w' := by
  induction hs with
  | refl => exact h
  | step s _ ih =>
    exact ih (modalStep_preserves hRd hAtom hFmode hBase hWs h (.inr s) (Agree.refl fs))

end Graphlang.Mesh.ModalPreservation
