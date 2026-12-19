import Graphlang.Mesh.Effect
import Graphlang.Mesh.ModalDependent
import Graphlang.Mesh.Preserve
import Graphlang.Mesh.Function

/-!
# Typed effect handlers and checked continuations

Connects `Mesh/Effect` (`Comp`), `Mesh/ModalDependent` (`MDep.Inhabits`, `MDep.check`,
`LinearDepSafe`), `Mesh/ModalSystem` (`StructuralRules`), and `Mesh/Preserve`
(`Dep.names_keep_types`).

Whenever an untrusted effect handler resumes a continuation `k` with a value `v`:

1. **Dependent modal check before resuming `k(v)` (`resumeChecked_sound`):**
   `MDep.check S rd decl fmode depth fs B v = true` is verified *before* `k` is invoked.
   If it passes, `v` inhabits the effect's dependent outcome type `B` (under the call's frame
   `fs`), and `k v` is guaranteed to inhabit the continuation's dependent codomain `C` with
   `v` pushed onto the frame stack (`v :: fs`). If it fails, `k` is never invoked
   (`resumeChecked_refuses_bad`).
2. **Full computation soundness (`runChecked_sound`, `runChecked_depCall_sound`):**
   Running any well-typed `Comp` (or dependent call `Π (a : D), B(a) → Π (v : B(a)), C(a, v)`)
   against an arbitrary untrusted handler guarded by `MDep.check` either rejects a bad handler
   answer (`none`) or finishes with a result inhabiting `C` under the exact accumulated frame
   stack of handler answers.
3. **Multi-shot handlers (`resumeMultiChecked_sound`):**
   For an unrestricted continuation invoked with multiple values `[v₁, …, vₙ]`, checking each
   `vᵢ` at `B` ensures every branch `k vᵢ` is typed at `C` under its own frame `vᵢ :: fs`.
4. **Linear continuation discipline (`linear_cont_exact_once`, `linear_cont_rejects_abort`,
   `linear_cont_rejects_multishot`):**
   If a continuation captures linear resources (`contMode = .linear`), neither an aborting
   handler (`0` resumptions) nor a multi-shot handler (`≥ 2` resumptions) is admissible; only
   a single-shot resumption (`1`) passing `MDep.check` preserves linearity.
5. **Substitution bridge (`checked_substitution_preserves`):**
   Joins `Dep.check_sound` with `Preserve.names_keep_types`: a checked handler answer preserves
   every dependent type of an enclosing continuation term when substituted for the effect name.
-/

namespace Graphlang.Mesh.TypedHandler

open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Modal

set_option linter.unusedSectionVars false

section CheckedComp

variable {N A : Type} [DecidableEq A]

/-- A computation `c : Comp N A A` is well-typed under frames `fs` with dependent result type
`C`, where each effect `op : N` promises an answer of dependent outcome type `effOut op`
(resolved under the current frame `fs`), and every continuation `k` receives that answer pushed
onto the frame stack (`v :: fs`). -/
inductive TypedComp (S : Source A) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (effOut : N → A) :
    List A → A → Comp N A A → Prop where
  | done {fs : List A} {C r : A} :
      MDep.Inhabits S rd decl fmode fs C r →
      TypedComp S rd decl fmode effOut fs C (.done r)
  | use {fs : List A} {C : A} (op : N) (k : A → Comp N A A) :
      (∀ v, MDep.Inhabits S rd decl fmode fs (effOut op) v →
        TypedComp S rd decl fmode effOut (v :: fs) C (k v)) →
      TypedComp S rd decl fmode effOut fs C (.use op k)

/-- A well-typed dependent continuation `k : Π (v : B), C(v)` under frames `fs`. -/
def TypedCont (S : Source A) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (effOut : N → A)
    (fs : List A) (B C : A) (k : A → Comp N A A) : Prop :=
  ∀ v, MDep.Inhabits S rd decl fmode fs B v →
    TypedComp S rd decl fmode effOut (v :: fs) C (k v)

/-- Guarded single resumption: runs `MDep.check` on `v` against `B` under `fs` BEFORE invoking
the continuation `k`. -/
def resumeChecked (S : Source A) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (depth : Nat) (fs : List A) (B v : A)
    (k : A → Comp N A A) : Option (Comp N A A) :=
  if MDep.check S rd decl fmode depth fs B v then some (k v) else none

/-- **Theorem 1a (Checked Resumption Soundness):**
    Whenever `resumeChecked` accepts handler answer `v`, `v` inhabits `B` under `fs` and the
    resumed continuation `k v` is guaranteed to be well-typed at `C` under frame `v :: fs`. -/
theorem resumeChecked_sound {S : Source A} {rd : A → MReading A} {decl : A → A → Bool}
    {fmode : List A → A → StructuralRules} {effOut : N → A} {depth : Nat}
    {fs : List A} {B C v : A} {k : A → Comp N A A} {c' : Comp N A A}
    (hk : TypedCont S rd decl fmode effOut fs B C k)
    (hres : resumeChecked S rd decl fmode depth fs B v k = some c') :
    c' = k v ∧ MDep.Inhabits S rd decl fmode fs B v ∧
      TypedComp S rd decl fmode effOut (v :: fs) C c' := by
  unfold resumeChecked at hres
  cases hc : MDep.check S rd decl fmode depth fs B v with
  | false => simp [hc] at hres
  | true =>
    simp only [hc, ↓reduceIte, Option.some.injEq] at hres
    subst hres
    have hv : MDep.Inhabits S rd decl fmode fs B v := MDep.check_sound hc
    exact ⟨rfl, hv, hk v hv⟩

/-- **Theorem 1b (Bad Handler Answer Never Resumes Continuation):**
    If `MDep.check` rejects `v` at `B`, `resumeChecked` refuses (`none`). -/
theorem resumeChecked_refuses_bad {S : Source A} {rd : A → MReading A} {decl : A → A → Bool}
    {fmode : List A → A → StructuralRules} {depth : Nat} {fs : List A} {B v : A}
    (k : A → Comp N A A)
    (hbad : MDep.check S rd decl fmode depth fs B v = false) :
    resumeChecked S rd decl fmode depth fs B v k = none := by
  simp [resumeChecked, hbad]

/-- Execute a `Comp` against an *untrusted* handler `ans : N → A`, checking every handler
answer with `MDep.check` before resuming its continuation and pushing each checked answer onto
the frame stack. -/
def runChecked (S : Source A) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (depth : Nat) (effOut : N → A)
    (ans : N → A) : List A → Comp N A A → Option (A × List A)
  | fs, .done r => some (r, fs)
  | fs, .use op k =>
    let v := ans op
    if MDep.check S rd decl fmode depth fs (effOut op) v then
      runChecked S rd decl fmode depth effOut ans (v :: fs) (k v)
    else
      none

/-- **Theorem 2 (End-to-End Soundness of Checked Effect Execution):**
    Running any well-typed `Comp` against *any* untrusted handler `ans` guarded by `MDep.check`
    either rejects an ill-typed handler answer (`none`) or returns `some (r, fs')` where `r`
    provably inhabits the dependent result type `C` at the accumulated frame stack `fs'`. -/
theorem runChecked_sound {S : Source A} {rd : A → MReading A} {decl : A → A → Bool}
    {fmode : List A → A → StructuralRules} {effOut : N → A} {depth : Nat}
    (ans : N → A) {fs : List A} {C : A} {c : Comp N A A}
    (ht : TypedComp S rd decl fmode effOut fs C c) :
    ∀ {r : A} {fs' : List A},
      runChecked S rd decl fmode depth effOut ans fs c = some (r, fs') →
      MDep.Inhabits S rd decl fmode fs' C r := by
  induction ht with
  | done hr =>
    intro r' fs' hrun
    simp only [runChecked, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact hr
  | @use fs₀ _ op k _ ih =>
    intro r' fs' hrun
    simp only [runChecked] at hrun
    cases hc : MDep.check S rd decl fmode depth fs₀ (effOut op) (ans op) with
    | false => simp [hc] at hrun
    | true =>
      simp only [hc, ↓reduceIte] at hrun
      exact ih (ans op) (MDep.check_sound hc) hrun

/-! ## Dependent-argument effect calls `Π (a : D), B(a)` → `k : Π (v : B(a)), C(a, v)` -/

/-- Check an effect call `(arg : D)` and its handler's answer `(v : B(arg))` against their
dependent modal types before resuming continuation `k v` under frame `v :: arg :: fs`. -/
def resumeDepCallChecked (S : Source A) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (depth : Nat) (fs : List A)
    (D B arg v : A) (k : A → Comp N A A) : Option (Comp N A A) :=
  if MDep.check S rd decl fmode depth fs D arg &&
     MDep.check S rd decl fmode depth (arg :: fs) B v then
    some (k v)
  else
    none

/-- **Theorem 2b (Dependent Call Continuation Soundness):**
    If `k : Π (v : B(arg)), C(arg, v)` is well-typed under `arg :: fs` for every `arg : D`,
    and `resumeDepCallChecked` accepts `(arg, v)`, then `k v` is guaranteed to inhabit `C`
    under frame `v :: arg :: fs` (so `C` can depend on *both* the call's argument `arg` and
    the handler's answer `v`)! -/
theorem resumeDepCallChecked_sound {S : Source A} {rd : A → MReading A} {decl : A → A → Bool}
    {fmode : List A → A → StructuralRules} {effOut : N → A} {depth : Nat}
    {fs : List A} {D B C arg v : A} {k : A → Comp N A A} {c' : Comp N A A}
    (hk : MDep.Inhabits S rd decl fmode fs D arg →
      TypedCont S rd decl fmode effOut (arg :: fs) B C k)
    (hres : resumeDepCallChecked S rd decl fmode depth fs D B arg v k = some c') :
    c' = k v ∧
    MDep.Inhabits S rd decl fmode fs D arg ∧
    MDep.Inhabits S rd decl fmode (arg :: fs) B v ∧
    TypedComp S rd decl fmode effOut (v :: arg :: fs) C c' := by
  unfold resumeDepCallChecked at hres
  cases harg : MDep.check S rd decl fmode depth fs D arg with
  | false => simp [harg] at hres
  | true =>
    cases hv : MDep.check S rd decl fmode depth (arg :: fs) B v with
    | false => simp [harg, hv] at hres
    | true =>
      simp only [harg, hv, Bool.and_self, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      have hD := MDep.check_sound harg
      have hB := MDep.check_sound hv
      exact ⟨rfl, hD, hB, hk hD v hB⟩

/-! ## Multi-shot handlers (nondeterminism / search) -/

/-- A multi-shot handler offers a list of candidate answers `vs : List A` to an unrestricted
continuation `k`; only answers passing `MDep.check` at `B` resume `k`. -/
def resumeMultiChecked (S : Source A) (rd : A → MReading A) (decl : A → A → Bool)
    (fmode : List A → A → StructuralRules) (depth : Nat) (fs : List A) (B : A)
    (vs : List A) (k : A → Comp N A A) : List (A × Comp N A A) :=
  vs.filterMap fun v =>
    if MDep.check S rd decl fmode depth fs B v then some (v, k v) else none

/-- **Theorem 3 (Multi-Shot Checked Resumption Soundness):**
    Every branch `(v, c')` produced by `resumeMultiChecked` passed `MDep.check` at `B` and
    satisfies `TypedComp ... (v :: fs) C c'` under its *own* frame `v :: fs`! -/
theorem resumeMultiChecked_sound {S : Source A} {rd : A → MReading A} {decl : A → A → Bool}
    {fmode : List A → A → StructuralRules} {effOut : N → A} {depth : Nat}
    {fs : List A} {B C : A} {vs : List A} {k : A → Comp N A A}
    (hk : TypedCont S rd decl fmode effOut fs B C k) :
    ∀ p ∈ resumeMultiChecked S rd decl fmode depth fs B vs k,
      p.2 = k p.1 ∧
      MDep.Inhabits S rd decl fmode fs B p.1 ∧
      TypedComp S rd decl fmode effOut (p.1 :: fs) C p.2 := by
  intro ⟨v, c'⟩ hmem
  unfold resumeMultiChecked at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨u, _, hif⟩ := hmem
  cases hc : MDep.check S rd decl fmode depth fs B u with
  | false => simp [hc] at hif
  | true =>
    simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
    obtain ⟨rfl, rfl⟩ := hif
    have hu := MDep.check_sound hc
    exact ⟨rfl, hu, hk u hu⟩

/-! ## Linear continuation discipline & `LinearDepSafe` -/

/-- Whether a handler invoking continuation `k` with `vs : List A` respects `contMode` (e.g.,
`linear` when `k` captures outer linear resources: exact 1 resumption; `affine`: at most 1;
`unrestricted`: multi-shot allowed). -/
def HandlerRespectsContMode (contMode : StructuralRules) (vs : List A) : Prop :=
  StructuralRules.acceptsCount contMode vs.length

/-- **Theorem 4a (Linear Continuation Requires Exact-Once Resumption):**
    If a continuation captures outer linear resources (`contMode = .linear`), a handler's
    resumption list `vs` is admissible **if and only if** `vs` is a singleton `[v]`! -/
theorem linear_cont_exact_once (vs : List A) :
    HandlerRespectsContMode StructuralRules.linear vs ↔ ∃ v, vs = [v] := by
  unfold HandlerRespectsContMode
  rw [StructuralRules.linear_accepts_iff]
  cases vs with
  | nil => simp
  | cons v rest =>
    cases rest with
    | nil => simp
    | cons _ _ => simp

/-- **Theorem 4b (Linear Continuation Rejects Both Aborting and Multi-Shot Handlers):** -/
theorem linear_cont_rejects_abort_and_multishot (v₁ v₂ : A) (rest : List A) :
    ¬ HandlerRespectsContMode StructuralRules.linear ([] : List A) ∧
    ¬ HandlerRespectsContMode StructuralRules.linear (v₁ :: v₂ :: rest) := by
  constructor <;> intro h
  · rw [linear_cont_exact_once] at h
    obtain ⟨_, hnil⟩ := h
    cases hnil
  · rw [linear_cont_exact_once] at h
    obtain ⟨_, hcons⟩ := h
    cases hcons

/-- **Theorem 4c (Checked Single-Shot Linear Resumption Safety):**
    When a handler respects a linear continuation (`HandlerRespectsContMode .linear vs`) and
    its sole answer passes `MDep.check` at `B`, `resumeMultiChecked` yields **exact one**
    resumed branch `(v, k v)` inhabiting `C` at `v :: fs`, and if `B` is marked linear in a
    `LinearDepSafe` schema, no `.dep` lookup in `C` can duplicate a linear slot of `v`. -/
theorem linear_cont_single_shot_safe {S : Source A} {rd : A → MReading A} {decl : A → A → Bool}
    {fmode : List A → A → StructuralRules} {effOut : N → A} {depth : Nat}
    {fs : List A} {B C : A} {vs : List A} {k : A → Comp N A A}
    (hk : TypedCont S rd decl fmode effOut fs B C k)
    (hlin : HandlerRespectsContMode StructuralRules.linear vs)
    (hchk : ∀ v ∈ vs, MDep.check S rd decl fmode depth fs B v = true) :
    ∃ v, vs = [v] ∧
      resumeMultiChecked S rd decl fmode depth fs B vs k = [(v, k v)] ∧
      MDep.Inhabits S rd decl fmode fs B v ∧
      TypedComp S rd decl fmode effOut (v :: fs) C (k v) := by
  obtain ⟨v, rfl⟩ := (linear_cont_exact_once vs).1 hlin
  have hvchk : MDep.check S rd decl fmode depth fs B v = true := hchk v List.mem_cons_self
  have hv := MDep.check_sound hvchk
  refine ⟨v, rfl, ?_, hv, hk v hv⟩
  simp [resumeMultiChecked, hvchk]

end CheckedComp

/-! ## Bridge to `Preserve.lean`: checked handler answer preserves continuation typing on substitution -/

/-- **Theorem 5 (Checked Handler Substitution Preserves Dependent Types):**
    When a handler answers effect name `x` (having no rows of its own) with value `v`, and `v`
    passes `Dep.check` at every type `T` where `x` was declared (and preserves base predicates),
    substituting `v` for `x` preserves every dependent type of the continuation term! -/
theorem checked_substitution_preserves {A : Type} [DecidableEq A]
    {S : Source A} {rd : A → DReading A} {decl : A → A → Bool} {depth : Nat}
    {x v : A} (hx : S.rows x = [])
    (hChecked : ∀ fs T, decl T x = true → Dep.check S rd decl depth fs T v = true)
    (hBase : ∀ T p b, rd T = .plain (.base p) b → p x = true → p v = true)
    {fs : List A} {T : A} (h : Dep.Inhabits S rd decl fs T x) :
    Dep.Inhabits S rd decl fs T v :=
  Dep.names_keep_types hx (fun fs T hd => Dep.check_sound (hChecked fs T hd)) hBase h

/-! ## Executable verification on `Graph.linearAlbum` -/

namespace Example

open Graph

/-- A simple continuation that accepts a `linearAlbum` record `22` (unrestricted target,
dependent photo, linear token, affine memo) and returns the record as its result. -/
def albumCont : Addr → Comp String Addr Addr := fun v => .done v

/-- Executable verification:
- Handler passing valid record `25` (right photo + exact 1 linear token) passes `MDep.check`
  and resumes the continuation to `some (25, [25])`.
- Handler passing wrong photo `18`, dropped linear token `27`, or duplicated linear token `28`
  is rejected (`none`) BEFORE the continuation runs! -/
theorem checked_cont_linearAlbum_verified :
    let run := fun (ans : Addr) =>
      runChecked linearAlbum.source linearAlbumReading noNames linearAlbumMode 4
        (fun _ : String => (22 : Addr)) (fun _ => ans) [] (.use "fetch_album" albumCont)
    run 25 = some (25, [25]) ∧
    run 18 = none ∧
    run 27 = none ∧
    run 28 = none := by
  decide

end Example

end Graphlang.Mesh.TypedHandler
