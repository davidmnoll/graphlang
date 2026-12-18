import Graphlang.Mesh.Preserve

/-!
# Function types

A function type has a domain `D` and a codomain `B`. The domain is a product type, that is,
a set of declared slots (fos's `decls`), and an argument is a term of it (fos's `args`).
The codomain is read with the argument pushed as a frame, so it may depend on the argument:
this is `Π (a : D), B a`.

What a function *is* stays open, as it does in fos. `ap f a out` says "`f`, given `a`, can
answer `out`", and anything can stand behind it: rows stored in a node (`apRows`), the
kernel's steps under `f` as a scope (`apStep`), or a capability's handler. `f` has the
function type when every answer it gives to an argument of the domain is a term of the
codomain at that argument. Silence is allowed: nothing here says `f` answers.

Two limits, both deliberate for now:

- Arguments are data. A domain is judged by `Inhabits`, which has no function types in it,
  so a function cannot take a function. (A relation with the domain in a negative position
  has no largest typing to take, and the coinductive definition would stop meaning
  anything.)
- A function cannot be checked on its own unless its arguments can be listed
  (`checkFun`). What can always be checked is one application (`IsFun.apply` with
  `check_sound`): given this argument, is this answer of the type the codomain becomes.
-/

namespace Graphlang.Mesh.Dep

open Source

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-- `f` is a function from `D` to `B`, where `B` may read the argument as frame 0. -/
def IsFun (S : Source A) (rd : A → DReading A) (decl : A → A → Bool) (ap : A → A → A → Prop)
    (fs : List A) (D B f : A) : Prop :=
  ∀ a out, Inhabits S rd decl fs D a → ap f a out → Inhabits S rd decl (a :: fs) B out

/-- Application: an answer to a typed argument has the codomain's type at that argument. -/
theorem IsFun.apply {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {ap : A → A → A → Prop} {fs : List A} {D B f a out : A} (hf : IsFun S rd decl ap fs D B f)
    (ha : Inhabits S rd decl fs D a) (h : ap f a out) : Inhabits S rd decl (a :: fs) B out :=
  hf a out ha h

/-- Composition. The second function's types may read both the first function's argument
and its answer. -/
theorem IsFun.comp {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {ap : A → A → A → Prop} {fs : List A} {D B C f g a v out : A}
    (hf : IsFun S rd decl ap fs D B f)
    (hg : ∀ a, Inhabits S rd decl fs D a → IsFun S rd decl ap (a :: fs) B C g)
    (ha : Inhabits S rd decl fs D a) (h₁ : ap f a v) (h₂ : ap g v out) :
    Inhabits S rd decl (v :: a :: fs) C out :=
  hg a ha v out (hf a v ha h₁) h₂

/-- An answer stays in the codomain while it is evaluated. -/
theorem IsFun.preserved {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {ap : A → A → A → Prop} {P : A → Prop} {top : A → A → Prop} {fs : List A}
    {D B f a out out' : A}
    (hRd : ∀ T d s, rd T = .dep d s → P s)
    (hAtom : ∀ T x, decl T x = true → S.rows x = [])
    (hTop : ∀ fs T w w', top w w' → Inhabits S rd decl fs T w → Inhabits S rd decl fs T w')
    (hBase : ∀ T p b w w', rd T = .plain (.base p) b → p w = true → Moves S P top w w' →
      p w' = true)
    (hf : IsFun S rd decl ap fs D B f) (ha : Inhabits S rd decl fs D a) (h : ap f a out)
    (m : Moves S P top out out') : Inhabits S rd decl (a :: fs) B out' :=
  Dep.preserved hRd hAtom hTop hBase (hf a out ha h) (.inr m) (Agree.refl _)

/-! ## Two ways to be a function -/

/-- A function stored as rows: `(out, a)` answers `out` to `a`. -/
def apRows (S : Source A) (f a out : A) : Prop := (out, a) ∈ S.rows f

/-- A function as a scope: the kernel steps `a` to `out` under `f`. -/
def apStep (S : Source A) (b : Builder S) (f a out : A) : Prop := Step S b f a out

/-- Whatever a stored function answers, it answers as a scope too. -/
theorem apRows_apStep {S : Source A} {b : Builder S} {f a out : A} (h : apRows S f a out) :
    apStep S b f a out := .hit h

/-! ## Checking a function whose arguments can be listed -/

/-- Check `f` on each listed argument that is in the domain, against every answer `run`
finds. -/
def checkFun (S : Source A) (rd : A → DReading A) (decl : A → A → Bool) (n : Nat)
    (fs : List A) (D B f : A) (args : List A) (run : A → A → List A) : Bool :=
  args.all fun a => !(check S rd decl n fs D a) || (run f a).all (check S rd decl n (a :: fs) B)

/-- If the listed arguments are all the checker has to consider and `run` finds every
answer, a function that passes is a function. -/
theorem checkFun_sound {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {ap : A → A → A → Prop} {n : Nat} {fs : List A} {D B f : A} {args : List A}
    {run : A → A → List A}
    (hArgs : ∀ a, Inhabits S rd decl fs D a → a ∈ args ∧ check S rd decl n fs D a = true)
    (hRun : ∀ a out, ap f a out → out ∈ run f a)
    (h : checkFun S rd decl n fs D B f args run = true) : IsFun S rd decl ap fs D B f := by
  intro a out ha hap
  obtain ⟨hmem, hc⟩ := hArgs a ha
  simp only [checkFun, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h a hmem with h | h
  · rw [hc] at h; cases h
  · exact check_sound (h out (hRun a out hap))

/-- All the answers a stored function gives to `a`. -/
def runRows (S : Source A) (f a : A) : List A := S.under f a

theorem runRows_complete {S : Source A} {f a out : A} (h : apRows S f a out) :
    out ∈ runRows S f a := mem_under.2 h

end Dep

/-! ## The photo for a target, as a function -/

namespace Graph

open Source

/-- The album of `Mesh/Dependent`, with: 21 the domain `{target : Target}`, 22 the argument
with target 3, 23 the function taking each target to one of its photos, and 24 a table that
answers target 2 with a photo of target 3. -/
def albumFun : Graph :=
  album ++ [(21, [(10, 4)]), (22, [(9, 4)]), (23, [(15, 19), (16, 22)]), (24, [(16, 19)])]

def albumFunReading : Addr → DReading Addr
  | 13 => .dep 0 4
  | 14 => .plain .product true
  | 21 => .plain .product true
  | _ => .plain .sum true

/-- Each answer of 23 is a photo of the target it was asked about. -/
example : Dep.checkFun albumFun.source albumFunReading noNames 4 [] 21 13 23 [19, 22]
    (Dep.runRows albumFun.source) = true := by decide

/-- 24 answers with a photo of the wrong target, and is refused. -/
example : Dep.checkFun albumFun.source albumFunReading noNames 4 [] 21 13 24 [19, 22]
    (Dep.runRows albumFun.source) = false := by decide

/-- One application, checked on its own: the codomain at argument 19 accepts photo 15. -/
example : Dep.check albumFun.source albumFunReading noNames 3 [19] 13 15 = true := by decide
example : Dep.check albumFun.source albumFunReading noNames 3 [19] 13 16 = false := by decide

end Graph

end Graphlang.Mesh
