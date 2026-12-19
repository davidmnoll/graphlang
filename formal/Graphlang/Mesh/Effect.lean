/-!
# Capabilities, and variables as a special case

A computation either is finished or uses a capability by name and waits to be continued
with the answer (`Comp`). Handling a capability means saying what happens at each use; the
handler is given the rest of the computation, the continuation, and decides how to go on.

A **variable** is a capability whose handler continues with the variable's value, every
time. `bindVar x v` is that handler. What it does is exactly substitution: handling `x` as
a variable with value `v` is the same as replacing every reference to `x` by `v`
(`bindVar_denote`). So a variable needs nothing of its own. It is a capability like any
other, and the only thing special is how simple its handler is.

A name nothing handles is **unbound**. A computation that reaches one cannot go on, and
`run` reports the name: a reference error (`run_ref`). Binding a name the computation never
uses changes nothing (`bindVar_unused`), and once every name is bound the computation
finishes (`run_closed`).

Writing a variable replaces the value later uses are continued with (`cell`).

Sources: fos's reading of a capability as a handler in scope, robo1 persistent facts,
pudding's pointers.
-/

namespace Graphlang.Mesh

/-- A computation: finished with a result, or using the capability `name` and waiting to be
continued with its answer. -/
inductive Comp (N V R : Type) where
  | done (r : R)
  | use (name : N) (k : V → Comp N V R)

namespace Comp

variable {N V R S : Type} [DecidableEq N]

/-- Go on with `k` once `c` is finished. -/
def andThen : Comp N V R → (R → Comp N V S) → Comp N V S
  | .done r, k => k r
  | .use n c, k => .use n fun v => andThen (c v) k

/-- The handler of a variable: wherever `x` is used, continue with `v`. Other names are left
for someone else to handle. -/
def bindVar (x : N) (v : V) : Comp N V R → Comp N V R
  | .done r => .done r
  | .use n k => if n = x then bindVar x v (k v) else .use n fun w => bindVar x v (k w)

/-- With nothing left to handle it, a use of a name is a reference error. -/
def run : Comp N V R → Except N R
  | .done r => .ok r
  | .use n _ => .error n

theorem bindVar_andThen (x : N) (v : V) : ∀ (c : Comp N V R) (k : R → Comp N V S),
    bindVar x v (andThen c k) = andThen (bindVar x v c) fun r => bindVar x v (k r)
  | .done r, k => rfl
  | .use n c, k => by
    by_cases h : n = x
    · simp only [andThen, bindVar, h, ↓reduceIte]
      exact bindVar_andThen x v (c v) k
    · simp only [andThen, bindVar, h, ↓reduceIte]
      congr 1
      funext w
      exact bindVar_andThen x v (c w) k

end Comp

/-- Expressions with references to names. -/
inductive Expr (N V : Type) where
  | val (v : V)
  | ref (name : N)
  | op (f : V → V → V) (a b : Expr N V)

namespace Expr

variable {N V : Type} [DecidableEq N]

/-- Evaluating an expression uses a capability at each reference. -/
def denote : Expr N V → Comp N V V
  | .val v => .done v
  | .ref n => .use n .done
  | .op f a b => (denote a).andThen fun x => (denote b).andThen fun y => .done (f x y)

/-- Replace every reference to `x` by `v`. -/
def subst (x : N) (v : V) : Expr N V → Expr N V
  | .val w => .val w
  | .ref n => if n = x then .val v else .ref n
  | .op f a b => .op f (subst x v a) (subst x v b)

def refs : Expr N V → List N
  | .val _ => []
  | .ref n => [n]
  | .op _ a b => refs a ++ refs b

/-- A variable is the capability that continues with its references replaced by its value. -/
theorem bindVar_denote (x : N) (v : V) : ∀ e : Expr N V,
    Comp.bindVar x v (denote e) = denote (subst x v e)
  | .val _ => rfl
  | .ref n => by
    by_cases h : n = x <;> simp [denote, subst, Comp.bindVar, h]
  | .op f a b => by
    simp only [denote, subst, Comp.bindVar_andThen, bindVar_denote x v a, bindVar_denote x v b]
    rfl

/-- Substituting for a name that is not referred to changes nothing. -/
theorem subst_unused (x : N) (v : V) : ∀ {e : Expr N V}, x ∉ refs e → subst x v e = e
  | .val _, _ => rfl
  | .ref n, h => by
    have : n ≠ x := fun hn => h (by simp [refs, hn])
    simp [subst, this]
  | .op f a b, h => by
    simp only [refs, List.mem_append, not_or] at h
    simp [subst, subst_unused x v h.1, subst_unused x v h.2]

/-- Binding a variable the computation never refers to changes nothing. -/
theorem bindVar_unused (x : N) (v : V) {e : Expr N V} (h : x ∉ refs e) :
    Comp.bindVar x v (denote e) = denote e := by
  rw [bindVar_denote, subst_unused x v h]

/-- A reference to a name nothing is bound to is a reference error. -/
theorem run_ref (n : N) : (denote (.ref n : Expr N V)).run = .error n := rfl

theorem andThen_done {R S : Type} (r : R) (k : R → Comp N V S) : (Comp.done r).andThen k = k r := rfl

/-- With no reference left, evaluation finishes. -/
theorem run_closed : ∀ {e : Expr N V}, refs e = [] → ∃ v, denote e = .done v
  | .val v, _ => ⟨v, rfl⟩
  | .ref n, h => by simp [refs] at h
  | .op f a b, h => by
    simp only [refs, List.append_eq_nil_iff] at h
    obtain ⟨x, hx⟩ := run_closed h.1
    obtain ⟨y, hy⟩ := run_closed h.2
    exact ⟨f x y, by simp [denote, hx, hy, Comp.andThen]⟩

end Expr

/-! ## Writing

The value a variable's handler continues with can be replaced. `cell` is the variable seen
from its handler's side: its state is the value, reading answers it, writing replaces it. -/

inductive VarOp (V : Type) where
  | get
  | set (v : V)

def cell {V : Type} : VarOp V → V → V × List V
  | .get, s => (s, [s])
  | .set v, _ => (v, [v])

section
variable {V : Type}

/-- Reading changes nothing. -/
theorem cell_get (s : V) : (cell .get s).1 = s := rfl

/-- What is read is what was last written. -/
theorem cell_get_set (v s : V) : cell .get (cell (.set v) s).1 = (v, [v]) := rfl

/-- A later write replaces an earlier one. -/
theorem cell_set_set (v w s : V) : (cell (.set w) (cell (.set v) s).1).1 = (cell (.set w) s).1 := rfl

/-- Writing the value it already has changes nothing. -/
theorem cell_set_same (s : V) : (cell (.set s) s).1 = s := rfl

end

end Graphlang.Mesh
