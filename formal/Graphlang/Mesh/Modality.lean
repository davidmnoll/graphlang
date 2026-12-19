/-!
# Modalities

The third way an application uses graphlang: it evaluates part of a shared syntax tree
itself. A modality is one reading of the shared constructors. A subtree marked for a
modality is evaluated by that modality, and its result re-enters the surrounding one as a
literal. Values cross the boundary in the common node type `N`; a modality with a private
value type takes part by converting at its edge.

Two things are proved. Evaluation of a tree depends only on the modalities that occur in
it, so an application can supply or replace its own evaluator without affecting any other
part of the tree. And a boundary between a modality and itself cannot be observed when that
modality reads literals as they are.

Sources: fos modality rows (`MOD_PURE`, `MOD_EVAL`, …) and the open "modality parameter"
question in its language design, graphlang's two evaluators over one substrate
(`machine` / `rewrite`), robo1 `provider_input` (a host evaluates the steps bound to it).
-/

namespace Graphlang.Mesh

inductive Term (M N : Type) where
  | lit (n : N)
  | app (f x : Term M N)
  | box (m : M) (t : Term M N)

structure Modality (N : Type) where
  lit : N → N
  app : N → N → N

variable {M N : Type}

def evalIn (mods : M → Modality N) (m : M) : Term M N → N
  | .lit n => (mods m).lit n
  | .app f x => (mods m).app (evalIn mods m f) (evalIn mods m x)
  | .box m' t => (mods m).lit (evalIn mods m' t)

/-- The modalities a tree hands work to. -/
def Term.occurs : Term M N → List M
  | .lit _ => []
  | .app f x => f.occurs ++ x.occurs
  | .box m t => m :: t.occurs

/-- Evaluation is local: only the modalities named in the tree matter. -/
theorem evalIn_local {mods mods' : M → Modality N} :
    ∀ (t : Term M N) (m : M), mods m = mods' m → (∀ m' ∈ t.occurs, mods m' = mods' m') →
      evalIn mods m t = evalIn mods' m t
  | .lit n, m, hm, _ => by simp [evalIn, hm]
  | .app f x, m, hm, h => by
    simp only [evalIn, hm]
    rw [evalIn_local f m hm (fun m' h' => h m' (by simp [Term.occurs, h'])),
        evalIn_local x m hm (fun m' h' => h m' (by simp [Term.occurs, h']))]
  | .box m' t, m, hm, h => by
    simp only [evalIn, hm]
    rw [evalIn_local t m' (h m' (by simp [Term.occurs]))
        (fun m'' h' => h m'' (by simp [Term.occurs, h']))]

/-- A tree with no marked subtrees is evaluated by the surrounding modality alone. -/
theorem evalIn_unboxed {mods mods' : M → Modality N} {t : Term M N} {m : M}
    (hm : mods m = mods' m) (ht : t.occurs = []) : evalIn mods m t = evalIn mods' m t :=
  evalIn_local t m hm (by simp [ht])

variable [DecidableEq M]

/-- Remove every boundary between a modality and itself. -/
def flatten (m : M) : Term M N → Term M N
  | .lit n => .lit n
  | .app f x => .app (flatten m f) (flatten m x)
  | .box m' t => if m' = m then flatten m t else .box m' (flatten m' t)

/-- If modalities read literals as they are, a boundary between a modality and itself
cannot be observed. -/
theorem evalIn_flatten {mods : M → Modality N} (hlit : ∀ m n, (mods m).lit n = n) :
    ∀ (t : Term M N) (m : M), evalIn mods m (flatten m t) = evalIn mods m t
  | .lit _, _ => rfl
  | .app f x, m => by
    simp only [flatten, evalIn, evalIn_flatten hlit f m, evalIn_flatten hlit x m]
  | .box m' t, m => by
    by_cases h : m' = m
    · subst h
      simp only [flatten, ↓reduceIte, evalIn, hlit, evalIn_flatten hlit t m']
    · simp only [flatten, h, ↓reduceIte, evalIn, evalIn_flatten hlit t m']

end Graphlang.Mesh
