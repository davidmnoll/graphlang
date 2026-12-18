import Graphlang.Mesh.Dependent
import Graphlang.Mesh.Step

/-!
# Evaluation keeps terms in their types

fos keeps two things apart: what a term can reach by stepping, and what inhabits a type.
This file connects them in one direction: a term of a type is still a term of that type
after it steps. That is what lets the answer to a typed query be used at the query's type
while it is still being evaluated.

A move (`Moves`) is either a rewrite of the whole term (`top`, left abstract: a name being
replaced by its value is one) or a move inside the value of one row, which leaves the row's
key alone. Two things are asked for:

- **Parameter slots stay put.** `P` marks the slots that types read. Families read only
  those, and a move never happens inside one. Without this a field's type could change
  under it: `{target: x, photo: p}` is typed with `p` a photo of `x`, and rewriting `x`
  would ask for `p` to be a photo of something else. fos's design notes call the missing
  piece transport along an equality; here the case is excluded, not solved.
- **Rewrites of the whole term keep its types** (`hTop`), and base types keep accepting a
  term as it moves (`hBase`). `names_keep_types` gives the first for an environment that
  gives each name a value of the type the name was declared at.

A step that rewrites a key (the kernel's `rowRight`) is not a move: it takes a row to
another slot, so the type would have to move with it.
-/

namespace Graphlang.Mesh.Dep

open Source

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-- `w` moves to `w'`: by a rewrite of the whole, or inside the value of a row whose key is
not a parameter slot. -/
inductive Moves (S : Source A) (P : A → Prop) (top : A → A → Prop) : A → A → Prop where
  | root {w w' : A} : top w w' → Moves S P top w w'
  | row {w w' l r l' : A} (k : Nat) : (S.rows w)[k]? = some (l, r) → ¬ P r →
      Moves S P top l l' → S.rows w' = (S.rows w).set k (l', r) → Moves S P top w w'

/-- Two stacks of frames hold the same values in every parameter slot. -/
inductive Agree (S : Source A) (P : A → Prop) : List A → List A → Prop where
  | nil : Agree S P [] []
  | cons {a a' : A} {fs fs' : List A} : (∀ s, P s → S.under a s = S.under a' s) →
      Agree S P fs fs' → Agree S P (a :: fs) (a' :: fs')

theorem Agree.refl {S : Source A} {P : A → Prop} : ∀ fs : List A, Agree S P fs fs
  | [] => .nil
  | _ :: fs => .cons (fun _ _ => rfl) (Agree.refl fs)

theorem Agree.push {S : Source A} {P : A → Prop} {fs fs' : List A} (h : Agree S P fs fs')
    {w w' : A} (hw : ∀ s, P s → S.under w s = S.under w' s) (b : Bool) :
    Agree S P (push b w fs) (push b w' fs') := by
  cases b
  · exact h
  · exact .cons hw h

theorem Agree.slotValue {S : Source A} {P : A → Prop} {fs fs' : List A} (h : Agree S P fs fs')
    {s : A} (hs : P s) : ∀ d, slotValue S fs d s = slotValue S fs' d s := by
  induction h with
  | nil => intro d; rfl
  | cons hab _ ih =>
    intro d
    cases d with
    | zero => simp [Dep.slotValue, hab s hs]
    | succ d => simpa [Dep.slotValue] using ih d

theorem Resolves.agree {S : Source A} {rd : A → DReading A} {P : A → Prop}
    (hRd : ∀ T d s, rd T = .dep d s → P s) {fs fs' : List A} (ag : Agree S P fs fs')
    {T T' : A} {r : Reading A} {b : Bool} (h : Resolves S rd fs T T' r b) :
    Resolves S rd fs' T T' r b := by
  induction h with
  | done h => exact .done h
  | step hr hv hB _ ih => exact .step hr (by rw [← ag.slotValue (hRd _ _ _ hr)]; exact hv) hB ih

/-- Replacing a row by one with the same key changes nothing at any other key. -/
theorem filterMap_set {α β : Type} (f : α → Option β) {a b : α} (ha : f a = none)
    (hb : f b = none) : ∀ (xs : List α) (k : Nat), xs[k]? = some a →
      (xs.set k b).filterMap f = xs.filterMap f
  | [], _, h => by simp at h
  | x :: xs, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [ha, hb]
  | x :: xs, k + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [List.set_cons_succ, List.filterMap_cons, filterMap_set f ha hb xs k h]

theorem under_set {S : Source A} {w w' l r l' s : A} {k : Nat}
    (hk : (S.rows w)[k]? = some (l, r)) (hrows : S.rows w' = (S.rows w).set k (l', r))
    (hs : s ≠ r) : S.under w s = S.under w' s := by
  unfold Source.under
  rw [hrows]
  exact (filterMap_set _ (by simp [Ne.symm hs]) (by simp [Ne.symm hs]) _ k hk).symm

/-- A term of a type is still a term of that type after it moves, and under any frames that
hold the same parameters. -/
theorem preserved {S : Source A} {rd : A → DReading A} {decl : A → A → Bool} {P : A → Prop}
    {top : A → A → Prop}
    (hRd : ∀ T d s, rd T = .dep d s → P s)
    (hAtom : ∀ T x, decl T x = true → S.rows x = [])
    (hTop : ∀ fs T w w', top w w' → Inhabits S rd decl fs T w → Inhabits S rd decl fs T w')
    (hBase : ∀ T p b w w', rd T = .plain (.base p) b → p w = true → Moves S P top w w' →
      p w' = true)
    {fs fs' : List A} {T w w' : A} (h : Inhabits S rd decl fs T w)
    (m : w = w' ∨ Moves S P top w w') (ag : Agree S P fs fs') :
    Inhabits S rd decl fs' T w' := by
  refine ⟨fun fs' T w' => ∃ fs w, Agree S P fs fs' ∧ Inhabits S rd decl fs T w ∧
    (w = w' ∨ Moves S P top w w'), ?_, ⟨fs, w, ag, h, m⟩⟩
  clear h m ag fs fs' T w w'
  -- the case where the term has not moved, used twice
  have still : ∀ {fs fs' : List A} {T w : A}, Agree S P fs fs' → Inhabits S rd decl fs T w →
      Justified S rd decl (fun fs' T w' => ∃ fs w, Agree S P fs fs' ∧ Inhabits S rd decl fs T w ∧
        (w = w' ∨ Moves S P top w w')) fs' T w := by
    intro fs fs' T w ag h
    obtain ⟨T', r, b, hres, hl⟩ := h.unfold
    refine ⟨T', r, b, hres.agree hRd ag, ?_⟩
    rcases hl with h | h | ⟨hne, hm⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨hne, ?_⟩)
      cases r with
      | product =>
        intro p hp
        obtain ⟨q, hq, hk, hr⟩ := hm p hp
        exact ⟨q, hq, hk, push b w fs, q.1, ag.push (fun _ _ => rfl) b, hr, .inl rfl⟩
      | sum =>
        obtain ⟨v, k, hw, p, hp, hk, hr⟩ := hm
        exact ⟨v, k, hw, p, hp, hk, fs, v, ag, hr, .inl rfl⟩
      | base p => exact hm
  rintro fs' T w' ⟨fs, w, ag, h, m⟩
  rcases m with rfl | m
  · exact still ag h
  · cases m with
    | root ht => exact still ag (hTop fs T w w' ht h)
    | @row _ _ l r l' k hk hP hsub hrows =>
      obtain ⟨T', r', b, hres, hl⟩ := h.unfold
      refine ⟨T', r', b, hres.agree hRd ag, ?_⟩
      have hlt : k < (S.rows w).length := by
        rcases Nat.lt_or_ge k (S.rows w).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hk; cases hk
      have hmem' : (l', r) ∈ S.rows w' := by
        rw [hrows]; exact List.mem_iff_getElem.2 ⟨k, by simpa using hlt, by simp⟩
      rcases hl with h | h | ⟨hne, hm⟩
      · rw [hAtom _ _ h] at hk; simp at hk
      · exact .inr (.inl h)
      · refine .inr (.inr ⟨hne, ?_⟩)
        cases r' with
        | product =>
          have agw : Agree S P (push b w fs) (push b w' fs') :=
            ag.push (fun s hs => under_set hk hrows (fun e => hP (e ▸ hs))) b
          intro p hp
          obtain ⟨q, hq, hkey, hr⟩ := hm p hp
          obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.1 hq
          by_cases hik : i = k
          · subst hik
            have hq' : q = (l, r) := by
              have := List.getElem?_eq_getElem hi
              rw [hk, hqi] at this
              exact (Option.some.inj this).symm
            subst hq'
            exact ⟨(l', r), hmem', hkey, push b w fs, l, agw, hr, .inr hsub⟩
          · refine ⟨q, ?_, hkey, push b w fs, q.1, agw, hr, .inl rfl⟩
            rw [hrows]
            exact List.mem_iff_getElem.2 ⟨i, by simpa using hi, by
              simp [Ne.symm hik, hqi]⟩
        | sum =>
          obtain ⟨v, k', hw, p, hp, hkey, hr⟩ := hm
          rw [hw] at hk hrows
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
            obtain ⟨rfl, rfl⟩ := hk
            exact ⟨l', k', by simpa using hrows, p, hp, hkey, fs, v, ag, hr, .inr hsub⟩
          | succ k => simp at hk
        | base p => exact hBase T' p b w w' hres.reading hm (.row k hk hP hsub hrows)

/-! ## Names replaced by their values -/

/-- A name is a term nothing but a declaration, the unit or a base type can accept: it has
no rows of its own. -/
theorem name_typed {S : Source A} {rd : A → DReading A} {decl : A → A → Bool} {fs : List A}
    {T x : A} (hx : S.rows x = []) (h : Inhabits S rd decl fs T x) :
    ∃ T' r b, Resolves S rd fs T T' r b ∧
      (decl T' x = true ∨ S.isUnit T' = true ∨ ∃ p, r = .base p ∧ S.rows T' ≠ [] ∧ p x = true) := by
  obtain ⟨T', r, b, hres, hl⟩ := h.unfold
  refine ⟨T', r, b, hres, ?_⟩
  rcases hl with h | h | ⟨hne, hm⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases r with
    | product =>
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨q, hq, _⟩ := hm p hp
      rw [hx] at hq; cases hq
    | sum =>
      obtain ⟨v, k, hw, _⟩ := hm
      rw [hx] at hw; cases hw
    | base p => exact .inr (.inr ⟨p, rfl, hne, hm⟩)

/-- Replacing a name by a value keeps every type the name had, when the value has each type
the name was declared at, is accepted by the base types that accept the name, and the name
has no rows. This is `hTop` of `preserved` for an environment of names. -/
theorem names_keep_types {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {x v : A} (hx : S.rows x = [])
    (hDecl : ∀ fs T, decl T x = true → Inhabits S rd decl fs T v)
    (hBase : ∀ T p b, rd T = .plain (.base p) b → p x = true → p v = true)
    {fs : List A} {T : A} (h : Inhabits S rd decl fs T x) : Inhabits S rd decl fs T v := by
  obtain ⟨T', r, b, hres, hcase⟩ := name_typed hx h
  rcases hcase with hd | hu | ⟨p, rfl, hne, hp⟩
  · -- declared: the value has the resolved type, which is where `T` leads
    obtain ⟨T'', r'', b'', hres', hl⟩ := (hDecl fs T' hd).unfold
    obtain ⟨rfl, rfl, rfl⟩ := hres'.plain hres.reading
    exact Inhabits.fold ⟨T'', r'', b'', hres, hl⟩
  · exact Inhabits.fold ⟨T', r, b, hres, .inr (.inl hu)⟩
  · exact Inhabits.fold ⟨T', _, b, hres, .inr (.inr ⟨hne, hBase T' p b hres.reading hp⟩)⟩

/-! ## The kernel's steps -/

/-- The kernel's steps that are moves: a hit on the whole term, or a step inside the value
of a row whose key is not a parameter slot. -/
inductive ValueStep (S : Source A) (b : Builder S) (P : A → Prop) (env : A) : A → A → Prop where
  | hit {x out : A} : (out, x) ∈ S.rows env → ValueStep S b P env x out
  | rowLeft {body l r l' : A} (k : Nat) : (S.rows body)[k]? = some (l, r) → ¬ P r →
      ValueStep S b P env l l' →
      ValueStep S b P env body (b.ofRows ((S.rows body).set k (l', r)))

/-- They are steps of the kernel. -/
theorem ValueStep.step {S : Source A} {b : Builder S} {P : A → Prop} {env x out : A}
    (h : ValueStep S b P env x out) : Step S b env x out := by
  induction h with
  | hit h => exact .hit h
  | rowLeft k hk _ _ ih => exact .rowLeft k hk ih

theorem ValueStep.moves {S : Source A} {b : Builder S} {P : A → Prop} {env x out : A}
    (h : ValueStep S b P env x out) : Moves S P (fun x out => (out, x) ∈ S.rows env) x out := by
  induction h with
  | hit h => exact .root h
  | rowLeft k hk hP _ ih => exact .row k hk hP ih (b.rows_ofRows _)

/-- Stepping under an environment keeps a term in its type, when every row of the
environment replaces a term by one with the same types. -/
theorem step_preserved {S : Source A} {b : Builder S} {rd : A → DReading A}
    {decl : A → A → Bool} {P : A → Prop} {env : A}
    (hRd : ∀ T d s, rd T = .dep d s → P s)
    (hAtom : ∀ T x, decl T x = true → S.rows x = [])
    (hEnv : ∀ out x, (out, x) ∈ S.rows env → ∀ fs T, Inhabits S rd decl fs T x →
      Inhabits S rd decl fs T out)
    (hBase : ∀ T p b w w', rd T = .plain (.base p) b → p w = true →
      Moves S P (fun x out => (out, x) ∈ S.rows env) w w' → p w' = true)
    {fs : List A} {T w w' : A} (h : Inhabits S rd decl fs T w)
    (s : ValueStep S b P env w w') : Inhabits S rd decl fs T w' :=
  preserved hRd hAtom (fun fs T _ _ ht h => hEnv _ _ ht fs T h) hBase h (.inr s.moves)
    (Agree.refl fs)

end Graphlang.Mesh.Dep
