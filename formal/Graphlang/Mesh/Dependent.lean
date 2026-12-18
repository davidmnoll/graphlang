import Graphlang.Mesh.Types

/-!
# Types that depend on values

`Mesh/Types` reads a type as a sum or a product. The type listed at a key may depend on the
key, but nothing in a type can depend on a value chosen elsewhere in the same term. This
file adds that, following fos's binders (`declaration`, `reference`, `push`, `FrameAt`,
`Bound` in `Kernel/Core`).

**Frames.** A product type is a set of declarations: a row `(B, k)` declares slot `k` at
type `B`. A term of it is the matching set of arguments: a row `(v, k)` fills slot `k` with
`v`. Checking a term against a product pushes the term as a frame, so the types of its
fields can read its other fields. Frames are counted outwards, the innermost being 0, as
fos's `(depth, slot)` addresses are.

**A dependent type** is a family, read `.dep depth slot`: a node whose rows `(B, v)` say
"when the slot holds `v`, the type is `B`". It is laid out exactly as a sum is. The
difference is who picks the row: for a sum the term does, for a family the value already in
the slot does. fos's `Bound` asks that a slot hold one value, and so does `slotValue`.

**Declared names.** `decl T x` says the name `x` is assumed at type `T` (fos's `intro`: "a
rigid local assumption"). This is how a term with references in it is typed before the
references are filled.

`Inhabits` stays coinductive, so terms and types may still be infinite. Resolving a family
is inductive: a chain of families has to arrive at a sum, product or base type in finitely
many lookups, and only then is the term looked at.

With no families and no declared names this is `Mesh/Types` exactly (`inhabits_plain`).
-/

namespace Graphlang.Mesh

inductive DReading (A : Type) where
  /-- A sum, product or base type, as in `Mesh/Types`. `frame` says whether a product's term
  is pushed as a frame. It is off for products that are only an encoding, such as the cells
  of a list, so that they do not count as a level of scope. -/
  | plain (r : Reading A) (frame : Bool)
  /-- A family: the row to use is the one keyed by what frame `depth` holds at `slot`. -/
  | dep (depth : Nat) (slot : A)

namespace Dep

open Source

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-- The one value frame `depth` holds at `slot`. -/
def slotValue (S : Source A) (fs : List A) (depth : Nat) (slot : A) : Option A :=
  match fs[depth]? with
  | some a =>
    match S.under a slot with
    | [v] => some v
    | _ => none
  | none => none

/-- `T` comes down to `T'`, read as `r`, by looking families up in the frames. -/
inductive Resolves (S : Source A) (rd : A → DReading A) (fs : List A) :
    A → A → Reading A → Bool → Prop where
  | done {T : A} {r : Reading A} {b : Bool} : rd T = .plain r b → Resolves S rd fs T T r b
  | step {T B T' v s : A} {d : Nat} {r : Reading A} {b : Bool} : rd T = .dep d s →
      slotValue S fs d s = some v → (B, v) ∈ S.rows T → Resolves S rd fs B T' r b →
      Resolves S rd fs T T' r b

theorem Resolves.reading {S : Source A} {rd : A → DReading A} {fs : List A} {T T' : A}
    {r : Reading A} {b : Bool} (h : Resolves S rd fs T T' r b) : rd T' = .plain r b := by
  induction h with
  | done h => exact h
  | step _ _ _ _ ih => exact ih

/-- The frames a product's fields are read under. -/
def push (b : Bool) (w : A) (fs : List A) : List A := if b then w :: fs else fs

/-- One level of checking against a resolved type. A product pushes the term as a frame. -/
def Level (S : Source A) (decl : A → A → Bool) (r : Reading A) (b : Bool) (fs : List A)
    (R : List A → A → A → Prop) (T w : A) : Prop :=
  decl T w = true ∨ S.isUnit T = true ∨ (S.rows T ≠ [] ∧
    match r with
    | .product => ∀ p ∈ S.rows T, ∃ q ∈ S.rows w, q.2 = p.2 ∧ R (push b w fs) p.1 q.1
    | .sum => ∃ v k, S.rows w = [(v, k)] ∧ ∃ p ∈ S.rows T, p.2 = k ∧ R fs p.1 v
    | .base p => p w = true)

def Justified (S : Source A) (rd : A → DReading A) (decl : A → A → Bool)
    (R : List A → A → A → Prop) (fs : List A) (T w : A) : Prop :=
  ∃ T' r b, Resolves S rd fs T T' r b ∧ Level S decl r b fs R T' w

def IsTyping (S : Source A) (rd : A → DReading A) (decl : A → A → Bool)
    (R : List A → A → A → Prop) : Prop :=
  ∀ fs T w, R fs T w → Justified S rd decl R fs T w

/-- Under the frames `fs`, `w` is a term of type `T`. -/
def Inhabits (S : Source A) (rd : A → DReading A) (decl : A → A → Bool) (fs : List A)
    (T w : A) : Prop :=
  ∃ R, IsTyping S rd decl R ∧ R fs T w

theorem Level.mono {S : Source A} {decl : A → A → Bool} {r : Reading A} {b : Bool}
    {fs : List A} {R R' : List A → A → A → Prop} (hR : ∀ fs T w, R fs T w → R' fs T w)
    {T w : A} (h : Level S decl r b fs R T w) : Level S decl r b fs R' T w := by
  rcases h with h | h | ⟨hne, hm⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨hne, ?_⟩)
    cases r with
    | product =>
      intro p hp
      obtain ⟨q, hq, hk, hr⟩ := hm p hp
      exact ⟨q, hq, hk, hR _ _ _ hr⟩
    | sum =>
      obtain ⟨v, k, hw, p, hp, hk, hr⟩ := hm
      exact ⟨v, k, hw, p, hp, hk, hR _ _ _ hr⟩
    | base p => exact hm

/-- `Inhabits` is itself a typing: a term of a type is justified one level down by terms of
types. -/
theorem Inhabits.unfold {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {fs : List A} {T w : A} (h : Inhabits S rd decl fs T w) :
    Justified S rd decl (Inhabits S rd decl) fs T w := by
  obtain ⟨R, hR, hTw⟩ := h
  obtain ⟨T', r, b, hres, hl⟩ := hR fs T w hTw
  exact ⟨T', r, b, hres, hl.mono fun _ _ _ h => ⟨R, hR, h⟩⟩

/-- A term is of a type as soon as one level of it is justified by terms of types. -/
theorem Inhabits.fold {S : Source A} {rd : A → DReading A} {decl : A → A → Bool}
    {fs : List A} {T w : A} (h : Justified S rd decl (Inhabits S rd decl) fs T w) :
    Inhabits S rd decl fs T w := by
  refine ⟨fun fs' T' w' => Inhabits S rd decl fs' T' w' ∨ (fs' = fs ∧ T' = T ∧ w' = w), ?_,
    .inr ⟨rfl, rfl, rfl⟩⟩
  intro fs' T' w' h'
  rcases h' with h' | ⟨rfl, rfl, rfl⟩
  · obtain ⟨T'', r, b, hres, hl⟩ := h'.unfold
    exact ⟨T'', r, b, hres, hl.mono fun _ _ _ h => .inl h⟩
  · obtain ⟨T'', r, b, hres, hl⟩ := h
    exact ⟨T'', r, b, hres, hl.mono fun _ _ _ h => .inl h⟩

/-! ## The checker -/

/-- Every type `T` comes down to, within `n` lookups. -/
def resolveAll (S : Source A) (rd : A → DReading A) : Nat → List A → A → List (A × Reading A × Bool)
  | 0, _, _ => []
  | n + 1, fs, T =>
    match rd T with
    | .plain r b => [(T, r, b)]
    | .dep d s =>
      match slotValue S fs d s with
      | some v => (S.under T v).flatMap fun B => resolveAll S rd n fs B
      | none => []

theorem resolveAll_sound {S : Source A} {rd : A → DReading A} {fs : List A} :
    ∀ {n : Nat} {T : A} {p : A × Reading A × Bool}, p ∈ resolveAll S rd n fs T →
      Resolves S rd fs T p.1 p.2.1 p.2.2
  | 0, _, _, h => by simp [resolveAll] at h
  | n + 1, T, p, h => by
    unfold resolveAll at h
    cases hr : rd T with
    | plain r b =>
      simp only [hr, List.mem_singleton] at h
      subst h
      exact .done hr
    | dep d s =>
      simp only [hr] at h
      cases hv : slotValue S fs d s with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, List.mem_flatMap] at h
        obtain ⟨B, hB, hp⟩ := h
        exact .step hr hv (mem_under.1 hB) (resolveAll_sound hp)

/-- The checker, to a given depth. Running out of depth is a refusal. -/
def check (S : Source A) (rd : A → DReading A) (decl : A → A → Bool) :
    Nat → List A → A → A → Bool
  | 0, _, _, _ => false
  | n + 1, fs, T, w =>
    (resolveAll S rd (n + 1) fs T).any fun t =>
      decl t.1 w || S.isUnit t.1 || (!(S.rows t.1).isEmpty &&
        match t.2.1 with
        | .product =>
          (S.rows t.1).all fun p =>
            (S.rows w).any fun q => q.2 == p.2 && check S rd decl n (push t.2.2 w fs) p.1 q.1
        | .sum =>
          match S.rows w with
          | [(v, k)] => (S.rows t.1).any fun p => p.2 == k && check S rd decl n fs p.1 v
          | _ => false
        | .base p => p w)

/-- Whatever the checker accepts is a term of the type. -/
theorem check_sound {S : Source A} {rd : A → DReading A} {decl : A → A → Bool} {n : Nat}
    {fs : List A} {T w : A} (h : check S rd decl n fs T w = true) :
    Inhabits S rd decl fs T w := by
  refine ⟨fun fs T w => ∃ n, check S rd decl n fs T w = true, ?_, ⟨n, h⟩⟩
  intro fs T w ⟨n, h⟩
  cases n with
  | zero => simp [check] at h
  | succ n =>
    simp only [check, List.any_eq_true] at h
    obtain ⟨t, ht, h⟩ := h
    refine ⟨t.1, t.2.1, t.2.2, resolveAll_sound ht, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    rcases h with (h | h) | ⟨hne, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨hne, ?_⟩)
      cases hr : t.2.1 with
      | product =>
        simp only [hr, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        intro p hp
        obtain ⟨q, hq, hk, hc⟩ := h p hp
        exact ⟨q, hq, hk, n, hc⟩
      | sum =>
        simp only [hr] at h
        split at h
        · rename_i v k hw
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨p, hp, hk, hc⟩ := h
          exact ⟨v, k, hw, p, hp, hk, n, hc⟩
        · cases h
      | base p => simpa only [hr] using h

/-- Query by type under frames: the candidates the checker accepts. -/
def select (S : Source A) (rd : A → DReading A) (decl : A → A → Bool) (depth : Nat)
    (fs : List A) (T : A) (candidates : List A) : List A :=
  candidates.filter (check S rd decl depth fs T)

/-- A query by type returns only terms of that type. -/
theorem select_sound {S : Source A} {rd : A → DReading A} {decl : A → A → Bool} {depth : Nat}
    {fs : List A} {T w : A} {candidates : List A}
    (h : w ∈ select S rd decl depth fs T candidates) : Inhabits S rd decl fs T w :=
  check_sound (List.mem_filter.1 h).2

/-! ## Nothing changes for types without families -/

theorem Resolves.plain {S : Source A} {rd : A → DReading A} {fs : List A} {T T' : A}
    {r r₀ : Reading A} {b b₀ : Bool} (h : Resolves S rd fs T T' r b) (hT : rd T = .plain r₀ b₀) :
    T' = T ∧ r = r₀ ∧ b = b₀ := by
  cases h with
  | done h => rw [hT] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | step h _ _ _ => rw [hT] at h; cases h

/-- With no families and no declared names, this is `Mesh/Types`. -/
theorem inhabits_plain {S : Source A} {rd : A → DReading A} {rd₀ : A → Reading A}
    {fr : A → Bool} (hrd : ∀ a, rd a = .plain (rd₀ a) (fr a)) {fs : List A} {T w : A} :
    Inhabits S rd (fun _ _ => false) fs T w ↔ Source.Inhabits S rd₀ T w := by
  constructor
  · rintro ⟨R, hR, hTw⟩
    refine ⟨fun T w => ∃ fs, R fs T w, ?_, ⟨fs, hTw⟩⟩
    rintro T w ⟨fs, h⟩
    obtain ⟨T', r, b, hres, hl⟩ := hR fs T w h
    obtain ⟨rfl, rfl, rfl⟩ := hres.plain (hrd T)
    rcases hl with h | h | ⟨hne, hm⟩
    · cases h
    · exact .inl h
    · refine .inr ⟨hne, ?_⟩
      cases hr : rd₀ T' with
      | product =>
        simp only [hr] at hm ⊢
        intro p hp
        obtain ⟨q, hq, hk, h⟩ := hm p hp
        exact ⟨q, hq, hk, _, h⟩
      | sum =>
        simp only [hr] at hm ⊢
        obtain ⟨v, k, hw, p, hp, hk, h⟩ := hm
        exact ⟨v, k, hw, p, hp, hk, _, h⟩
      | base p => simpa only [hr] using hm
  · rintro ⟨R, hR, hTw⟩
    refine ⟨fun _ T w => R T w, ?_, hTw⟩
    intro fs T w h
    refine ⟨T, rd₀ T, fr T, .done (hrd T), ?_⟩
    rcases hR T w h with h | ⟨hne, hm⟩
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨hne, ?_⟩)
      cases hr : rd₀ T with
      | product => simpa only [hr] using hm
      | sum => simpa only [hr] using hm
      | base p => simpa only [hr] using hm

/-- And the checker of `Mesh/Types` is this checker: there is one, not two. -/
theorem check_plain {S : Source A} {rd : A → DReading A} {rd₀ : A → Reading A}
    {fr : A → Bool} (hrd : ∀ a, rd a = .plain (rd₀ a) (fr a)) :
    ∀ (n : Nat) (fs : List A) (T w : A),
      check S rd (fun _ _ => false) n fs T w = Source.check S rd₀ n T w
  | 0, _, _, _ => rfl
  | n + 1, fs, T, w => by
    have ih := fun fs T w => check_plain (S := S) hrd n fs T w
    simp only [check, Source.check, resolveAll, hrd T, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_or, ih]
    cases rd₀ T <;> rfl

/-! ## Interfaces -/

/-- Read an interface off a type, given what has been filled in so far. `w` is the partial
term and `emp` an address with no rows, standing for a part not yet filled. A field whose
type depends on a slot that is still empty shows as `.later`: fill the slot and ask again. -/
def form (S : Source A) (rd : A → DReading A) (emp : A) : Nat → List A → A → A → Form A
  | 0, _, T, _ => .later T
  | n + 1, fs, T, w =>
    match resolveAll S rd (n + 1) fs T with
    | [t] =>
      if S.isUnit t.1 then .anything
      else if (S.rows t.1).isEmpty then .nothing
      else match t.2.1 with
        | .sum => .choice ((S.rows t.1).map fun p =>
            (p.2, form S rd emp n fs p.1
              (match S.rows w with
                | [(v, k)] => if k = p.2 then v else emp
                | _ => emp)))
        | .product => .fields ((S.rows t.1).map fun p =>
            (p.2, form S rd emp n (push t.2.2 w fs) p.1 ((S.under w p.2).head?.getD emp)))
        | .base _ => .value t.1
    | _ => .later T

end Dep

/-! ## A record whose second field depends on its first -/

namespace Graph

open Source

/-- 0 `∅`, 1 unit. 2 and 3 name two targets, 4 and 5 are the keys `target` and `photo`,
6 and 7 name two photos. 8 and 9 are the terms "target 2" and "target 3", of the type 10.
11 and 12 are the types "a photo of target 2" and "a photo of target 3", and 13 is the
family taking a target to its type of photos. 14 is the record type
`{target : Target, photo : Photo target}`. 15 and 16 are photo terms. 17 is a record with a
photo of its own target, 18 one with a photo of the other target, and 19 a record with only
the target filled in. -/
def album : Graph :=
  [(0, []), (1, [(0, 0)]), (2, [(1, 1)]), (3, [(2, 2)]), (4, [(3, 3)]), (5, [(4, 4)]),
   (6, [(5, 5)]), (7, [(6, 6)]),
   (8, [(0, 2)]), (9, [(0, 3)]), (10, [(1, 2), (1, 3)]),
   (11, [(1, 6)]), (12, [(1, 7)]), (13, [(11, 8), (12, 9)]),
   (14, [(10, 4), (13, 5)]),
   (15, [(0, 6)]), (16, [(0, 7)]),
   (17, [(8, 4), (15, 5)]), (18, [(8, 4), (16, 5)]), (19, [(8, 4)])]

def albumReading : Addr → DReading Addr
  | 13 => .dep 0 4
  | 14 => .plain .product true
  | _ => .plain .sum true

def noNames : Addr → Addr → Bool := fun _ _ => false

example : Dep.check album.source albumReading noNames 4 [] 14 17 = true := by decide
example : Dep.check album.source albumReading noNames 4 [] 14 18 = false := by decide
example : Dep.select album.source albumReading noNames 4 [] 14 [17, 18, 19] = [17] := by decide

/-- Nothing filled in: choose the target; the photo field cannot be shown yet. -/
example : Dep.form album.source albumReading 0 3 [] 14 0 =
    .fields [(4, .choice [(2, .anything), (3, .anything)]), (5, .later 13)] := by rfl

/-- With the target filled in, the photo field offers that target's photos and no others. -/
example : Dep.form album.source albumReading 0 3 [] 14 19 =
    .fields [(4, .choice [(2, .anything), (3, .anything)]), (5, .choice [(6, .anything)])] := by
  rfl

end Graph

end Graphlang.Mesh
