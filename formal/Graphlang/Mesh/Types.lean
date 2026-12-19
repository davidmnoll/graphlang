import Graphlang.Mesh.Graph
import Graphlang.Mesh.Source

/-!
# Types as nodes

fos's reading: a row `(T, p)` is `(type, proof)`. Left is what is provided, right is what
it is provided for. A type is an ordinary node, and each of its rows `(B, k)` says "at key
`k`, something of type `B`". A term is an ordinary node, and a row `(v, k)` of it offers
`v` at `k`.

A type node is read one of two ways, chosen outside the node (fos: "the applicable modality
validates it"):

- as a **sum**: a term is one row `(v, k)`, for a `k` the type lists, with `v` of the type
  listed there. The type listed at `k` depends on `k`, so this is the dependent pair
  `Σ k, B k`.
- as a **product**: a term has, for every row `(B, k)` of the type, a row `(v, k)` with `v`
  of type `B`. Extra rows are fine. This is the dependent function `Π k, B k`, tabulated.

The unit `{(∅, ∅)}` takes any proof, and nothing checks against `∅`.

Checking answers one level and leaves pairs open (fos: "a check answers one level; nested
records … are checked by the pairs it leaves open"). `Inhabits` is therefore defined
coinductively, as membership in a relation every pair of which is justified one level down
by pairs in the same relation. Everything is stated over `Source`, so it holds for every representation of a node. A
source may refer to itself, so types and terms may be infinite: `ones_inhabits_stream` is a term containing itself, of a type containing itself.

`check` is the executable version with a depth limit, `select` is a query by type, and
`form` reads an interface off a type. The shape follows pudding's `Schema.accepts`,
`Matches`, `accepts_iff_matches` and `View.mem_select`.

Sources: fos `docs/language-design.md` ("Computation with evidence"), `structural.test.ts`,
and `docs/fos-notes/signed-dependency-calculus.md` §1.2 and §2.1.
-/

namespace Graphlang.Mesh

inductive Reading (A : Type) where
  | sum | product
  /-- A base type: a test on the term itself. This is how strings, numbers and any other
  atoms a representation has are typed. -/
  | base (p : A → Bool)

/-- A graph table as a source. -/
def Graph.source (g : Graph) : Source Addr := ⟨g.rows⟩

namespace Source

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-- The unit `{(∅, ∅)}`, recognized by its rows. -/
def isUnit (S : Source A) (T : A) : Bool :=
  match S.rows T with
  | [(l, r)] => (S.rows l).isEmpty && (S.rows r).isEmpty
  | _ => false

/-- One level of checking, with the pairs it leaves open required to be in `R`. -/
def Justified (S : Source A) (rd : A → Reading A) (R : A → A → Prop) (T w : A) : Prop :=
  S.isUnit T = true ∨ (S.rows T ≠ [] ∧
    match rd T with
    | .product => ∀ p ∈ S.rows T, ∃ q ∈ S.rows w, q.2 = p.2 ∧ R p.1 q.1
    | .sum => ∃ v k, S.rows w = [(v, k)] ∧ ∃ p ∈ S.rows T, p.2 = k ∧ R p.1 v
    | .base p => p w = true)

def IsTyping (S : Source A) (rd : A → Reading A) (R : A → A → Prop) : Prop :=
  ∀ T w, R T w → Justified S rd R T w

/-- `w` is a term of type `T`. Coinductive: no bound on depth, and none needed. -/
def Inhabits (S : Source A) (rd : A → Reading A) (T w : A) : Prop :=
  ∃ R, IsTyping S rd R ∧ R T w

/-- The checker, to a given depth. Running out of depth is a refusal, never an acceptance. -/
def check (S : Source A) (rd : A → Reading A) : Nat → A → A → Bool
  | 0, _, _ => false
  | n + 1, T, w =>
    S.isUnit T || (!(S.rows T).isEmpty &&
      match rd T with
      | .product =>
        (S.rows T).all fun p => (S.rows w).any fun q => q.2 == p.2 && check S rd n p.1 q.1
      | .sum =>
        match S.rows w with
        | [(v, k)] => (S.rows T).any fun p => p.2 == k && check S rd n p.1 v
        | _ => false
      | .base p => p w)

/-- Whatever the checker accepts is a term of the type. -/
theorem check_sound {S : Source A} {rd : A → Reading A} {n : Nat} {T w : A}
    (h : check S rd n T w = true) : Inhabits S rd T w := by
  refine ⟨fun T w => ∃ n, check S rd n T w = true, ?_, ⟨n, h⟩⟩
  intro T w ⟨n, h⟩
  cases n with
  | zero => simp [check] at h
  | succ n =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    rcases h with h | ⟨hne, h⟩
    · exact .inl h
    · refine .inr ⟨hne, ?_⟩
      cases hrd : rd T with
      | product =>
        simp only [hrd, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
        intro p hp
        obtain ⟨q, hq, hk, hc⟩ := h p hp
        exact ⟨q, hq, hk, n, hc⟩
      | sum =>
        simp only [hrd] at h ⊢
        split at h
        · rename_i v k hw
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨p, hp, hk, hc⟩ := h
          exact ⟨v, k, hw, p, hp, hk, n, hc⟩
        · cases h
      | base p => simpa only [hrd] using h

/-! ## The checker is exact on finite types -/

/-- `T` has no rows left after `n` levels: a type of finite depth. -/
def shallow (S : Source A) : Nat → A → Bool
  | 0, T => (S.rows T).isEmpty
  | n + 1, T => (S.rows T).all fun p => shallow S n p.1

/-- On a type of finite depth the checker misses nothing: every term is accepted, given one
level more than the type's depth. -/
theorem check_complete {S : Source A} {rd : A → Reading A} : ∀ {n : Nat} {T w : A},
    shallow S n T = true → Inhabits S rd T w → check S rd (n + 1) T w = true
  | n, T, w, hs, ⟨R, hR, hTw⟩ => by
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    rcases hR T w hTw with h | ⟨hne, hm⟩
    · exact .inl h
    · refine .inr ⟨hne, ?_⟩
      cases n with
      | zero => simp only [shallow, List.isEmpty_iff] at hs; exact absurd hs hne
      | succ m =>
        simp only [shallow, List.all_eq_true] at hs
        cases hr : rd T with
        | product =>
          simp only [hr, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm ⊢
          intro p hp
          obtain ⟨q, hq, hk, hq'⟩ := hm p hp
          exact ⟨q, hq, hk, check_complete (hs p hp) ⟨R, hR, hq'⟩⟩
        | sum =>
          simp only [hr] at hm ⊢
          obtain ⟨v, k, hw, p, hp, hk, hq'⟩ := hm
          rw [hw]
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨p, hp, hk, check_complete (hs p hp) ⟨R, hR, hq'⟩⟩
        | base p => simpa only [hr] using hm

/-- So on a type of finite depth, checking and typing are the same thing, and a query by
type returns exactly the candidates of that type. -/
theorem check_iff {S : Source A} {rd : A → Reading A} {n : Nat} {T w : A}
    (hs : shallow S n T = true) : check S rd (n + 1) T w = true ↔ Inhabits S rd T w :=
  ⟨check_sound, check_complete hs⟩

/-! ## Moving through typed data -/

/-- A term of a product type offers, at each key the type lists, a term of the type listed
there. Stepping down by key keeps you inside well-typed data. -/
theorem Inhabits.field {S : Source A} {rd : A → Reading A} {T w B k : A}
    (h : Inhabits S rd T w) (hu : S.isUnit T = false) (hp : rd T = .product)
    (hB : (B, k) ∈ S.rows T) : ∃ v, (v, k) ∈ S.rows w ∧ Inhabits S rd B v := by
  obtain ⟨R, hR, hTw⟩ := h
  rcases hR T w hTw with h | ⟨_, hm⟩
  · rw [hu] at h; cases h
  · simp only [hp] at hm
    obtain ⟨q, hq, hk, hr⟩ := hm (B, k) hB
    have hk' : q.2 = k := hk
    exact ⟨q.1, by rw [← hk']; exact hq, R, hR, hr⟩

/-- A term of a sum type is one row: a key the type lists, and a term of the type listed
there. -/
theorem Inhabits.case {S : Source A} {rd : A → Reading A} {T w : A}
    (h : Inhabits S rd T w) (hu : S.isUnit T = false) (hs : rd T = .sum) :
    ∃ v k B, S.rows w = [(v, k)] ∧ (B, k) ∈ S.rows T ∧ Inhabits S rd B v := by
  obtain ⟨R, hR, hTw⟩ := h
  rcases hR T w hTw with h | ⟨_, hm⟩
  · rw [hu] at h; cases h
  · simp only [hs] at hm
    obtain ⟨v, k, hw, p, hp, hk, hr⟩ := hm
    exact ⟨v, k, p.1, hw, by rw [← hk]; exact hp, R, hR, hr⟩

/-! ## Agreement between representations -/

/-- Two readings say the same thing across a map. -/
def _root_.Graphlang.Mesh.Reading.Along {B : Type} (f : A → B) : Reading A → Reading B → Prop
  | .sum, .sum => True
  | .product, .product => True
  | .base p, .base p' => ∀ a, p a = true → p' (f a) = true
  | _, _ => False

theorem Hom.isUnit {B : Type} [DecidableEq B] {S : Source A} {S' : Source B} (f : Hom S S')
    {T : A} (h : S.isUnit T = true) : S'.isUnit (f.map T) = true := by
  unfold Source.isUnit at h ⊢
  rw [f.rows_map]
  cases hT : S.rows T with
  | nil => simp [hT] at h
  | cons p rest =>
    cases rest with
    | nil =>
      obtain ⟨l, r⟩ := p
      simp only [hT, Bool.and_eq_true, List.isEmpty_iff] at h
      simp [f.rows_map, h.1, h.2]
    | cons _ _ => simp [hT] at h

/-- Typing is carried along any rows-preserving map: if two representations agree on rows,
they agree on what inhabits what. -/
theorem Inhabits.map {B : Type} [DecidableEq B] {S : Source A} {S' : Source B} (f : Hom S S')
    {rd : A → Reading A} {rd' : B → Reading B} (hrd : ∀ a, (rd a).Along f.map (rd' (f.map a)))
    {T w : A} (h : Inhabits S rd T w) : Inhabits S' rd' (f.map T) (f.map w) := by
  obtain ⟨R, hR, hTw⟩ := h
  refine ⟨fun T' w' => ∃ T w, T' = f.map T ∧ w' = f.map w ∧ R T w, ?_, ⟨T, w, rfl, rfl, hTw⟩⟩
  rintro _ _ ⟨T, w, rfl, rfl, hTw⟩
  rcases hR T w hTw with h | ⟨hne, hm⟩
  · exact .inl (f.isUnit h)
  · refine .inr ⟨by rw [f.rows_map]; simpa using hne, ?_⟩
    have hrd' := hrd T
    cases hr : rd T with
    | base p =>
      rw [hr] at hrd'
      cases hr' : rd' (f.map T) with
      | base p' => rw [hr'] at hrd'; simp only [hr] at hm; exact hrd' w hm
      | sum => rw [hr'] at hrd'; cases hrd'
      | product => rw [hr'] at hrd'; cases hrd'
    | product =>
      have hr' : rd' (f.map T) = .product := by
        rw [hr] at hrd'; cases h' : rd' (f.map T) <;> rw [h'] at hrd' <;> first | rfl | cases hrd'
      simp only [hr', hr] at hm ⊢
      intro p' hp'
      rw [f.rows_map] at hp'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨q, hq, hk, hq'⟩ := hm p hp
      refine ⟨(f.map q.1, f.map q.2), ?_, by simp [hk], ⟨p.1, q.1, rfl, rfl, hq'⟩⟩
      rw [f.rows_map]
      exact List.mem_map.2 ⟨q, hq, rfl⟩
    | sum =>
      have hr' : rd' (f.map T) = .sum := by
        rw [hr] at hrd'; cases h' : rd' (f.map T) <;> rw [h'] at hrd' <;> first | rfl | cases hrd'
      simp only [hr', hr] at hm ⊢
      obtain ⟨v, k, hw, p, hp, hk, hq'⟩ := hm
      refine ⟨f.map v, f.map k, by rw [f.rows_map, hw]; rfl, (f.map p.1, f.map p.2), ?_, by simp [hk],
        ⟨p.1, v, rfl, rfl, hq'⟩⟩
      rw [f.rows_map]
      exact List.mem_map.2 ⟨p, hp, rfl⟩

/-! ## Queries -/

/-- Query by type: the candidates the checker accepts. -/
def select (S : Source A) (rd : A → Reading A) (depth : Nat) (T : A) (candidates : List A) :
    List A :=
  candidates.filter (check S rd depth T)

theorem mem_select {S : Source A} {rd : A → Reading A} {depth : Nat} {T w : A}
    {candidates : List A} :
    w ∈ select S rd depth T candidates ↔ w ∈ candidates ∧ check S rd depth T w = true := by
  simp [select]

/-- On a type of finite depth, a query by type returns exactly the candidates of that type. -/
theorem mem_select_iff {S : Source A} {rd : A → Reading A} {n : Nat} {T w : A}
    {candidates : List A} (hs : shallow S n T = true) :
    w ∈ select S rd (n + 1) T candidates ↔ w ∈ candidates ∧ Inhabits S rd T w := by
  rw [mem_select, check_iff hs]

/-- A query by type returns only terms of that type. -/
theorem select_sound {S : Source A} {rd : A → Reading A} {depth : Nat} {T w : A}
    {candidates : List A} (h : w ∈ select S rd depth T candidates) : Inhabits S rd T w :=
  check_sound (mem_select.1 h).2

/-! ## Interfaces -/

/-- What to show for a type. -/
inductive Form (A : Type) where
  /-- Accepts anything. -/
  | anything
  /-- Cannot be filled. -/
  | nothing
  /-- Opened on demand: how an infinite type gets a finite interface. -/
  | later (T : A)
  /-- Pick one key, then fill what it asks for. -/
  | choice (cases : List (A × Form A))
  /-- Fill every key. -/
  | fields (fields : List (A × Form A))
  /-- Enter a value the base type `T` accepts. -/
  | value (T : A)

/-- Read an interface off a type, to a given depth. -/
def form (S : Source A) (rd : A → Reading A) : Nat → A → Form A
  | 0, T => .later T
  | n + 1, T =>
    if S.isUnit T then .anything
    else if (S.rows T).isEmpty then .nothing
    else match rd T with
      | .sum => .choice ((S.rows T).map fun p => (p.2, form S rd n p.1))
      | .product => .fields ((S.rows T).map fun p => (p.2, form S rd n p.1))
      | .base _ => .value T

end Source

namespace Graph

open Source

/-! ## A dependent pair: a photo of a particular target -/

/-- 0 `∅`, 1 unit, 2 and 3 two targets, 6 and 7 two photo identities.
9 and 11 are the types "photos of target 2" and "photos of target 3"; 8 and 10 are their
values. 12 is `Σ target, Photo target`. 13 pairs a photo with its own target; 14 pairs it
with the wrong one. -/
def photos : Graph :=
  [(0, []), (1, [(0, 0)]), (2, [(1, 1)]), (3, [(2, 2)]), (6, [(3, 3)]), (7, [(6, 6)]),
   (8, [(0, 6)]), (9, [(1, 6)]), (10, [(0, 7)]), (11, [(1, 7)]),
   (12, [(9, 2), (11, 3)]), (13, [(8, 2)]), (14, [(10, 2)])]

def allSums : Addr → Reading Addr := fun _ => .sum

example : check photos.source allSums 3 12 13 = true := by decide
example : check photos.source allSums 3 12 14 = false := by decide
example : select photos.source allSums 3 12 [13, 14] = [13] := by decide

/-- The interface for "a photo of a target": choose the target, then one of its photos. -/
example : form photos.source allSums 3 12 =
    .choice [(2, .choice [(6, .anything)]), (3, .choice [(7, .anything)])] := by rfl

/-! ## An infinite term of an infinite type -/

/-- 2 and 3 are the keys `head` and `tail`. 4 is the type `Stream = {head : 1, tail : Stream}`
and 5 is the stream that is its own tail. -/
def streams : Graph :=
  [(0, []), (1, [(0, 0)]), (2, [(1, 1)]), (3, [(2, 2)]),
   (4, [(1, 2), (4, 3)]), (5, [(1, 2), (5, 3)])]

def allProducts : Addr → Reading Addr := fun _ => .product

/-- The self-containing stream is a stream. No depth-limited check can show this, because
the justification is itself circular. -/
theorem ones_inhabits_stream : Inhabits streams.source allProducts 4 5 := by
  refine ⟨fun T w => (T = 4 ∧ w = 5) ∨ T = 1, ?_, .inl ⟨rfl, rfl⟩⟩
  intro T w h
  rcases h with ⟨rfl, rfl⟩ | rfl
  · refine .inr ⟨by decide, ?_⟩
    show ∀ p ∈ streams.source.rows 4, ∃ q ∈ streams.source.rows 5, q.2 = p.2 ∧ _
    intro p hp
    have hp' : p = (1, 2) ∨ p = (4, 3) := by simpa [streams, source, rows, List.lookup] using hp
    rcases hp' with rfl | rfl
    · exact ⟨(1, 2), by decide, rfl, .inr rfl⟩
    · exact ⟨(5, 3), by decide, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact .inl (by decide)

example : check streams.source allProducts 8 4 5 = false := by decide

/-- Its interface opens one level at a time. -/
example : form streams.source allProducts 2 4 =
    .fields [(2, .anything), (3, .fields [(2, .later 1), (3, .later 4)])] := by rfl

end Graph

end Graphlang.Mesh
