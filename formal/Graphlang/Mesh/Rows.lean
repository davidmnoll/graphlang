/-!
# Rows of a node

A node is a set of rows. Its stored form is the rows sorted with no repeats, so the order
they were written in and how many times each was written cannot be observed: two lists with
the same members have the same stored form (`canon_ext`). This is the storage counterpart of
`Core.ext` in the kernel.

Multiplicity is therefore not a property of storage. Where a count matters it has to be
carried in the rows themselves.
-/

namespace Graphlang.Mesh.Rows

/-- A strict total order, which is what sorting needs. -/
structure StrictOrder (α : Type) where
  lt : α → α → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, a = b ∨ lt a b ∨ lt b a

variable {α : Type} [DecidableEq α] (o : StrictOrder α) [DecidableRel o.lt]

def insert (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x = y then y :: ys else if o.lt x y then x :: y :: ys else y :: insert x ys

/-- The stored form of a list of rows. -/
def canon (l : List α) : List α := l.foldr (insert o) []

theorem mem_insert {x z : α} : ∀ {l : List α}, z ∈ insert o x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insert]
  | y :: ys => by
    unfold insert
    split
    · rename_i h; subst h; simp
    · split
      · simp
      · simp only [List.mem_cons, mem_insert (l := ys)]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem mem_canon {z : α} : ∀ {l : List α}, z ∈ canon o l ↔ z ∈ l
  | [] => by simp [canon]
  | x :: xs => by
    have ih := mem_canon (z := z) (l := xs)
    simp only [canon, List.foldr_cons] at ih ⊢
    rw [mem_insert, ih, List.mem_cons]

theorem sorted_insert {x : α} : ∀ {l : List α}, l.Pairwise o.lt → (insert o x l).Pairwise o.lt
  | [], _ => by simp [insert]
  | y :: ys, h => by
    have hy := (List.pairwise_cons.1 h).1
    have hys := List.Pairwise.of_cons h
    unfold insert
    split
    · exact h
    · rename_i hne
      split
      · rename_i hlt
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hlt
        · exact o.trans hlt (hy _ hz)
      · rename_i hnlt
        have hyx : o.lt y x := by
          rcases o.total x y with h | h | h
          · exact absurd h hne
          · exact absurd h hnlt
          · exact h
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, sorted_insert hys⟩
        rcases (mem_insert o).1 hz with rfl | hz
        · exact hyx
        · exact hy _ hz

theorem sorted_canon : ∀ (l : List α), (canon o l).Pairwise o.lt
  | [] => by simp [canon]
  | x :: xs => by
    have ih := sorted_canon xs
    simp only [canon, List.foldr_cons] at ih ⊢
    exact sorted_insert o ih

omit [DecidableEq α] [DecidableRel o.lt] in
/-- A sorted list with no repeats is determined by its members. -/
theorem sorted_ext : ∀ {a b : List α}, a.Pairwise o.lt → b.Pairwise o.lt →
    (∀ z, z ∈ a ↔ z ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 List.mem_cons_self) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, ha, hb, h => by
    have hx := (List.pairwise_cons.1 ha).1
    have hy := (List.pairwise_cons.1 hb).1
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 List.mem_cons_self) with e | hxin
      · exact e
      · rcases List.mem_cons.1 ((h y).2 List.mem_cons_self) with e | hyin
        · exact e.symm
        · exact absurd (o.trans (hy _ hxin) (hx _ hyin)) (o.irrefl _)
    subst hxy
    have tails : ∀ z, z ∈ xs ↔ z ∈ ys := fun z => by
      constructor
      · intro hz
        rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with e | hz'
        · subst e; exact absurd (hx _ hz) (o.irrefl _)
        · exact hz'
      · intro hz
        rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with e | hz'
        · subst e; exact absurd (hy _ hz) (o.irrefl _)
        · exact hz'
    rw [sorted_ext (List.Pairwise.of_cons ha) (List.Pairwise.of_cons hb) tails]

/-- Drop a row equal to the one after it. -/
def squash : List α → List α :=
  List.foldr (init := []) fun x acc =>
    match acc with
    | y :: _ => if x = y then acc else x :: acc
    | [] => [x]

private def increasing : List α → Bool
  | x :: y :: xs => if o.lt x y then increasing (y :: xs) else false
  | _ => true

omit [DecidableEq α] in
private theorem increasing_sorted : ∀ l : List α, increasing o l = true → l.Pairwise o.lt
  | [], _ => .nil
  | [_], _ => by simp
  | x :: y :: xs, h => by
    simp only [increasing] at h
    split at h
    · rename_i hxy
      have tail := increasing_sorted (y :: xs) h
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact o.trans hxy ((List.pairwise_cons.mp tail).1 z hz)
    · contradiction

/-- A canonical input needs only an adjacent-pair scan. -/
def canonFast (l : List α) : List α :=
  if increasing o l then l else squash (l.mergeSort fun a b => decide (¬ o.lt b a))

omit [DecidableRel o.lt] in
theorem squash_spec : ∀ {l : List α}, l.Pairwise (fun a b => ¬ o.lt b a) →
    (squash l).Pairwise o.lt ∧ ∀ z, z ∈ squash l ↔ z ∈ l
  | [], _ => by simp [squash]
  | x :: xs, h => by
    have hx := (List.pairwise_cons.1 h).1
    obtain ⟨ihs, ihm⟩ := squash_spec (List.Pairwise.of_cons h)
    have step : squash (x :: xs) =
        match squash xs with
        | y :: _ => if x = y then squash xs else x :: squash xs
        | [] => [x] := rfl
    rw [step]
    cases hacc : squash xs with
    | nil =>
      have hnil : ∀ z, z ∉ xs := fun z hz => by
        have := (ihm z).2 hz
        rw [hacc] at this
        cases this
      refine ⟨by simp, fun z => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun e => .inl e, fun e => e.resolve_right (hnil z)⟩
    | cons y ys =>
      rw [hacc] at ihs ihm
      have hy : y ∈ xs := (ihm y).1 List.mem_cons_self
      by_cases hxy : x = y
      · simp only [hxy, ite_true]
        refine ⟨ihs, fun z => ?_⟩
        rw [ihm z, List.mem_cons]
        exact ⟨.inr, fun e => e.elim (fun e => e ▸ hy) id⟩
      · simp only [hxy, ite_false]
        have hlt : o.lt x y := by
          rcases o.total x y with e | e | e
          · exact absurd e hxy
          · exact e
          · exact absurd e (hx y hy)
        refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, ihs⟩, fun z => ?_⟩
        · rcases List.mem_cons.1 hz with e | hz
          · exact e ▸ hlt
          · exact o.trans hlt ((List.pairwise_cons.1 ihs).1 z hz)
        · rw [List.mem_cons, List.mem_cons (a := z) (b := x) (l := xs), ← ihm z]

/-- The fast form is the stored form. -/
theorem canonFast_eq (l : List α) : canonFast o l = canon o l := by
  unfold canonFast
  split
  · rename_i h
    exact sorted_ext o (increasing_sorted o l h) (sorted_canon o l) (fun z => (mem_canon o).symm)
  have sorted : (l.mergeSort fun a b => decide (¬ o.lt b a)).Pairwise (fun a b => ¬ o.lt b a) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (¬ o.lt b a))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        intro hca
        rcases o.total b a with e | e | e
        · exact hbc (e ▸ hca)
        · exact hab e
        · exact hbc (o.trans hca e))
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases h : o.lt b a
        · exact .inr fun h' => o.irrefl _ (o.trans h h')
        · exact .inl h) l
    exact this.imp fun h => by simpa using h
  obtain ⟨hs, hm⟩ := squash_spec o sorted
  refine sorted_ext o hs (sorted_canon o l) fun z => ?_
  rw [mem_canon]
  exact (hm z).trans (List.mem_mergeSort)

@[csimp] theorem canon_eq_canonFast : @canon = @canonFast := by
  funext α _ o _ l
  exact (canonFast_eq o l).symm

/-- Lists of rows with the same members are stored identically, whatever their order and
however often a row is repeated. -/
theorem canon_ext {a b : List α} (h : ∀ z, z ∈ a ↔ z ∈ b) : canon o a = canon o b :=
  sorted_ext o (sorted_canon o a) (sorted_canon o b)
    (fun z => by rw [mem_canon, mem_canon]; exact h z)

/-- Writing a row that is already there changes nothing. -/
theorem canon_repeat (x : α) (l : List α) : canon o (x :: x :: l) = canon o (x :: l) :=
  canon_ext o (fun z => by simp)

/-- Order of writing does not matter. -/
theorem canon_swap (x y : α) (l : List α) : canon o (x :: y :: l) = canon o (y :: x :: l) :=
  canon_ext o (fun z => by simp [or_left_comm])

/-- Storing is idempotent. -/
theorem canon_canon (l : List α) : canon o (canon o l) = canon o l :=
  canon_ext o (fun _ => mem_canon o)

/-- Rows as pairs of addresses, ordered by left then right. -/
def pairOrder : StrictOrder (Nat × Nat) where
  lt a b := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
  irrefl a := by omega
  trans := by intro a b c h1 h2; omega
  total a b := by
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact .inr (.inl (.inl h))
    · rcases Nat.lt_trichotomy a.2 b.2 with h' | h' | h'
      · exact .inr (.inl (.inr ⟨h, h'⟩))
      · exact .inl (Prod.ext h h')
      · exact .inr (.inr (.inr ⟨h.symm, h'⟩))
    · exact .inr (.inr (.inl h))

instance : DecidableRel pairOrder.lt := fun a b =>
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

example : canon pairOrder [(2, 1), (0, 0), (2, 1), (1, 5), (0, 0)] = [(0, 0), (1, 5), (2, 1)] := by
  decide

end Graphlang.Mesh.Rows

/-! ## Carry: repeats as occurrence keys

Storage keeps sets, so a row written twice would collapse. Where the count matters, each
occurrence is written with a key: the first use of a row has key 0, and writing the same
row again carries to the next free key. The keyed rows are all distinct, so a set store
keeps every one of them, and the count can be read back.

This is fos's rule ("`Core.ext` deduplicates identical rows; carry-indexed occurrence keys
reconcile sets with multiplicity", `docs/language-design.md`). In the fos kernel the keys
are the activation paths of hit events, and `coherence_reindex_invariant` /
`fcoherence_reindex_and_memo` show that only their distinctness matters. Here a key is a
number; fos's experimental modules, which are not in its repository, use bit paths.
-/

namespace Graphlang.Mesh.Rows

variable {α : Type} [DecidableEq α]

/-- Give every occurrence its key. Writing `x` onto `l` uses the next key free for `x`. -/
def keyed : List α → List (α × Nat)
  | [] => []
  | x :: l => (x, l.count x) :: keyed l

/-- Carry: a repeated row lands on the next key and disturbs nothing already written. -/
theorem keyed_cons (x : α) (l : List α) : keyed (x :: l) = (x, l.count x) :: keyed l := rfl

/-- The keys in use for a row are exactly `0 … count - 1`. -/
theorem mem_keyed {x : α} {k : Nat} : ∀ {l : List α}, (x, k) ∈ keyed l ↔ k < l.count x
  | [] => by simp [keyed]
  | y :: l => by
    have ih := mem_keyed (x := x) (k := k) (l := l)
    by_cases h : y = x
    · subst h
      simp only [keyed, List.mem_cons, Prod.mk.injEq, true_and, ih, List.count_cons_self]
      omega
    · have hne : ¬ x = y := fun e => h e.symm
      simp only [keyed, List.mem_cons, Prod.mk.injEq, hne, false_and, false_or, ih]
      rw [List.count_cons_of_ne h]

/-- Keyed rows never repeat, so a set store loses none of them. -/
theorem keyed_nodup : ∀ (l : List α), (keyed l).Nodup
  | [] => by simp [keyed]
  | x :: l => by
    refine List.nodup_cons.2 ⟨fun h => ?_, keyed_nodup l⟩
    exact Nat.lt_irrefl _ (mem_keyed.1 h)

/-- A row is present exactly when its first key is. -/
theorem mem_iff_first_key {x : α} {l : List α} : x ∈ l ↔ (x, 0) ∈ keyed l := by
  rw [mem_keyed, List.count_pos_iff]

/-- Two lists have the same keyed rows exactly when every row occurs equally often in both. -/
theorem keyed_ext {a b : List α} :
    (∀ z, z ∈ keyed a ↔ z ∈ keyed b) ↔ ∀ x, a.count x = b.count x := by
  constructor
  · intro h x
    have h1 := fun k => (mem_keyed (x := x) (k := k) (l := a)).symm.trans
      ((h (x, k)).trans mem_keyed)
    have ha := h1 (a.count x)
    have hb := h1 (b.count x)
    omega
  · intro h z
    obtain ⟨x, k⟩ := z
    rw [mem_keyed, mem_keyed, h x]

/-- Stored as a set of keyed rows, a node is determined by how often each row occurs: the
set store and the count agree. -/
theorem canon_keyed (o : StrictOrder (α × Nat)) [DecidableRel o.lt] {a b : List α} :
    canon o (keyed a) = canon o (keyed b) ↔ ∀ x, a.count x = b.count x := by
  rw [← keyed_ext]
  constructor
  · intro h z
    rw [← mem_canon o (l := keyed a), ← mem_canon o (l := keyed b), h]
  · exact canon_ext o

end Graphlang.Mesh.Rows
