import Graphlang.Kernel.Core
import Graphlang.Mesh.Stream

/-!
# Streams as Kernel Coalgebras & `Fos.ObservationModel` Productivity

Connects `Graphlang.Mesh.Producer` (`Mesh/Stream`) directly to fos's coinductive kernel
(`Fos.Core.Coalgebra`, `Bisim`, `Projection`) and `Fos.ObservationModel` (`model`, `omega`):

1. **Kernel realization (`RealizesStream`):** A node `node : C.State` in any kernel `Core` `C`
   realizes `(p, s)` (under item encoding `enc : α → C.State`) when its unfolding rows follow
   `p.next`: empty rows on termination (`none`), and the unique row `(enc a, tail)` on emission
   (`some (a, s')`).
2. **`Fos.ObservationModel.omega` IS `Producer.forever ()` (`omega_realizes_forever_unit`):**
   Proves that fos's canonical infinite stream `Fos.ObservationModel.omega` realizes
   `Producer.forever ()` with item encoding `fun () => Core.one`.
3. **Finite observation correspondence (`realizes_take_projection`):**
   Every emitted item in `p.take n s` corresponds to an explicit finite `Core.Projection` path
   in `C.toCoalgebra` (right-spine of length `k < n` followed by left projection to `enc a`).
4. **Bisimulation equivalence (`bisim_of_realizes_bisim` & `realizes_bisim_of_producer_bisim`):**
   When `enc` maps distinct items to non-bisimilar nodes, `Producer.Bisim p q s t` holds
   **if and only if** their kernel realizations are `Core.Bisim` in `C.toCoalgebra`.
5. **Observational productivity (`Productive`):**
   A stream `(p, s)` is productive (`∀ n, (p.take n s).length = n`) **if and only if** its
   kernel realization admits an infinite family of right-spine `Core.Projection`s of every finite
   length `n`, invariant under `Producer.Bisim` (`productive_of_bisim`).
-/

namespace Graphlang.Mesh.StreamObservation

open Fos
open Fos.Core
open Fos.ObservationModel
open Graphlang.Mesh

/-! ## 1. Observational Productivity -/

/-- A `Producer` state is observationally productive when every finite prefix request of length
`n` produces `n` defined elements (never terminates prematurely). -/
def Productive {α : Type} (p : Producer α) (s : p.State) : Prop :=
  ∀ n : Nat, (p.take n s).length = n

theorem productive_forever {α : Type} (a : α) : Productive (Producer.forever a) () :=
  fun n => Producer.take_forever a n

theorem not_productive_ofList_nil {α : Type} : ¬ Productive (Producer.ofList α) [] := by
  intro h
  have h1 := h 1
  simp [Producer.take, Producer.ofList] at h1

theorem not_productive_ofList {α : Type} (l : List α) : ¬ Productive (Producer.ofList α) l := by
  intro h
  have h1 := h (l.length + 1)
  rw [Producer.take_ofList, List.length_take] at h1
  omega

/-- Observational productivity is invariant under stream bisimulation. -/
theorem productive_of_bisim {α : Type} {p q : Producer α} {s : p.State} {t : q.State}
    (hb : Producer.Bisim p q s t) : Productive p s ↔ Productive q t := by
  have htake := Producer.bisim_iff_take.mp hb
  constructor
  · intro hp n; rw [← htake n]; exact hp n
  · intro hq n; rw [htake n]; exact hq n

/-! ## 2. Realizing a `Producer` in Any Kernel `Core` -/

/-- A relation `R` witnesses that `C`-nodes realize states of `p : Producer α` under item
encoding `enc : α → C.State`. -/
def IsStreamRel {α : Type} (C : Fos.Core) (enc : α → C.State) (p : Producer α)
    (R : p.State → C.State → Prop) : Prop :=
  ∀ s node, R s node →
    match p.next s with
    | none => ∀ l r, ¬ C.unfold node l r
    | some (a, s') => ∃ tail, (∀ l r, C.unfold node l r ↔ l = enc a ∧ r = tail) ∧ R s' tail

/-- `node : C.State` realizes the coinductive stream `(p, s)` in kernel `Core` `C`. -/
def RealizesStream {α : Type} (C : Fos.Core) (enc : α → C.State) (p : Producer α)
    (s : p.State) (node : C.State) : Prop :=
  ∃ R, IsStreamRel C enc p R ∧ R s node

/-- Every finite prefix observation of `(p, s)` corresponds to a finite right-spine `Projection`
in `C.toCoalgebra`, with left-projection to `enc a` at every step. -/
theorem realizes_take_projection {α : Type} {C : Fos.Core} {enc : α → C.State}
    {p : Producer α} {R : p.State → C.State → Prop} (hR : IsStreamRel C enc p R) :
    ∀ (n : Nat) (s : p.State) (node : C.State), R s node →
      ∀ (i : Nat) (a : α), (p.take n s)[i]? = some a →
        Projection C.toCoalgebra node (List.replicate i true ++ [false]) (enc a) := by
  intro n
  induction n with
  | zero =>
    intro s node _ i a hi
    simp [Producer.take] at hi
  | succ n ih =>
    intro s node hsn i a hi
    have hstep := hR s node hsn
    unfold Producer.take at hi
    cases hnext : p.next s with
    | none =>
      rw [hnext] at hi
      simp at hi
    | some pair =>
      obtain ⟨b, s'⟩ := pair
      rw [hnext] at hstep hi
      obtain ⟨tail, hunfold, htail⟩ := hstep
      have hrow : C.unfold node (enc b) tail := (hunfold (enc b) tail).mpr ⟨rfl, rfl⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact .left hrow (.here _)
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hi
        rw [List.replicate_succ, List.cons_append]
        exact .right hrow (ih s' tail htail i' a hi)

/-- A stream realizes an infinite family of right-spine `Projection`s of every length `n`
**if and only if** it is observationally productive. -/
theorem realizes_productive_iff_projections {α : Type} {C : Fos.Core} {enc : α → C.State}
    {p : Producer α} {s : p.State} {node : C.State}
    (hreal : RealizesStream C enc p s node) :
    Productive p s ↔ ∀ n : Nat, ∃ tail, Projection C.toCoalgebra node (List.replicate n true) tail := by
  obtain ⟨R, hR, hsn⟩ := hreal
  have aux : ∀ (n : Nat) (s : p.State) (node : C.State), R s node →
      ((p.take n s).length = n ↔ ∃ tail, Projection C.toCoalgebra node (List.replicate n true) tail) := by
    intro n
    induction n with
    | zero =>
      intro s node _
      exact ⟨fun _ => ⟨node, .here _⟩, fun _ => rfl⟩
    | succ n ih =>
      intro s node hsn
      have hstep := hR s node hsn
      unfold Producer.take
      cases hnext : p.next s with
      | none =>
        rw [hnext] at hstep
        dsimp only at hstep ⊢
        constructor
        · intro hlen; simp at hlen
        · rintro ⟨tail, hproj⟩
          rw [List.replicate_succ] at hproj
          cases hproj with
          | right hrow _ => exact False.elim (hstep _ _ hrow)
      | some pair =>
        obtain ⟨a, s'⟩ := pair
        rw [hnext] at hstep
        dsimp only at hstep ⊢
        obtain ⟨tail, hunfold, htail⟩ := hstep
        constructor
        · intro hlen
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          obtain ⟨tail', hproj'⟩ := (ih s' tail htail).mp hlen
          refine ⟨tail', ?_⟩
          rw [List.replicate_succ]
          exact .right ((hunfold (enc a) tail).mpr ⟨rfl, rfl⟩) hproj'
        · rintro ⟨tail', hproj⟩
          rw [List.replicate_succ] at hproj
          cases hproj with
          | right hrow hproj' =>
            obtain ⟨_, rfl⟩ := (hunfold _ _).mp hrow
            simp only [List.length_cons, Nat.add_right_cancel_iff]
            exact (ih s' _ htail).mpr ⟨tail', hproj'⟩
  constructor
  · intro hp n; exact (aux n s node hsn).mp (hp n)
  · intro hp n; exact (aux n s node hsn).mpr (hp n)

/-! ## 3. Bisimulation Correspondence Between `Mesh/Stream` and `Fos.Core` -/

/-- If two producers are `Producer.Bisim`, their kernel realizations are `Core.Bisim`. -/
theorem core_bisim_of_producer_bisim {α : Type} {C : Fos.Core} {enc : α → C.State}
    {p q : Producer α} {s : p.State} {t : q.State} {n₁ n₂ : C.State}
    (hp : RealizesStream C enc p s n₁) (hq : RealizesStream C enc q t n₂)
    (hb : Producer.Bisim p q s t) :
    Bisim C.toCoalgebra n₁ n₂ := by
  obtain ⟨Rp, hRp, hps⟩ := hp
  obtain ⟨Rq, hRq, hqt⟩ := hq
  obtain ⟨B, hB, hst⟩ := hb
  let K : C.State → C.State → Prop := fun x y =>
    x = y ∨ ∃ s' t', Rp s' x ∧ Rq t' y ∧ B s' t'
  refine ⟨K, ?_, Or.inr ⟨s, t, hps, hqt, hst⟩⟩
  intro x y hxy
  rcases hxy with rfl | ⟨s', t', hxs, hyt, hbst⟩
  · exact ⟨fun l r h => ⟨l, r, h, Or.inl rfl, Or.inl rfl⟩,
           fun l r h => ⟨l, r, h, Or.inl rfl, Or.inl rfl⟩⟩
  · have hrel := hB s' t' hbst
    have hpx := hRp s' x hxs
    have hqy := hRq t' y hyt
    generalize hnp : p.next s' = np at hrel hpx
    generalize hnq : q.next t' = nq at hrel hqy
    match np, nq, hrel with
    | none, none, _ =>
      exact ⟨fun l r h => False.elim (hpx l r h), fun l r h => False.elim (hqy l r h)⟩
    | some (a, s''), some (b, t''), ⟨hab, hB'⟩ =>
      subst hab
      obtain ⟨tx, hunfx, htx⟩ := hpx
      obtain ⟨ty, hunfy, hty⟩ := hqy
      constructor
      · intro l r hx
        obtain ⟨rfl, rfl⟩ := (hunfx l r).mp hx
        exact ⟨enc a, ty, (hunfy (enc a) ty).mpr ⟨rfl, rfl⟩, Or.inl rfl, Or.inr ⟨s'', t'', htx, hty, hB'⟩⟩
      · intro l r hy
        obtain ⟨rfl, rfl⟩ := (hunfy l r).mp hy
        exact ⟨enc a, tx, (hunfx (enc a) tx).mpr ⟨rfl, rfl⟩, Or.inl rfl, Or.inr ⟨s'', t'', htx, hty, hB'⟩⟩
    | none, some _, h => exact False.elim h
    | some _, none, h => exact False.elim h

/-- Conversely, when `enc` maps distinct items to non-bisimilar kernel nodes, `Core.Bisim` of
realizations implies `Producer.Bisim`. -/
theorem producer_bisim_of_core_bisim {α : Type} {C : Fos.Core} {enc : α → C.State}
    (hEnc : ∀ a b, Bisim C.toCoalgebra (enc a) (enc b) → a = b)
    {p q : Producer α} {s : p.State} {t : q.State} {n₁ n₂ : C.State}
    (hp : RealizesStream C enc p s n₁) (hq : RealizesStream C enc q t n₂)
    (hb : Bisim C.toCoalgebra n₁ n₂) :
    Producer.Bisim p q s t := by
  obtain ⟨Rp, hRp, hps⟩ := hp
  obtain ⟨Rq, hRq, hqt⟩ := hq
  obtain ⟨K, hK, hn12⟩ := hb
  let B : p.State → q.State → Prop := fun s' t' =>
    ∃ x y, Rp s' x ∧ Rq t' y ∧ K x y
  refine ⟨B, ?_, ⟨n₁, n₂, hps, hqt, hn12⟩⟩
  rintro s' t' ⟨x, y, hxs, hyt, hkxy⟩
  have hpx := hRp s' x hxs
  have hqy := hRq t' y hyt
  cases hnp : p.next s' with
  | none =>
    rw [hnp] at hpx
    cases hnq : q.next t' with
    | none => trivial
    | some pair =>
      obtain ⟨b, t''⟩ := pair
      rw [hnq] at hqy
      obtain ⟨ty, hunfy, _⟩ := hqy
      obtain ⟨lx, rx, hrowx, _, _⟩ := (hK x y hkxy).2 (enc b) ty ((hunfy _ _).mpr ⟨rfl, rfl⟩)
      exact False.elim (hpx lx rx hrowx)
  | some pair =>
    obtain ⟨a, s''⟩ := pair
    rw [hnp] at hpx
    obtain ⟨tx, hunfx, htx⟩ := hpx
    cases hnq : q.next t' with
    | none =>
      rw [hnq] at hqy
      obtain ⟨ly, ry, hrowy, _, _⟩ := (hK x y hkxy).1 (enc a) tx ((hunfx _ _).mpr ⟨rfl, rfl⟩)
      exact False.elim (hqy ly ry hrowy)
    | some pair2 =>
      obtain ⟨b, t''⟩ := pair2
      rw [hnq] at hqy
      obtain ⟨ty, hunfy, hty⟩ := hqy
      obtain ⟨ly, ry, hrowy, hkl, hkr⟩ := (hK x y hkxy).1 (enc a) tx ((hunfx _ _).mpr ⟨rfl, rfl⟩)
      obtain ⟨rfl, rfl⟩ := (hunfy ly ry).mp hrowy
      have hab : a = b := hEnc a b ⟨K, hK, hkl⟩
      exact ⟨hab, ⟨tx, ry, htx, hty, hkr⟩⟩

/-- **Theorem (Full Bisimulation Equivalence):**
Under any bisimulation-injective item encoding `enc`, two streams are `Producer.Bisim`
**if and only if** their kernel realizations are `Core.Bisim`! -/
theorem producer_bisim_iff_core_bisim {α : Type} {C : Fos.Core} {enc : α → C.State}
    (hEnc : ∀ a b, Bisim C.toCoalgebra (enc a) (enc b) → a = b)
    {p q : Producer α} {s : p.State} {t : q.State} {n₁ n₂ : C.State}
    (hp : RealizesStream C enc p s n₁) (hq : RealizesStream C enc q t n₂) :
    Producer.Bisim p q s t ↔ Bisim C.toCoalgebra n₁ n₂ :=
  ⟨core_bisim_of_producer_bisim hp hq, producer_bisim_of_core_bisim hEnc hp hq⟩

/-! ## 4. `Fos.ObservationModel.omega` Realizes `Producer.forever ()` -/

/-- **Theorem:** `Fos.ObservationModel.omega` realizes `Producer.forever ()` in
`Fos.ObservationModel.model` (with `()` encoded as `Core.one`). -/
theorem omega_realizes_forever_unit :
    RealizesStream Fos.ObservationModel.model (fun () => @Core.one Fos.ObservationModel.model)
      (Producer.forever ()) () omega := by
  refine ⟨fun () node => node = omega, ?_, rfl⟩
  intro () node hnode
  subst hnode
  exact ⟨omega, Fos.ObservationModel.omega_row_iff, rfl⟩

/-- Corollary: `omega` is productive in `Fos.ObservationModel`, admitting a right-spine
`Projection` of every finite length `n`. -/
theorem omega_has_all_projections :
    ∀ n : Nat, ∃ tail, Projection Fos.ObservationModel.model.toCoalgebra omega (List.replicate n true) tail :=
  (realizes_productive_iff_projections omega_realizes_forever_unit).mp (productive_forever ())

end Graphlang.Mesh.StreamObservation
