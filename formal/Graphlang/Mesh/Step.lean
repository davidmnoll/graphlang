import Graphlang.Mesh.Sources

/-!
# One step relation

The five rules (hit, id, chain, rowLeft, rowRight) arrived three times: over the abstract
kernel (`Fos.Core.Step`), over fos's finite node (`FStep`) and over its experimental node
(`HStep`). Here they are stated once, over any `Source` that can also build a node from
rows (`Builder`), and:

- `FStep` and `HStep` are each exactly this relation at their own source (`fstep_iff`,
  `hstep_iff`);
- a rows-preserving map that respects building carries steps (`Step.map`);
- so every step of the finite node is a step of the experimental node (`fstep_hstep`).

The link from `FStep` to the abstract kernel is fos's own `FStep.toCoreFlat`.

Not here: a step preserving a type. That needs a function type, which the type layer does
not have yet.
-/

namespace Graphlang.Mesh.Source

variable {A B : Type}

/-- Building a node from its rows. -/
structure Builder (S : Source A) where
  ofRows : List (A × A) → A
  rows_ofRows : ∀ l, S.rows (ofRows l) = l

def Builder.zero {S : Source A} (b : Builder S) : A := b.ofRows []

/-- The five rules. `env` is the scope, `x` what is asked, `out` what comes back. -/
inductive Step (S : Source A) (b : Builder S) : A → A → A → Prop where
  | hit {env x out : A} : (out, x) ∈ S.rows env → Step S b env x out
  | id {env x : A} : (b.zero, b.zero) ∈ S.rows env → Step S b env x x
  | chain {env head proj x v out : A} : (head, proj) ∈ S.rows env →
      Step S b proj x v → Step S b head v out → Step S b env x out
  | rowLeft {env body l r l' : A} (k : Nat) : (S.rows body)[k]? = some (l, r) →
      Step S b env l l' → Step S b env body (b.ofRows ((S.rows body).set k (l', r)))
  | rowRight {env body l r r' : A} (k : Nat) : (S.rows body)[k]? = some (l, r) →
      Step S b env r r' → Step S b env body (b.ofRows ((S.rows body).set k (l, r')))

/-- A rows-preserving map that respects building carries steps. -/
theorem Step.map {S : Source A} {S' : Source B} {b : Builder S} {b' : Builder S'} (f : Hom S S')
    (hb : ∀ l, f.map (b.ofRows l) = b'.ofRows (l.map fun p => (f.map p.1, f.map p.2)))
    {env x out : A} (s : Step S b env x out) : Step S' b' (f.map env) (f.map x) (f.map out) := by
  have hz : f.map b.zero = b'.zero := by simpa [Builder.zero] using hb []
  induction s with
  | hit h => exact .hit (by rw [f.rows_map]; exact List.mem_map.2 ⟨_, h, rfl⟩)
  | id h => exact .id (by rw [f.rows_map, ← hz]; exact List.mem_map.2 ⟨_, h, rfl⟩)
  | chain h _ _ ih₁ ih₂ =>
    exact .chain (by rw [f.rows_map]; exact List.mem_map.2 ⟨_, h, rfl⟩) ih₁ ih₂
  | rowLeft k h _ ih =>
    rw [hb, List.map_set, ← f.rows_map]
    exact .rowLeft k (by rw [f.rows_map]; simp [h]) ih
  | rowRight k h _ ih =>
    rw [hb, List.map_set, ← f.rows_map]
    exact .rowRight k (by rw [f.rows_map]; simp [h]) ih

/-! ## fos's finite node -/

open Fos.Core.Finite FosCarry FosRep FosAudit

def fBuilder : Builder ofFNode := ⟨ofFRows, fRows_ofFRows⟩

theorem fstep_step {env x out : FNode} (s : FStep env x out) : Step ofFNode fBuilder env x out := by
  induction s with
  | hit i h => exact .hit (h ▸ List.getElem_mem i.isLt)
  | id i h => exact .id (h ▸ List.getElem_mem i.isLt)
  | chain i h _ _ ih₁ ih₂ => exact .chain (h ▸ List.getElem_mem i.isLt) ih₁ ih₂
  | rowLeft k h _ ih => exact .rowLeft k.val (List.getElem?_eq_some_iff.2 ⟨k.isLt, h⟩) ih
  | rowRight k h _ ih => exact .rowRight k.val (List.getElem?_eq_some_iff.2 ⟨k.isLt, h⟩) ih

theorem step_fstep {env x out : FNode} (s : Step ofFNode fBuilder env x out) :
    Nonempty (FStep env x out) := by
  induction s with
  | hit h =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    exact ⟨.hit ⟨i, hi⟩ e⟩
  | id h =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    exact ⟨.id ⟨i, hi⟩ e⟩
  | chain h _ _ ih₁ ih₂ =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    obtain ⟨s₁⟩ := ih₁
    obtain ⟨s₂⟩ := ih₂
    exact ⟨.chain ⟨i, hi⟩ e s₁ s₂⟩
  | rowLeft k h _ ih =>
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨s⟩ := ih
    exact ⟨.rowLeft ⟨k, hk⟩ e s⟩
  | rowRight k h _ ih =>
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨s⟩ := ih
    exact ⟨.rowRight ⟨k, hk⟩ e s⟩

/-- `FStep` is the one step relation, at fos's finite node. -/
theorem fstep_iff {env x out : FNode} :
    Nonempty (FStep env x out) ↔ Step ofFNode fBuilder env x out :=
  ⟨fun ⟨s⟩ => fstep_step s, step_fstep⟩

/-! ## fos's experimental node -/

def rawBuilder : Builder ofRawNode := ⟨ofRowList, nodeRows_ofRowList⟩

theorem replaceAt_eq_set : ∀ (rs : List (RawNode × RawNode)) (k : Nat) (row : RawNode × RawNode),
    replaceAt rs k row = rs.set k row
  | [], _, _ => by simp [replaceAt]
  | _ :: _, 0, _ => by simp [replaceAt]
  | _ :: tl, k + 1, row => by simp [replaceAt, replaceAt_eq_set tl k row]

theorem hstep_step {env x out : RawNode} (s : HStep env x out) :
    Step ofRawNode rawBuilder env x out := by
  induction s with
  | hit i h => exact .hit (h ▸ List.getElem_mem i.isLt)
  | id i h => exact .id (h ▸ List.getElem_mem i.isLt)
  | chain i h _ _ ih₁ ih₂ => exact .chain (h ▸ List.getElem_mem i.isLt) ih₁ ih₂
  | rowLeft k h _ ih =>
    rw [replaceAt_eq_set]
    exact .rowLeft k.val (List.getElem?_eq_some_iff.2 ⟨k.isLt, h⟩) ih
  | rowRight k h _ ih =>
    rw [replaceAt_eq_set]
    exact .rowRight k.val (List.getElem?_eq_some_iff.2 ⟨k.isLt, h⟩) ih

theorem step_hstep {env x out : RawNode} (s : Step ofRawNode rawBuilder env x out) :
    Nonempty (HStep env x out) := by
  induction s with
  | hit h =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    exact ⟨.hit ⟨i, hi⟩ e⟩
  | id h =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    exact ⟨.id ⟨i, hi⟩ e⟩
  | chain h _ _ ih₁ ih₂ =>
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    obtain ⟨s₁⟩ := ih₁
    obtain ⟨s₂⟩ := ih₂
    exact ⟨.chain ⟨i, hi⟩ e s₁ s₂⟩
  | rowLeft k h _ ih =>
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨s⟩ := ih
    have := HStep.rowLeft ⟨k, hk⟩ e s
    rw [replaceAt_eq_set] at this
    exact ⟨this⟩
  | rowRight k h _ ih =>
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨s⟩ := ih
    have := HStep.rowRight ⟨k, hk⟩ e s
    rw [replaceAt_eq_set] at this
    exact ⟨this⟩

/-- `HStep` is the one step relation, at fos's experimental node. -/
theorem hstep_iff {env x out : RawNode} :
    Nonempty (HStep env x out) ↔ Step ofRawNode rawBuilder env x out :=
  ⟨fun ⟨s⟩ => hstep_step s, step_hstep⟩

/-! ## The two agree -/

theorem toRawRows_list : ∀ l : List (FNode × FNode),
    toRawRows (listToFRowList l) = listToRowList (l.map fun p => (toRaw p.1, toRaw p.2))
  | [] => by simp [listToFRowList, listToRowList, toRawRows]
  | (l, r) :: tl => by simp [listToFRowList, listToRowList, toRawRows, toRawRows_list tl]

/-- Every step of fos's finite node is a step of its experimental node. -/
theorem fstep_hstep {env x out : FNode} (s : FStep env x out) :
    Nonempty (HStep (toRaw env) (toRaw x) (toRaw out)) :=
  step_hstep ((fstep_step s).map fnodeToRaw fun l => by
    simp [fnodeToRaw, fBuilder, rawBuilder, ofFRows, ofRowList, toRaw, toRawRows_list])

end Graphlang.Mesh.Source
