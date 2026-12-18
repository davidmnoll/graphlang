import Graphlang.Kernel.Core

/-!
# Sources

The single interface. A source is anything that answers one question about an address:
"what are the rows here?". Every representation of a node in this repository is a source:
the serializable graph table, fos's finite node, fos's experimental `RawNode`, and pudding's
store (`Mesh/Sources`). Types, queries by type and derived interfaces are defined once, over
`Source`, and so apply to all of them (`Mesh/Types`).

A source says nothing about whether nodes are finite. A table that refers to itself, or a
peer that answers forever, is a source like any other.

A `Hom` is a map between sources that preserves rows. Typing is carried along it
(`Inhabits.map`), which is what it means for two representations to agree.
-/

namespace Graphlang.Mesh

structure Source (A : Type) where
  rows : A → List (A × A)

namespace Source

variable {A B : Type}

/-- Every source is a coalgebra in the kernel's sense. -/
def coalgebra (S : Source A) : Fos.Coalgebra where
  State := A
  unfold a l r := (l, r) ∈ S.rows a

/-- A rows-preserving map. -/
structure Hom (S : Source A) (S' : Source B) where
  map : A → B
  rows_map : ∀ a, S'.rows (map a) = (S.rows a).map fun p => (map p.1, map p.2)

def Hom.id (S : Source A) : Hom S S := ⟨fun a => a, fun a => by simp⟩

def Hom.comp {C : Type} {S : Source A} {S' : Source B} {S'' : Source C}
    (g : Hom S' S'') (f : Hom S S') : Hom S S'' :=
  ⟨fun a => g.map (f.map a), fun a => by simp [g.rows_map, f.rows_map]⟩

/-! ## Moving by key -/

variable [DecidableEq A]

/-- What is offered at key `k`: the lefts of the rows whose right is `k`. -/
def under (S : Source A) (a k : A) : List A :=
  (S.rows a).filterMap fun p => if p.2 = k then some p.1 else none

theorem mem_under {S : Source A} {a k v : A} : v ∈ S.under a k ↔ (v, k) ∈ S.rows a := by
  simp only [under, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    split at h
    · rename_i hk
      cases h
      rw [← hk]
      exact hp
    · cases h
  · intro h
    exact ⟨(v, k), h, by simp⟩

/-- One step down by key, when the key is offered. -/
def step? (S : Source A) (a k : A) : Option A := (S.under a k).head?

theorem step?_row {S : Source A} {a k v : A} (h : S.step? a k = some v) : (v, k) ∈ S.rows a :=
  mem_under.1 (List.mem_of_head? h)

/-- Follow a path of keys. -/
def walk (S : Source A) (a : A) : List A → Option A
  | [] => some a
  | k :: ks => (S.step? a k).bind fun b => walk S b ks

end Source

end Graphlang.Mesh
