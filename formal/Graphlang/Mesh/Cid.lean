import Graphlang.Mesh.Canon
import Graphlang.Mesh.Read
import Graphlang.Mesh.Stored
import Std.Data.String.ToInt

/-!
# A node's identity, and writing it down

A node's identity is the hash of its rows, each a pair of the identities of the two nodes
in it, sorted, each once (`Stored.setHash`, the store's hash of a node's edges). It is
taken of the node's one form (`Mesh/Canon`), so the order rows were written in and how
often cannot change it (`cid_ext`). Every node has its identity this way; nothing in the
graph is a literal.

Written to bytes, text or a whole number in range may be put down as a literal instead of
its rows (`literal?`). That is a shorter way of writing the same node: reading it gives the
node back (`ofLiteral_literal?`), and its identity is still that of its rows.
-/

namespace Graphlang.Mesh.Cid

open Fos.Core.Finite PuddingDB.Merkle Graphlang.Mesh.Data Graphlang.Mesh.Canon

/-! ## Literals -/

/-- Whole numbers written as literals: those that fit in 64 bits with a sign. Larger ones
are written by their rows. -/
def inRange (i : Int) : Bool := decide (-(2 : Int) ^ 63 ≤ i ∧ i < (2 : Int) ^ 63)

/-- The literal a node is written as, if it is exactly the node of some text or of a whole
number in range. -/
def literal? (n : FNode) : Option Atom :=
  match Read.str? n with
  | some s => if Read.ofStr s = n then some ⟨.str, s⟩ else none
  | none =>
    match Read.int? n with
    | some i => if inRange i = true ∧ Read.ofInt i = n then some ⟨.int, toString i⟩ else none
    | none => none

/-- The node a literal writes. -/
def ofLiteral : Atom → Option FNode
  | ⟨.str, s⟩ => some (Read.ofStr s)
  | ⟨.int, s⟩ => s.toInt?.map Read.ofInt
  | _ => none

/-- Reading a literal gives back the node it was written for. -/
theorem ofLiteral_literal? {n : FNode} {a : Atom} (h : literal? n = some a) : ofLiteral a = some n := by
  unfold literal? at h
  split at h
  · split at h
    · rename_i e; cases h; simp [ofLiteral, e]
    · cases h
  · split at h
    · split at h
      · rename_i e; cases h; simp [ofLiteral, Int.toInt?_repr, e.2]
      · cases h
    · cases h

theorem kind_eq_iff {a b : Nat} : kind a = kind b ↔ a = b := ⟨kind_inj, fun h => by rw [h]⟩

theorem literal?_ofStr (s : String) : literal? (Read.ofStr s) = some ⟨.str, s⟩ := by
  simp [literal?, Read.str?_ofStr]

theorem literal?_ofInt {i : Int} (h : inRange i = true) : literal? (Read.ofInt i) = some ⟨.int, toString i⟩ := by
  have hs : Read.str? (Read.ofInt i) = none := by
    simp [Read.str?, Read.untag, Read.ofInt, tagged, fRows_row, kind_eq_iff]
  simp [literal?, hs, Read.int?_ofInt, h]

/-! ## Data's scalars are already in their one form -/

theorem canon_index : ∀ n : Nat, canon (fIndex n) = fIndex n
  | 0 => rfl
  | n + 1 => canon_row canon_zero (canon_index n)

theorem canon_kind (k : Nat) : canon (kind k) = kind k := canon_row (canon_index _) canon_zero

theorem canon_tagged (t : Nat) {x : FNode} (h : canon x = x) : canon (tagged t x) = tagged t x :=
  canon_row h (canon_kind t)

theorem canon_bit (b : Bool) : canon (encBit b) = encBit b := by cases b <;> rfl

theorem canon_pos (n : Nat) : canon (pos n) = pos n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; rw [pos_zero]; rfl
    · rw [pos_succ h]; exact canon_row (canon_bit _) (ih (n / 2) (by omega))

/-- Positions compare as their numbers do, so a list's rows are written in sorted order. -/
theorem cmp_pos_lt {i j : Nat} (h : i < j) : cmp (pos i) (pos j) = .lt := by
  induction j using Nat.strongRecOn generalizing i with
  | _ j ih =>
    have hj : j ≠ 0 := by omega
    by_cases hi : i = 0
    · subst hi; rw [pos_zero, pos_succ hj]; simp [fZero, FNode.row, cmp, cmpRows]
    · rw [pos_succ hi, pos_succ hj]
      simp only [FNode.row, cmp, cmpRows]
      by_cases hh : i / 2 < j / 2
      · rw [ih (j / 2) (by omega) hh]; rfl
      · have he : i / 2 = j / 2 := by omega
        have hi2 : i % 2 = 0 := by omega
        have hj2 : j % 2 = 1 := by omega
        rw [he, cmp_refl, hi2, hj2]
        decide

theorem indexed_keys : ∀ (i : Nat) (xs : List FNode) (p : FNode × FNode),
    p ∈ indexed i xs → ∃ j, i ≤ j ∧ p.2 = pos j
  | _, [], _, h => by simp [indexed] at h
  | i, x :: xs, p, h => by
    simp only [indexed, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, hj, e⟩ := indexed_keys (i + 1) xs p h
      exact ⟨j, by omega, e⟩

theorem indexed_sorted : ∀ (i : Nat) (xs : List FNode), (indexed i xs).Pairwise rowOrder.lt
  | _, [] => by simp [indexed]
  | i, x :: xs => by
    refine List.pairwise_cons.2 ⟨fun p hp => ?_, indexed_sorted (i + 1) xs⟩
    obtain ⟨j, hj, e⟩ := indexed_keys (i + 1) xs p hp
    show (cmp (pos i) p.2).then _ = .lt
    rw [e, cmp_pos_lt (by omega)]; rfl

/-- Rows already sorted, each once, are their own stored form. -/
theorem canon_sorted {l : List (FNode × FNode)} (h : l.Pairwise rowOrder.lt) :
    Rows.canon rowOrder l = l :=
  Rows.sorted_ext rowOrder (Rows.sorted_canon rowOrder l) h fun _ => Rows.mem_canon rowOrder

theorem map_indexed (f : FNode → FNode) : ∀ (i : Nat) (xs : List FNode),
    (indexed i xs).map (fun p => (f p.1, canon p.2)) = indexed i (xs.map f)
  | _, [] => rfl
  | i, x :: xs => by simp [indexed, canon_pos, map_indexed f (i + 1) xs]

/-- A list of nodes in their one form is in its one form. -/
theorem canon_list {xs : List FNode} (h : ∀ x ∈ xs, canon x = x) : canon (encList xs) = encList xs := by
  rw [encList, canon_ofFRows, map_indexed canon, List.map_congr_left h, List.map_id',
    canon_sorted (indexed_sorted 0 xs)]

theorem canon_nat (n : Nat) : canon (encNat n) = encNat n := canon_pos n

theorem canon_str (s : String) : canon (encStr s) = encStr s :=
  canon_list fun x hx => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact canon_nat _

theorem canon_int (i : Int) : canon (encInt i) = encInt i := canon_row (canon_bit _) (canon_nat _)

theorem canon_ofStr (s : String) : canon (Read.ofStr s) = Read.ofStr s := canon_tagged 3 (canon_str s)

theorem canon_ofInt (i : Int) : canon (Read.ofInt i) = Read.ofInt i := canon_tagged 2 (canon_int i)

/-- A reference is in its one form, so a term's references are the environment's keys
whichever order the term's rows are in. -/
theorem canon_name (path : List String) : canon (name path) = name path :=
  canon_tagged 6 (canon_list fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
    exact canon_str s)

/-! ## Identity -/

mutual
  /-- The identity of a node that is in its one form. -/
  def idOf : FNode → Hash
    | .mk rows => Stored.setHash (pairsOf rows)
  /-- A row as the store keeps it: the key's identity, then the value's. -/
  def pairsOf : FRowList → List Pair
    | .nil => []
    | .cons l r t => (idOf r, idOf l) :: pairsOf t
end

/-- A node's identity. -/
def cid (n : FNode) : Hash := idOf (canon n)

/-- Nodes with the same rows, in whatever order and however often, have one identity. -/
theorem cid_ext {a b : List (FNode × FNode)} (h : ∀ z, z ∈ a ↔ z ∈ b) :
    cid (ofFRows a) = cid (ofFRows b) := by
  rw [cid, cid, canon_ext h]

end Graphlang.Mesh.Cid
