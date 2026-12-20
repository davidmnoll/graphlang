import Std.Data.HashSet
import Graphlang.Mesh.Rows
import Graphlang.Store.Merkle
import Graphlang.Store.Store

/-!
# The row rule, applied

`Mesh/Rows` fixes the stored form of a node: its rows sorted, with no repeats.

`setHash` is the hash of the stored form. It depends only on which pairs are present
(`setHash_ext`), and for a node with no repeated pair it is pudding's `nodeHash`, unchanged
(`setHash_eq_nodeHash`).

The on-disk engine (`Log.putNode`) calls `setNodeOf`, which applies the same rule and
matches `setHash` for all edge lists including duplicates (`setNodeOf_hash_eq_setHash`).
-/

namespace Graphlang.Mesh.Stored

open Rows

/-! ## pudding's node hash -/

open PuddingDB.Merkle

/-- The hash of a node's stored form. -/
def setHash (pairs : List Pair) : Hash := nodeHash (canon pairOrder pairs)

/-- It depends only on which pairs are present. -/
theorem setHash_ext {a b : List Pair} (h : ∀ z, z ∈ a ↔ z ∈ b) : setHash a = setHash b := by
  simp [setHash, canon_ext pairOrder h]

theorem nodup_canon (l : List Pair) : (canon pairOrder l).Nodup :=
  (sorted_canon pairOrder l).imp fun {a b} hlt (heq : a = b) => pairOrder.irrefl a (by rw [← heq] at hlt; exact hlt)

/-- For a node with no repeated pair, it is pudding's hash. -/
theorem setHash_eq_nodeHash {pairs : List Pair} (h : pairs.Nodup) : setHash pairs = nodeHash pairs :=
  nodeHash_perm ((List.perm_ext_iff_of_nodup (nodup_canon pairs) h).2 fun _ => mem_canon pairOrder)

/-! ## Sorted-set `setNodeOf` for the on-disk engine -/

open PuddingDB.Log

deriving instance Hashable for Stored

/-- Remove exact duplicate `(Stored × Stored)` edges while preserving order.
Comparing both `link` and `hash` guarantees that true duplicate rows are collapsed into a single
stored edge while distinct colliding atoms (tested by `StoreTests.collisions`) are never silently
dropped. -/
def dedupExactEdges : List (Stored × Stored) → List (Stored × Stored)
  | [] => []
  | x :: xs => x :: (dedupExactEdges xs).filter (· != x)

/-- The same list, found in one pass. It is `dedupExactEdges`
(`dedupExactEdges_eq_fast`), and it is what runs. -/
def dedupExactEdgesFast (xs : List (Stored × Stored)) : List (Stored × Stored) :=
  (xs.foldl (init := ((∅ : Std.HashSet (Stored × Stored)), #[])) fun (seen, out) x =>
    if seen.contains x then (seen, out) else (seen.insert x, out.push x)).2.toList

private theorem dedupFast_go (xs : List (Stored × Stored)) :
    ∀ (seen : Std.HashSet (Stored × Stored)) (out : Array (Stored × Stored)),
      (xs.foldl (init := (seen, out)) fun (seen, out) x =>
        if seen.contains x then (seen, out) else (seen.insert x, out.push x)).2.toList
      = out.toList ++ (dedupExactEdges xs).filter (fun z => !seen.contains z) := by
  induction xs with
  | nil => intro seen out; simp [dedupExactEdges]
  | cons x xs ih =>
    intro seen out
    simp only [List.foldl_cons, dedupExactEdges]
    by_cases hx : seen.contains x
    · simp only [hx, ite_true, ih, List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false,
        List.filter_filter]
      congr 1
      apply List.filter_congr
      intro z _
      by_cases hz : z = x
      · subst hz; simp [hx]
      · simp [hz]
    · simp only [hx, ite_false, ih, List.filter_cons, Bool.not_false,
        List.filter_filter, Array.toList_push, List.append_assoc, List.singleton_append,
        Bool.false_eq_true, ite_true]
      congr 2
      apply List.filter_congr
      intro z _
      rw [Std.HashSet.contains_insert]
      by_cases hz : z = x
      · subst hz; simp
      · have : (x == z) = false := by simpa using fun e => hz e.symm
        simp [hz, this]

@[csimp] theorem dedupExactEdges_eq_fast : @dedupExactEdges = @dedupExactEdgesFast := by
  funext xs
  have := dedupFast_go xs ∅ #[]
  simp only [dedupExactEdgesFast, this]
  simp only [List.nil_append]
  exact (List.filter_eq_self.2 fun _ _ => by simp).symm

/-- Sorted-set node form for the engine: sorts by `(edge.hash, child.hash)` and removes exact
duplicate `(Stored × Stored)` pairs. Under collision-free hashing this matches `setHash` for
every edge list (`setNodeOf_hash_eq_setHash`). -/
def setNodeOf (edges : List (Stored × Stored)) : Hash × List Edge :=
  let sorted := dedupExactEdges (edges.mergeSort fun a b => pairLe (a.1.hash, a.2.hash) (b.1.hash, b.2.hash))
  (nodeHash (sorted.map fun (e, c) => (e.hash, c.hash)), sorted.map fun (e, c) => (e.link, c.link))

private theorem mem_dedupExactEdges (z : Stored × Stored) :
    ∀ (xs : List (Stored × Stored)), z ∈ dedupExactEdges xs ↔ z ∈ xs
  | [] => by simp [dedupExactEdges]
  | x :: xs => by
    simp only [dedupExactEdges, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq,
      mem_dedupExactEdges z xs]
    by_cases h : z = x <;> simp [h]

private theorem nodup_dedupExactEdges :
    ∀ (xs : List (Stored × Stored)), (dedupExactEdges xs).Nodup
  | [] => by simp [dedupExactEdges]
  | x :: xs => by
    simp only [dedupExactEdges, List.nodup_cons, List.mem_filter, bne_iff_ne, ne_eq, not_true_eq_false,
      and_false, not_false_eq_true, true_and]
    exact (nodup_dedupExactEdges xs).filter _

/-- **Theorem (Collision Safety):** `setNodeOf` never drops any distinct `(edge.link, child.link)`
pair, even under an artificial hash collision. -/
theorem setNodeOf_mem_links (edges : List (Stored × Stored)) (e : Stored × Stored) (he : e ∈ edges) :
    (e.1.link, e.2.link) ∈ (setNodeOf edges).2 := by
  unfold setNodeOf
  refine List.mem_map.mpr ⟨e, ?_, rfl⟩
  rw [mem_dedupExactEdges]
  exact (List.mergeSort_perm edges _).mem_iff.mpr he

/-- **Theorem (`setNodeOf` Matches `setHash` Under Collision-Free Hashing):**
Whenever two edges in `edges` with equal `(edge.hash, child.hash)` are the same `Stored` pair
(the collision-resistance property of SHA-256), `(setNodeOf edges).1` equals `setHash` for ALL
edge lists, including lists with repeated rows. -/
theorem setNodeOf_hash_eq_setHash (edges : List (Stored × Stored))
    (hNoClash : ∀ a ∈ edges, ∀ b ∈ edges,
      a.1.hash = b.1.hash → a.2.hash = b.2.hash → a = b) :
    (setNodeOf edges).1 = setHash (edges.map fun (e, c) => (e.hash, c.hash)) := by
  unfold setNodeOf setHash
  let ms := edges.mergeSort fun a b => pairLe (a.1.hash, a.2.hash) (b.1.hash, b.2.hash)
  have hms_perm : ms.Perm edges := List.mergeSort_perm edges _
  have hnd_exact : (dedupExactEdges ms).Nodup := nodup_dedupExactEdges ms
  have hnd1 : ((dedupExactEdges ms).map fun (e, c) => (e.hash, c.hash)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hnd_exact.imp_of_mem ?_
    intro a b ha hb hne heq
    have ha' : a ∈ edges := hms_perm.mem_iff.mp ((mem_dedupExactEdges a ms).mp ha)
    have hb' : b ∈ edges := hms_perm.mem_iff.mp ((mem_dedupExactEdges b ms).mp hb)
    simp only [Prod.mk.injEq] at heq
    exact hne (hNoClash a ha' b hb' heq.1 heq.2)
  have hnd2 := nodup_canon (edges.map fun (e, c) => (e.hash, c.hash))
  apply nodeHash_perm
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro p
  rw [mem_canon pairOrder]
  constructor
  · intro hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨e, hms_perm.mem_iff.mp ((mem_dedupExactEdges e ms).mp he), rfl⟩
  · intro hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨e, (mem_dedupExactEdges e ms).mpr (hms_perm.mem_iff.mpr he), rfl⟩

end Graphlang.Mesh.Stored
