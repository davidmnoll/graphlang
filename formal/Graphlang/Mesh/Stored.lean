import Graphlang.Mesh.Rows
import Graphlang.Kernel.Storage
import Graphlang.Store.Merkle
import Graphlang.Store.Store

/-!
# The row rule, applied

`Mesh/Rows` fixes the stored form of a node: its rows sorted, with no repeats. The copied
code was written before that was decided. Neither copy is edited; the rule goes in front.

**fos.** `LawfulStore` asks a backend to hand back exactly the list it was given. That is a
fair law for a backend, and it stays. `setStore` puts the rule in front of any backend: rows
are put in stored form before they are written. Then two writes with the same members are
the same write, with the same resulting state and the same handle (`setStore_ext`), and on
fos's address store a row written twice gets the handle of the row written once
(`setStore_repeat_same_handle`; compare `addrStore_preserves_multiplicity_and_shares`).

**pudding.** `nodeHash` sorts but keeps repeats. `setHash` is the hash of the stored form.
It depends only on which pairs are present (`setHash_ext`), and for a node with no repeated
pair it is pudding's hash, unchanged (`setHash_eq_nodeHash`). So existing pudding data
without repeats keeps its hashes.

The on-disk engine (`Log.putNode`) now calls `setNodeOf`, which applies the same sorted-set rule
and matches `setHash` for all edge lists including duplicates (`setNodeOf_hash_eq_setHash`).
-/

namespace Graphlang.Mesh.Stored

open Rows

/-! ## fos's storage law -/

section
open Fos.Core.Storage

variable {S H : Type} [DecidableEq H] (o : StrictOrder (H × H)) [DecidableRel o.lt]

/-- Any backend, with rows put in stored form before they are written. -/
def setStore (st : GraphStore S H) : GraphStore S H :=
  { st with putRows := fun s rs => st.putRows s (canon o rs) }

/-- What is read back is the stored form. -/
theorem setStore_get_put {st : GraphStore S H} (law : LawfulStore st) (s : S) (rs : List (H × H)) :
    (setStore o st).getRows ((setStore o st).putRows s rs).1 ((setStore o st).putRows s rs).2 =
      some (canon o rs) :=
  law.get_put_self s (canon o rs)

/-- Writing never disturbs what was already there. -/
theorem setStore_mono {st : GraphStore S H} (law : LawfulStore st) (s : S) (rs : List (H × H))
    (h : H) (rs' : List (H × H)) (hget : (setStore o st).getRows s h = some rs') :
    (setStore o st).getRows ((setStore o st).putRows s rs).1 h = some rs' :=
  law.get_put_mono s (canon o rs) h rs' hget

/-- Order and repeats cannot be observed: writes with the same members are the same write. -/
theorem setStore_ext (st : GraphStore S H) (s : S) {a b : List (H × H)}
    (h : ∀ z, z ∈ a ↔ z ∈ b) : (setStore o st).putRows s a = (setStore o st).putRows s b := by
  simp [setStore, canon_ext o h]

end

/-- On fos's address store, a row written twice gets the handle of the row written once. -/
theorem setStore_repeat_same_handle :
    let st := setStore pairOrder Fos.Core.Storage.addrStore
    let (s1, hSingle) := st.putRows st.empty [(0, 0)]
    let (_, hDup) := st.putRows s1 [(0, 0), (0, 0)]
    hDup = hSingle := by
  decide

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

/-- Remove exact duplicate `(Stored × Stored)` edges while preserving order.
Comparing both `link` and `hash` guarantees that true duplicate rows are collapsed into a single
stored edge while distinct colliding atoms (tested by `StoreTests.collisions`) are never silently
dropped. -/
def dedupExactEdges : List (Stored × Stored) → List (Stored × Stored)
  | [] => []
  | x :: xs => x :: (dedupExactEdges xs).filter (· != x)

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
