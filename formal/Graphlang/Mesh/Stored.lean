import Graphlang.Mesh.Rows
import Graphlang.Kernel.Storage
import Graphlang.Store.Merkle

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

Not done: the engine executable still hashes with `nodeOf`, which does not drop repeats.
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

end Graphlang.Mesh.Stored
