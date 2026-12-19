import Graphlang.Mesh.Types
import Graphlang.Kernel.Finite
import Graphlang.Foundations.Audit
import Graphlang.Store.Model

/-!
# Every representation is a source

Four representations of a node arrived in this repository from three projects. Each one
answers "what are the rows here?", so each is a `Source`, and types, queries by type and
derived interfaces apply to all of them without being restated.

- `Graph.source`: the serializable table (`Mesh/Graph`).
- `ofFNode`: fos's finite node, the one its evaluator and Rust mirror run on.
- `ofRawNode`: fos's experimental node, the one the carry, tensor and resource layers use.
- `ofModel`: pudding's store. A link to a stored node has that node's edges as rows; a link
  to an atom (a string or number written in place) has none. pudding writes an edge as
  (name, child); a row is (child, name), so that the name is the key (`Source.under`).

`fnodeToRaw` shows the two fos nodes are the same thing: there is a rows-preserving map
between them, so anything typed over one is typed over the other (`typed_fnode_is_typed_raw`).
-/

namespace Graphlang.Mesh.Source

open Fos.Core.Finite FosCarry FosRep FosAudit

def ofFNode : Source FNode := ⟨fRows⟩

def ofRawNode : Source RawNode := ⟨nodeRows⟩

/-- pudding's store, as it stands at one moment. -/
def ofModel (s : PuddingDB.Log.Model) : Source PuddingDB.Log.Link where
  rows
    | .at i =>
      match s.objects i with
      | some (.node _ edges) => edges.map fun e => (e.2, e.1)
      | _ => []
    | .atom _ => []

/-! ## The two fos nodes agree -/

mutual
  def toRaw : FNode → RawNode
    | .mk rl => .mk (toRawRows rl)
  def toRawRows : FRowList → RowList
    | .nil => .nil
    | .cons l r t => .cons (toRaw l) (toRaw r) (toRawRows t)
end

theorem rows_toRawRows : ∀ rl : FRowList,
    rowListToList (toRawRows rl) = (frowListToList rl).map fun p => (toRaw p.1, toRaw p.2)
  | .nil => by simp [toRawRows, rowListToList, frowListToList]
  | .cons l r t => by simp [toRawRows, rowListToList, frowListToList, rows_toRawRows t]

def fnodeToRaw : Hom ofFNode ofRawNode where
  map := toRaw
  rows_map n := by
    cases n with
    | mk rl => simp [ofFNode, ofRawNode, fRows, nodeRows, toRaw, rows_toRawRows]

/-- Whatever is typed over fos's finite node is typed over its experimental node. -/
theorem typed_fnode_is_typed_raw {rd : FNode → Reading FNode} {rd' : RawNode → Reading RawNode}
    (hrd : ∀ n, (rd n).Along toRaw (rd' (toRaw n))) {T w : FNode} (h : Inhabits ofFNode rd T w) :
    Inhabits ofRawNode rd' (toRaw T) (toRaw w) :=
  h.map fnodeToRaw hrd

/-! ## The store only grows -/

/-- Appending to pudding's store leaves the rows of everything already stored as they were. -/
theorem ofModel_append (layout : PuddingDB.Log.Model.Layout) (s : PuddingDB.Log.Model)
    (o : PuddingDB.Log.Object) {i : Nat} (hi : i ≠ s.size) :
    (ofModel (s.append layout o)).rows (.at i) = (ofModel s).rows (.at i) := by
  simp [ofModel, PuddingDB.Log.Model.append, hi]

end Graphlang.Mesh.Source
