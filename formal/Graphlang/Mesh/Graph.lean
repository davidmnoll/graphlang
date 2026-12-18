import Graphlang.Kernel.Core
import Graphlang.Mesh.Rows

/-!
# Graphs that can be written down

The working representation. A graph is a finite table from addresses to rows, and a row is
a pair of addresses. A node is an address in some graph, not a tree: a table may refer to
itself, so a finite table can present a node that has no finite unfolding. Nothing here
assumes nodes are finite; what is finite is the table that gets serialized.

The interface is one question, "what are the rows here?" (`Graph.rows`). That is exactly a
kernel `Coalgebra`, so bisimulation, and everything stated over `Coalgebra`, applies to any
graph. A source that answers the question lazily, or forever, fits the same interface; only
a table can be written to bytes.

`encode` / `decode` turn a table into a flat sequence of numbers and back, and
`decode_encode` proves nothing is lost.
-/

namespace Graphlang.Mesh

abbrev Addr := Nat

/-- A finite table: each entry gives the rows of one address. -/
abbrev Graph := List (Addr × List (Addr × Addr))

namespace Graph

def rows (g : Graph) (a : Addr) : List (Addr × Addr) := (g.lookup a).getD []

/-- Any graph is a coalgebra in the kernel's sense. -/
def coalgebra (g : Graph) : Fos.Coalgebra where
  State := Addr
  unfold a l r := (l, r) ∈ g.rows a

/-! ## Writing and reading -/

def encodeRows : List (Addr × Addr) → List Nat
  | [] => []
  | (l, r) :: rs => 2 :: l :: r :: encodeRows rs

/-- `1 a` opens the entry for address `a`; each `2 l r` after it is one of its rows. -/
def encode : Graph → List Nat
  | [] => []
  | (a, rs) :: g => 1 :: a :: (encodeRows rs ++ encode g)

/-- Reads from the right: rows met before an entry opens are the rows of that entry. -/
def decodeAux : List Nat → Option (Graph × List (Addr × Addr))
  | [] => some ([], [])
  | 1 :: a :: rest => (decodeAux rest).map fun (g, pending) => ((a, pending) :: g, [])
  | 2 :: l :: r :: rest => (decodeAux rest).map fun (g, pending) => (g, (l, r) :: pending)
  | _ => none

def decode (tokens : List Nat) : Option Graph :=
  (decodeAux tokens).bind fun (g, pending) => if pending.isEmpty then some g else none

theorem decodeAux_rows (rs : List (Addr × Addr)) (tail : List Nat) :
    decodeAux (encodeRows rs ++ tail) =
      (decodeAux tail).map fun (g, pending) => (g, rs ++ pending) := by
  induction rs with
  | nil => cases h : decodeAux tail <;> simp [encodeRows, h]
  | cons row rs ih =>
    obtain ⟨l, r⟩ := row
    simp only [encodeRows, List.cons_append, decodeAux, ih]
    cases decodeAux tail <;> simp

theorem decodeAux_encode : ∀ g : Graph, decodeAux (encode g) = some (g, [])
  | [] => rfl
  | (a, rs) :: g => by
    simp [encode, decodeAux, decodeAux_rows, decodeAux_encode g]

/-- Reading back what was written gives the same graph. -/
theorem decode_encode (g : Graph) : decode (encode g) = some g := by
  simp [decode, decodeAux_encode]

/-- So writing loses nothing: two graphs with the same bytes are the same graph. -/
theorem encode_injective {g h : Graph} (e : encode g = encode h) : g = h := by
  have := congrArg decode e
  rw [decode_encode, decode_encode] at this
  exact Option.some.inj this

/-! ## Stored form -/

/-- Each entry's rows sorted with no repeats. -/
def normalize (g : Graph) : Graph := g.map fun (a, rs) => (a, Rows.canon Rows.pairOrder rs)

theorem rows_normalize (g : Graph) (a : Addr) :
    (normalize g).rows a = Rows.canon Rows.pairOrder (g.rows a) := by
  induction g with
  | nil => simp [normalize, rows, Rows.canon]
  | cons e g ih =>
    obtain ⟨b, rs⟩ := e
    by_cases h : a = b
    · subst h; simp [normalize, rows, List.lookup]
    · have hb : (a == b) = false := by simpa using h
      simp only [normalize, rows, List.map_cons, List.lookup, hb] at ih ⊢
      exact ih

/-- Normalizing changes how a graph is written, never what it means. -/
theorem unfold_normalize (g : Graph) (a l r : Addr) :
    (normalize g).coalgebra.unfold a l r ↔ g.coalgebra.unfold a l r := by
  simp only [coalgebra, rows_normalize]
  exact Rows.mem_canon Rows.pairOrder

/-! ## A node that is not a finite tree -/

/-- Address 0 is the empty node, 1 is `{(0,0)}`, and 2 is `{(1, itself)}`. -/
def omega : Graph := [(0, []), (1, [(0, 0)]), (2, [(1, 2)])]

/-- The table is three entries long; the node at 2 contains itself. -/
theorem omega_row : omega.coalgebra.unfold (2 : Addr) (1 : Addr) (2 : Addr) := by
  show ((1 : Addr), (2 : Addr)) ∈ omega.rows 2
  decide

example : decode (encode omega) = some omega := decode_encode omega
example : encode omega = [1, 0, 1, 1, 2, 0, 0, 1, 2, 2, 1, 2] := by decide

end Graph

end Graphlang.Mesh
