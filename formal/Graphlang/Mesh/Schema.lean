import Graphlang.Mesh.Types
import Graphlang.Store.Correctness

/-!
# pudding's schemas are types

pudding queries with a `Schema`: a table of shapes, each one `any`, a base type, a sequence
or a sum of constructors with named fields. `Matches` says when a value has a shape. This
file reads a schema and its values as nodes of one source and shows that matching is
typing: `matches_inhabits`. A query by schema is a query by type.

How each piece is read:

- `any` is the unit, which takes anything.
- `str`, `int`, `nat` are base types.
- a sum of constructors is a sum type: one row per constructor, keyed by its name, leading
  to the product type of that constructor's fields.
- a constructor value is one row, keyed by the constructor's name, leading to a record with
  one row per argument.
- a sequence type is the type that contains itself, `nil | cons {head, tail}`, and a
  sequence value is a chain of such cells. No separate notion of list is needed.

`Matches` asks for every listed field and allows others, which is the rule for a product
type. The matcher used to demand exactly the listed names; it was changed to the shared rule
so that a query by schema and a query by type cannot disagree about a record.
-/

namespace Graphlang.Mesh.Schema

open PuddingDB Source

/-- The nodes: shapes and the pieces of them, values and the pieces of them, and keys. -/
inductive N where
  | shape (i : Nat)
  | ctor (i : Nat) (name : String)
  | cell (i : Nat)
  | val (v : Value)
  | record (args : Array (String × Value))
  | cons (x : Value) (xs : List Value)
  | key (s : String)
  | unit
  | nil
  deriving DecidableEq

/-- One row per field, with the shape that `Schema.accepts` would use for that name. -/
def fieldRows (fields : Array (String × Nat)) : List (N × N) :=
  fields.toList.filterMap fun fl =>
    (fields.find? (·.1 == fl.1)).map fun found => (.shape found.2, .key fl.1)

def orUnit (rows : List (N × N)) : List (N × N) := if rows.isEmpty then [(.nil, .nil)] else rows

def source (schema : Schema) : Source N where
  rows
    | .shape i =>
      match schema.shapes[i]? with
      | some .any => [(.nil, .nil)]
      | some .str => [(.nil, .key "str")]
      | some .int => [(.nil, .key "int")]
      | some .nat => [(.nil, .key "nat")]
      | some (.seq _) => [(.unit, .key "nil"), (.cell i, .key "cons")]
      | some (.sum ctors) => ctors.toList.map fun c => (.ctor i c.1, .key c.1)
      | none => []
    | .ctor i name =>
      match schema.shapes[i]? with
      | some (.sum ctors) =>
        match ctors.find? (·.1 == name) with
        | some entry => orUnit (fieldRows entry.2)
        | none => []
      | _ => []
    | .cell i =>
      match schema.shapes[i]? with
      | some (.seq item) => [(.shape item, .key "head"), (.shape i, .key "tail")]
      | _ => []
    | .val (.ctor name args) => [(.record args, .key name)]
    | .val (.seq ⟨[]⟩) => [(.unit, .key "nil")]
    | .val (.seq ⟨x :: xs⟩) => [(.cons x xs, .key "cons")]
    | .val _ => []
    | .record args => args.toList.map fun a => (.val a.2, .key a.1)
    | .cons x xs => [(.val x, .key "head"), (.val (.seq ⟨xs⟩), .key "tail")]
    | .key _ => []
    | .unit => [(.nil, .nil)]
    | .nil => []

def reading (schema : Schema) : N → Reading N
  | .shape i =>
    match schema.shapes[i]? with
    | some .str => .base fun | .val (.str _) => true | _ => false
    | some .int => .base fun | .val (.int _) => true | _ => false
    | some .nat => .base fun | .val (.int n) => decide (0 ≤ n) | _ => false
    | _ => .sum
  | _ => .product

/-- The pairs that justify one another. -/
inductive Rel (schema : Schema) : N → N → Prop where
  | unit (w : N) : Rel schema .unit w
  | value {i : Nat} {v : Value} : Matches schema i v → Rel schema (.shape i) (.val v)
  | cell {i item : Nat} {x : Value} {xs : List Value} :
      schema.shapes[i]? = some (.seq item) → Matches schema item x →
      (∀ v ∈ xs, Matches schema item v) → Rel schema (.cell i) (.cons x xs)
  | record {i : Nat} {name : String} {ctors : Array (String × Array (String × Nat))}
      {entry : String × Array (String × Nat)} {args : Array (String × Value)}
      (pick : String × Nat → String × Value) :
      schema.shapes[i]? = some (.sum ctors) → ctors.find? (·.1 == name) = some entry →
      (∀ fl ∈ entry.2, pick fl ∈ args ∧ (pick fl).1 = fl.1) →
      (∀ fl ∈ entry.2, Matches schema fl.2 (pick fl).2) → Rel schema (.ctor i name) (.record args)

theorem isUnit_orUnit_nil (schema : Schema) {T : N} (h : (source schema).rows T = [(.nil, .nil)]) :
    (source schema).isUnit T = true := by
  unfold isUnit
  rw [h]
  rfl

theorem rel_isTyping (schema : Schema) : IsTyping (source schema) (reading schema) (Rel schema) := by
  intro T w h
  cases h with
  | unit w => exact .inl (isUnit_orUnit_nil schema rfl)
  | @cell i item x xs hs hx hxs =>
    refine .inr ⟨by simp [source, hs], ?_⟩
    simp only [reading, source, hs]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(.val x, .key "head"), by simp, rfl, .value hx⟩
    · exact ⟨(.val (.seq ⟨xs⟩), .key "tail"), by simp, rfl, .value (.seq hs (by simpa using hxs))⟩
  | @record i name ctors entry args pick hs hfound hfields heach =>
    have hrows : (source schema).rows (.ctor i name) = orUnit (fieldRows entry.2) := by
      simp [source, hs, hfound]
    by_cases hempty : (fieldRows entry.2).isEmpty = true
    · exact .inl (isUnit_orUnit_nil schema (by rw [hrows]; simp [orUnit, hempty]))
    · refine .inr ⟨by rw [hrows]; simp [orUnit, hempty]; simpa using hempty, ?_⟩
      simp only [reading, hrows, orUnit, hempty]
      intro p hp
      simp only [Bool.false_eq_true, ↓reduceIte, fieldRows, List.mem_filterMap,
        Option.map_eq_some_iff] at hp
      obtain ⟨fl, hfl, found, hfind, rfl⟩ := hp
      have hmem : found ∈ entry.2 := Array.mem_of_find?_eq_some hfind
      have hname : found.1 = fl.1 := by simpa using Array.find?_some hfind
      obtain ⟨harg, hpick⟩ := hfields found hmem
      refine ⟨(.val (pick found).2, .key (pick found).1), ?_, by simp [hpick, hname],
        .value (heach found hmem)⟩
      simp only [source, List.mem_map]
      exact ⟨pick found, by simpa using harg, rfl⟩
  | @value i v hm =>
    cases hm with
    | any h => exact .inl (isUnit_orUnit_nil schema (by simp [source, h]))
    | str h => exact .inr ⟨by simp [source, h], by simp [reading, h]⟩
    | int h => exact .inr ⟨by simp [source, h], by simp [reading, h]⟩
    | nat h nonneg => exact .inr ⟨by simp [source, h], by simp [reading, h, nonneg]⟩
    | @seq _ item items h each =>
      refine .inr ⟨by simp [source, h], ?_⟩
      simp only [reading, h]
      obtain ⟨l⟩ := items
      cases l with
      | nil => exact ⟨.unit, .key "nil", rfl, (.unit, .key "nil"), by simp [source, h], rfl, .unit _⟩
      | cons x xs =>
        refine ⟨.cons x xs, .key "cons", rfl, (.cell i, .key "cons"), by simp [source, h], rfl, ?_⟩
        exact .cell h (each x (by simp)) fun v hv => each v (by simp [hv])
    | @ctor _ ctors name args entry pick h found fields each =>
      have hname : entry.1 = name := by simpa using Array.find?_some found
      refine .inr ⟨?_, ?_⟩
      · simp only [source, h]
        intro hnil
        have := Array.mem_of_find?_eq_some found
        simp at hnil
        simp [hnil] at this
      · simp only [reading, h]
        refine ⟨.record args, .key name, rfl, (.ctor i name, .key name), ?_, rfl,
          .record pick h found fields each⟩
        simp only [source, h, List.mem_map]
        exact ⟨entry, by simpa using Array.mem_of_find?_eq_some found, by simp [hname]⟩

/-- A value that matches a shape is a term of that shape's type. -/
theorem matches_inhabits {schema : Schema} {i : Nat} {v : Value} (h : Matches schema i v) :
    Inhabits (source schema) (reading schema) (.shape i) (.val v) :=
  ⟨Rel schema, rel_isTyping schema, .value h⟩

/-- What pudding's matcher accepts is a term of the type. -/
theorem accepts_inhabits {schema : Schema} {i : Nat} {v : Value}
    (h : schema.accepts i v = true) : Inhabits (source schema) (reading schema) (.shape i) (.val v) :=
  matches_inhabits (matches_of_accepts v i h)

end Graphlang.Mesh.Schema
