import Graphlang.Mesh.Inclusion
import Graphlang.Mesh.Read

/-! A dependent join of two named-pointer relations. The left value is the
right key. The right module and the projection are fixed before any data
arrives. Each input is a partial function at its own observed version. -/
namespace Graphlang.Mesh.Lookup
open Fos.Core.Finite

structure Plan where
  source : Module.Import
  name : String
  scope : String
  fields : List String

/-- Decode ordinary data, never an executable term or a path supplied by a row. -/
def decode (n : FNode) : Option Plan := do
  let some [("Lookup.mk", body)] := Read.fields? n | none
  let fields ← Read.fields? body
  guard (fields.length == 4)
  let path ← (Read.get body "source").bind Read.strs?
  let source ← Module.Import.decode ("modules" :: "query" :: path)
  let name ← (Read.get body "name").bind Read.str?
  let scope ← (Read.get body "scope").bind Read.str?
  let projection ← (Read.get body "fields").bind Read.strs?
  guard (!name.isEmpty && !scope.isEmpty && !projection.any String.isEmpty &&
         projection.eraseDups == projection)
  return ⟨source, name, scope, projection⟩

/-- The module SQL planner fixes the complete source list before any reads. -/
def permittedAll (sources : List Module.Import) (allows : Path String → Bool) : Bool :=
  sources.all fun source => allows source.target

theorem every_source {sources : List Module.Import} {allows : Path String → Bool}
    (h : permittedAll sources allows = true) {s : Module.Import} (hs : s ∈ sources) :
    allows s.target = true := List.all_eq_true.mp h s hs

theorem relay_all (sources : List Module.Import) (base : Nat → Right String → Bool)
    (dead : Nat → Bool) (t : Token (Right String)) (steps : List (Nat × (Right String → Bool)))
    (h : permittedAll sources (fun path => Token.authorized base dead (t.relay steps) (path, .goal)) = true) :
    permittedAll sources (fun path => Token.authorized base dead t (path, .goal)) = true :=
  List.all_eq_true.mpr fun _ hs => Token.relay_le steps t (every_source h hs)

/-- An indexed probe for a bound name preserves the result of a scan filtered
by the same equality, stated in terms of result membership. -/
theorem probe_eq_filter {A B : Type} (left : List A) (right : String → Option B)
    (key : A → String) (a : A) (b : B) :
    (a, b) ∈ left.flatMap (fun x => (right (key x)).toList.map fun y => (x, y)) ↔
    a ∈ left ∧ ∃ k, right k = some b ∧ k = key a := by
  simp [List.mem_flatMap, List.mem_map]
  <;> grind

def Plan.permitted (p : Plan) (allows : Path String → Bool) : Bool :=
  allows p.source.target && allows (Module.Import.query p.scope).target

theorem both_rights (p : Plan) (allows : Path String → Bool)
    (h : p.permitted allows = true) :
    allows p.source.target = true ∧ allows [.tag .store, .key p.scope] = true := by
  simpa [Plan.permitted, Module.Import.target] using h

theorem relay_le (p : Plan) (base : Nat → Right String → Bool) (dead : Nat → Bool)
    (t : Token (Right String)) (steps : List (Nat × (Right String → Bool)))
    (h : p.permitted (fun path => Token.authorized base dead (t.relay steps) (path, .goal)) = true) :
    p.permitted (fun path => Token.authorized base dead t (path, .goal)) = true := by
  simp only [Plan.permitted, Bool.and_eq_true] at h ⊢
  exact ⟨Token.relay_le steps t h.1, Token.relay_le steps t h.2⟩

variable {V R : Type}

/-- Exactly one source read and at most one target read. -/
def run (name : String) (inputs : String → Option String) (docs : String → Option V)
    (project : V → R) : Option R :=
  (inputs name).bind fun k => (docs k).map project

/-- Relational specification over the combined graph at the two observed versions. -/
theorem join_iff (name : String) (inputs : String → Option String) (docs : String → Option V)
    (project : V → R) (row : R) :
    run name inputs docs project = some row ↔
      ∃ key value, inputs name = some key ∧ docs key = some value ∧ project value = row := by
  simp [run, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  <;> grind

/-- Changes outside the selected input and its matching target cannot affect the answer. -/
theorem locality {name : String} {a b : String → Option String} {x y : String → Option V}
    (project : V → R) (left : a name = b name)
    (right : ∀ k, a name = some k → x k = y k) :
    run name a x project = run name b y project := by
  unfold run
  rw [← left]
  cases h : a name with
  | none => rfl
  | some k => simp [right k h]

end Graphlang.Mesh.Lookup
