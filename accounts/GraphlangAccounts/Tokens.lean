import GraphlangAccounts.Accounts
import Graphlang.Mesh.Handle

/-!
# pudding's limits are caveats

pudding's `Limits` (which scopes a grant may read and write, and which operations it may ask
for) and the mesh's `Token` are one grant model. A `Limits` is a single caveat on a token:
reading a scope is a goal on `store/<scope>` or `sub/<scope>`, writing one is a goal on
`commit/<scope>`, and the operation is the tag. Making a grant from a grant
(`Limits.narrow`) is attenuating twice (`narrow_is_attenuate`). That a grant never exceeds
its account, and ends when its parent does, are then `Token.authorized_le_base` and
`Token.revoke_cascades`, already proved.

Which pudding operation name each tag answers to is a parameter (`opName`); pudding's
service names its operations differently from the protocol and the mapping is not fixed yet.
-/

namespace Pudding.Auth

open Graphlang.Mesh

/-- The requests a `Limits` lets through. -/
def Limits.caveat (opName : Tag → String) (l : Limits) : Right String → Bool
  | (.tag t :: rest, _) =>
    Limits.allows l.ops (opName t) &&
      match t, rest with
      | .store, .key scope :: _ => Limits.allows l.read scope
      | .sub, .key scope :: _ => Limits.allows l.read scope
      | .commit, .key scope :: _ => Limits.allows l.write scope
      | .store, _ => l.read.isNone
      | .sub, _ => l.read.isNone
      | .commit, _ => l.write.isNone
      | _, _ => true
  | _ => true

/-- A grant made from a grant lets through exactly what both let through. -/
theorem Limits.caveat_narrow (opName : Tag → String) (outer inner : Limits) (r : Right String) :
    (outer.narrow inner).caveat opName r = (outer.caveat opName r && inner.caveat opName r) := by
  obtain ⟨p, v⟩ := r
  have ha := Limits.narrow_allows outer inner
  have hn := Limits.narrow_isNone outer inner
  cases p with
  | nil => simp [Limits.caveat]
  | cons s rest =>
    cases s with
    | key k => simp [Limits.caveat]
    | tag t =>
      cases t <;> cases rest with
      | nil => simp [Limits.caveat, ha, hn, Bool.and_assoc, Bool.and_left_comm]
      | cons s' _ =>
        cases s' <;> simp [Limits.caveat, ha, hn, Bool.and_assoc, Bool.and_left_comm]

/-- So narrowing limits is the same as attenuating the token twice. -/
theorem narrow_is_attenuate (opName : Tag → String) (t : Token (Right String)) (i j : Nat)
    (outer inner : Limits) (base : Nat → Right String → Bool) (revoked : Nat → Bool)
    (r : Right String) :
    Token.authorized base revoked
        ((t.attenuate i (outer.caveat opName)).attenuate j (inner.caveat opName)) r =
      Token.authorized base revoked
        ((t.attenuate i (fun _ => true)).attenuate j ((outer.narrow inner).caveat opName)) r := by
  simp [Token.authorized, Limits.caveat_narrow, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

end Pudding.Auth
