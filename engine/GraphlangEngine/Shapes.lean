import Graphlang.Store.Value

/-!
How a commit and what a name holds are written for the query languages, on the wire and
in the drivers: records added to and removed from a scope's set, and names given a record
with, optionally, its layout. What is kept is nodes (`GraphlangEngine/Graph`); these are
only shapes of messages.
-/

namespace PuddingDB.Repo
open Lean

/-- Records to add to and remove from a scope's unordered set of members. -/
structure Change where
  scope : String
  add : Array Value := #[]
  remove : Array Value := #[]
  deriving Inhabited, BEq, ToJson, FromJson

/-- What a name holds. `layout` is anything that is not part of the record's identity, such
as order, whitespace and comments. -/
structure Target where
  value : Value
  layout : Option Value := none
  deriving DecidableEq, Inhabited, Repr, ToJson, FromJson

/-- Give a name a target, or nothing. -/
structure Move where
  scope : String
  name : String
  target : Option Target
  deriving Inhabited, BEq, ToJson, FromJson

end PuddingDB.Repo

namespace PuddingDB.History
open Lean Repo

abbrev Change := Repo.Change

structure Transaction where
  base : String
  message : String
  changes : Array Change
  strict : Option Bool := none
  moves : Option (Array Move) := none
  deriving ToJson, FromJson

/-- A name and what it holds, as it is sent between processes. -/
structure Named where
  name : String
  target : Target
  deriving ToJson, FromJson

/-- The id of the empty version that comes before every first commit. -/
def emptyId := String.ofList (List.replicate 64 '0')

end PuddingDB.History
