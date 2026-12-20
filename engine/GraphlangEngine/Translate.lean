import GraphlangEngine.View
import Graphlang.Store.Rule

/-! The server's translations. Rules are stored in the `rules` scope, one pointer per rule. Every query
sees the visible objects and what the rules read from them, so an application queries its own types
without knowing which format or shape the objects are stored in. A translated object can be written
back: only the place it was read from changes. -/

namespace PuddingDB.Translate
open Repo

def scope := "rules"

/-- The visible objects, and what each rule reads from each of them. Translated objects are not
translated again. -/
def translated (view : View) (rules : Array Rule) : View :=
  view.extend <| view.objects.foldl (init := #[]) fun acc (_, obj) =>
    rules.foldl (init := acc) fun acc r => match r.lens.get obj with
      | some d => acc.push d
      | none => acc

/-- Where a translated object was read from: a pointer, a place inside its target, and the rule. -/
structure Origin where
  rule : String
  scope : String
  name : String
  path : List Step
  deriving Lean.ToJson, Lean.FromJson, Repr, BEq

end PuddingDB.Translate
