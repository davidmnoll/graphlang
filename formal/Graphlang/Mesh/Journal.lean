import Graphlang.Mesh.Read

/-!
# What a transaction's journal holds

A transaction that is open keeps a journal of what it has done outside the store: each
effect asked for in it, and each lease reserved in it (`Mesh/Compensation`, `Mesh/Lease`).
An entry is a node, an object written by `enc` and read by `dec`, and nothing else reads
it. What is still owed after an abort is the same entry with the reason added (`owed`),
and reads back as the entry (`dec_owed`).
-/

namespace Graphlang.Mesh.Journal
open Fos.Core.Finite Graphlang.Mesh.Read

/-- Who asked. -/
structure Asker where
  id : String
  login : String
  deriving DecidableEq, Repr

inductive Entry where
  /-- An effect: the goal its handler was given, the capability, its arguments, the
  capability that reverses it, and its first answer once it has one. -/
  | effect (goal : String) (path : List String) (args : FNode) (undo : Option (List String))
      (answer : Option FNode) (asker : Asker)
  /-- A lease on a pool, and how a close is to settle it once the transaction has said:
  consumed if `true`, released if `false`. -/
  | lease (goal : String) (pool : List String) (amount : Nat) (settle : Option Bool) (asker : Asker)
  deriving DecidableEq

namespace Entry

/-- What names it: the effect's goal, or the lease. -/
def goal : Entry → String
  | .effect goal .. => goal
  | .lease goal .. => goal

def asker : Entry → Asker
  | .effect _ _ _ _ _ a => a
  | .lease _ _ _ _ a => a

def isLease : Entry → Bool
  | .lease .. => true
  | .effect .. => false

def answered : Entry → Bool
  | .effect _ _ _ _ answer _ => answer.isSome
  | .lease .. => false

end Entry

def encAsker (a : Asker) : FNode := obj [("id", ofStr a.id), ("login", ofStr a.login)]

def decAsker (n : FNode) : Option Asker :=
  match (get n "id").bind str?, (get n "login").bind str? with
  | some id, some login => some ⟨id, login⟩
  | _, _ => none

theorem decAsker_encAsker (a : Asker) : decAsker (encAsker a) = some a := by
  simp [decAsker, encAsker, get_obj, List.find?, str?_ofStr]

def settleName (consume : Bool) : String := if consume then "consume" else "release"

/-- An entry's fields. What it does not have is left out. -/
def fields : Entry → List (String × FNode)
  | .effect goal path args undo answer asker =>
    [("kind", ofStr "effect"), ("goal", ofStr goal), ("path", ofStrs path), ("args", args),
     ("answered", ofBool answer.isSome), ("by", encAsker asker)] ++
    (match answer with | some a => [("answer", a)] | none => []) ++
    (match undo with | some u => [("undo", ofStrs u)] | none => [])
  | .lease goal pool amount settle asker =>
    [("kind", ofStr "lease"), ("goal", ofStr goal), ("pool", ofStrs pool), ("amount", ofNat amount),
     ("by", encAsker asker)] ++
    (match settle with | some c => [("settle", ofStr (settleName c))] | none => [])

def enc (e : Entry) : FNode := obj (fields e)

/-- An entry still owed after an abort: the entry, and why it could not be reversed. -/
def owed (e : Entry) (reason : String) : FNode := obj (fields e ++ [("reason", ofStr reason)])

def dec (n : FNode) : Option Entry :=
  match (get n "kind").bind str?, (get n "goal").bind str?, (get n "by").bind decAsker with
  | some kind, some goal, some asker =>
    if kind = "effect" then
      match (get n "path").bind strs?, get n "args" with
      | some path, some args =>
        some (.effect goal path args ((get n "undo").bind strs?) (get n "answer") asker)
      | _, _ => none
    else if kind = "lease" then
      match (get n "pool").bind strs?, (get n "amount").bind nat? with
      | some pool, some amount =>
        some (.lease goal pool amount (((get n "settle").bind str?).map (· == "consume")) asker)
      | _, _ => none
    else none
  | _, _, _ => none

theorem dec_owed (e : Entry) (reason : String) : dec (owed e reason) = some e := by
  cases e with
  | effect goal path args undo answer asker =>
    cases undo <;> cases answer <;>
      simp [dec, owed, fields, get_obj, List.find?, str?_ofStr, strs?_ofStrs, decAsker_encAsker]
  | lease goal pool amount settle asker =>
    rcases settle with _ | (_ | _) <;>
      simp [dec, owed, fields, get_obj, List.find?, str?_ofStr, strs?_ofStrs, nat?_ofNat,
        decAsker_encAsker, settleName]

theorem dec_enc (e : Entry) : dec (enc e) = some e := by
  cases e with
  | effect goal path args undo answer asker =>
    cases undo <;> cases answer <;>
      simp [dec, enc, fields, get_obj, List.find?, str?_ofStr, strs?_ofStrs, decAsker_encAsker]
  | lease goal pool amount settle asker =>
    rcases settle with _ | (_ | _) <;>
      simp [dec, enc, fields, get_obj, List.find?, str?_ofStr, strs?_ofStrs, nat?_ofNat,
        decAsker_encAsker, settleName]

/-- A journal, newest entry first. -/
def encAll (entries : List Entry) : FNode := ofItems (entries.map enc)

def decAll (n : FNode) : Option (List Entry) := (items? n).bind (Read.decAll dec)

theorem decAll_encAll (entries : List Entry) : decAll (encAll entries) = some entries := by
  simp [decAll, encAll, items?_ofItems, decAll_map dec_enc]

/-! ## What happens to an entry -/

/-- The first answer to a journaled effect is kept with it. -/
def answer (about : String) (value : FNode) (entries : List Entry) : List Entry :=
  entries.map fun
    | .effect goal path args undo none asker =>
      if goal = about then .effect goal path args undo (some value) asker
      else .effect goal path args undo none asker
    | e => e

/-- An effect its handler refused before answering did not happen. -/
def refuse (about : String) (entries : List Entry) : List Entry :=
  entries.filter fun
    | .effect goal _ _ _ none _ => goal ≠ about
    | _ => true

/-- Say how a close is to settle a lease. -/
def settle (lease : String) (pool : List String) (consume : Bool) (entries : List Entry) : List Entry :=
  entries.map fun
    | .lease goal p amount s asker =>
      if goal = lease ∧ p = pool then .lease goal p amount (some consume) asker
      else .lease goal p amount s asker
    | e => e

theorem answer_length (about : String) (value : FNode) (entries : List Entry) :
    (answer about value entries).length = entries.length := by simp [answer]

/-- Refusing drops nothing that has answered, and no lease. -/
theorem mem_refuse_of_answered {about : String} {entries : List Entry} {e : Entry}
    (h : e ∈ entries) (ha : e.answered = true ∨ e.isLease = true) : e ∈ refuse about entries := by
  refine List.mem_filter.2 ⟨h, ?_⟩
  cases e with
  | effect goal path args undo answer asker =>
    cases answer with
    | none => simp [Entry.answered, Entry.isLease] at ha
    | some a => rfl
  | lease => rfl

end Graphlang.Mesh.Journal
