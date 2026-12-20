import Graphlang.Mesh.Box
import Graphlang.Mesh.Lease

/-!
# Reading data nodes

What an instance knows about a capability is nodes: its manifest and its value are written
by `Data.enc` and by nothing else. This file is how they are read: a field of an object is
the row under its key (`get`), and a flag, a number, text or a list is read from its rows. Each reader gives back what the matching writer wrote
(`bool?_ofBool`, `nat?_ofNat`, `str?_ofStr`, `strs?_ofStrs`, `get_obj`), and the writers are
`Data.enc` on that kind of term (`enc_bool`, `enc_str`, `enc_obj`, …).

On top of those: what a manifest says (`Manifest.read`), and what a pool holds
(`encKept`, `decKept`, `decKept_encKept`).
-/

namespace Graphlang.Mesh.Read

open Fos.Core.Finite Graphlang.Mesh.Data Graphlang.Mesh.Box

/-! ## The pieces read back -/

/-- Read every node of a list, or none of them. -/
def decAll {α : Type} (f : FNode → Option α) : List FNode → Option (List α)
  | [] => some []
  | x :: xs =>
    match f x, decAll f xs with
    | some a, some rest => some (a :: rest)
    | _, _ => none

theorem decAll_map {α : Type} {f : FNode → Option α} {g : α → FNode} (h : ∀ a, f (g a) = some a) :
    ∀ xs : List α, decAll f (xs.map g) = some xs
  | [] => rfl
  | x :: xs => by simp [decAll, h x, decAll_map h xs]

def decNat (n : FNode) : Option Nat := decPos n

theorem decNat_encNat (n : Nat) : decNat (encNat n) = some n := decPos_pos n

def decChar (n : FNode) : Option Char := (decNat n).map Char.ofNat

theorem decChar_enc (c : Char) : decChar (encNat c.toNat) = some c := by
  simp [decChar, decNat_encNat]

def decStr (n : FNode) : Option String :=
  match decList n with
  | some codes => (decAll decChar codes).map String.ofList
  | none => none

theorem decStr_encStr (s : String) : decStr (encStr s) = some s := by
  simp [decStr, encStr, decList_encList, decAll_map decChar_enc]

def decInt (n : FNode) : Option Int :=
  match fRows n with
  | [(sign, size)] =>
    match decBit sign, decNat size with
    | some negative, some size => some (if negative then -(size : Int) else size)
    | _, _ => none
  | _ => none

theorem decInt_encInt (i : Int) : decInt (encInt i) = some i := by
  simp only [decInt, encInt, fRows_row, decBit_encBit, decNat_encNat, Option.some.injEq]
  by_cases h : i < 0 <;> simp [h] <;> omega

/-! ## Values of each kind -/

/-- The payload of a scalar of kind `t`. -/
def untag (t : Nat) (n : FNode) : Option FNode :=
  match fRows n with
  | [(x, key)] => if key = kind t then some x else none
  | _ => none

theorem untag_tagged (t : Nat) (x : FNode) : untag t (tagged t x) = some x := by
  simp [untag, tagged, fRows_row]

def null : FNode := tagged 0 fZero
def ofBool (b : Bool) : FNode := tagged 1 (encBit b)
def ofInt (i : Int) : FNode := tagged 2 (encInt i)
def ofNat (n : Nat) : FNode := ofInt n
def ofFrac (mantissa : Int) (exponent : Nat) : FNode := tagged 8 (FNode.row (encInt mantissa) (encNat exponent))
def ofStr (s : String) : FNode := tagged 3 (encStr s)
/-- A list: a row `(item, position)` for each item. -/
def ofItems : List FNode → FNode
  | [] => tagged 4 fZero
  | xs => ofFRows (indexed 0 xs)
def ofStrs (xs : List String) : FNode := ofItems (xs.map ofStr)
/-- An object: a row `(value, key)` for each field. -/
def obj (fields : List (String × FNode)) : FNode := ofFRows (fields.map fun f => (f.2, ofStr f.1))

theorem ofStr_inj {a b : String} (h : ofStr a = ofStr b) : a = b := keyOf_inj h

def bool? (n : FNode) : Option Bool := (untag 1 n).bind decBit
def int? (n : FNode) : Option Int := (untag 2 n).bind decInt
def nat? (n : FNode) : Option Nat := (int? n).bind fun i => if 0 ≤ i then some i.toNat else none
def str? (n : FNode) : Option String := (untag 3 n).bind decStr
def items? (n : FNode) : Option (List FNode) :=
  if n = tagged 4 fZero then some []
  else match fRows n with
    | [] => none
    | rows => unindexed 0 rows
def strs? (n : FNode) : Option (List String) := (items? n).bind (decAll str?)

/-- An object's fields, each under its name. None if some key is not a name. -/
def fields? (n : FNode) : Option (List (String × FNode)) :=
  (fRows n).mapM fun (value, key) => (str? key).map (·, value)

/-- A field of an object: what stands in the row under its key. The first, if the key is
repeated. -/
def get (n : FNode) (key : String) : Option FNode :=
  ((fRows n).find? fun row => row.2 = ofStr key).map (·.1)

theorem bool?_ofBool (b : Bool) : bool? (ofBool b) = some b := by
  simp [bool?, ofBool, untag_tagged, decBit_encBit]

theorem int?_ofInt (i : Int) : int? (ofInt i) = some i := by
  simp [int?, ofInt, untag_tagged, decInt_encInt]

theorem nat?_ofNat (n : Nat) : nat? (ofNat n) = some n := by
  simp [nat?, ofNat, int?_ofInt]

theorem str?_ofStr (s : String) : str? (ofStr s) = some s := by
  simp [str?, ofStr, untag_tagged, decStr_encStr]

theorem items?_ofItems : ∀ xs : List FNode, items? (ofItems xs) = some xs
  | [] => by simp [items?, ofItems]
  | x :: xs => by
    have hne : ofFRows (indexed 0 (x :: xs)) ≠ tagged 4 fZero := by
      intro h
      have := congrArg fRows h
      rw [fRows_ofFRows] at this
      simp only [indexed, tagged, fRows_row, List.cons.injEq, Prod.mk.injEq, pos_zero] at this
      exact absurd this.1.2 (by intro e; cases e)
    have hu := unindexed_indexed 0 (x :: xs)
    simp only [items?, ofItems, hne, ↓reduceIte, fRows_ofFRows]
    simpa [indexed] using hu

theorem strs?_ofStrs (xs : List String) : strs? (ofStrs xs) = some xs := by
  simp [strs?, ofStrs, items?_ofItems, decAll_map str?_ofStr]

theorem fields?_obj (fields : List (String × FNode)) : fields? (obj fields) = some fields := by
  simp only [fields?, obj, fRows_ofFRows]
  induction fields with
  | nil => rfl
  | cons f rest ih => simp [List.mapM_cons, str?_ofStr, ih]

/-- A field read from an object is the first one written under that key. -/
theorem get_obj (fields : List (String × FNode)) (key : String) :
    get (obj fields) key = (fields.find? fun f => f.1 = key).map (·.2) := by
  simp only [get, obj, fRows_ofFRows]
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    by_cases h : f.1 = key
    · simp [List.find?, h]
    · have : ofStr f.1 ≠ ofStr key := fun e => h (ofStr_inj e)
      simpa [List.find?, h, this] using ih

/-! ## The writers are `Data.enc` -/

def itemsOf : TermList → List FNode
  | .nil => []
  | .cons head tail => enc head :: itemsOf tail

def fieldsOf : TermFields → List (String × FNode)
  | .nil => []
  | .cons key value rest => (key, enc value) :: fieldsOf rest

theorem enc_null : enc .null = null := rfl
theorem enc_bool (b : Bool) : enc (.bool b) = ofBool b := rfl
theorem enc_int (i : Int) : enc (.int i) = ofInt i := rfl
theorem enc_frac (m : Int) (e : Nat) : enc (.frac m e) = ofFrac m e := rfl
theorem enc_str (s : String) : enc (.str s) = ofStr s := rfl

theorem encItems_eq : ∀ (i : Nat) (xs : TermList),
    frowListToList (encItems i xs) = indexed i (itemsOf xs)
  | _, .nil => rfl
  | i, .cons _ tail => by simp [encItems, itemsOf, indexed, frowListToList, encItems_eq (i + 1) tail]

theorem encFields_eq : ∀ fs : TermFields,
    frowListToList (encFields fs) = (fieldsOf fs).map fun f => (f.2, ofStr f.1)
  | .nil => rfl
  | .cons _ _ rest => by simp [encFields, fieldsOf, frowListToList, encFields_eq rest, keyOf, ofStr]

theorem mk_eq_ofFRows (rl : FRowList) : FNode.mk rl = ofFRows (frowListToList rl) :=
  (ofFRows_fRows (.mk rl)).symm

theorem enc_arr : ∀ items : TermList, enc (.arr items) = ofItems (itemsOf items)
  | .nil => rfl
  | .cons head tail => by
    simp only [enc, arrNode, encItems, itemsOf, ofItems]
    rw [mk_eq_ofFRows]
    simp [frowListToList, indexed, encItems_eq]

theorem enc_obj (fields : TermFields) : enc (.obj fields) = obj (fieldsOf fields) := by
  simp only [enc, obj]
  rw [mk_eq_ofFRows, encFields_eq]

/-! ## What a manifest says

A manifest is an object. What the instance acts on is read from it here and nowhere else;
anything more in it is the application's. -/

structure Manifest where
  /-- Each invocation is answered exactly once. -/
  linear : Bool := false
  readOnly : Bool := false
  /-- Bound with the instance as its handler. -/
  var : Bool := false
  pool : Bool := false
  /-- Stated by the instance for an effect not yet reversed. -/
  owed : Bool := false
  requires : List String := []
  grants : List String := []
  exports : List String := []
  /-- The capability that reverses this one. -/
  undo : Option (List String) := none
  /-- A stream's kind and direction. -/
  stream : Option (String × String) := none
  deriving Repr, DecidableEq

def flag (m : FNode) (key : String) : Bool := (get m key).bind bool? == some true

def names (m : FNode) (key : String) : List String := ((get m key).bind strs?).getD []

def Manifest.read (m : FNode) : Manifest where
  linear := (get m "mode").bind str? == some "linear"
  readOnly := flag m "readOnly"
  var := flag m "variable"
  pool := flag m "pool"
  owed := flag m "owed"
  requires := names m "requires"
  grants := names m "grants"
  exports := names m "exports"
  undo := (get m "undo").bind strs?
  stream := (get m "stream").bind fun s =>
    ((get s "kind").bind str?).map fun kind => (kind, ((get s "direction").bind str?).getD "")

/-- A flag is set exactly when the first field under its key is `true`. -/
theorem flag_obj (fields : List (String × FNode)) (key : String) :
    flag (obj fields) key = (((fields.find? fun f => f.1 = key).map (·.2)).bind bool? == some true) := by
  simp [flag, get_obj]

theorem names_obj (fields : List (String × FNode)) (key : String) :
    names (obj fields) key = (((fields.find? fun f => f.1 = key).map (·.2)).bind strs?).getD [] := by
  simp [names, get_obj]

/-! ## What a pool holds -/

structure Held where
  id : Nat
  amount : Nat
  /-- When the reservation runs out, if it does. -/
  expires : Option Nat
  deriving DecidableEq, Repr

/-- A pool as it is kept: what is free, what was spent, and each open reservation. -/
structure Kept where
  balance : Nat := 0
  spent : Nat := 0
  held : List Held := []
  deriving DecidableEq, Repr

/-- The pool `Mesh/Lease` reasons about. -/
def Kept.pool (k : Kept) : Pool :=
  { balance := k.balance, spent := k.spent, leases := k.held.map fun h => (h.id, h.amount) }

def encHeld (h : Held) : FNode :=
  obj ([("id", ofNat h.id), ("amount", ofNat h.amount)] ++
    match h.expires with
    | some time => [("until", ofNat time)]
    | none => [])

def decHeld (n : FNode) : Option Held :=
  match (get n "id").bind nat?, (get n "amount").bind nat? with
  | some id, some amount => some ⟨id, amount, (get n "until").bind nat?⟩
  | _, _ => none

theorem decHeld_encHeld (h : Held) : decHeld (encHeld h) = some h := by
  obtain ⟨id, amount, expires⟩ := h
  cases expires <;> simp [decHeld, encHeld, get_obj, List.find?, nat?_ofNat]

def encKept (k : Kept) : FNode :=
  obj [("balance", ofNat k.balance), ("spent", ofNat k.spent), ("leases", ofItems (k.held.map encHeld))]

/-- What a pool's value holds. What it does not say is nothing: no balance, nothing spent,
no reservations. -/
def decKept (n : FNode) : Kept where
  balance := ((get n "balance").bind nat?).getD 0
  spent := ((get n "spent").bind nat?).getD 0
  held := (((get n "leases").bind items?).bind (decAll decHeld)).getD []

theorem decKept_encKept (k : Kept) : decKept (encKept k) = k := by
  simp [decKept, encKept, get_obj, List.find?, nat?_ofNat, items?_ofItems, decAll_map decHeld_encHeld]

end Graphlang.Mesh.Read
