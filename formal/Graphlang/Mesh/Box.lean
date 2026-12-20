import Graphlang.Mesh.Data
import Graphlang.Mesh.ModalSystem

/-!
# Boxes as nodes

A box is a boundary between modes (`Mesh/Modality`): the term inside is evaluated in the
mode the box names, and its value takes the box's place. This file fixes how a box is
written as a node, so that a box is part of the graph like any other term, and proves it
reads back as written (`decode?_box`).

What a box says is itself nodes. Its evaluation mode is the kernel's own mode node
(`decodeMode`). Its place is a `PlaceMode` over nodes: a route is a list of name nodes,
never text taken apart. Its linear and affine names are the reference nodes themselves.

Whether a box may sit where it does is the mode theories' boundary policy and nothing else
(`modeAllowed_iff`, `placeAllowed_iff`). A box the place theory allows is evaluated where
it stands. One it does not allow is not used from here at all: it is refused if it stands
in something mobile, and otherwise the box itself is sent to the place it names
(`whereTo`, `whereTo_stay_iff`, `whereTo_mobile`). The theory does not model the sending.
-/

namespace Graphlang.Mesh.Box

open Fos.Core.Finite Graphlang.Mesh.Data Graphlang.Mesh.Modal

/-! ## A record, by name -/

/-- A record: a row for each field, its value under its name. -/
def named (fields : List (String × FNode)) : FNode := ofFRows (fields.map fun f => (f.2, keyOf f.1))

def field (name : String) (n : FNode) : Option FNode :=
  ((fRows n).find? fun row => row.2 = keyOf name).map (·.1)

theorem field_named (fields : List (String × FNode)) (name : String) :
    field name (named fields) = (fields.find? fun f => f.1 = name).map (·.2) := by
  simp only [field, named, fRows_ofFRows]
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    by_cases h : f.1 = name
    · simp [List.find?, h]
    · have : keyOf f.1 ≠ keyOf name := fun e => h (keyOf_inj e)
      simpa [List.find?, h, this] using ih

/-! ## What a box says -/

def encMode : EvalMode → FNode
  | .opaqueLookup => modeOpaque
  | .structural => modeStructural
  | .workspace d => modeWorkspace d

/-- `workspace 0` and `structural` have the same steps and the same node. -/
theorem decodeMode_encMode {m : EvalMode} (h : m ≠ .workspace 0) : decodeMode (encMode m) = m := by
  cases m with
  | opaqueLookup => rfl
  | structural => rfl
  | workspace d =>
    cases d with
    | zero => exact absurd rfl h
    | succ d => simp [encMode, modeWorkspace, decodeMode, decodeFIndex_fIndex]

/-- Where: over nodes. A route is a list of name nodes. -/
abbrev Place := PlaceMode FNode

def encPlace : Place → FNode
  | .mobile => FNode.row (fIndex 0) fZero
  | .atPath route => FNode.row (fIndex 1) (encList route)
  | .quorum members k => FNode.row (fIndex 2) (FNode.row (encList members) (fIndex k))

def decPlace (n : FNode) : Option Place :=
  match fRows n with
  | [(t, p)] =>
    match decodeFIndex t with
    | some 0 => if p = fZero then some .mobile else none
    | some 1 => (decList p).map .atPath
    | some 2 =>
      match fRows p with
      | [(members, k)] =>
        match decList members, decodeFIndex k with
        | some members, some k => some (.quorum members k)
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

theorem decPlace_encPlace (p : Place) : decPlace (encPlace p) = some p := by
  cases p <;> simp [encPlace, decPlace, fRows_row, decodeFIndex_fIndex, decList_encList]

structure Spec where
  /-- The mode inside. With none, the mode outside. -/
  mode : Option EvalMode := none
  /-- The place inside. With none, the place outside. -/
  place : Option Place := none
  /-- Names used exactly once inside, and at most once. -/
  linear : List FNode := []
  affine : List FNode := []
  fuel : Option Nat := none

/-- What a box says, as a record: each thing it says under its name, and what it does not
say left out. -/
def encSpec (s : Spec) : FNode :=
  named ((match s.mode with | some m => [("mode", encMode m)] | none => []) ++
    (match s.place with | some p => [("place", encPlace p)] | none => []) ++
    [("linear", encList s.linear), ("affine", encList s.affine)] ++
    (match s.fuel with | some f => [("fuel", fIndex f)] | none => []))

def decSpec (n : FNode) : Option Spec :=
  let place : Option (Option Place) := match field "place" n with
    | none => some none
    | some p => (decPlace p).map some
  let fuel : Option (Option Nat) := match field "fuel" n with
    | none => some none
    | some f => (decodeFIndex f).map some
  match place, (field "linear" n).bind decList, (field "affine" n).bind decList, fuel with
  | some place, some linear, some affine, some fuel =>
    some ⟨(field "mode" n).map decodeMode, place, linear, affine, fuel⟩
  | _, _, _, _ => none

theorem decSpec_encSpec (s : Spec) (h : s.mode ≠ some (.workspace 0)) :
    decSpec (encSpec s) = some s := by
  obtain ⟨mode, place, linear, affine, fuel⟩ := s
  have hm : ∀ m, mode = some m → decodeMode (encMode m) = m := fun m hm =>
    decodeMode_encMode fun h0 => h (by rw [hm, h0])
  cases mode <;> cases place <;> cases fuel <;>
    simp [encSpec, decSpec, field_named, List.find?, decList_encList, decPlace_encPlace,
      decodeFIndex_fIndex, hm]

/-! ## The box -/

/-- The kind of a box, among `Data.enc`'s. -/
def boxTag : Nat := 7

def box (s : Spec) (body : FNode) : FNode := tagged boxTag (FNode.row (encSpec s) body)

def decode? (n : FNode) : Option (Spec × FNode) :=
  match fRows n with
  | [(payload, key)] =>
    if key = kind boxTag then
      match fRows payload with
      | [(spec, body)] => (decSpec spec).map (·, body)
      | _ => none
    else none
  | _ => none

/-- A box reads back as it was written. -/
theorem decode?_box (s : Spec) (body : FNode) (h : s.mode ≠ some (.workspace 0)) :
    decode? (box s body) = some (s, body) := by
  simp [box, tagged, decode?, fRows_row, decSpec_encSpec s h]

theorem box_inj {s t : Spec} {a b : FNode} (h : box s a = box t b) : encSpec s = encSpec t ∧ a = b :=
  row_inj (tagged_inj h).2

/-! ## Where a box may sit -/

def modeAllowed (outer inner : EvalMode) : Bool :=
  decide (EvalModeOrder.rank inner ≤ EvalModeOrder.rank outer)

theorem modeAllowed_iff {outer inner : EvalMode} :
    modeAllowed outer inner = true ↔ EvalModeOrder.theory.allowBox outer inner := by
  simp [modeAllowed, EvalModeOrder.theory, EvalModeOrder.le]

def placeAllowed (outer inner : Place) : Bool := decide (inner = .mobile ∨ outer = inner)

theorem placeAllowed_iff {outer inner : Place} :
    placeAllowed outer inner = true ↔ (PlaceMode.theory FNode).allowBox outer inner := by
  simp [placeAllowed, PlaceMode.theory]

/-- What becomes of a box at `inner` standing in `outer`. -/
inductive Where where
  /-- Evaluated where it stands, as something of this place. -/
  | stay (place : Place)
  /-- Sent along a route, to be evaluated at its end. -/
  | go (route : List FNode)
  /-- Sent to every member, for a value `k` of them agree on. -/
  | agree (k : Nat)
  | refused
  deriving DecidableEq

def whereTo (outer inner : Place) : Where :=
  if placeAllowed outer inner then .stay inner
  else match outer, inner with
    | .mobile, _ => .refused
    | _, .atPath route => .go route
    | _, .quorum _ k => .agree k
    | _, .mobile => .stay .mobile

/-- A box is evaluated where it stands exactly when the place theory allows it there. -/
theorem whereTo_stay_iff {outer inner : Place} :
    (∃ p, whereTo outer inner = .stay p) ↔ (PlaceMode.theory FNode).allowBox outer inner := by
  rw [← placeAllowed_iff]
  unfold whereTo
  by_cases h : placeAllowed outer inner = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false, not_exists]
    intro p
    have hne : inner ≠ .mobile := fun hm => h (by simp [placeAllowed, hm])
    cases outer <;> cases inner <;> simp_all

/-- Inside something mobile, whatever is not mobile is refused. -/
theorem whereTo_mobile {inner : Place} (h : inner ≠ .mobile) : whereTo .mobile inner = .refused := by
  have : placeAllowed .mobile inner = false := by
    cases inner <;> simp_all [placeAllowed]
  simp [whereTo, this]

end Graphlang.Mesh.Box
