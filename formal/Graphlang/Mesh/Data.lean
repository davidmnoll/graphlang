import Graphlang.Kernel.Finite

/-!
# Data and references as nodes

What applications send is JSON. What the kernel evaluates is nodes. This file is the one
way a JSON value, possibly with references to capabilities inside it, is a node, and proves
that no two of them are the same node (`enc_inj`).

- An object is a record: one row `(value, key)` for each field, the key being the node of
  the field's name. So a field is read by looking up its key, which is what the kernel's
  `hit` rule and the type checker do with any node.
- A list is a record whose keys are the positions: a row `(item, pos i)` for each item.
- Everything else is a scalar: a single row `(payload, kind k)`, where `kind k` is a key no
  record and no list uses. The empty list is a scalar too, so that it is not the empty
  object. A serialization writes a string or a number as a literal instead of these rows
  (`Mesh/Cid`); that is a way of writing this node, not another node.

A term is JSON, a whole number kept apart from one with a decimal point, with two more
forms: `ref path`, a reference to the capability at `path`, and `box spec body`, a boundary
between modes (`Mesh/Box`).

Then evaluation needs nothing new. An environment has a row `(value, name)` for each
variable in scope. The kernel's `hit` rule takes a reference to its value (`ref_steps`),
and its row rules do so wherever the reference sits inside a term (`ref_steps_left`,
`ref_steps_right`). A reference to a name the environment has no row for has no `hit` step:
it stays in the term, which is how an unbound name shows.
-/

namespace Graphlang.Mesh.Data

open Fos.Core.Finite

mutual
  inductive Term where
    | null
    | bool (b : Bool)
    | int (i : Int)
    /-- A number with a decimal point: `mantissa / 10 ^ exponent`. -/
    | frac (mantissa : Int) (exponent : Nat)
    | str (s : String)
    | arr (items : TermList)
    | obj (fields : TermFields)
    /-- A reference to the capability at this path. -/
    | ref (path : List String)
    /-- A box: what it says, already a node (`Mesh/Box`), and the term inside. -/
    | box (spec : FNode) (body : Term)
  inductive TermList where
    | nil
    | cons (head : Term) (tail : TermList)
  inductive TermFields where
    | nil
    | cons (key : String) (value : Term) (rest : TermFields)
end

/-! ## The pieces -/

theorem row_inj {a b c d : FNode} (h : FNode.row a b = FNode.row c d) : a = c ∧ b = d := by
  simpa [FNode.row] using h

/-- The key a scalar of kind `k` stands under. It is not a position (`kind_ne_index`), not
the kernel's scope key, and not a scalar itself, so no record or list has it as a key. -/
def kind (k : Nat) : FNode := FNode.row (fIndex (k + 2)) fZero

theorem kind_inj {t u : Nat} (h : kind t = kind u) : t = u := by
  have := fIndex_inj (row_inj h).1
  omega

/-- A scalar: its payload under its kind. -/
def tagged (t : Nat) (x : FNode) : FNode := FNode.row x (kind t)

theorem tagged_inj {t u : Nat} {x y : FNode} (h : tagged t x = tagged u y) : t = u ∧ x = y :=
  ⟨kind_inj (row_inj h).2, (row_inj h).1⟩

/-- Which kind a key is, if it is one. -/
def kindOf? : FNode → Option Nat
  | .mk (.cons a (.mk .nil) .nil) =>
    match decodeFIndex a with
    | some (n + 2) => some n
    | _ => none
  | _ => none

theorem kindOf?_kind (k : Nat) : kindOf? (kind k) = some k := by
  show (match decodeFIndex (fIndex (k + 2)) with | some (n + 2) => some n | _ => none) = some k
  rw [decodeFIndex_fIndex]

/-- What a node is, read from the key of its first row: a scalar's kind, 4 for a list and 5
for an object. -/
def tagOf : FNode → Nat
  | .mk .nil => 5
  | .mk (.cons _ k _) => if k = fZero then 4 else (kindOf? k).getD 5

theorem tagOf_tagged (t : Nat) (x : FNode) : tagOf (tagged t x) = t := by
  have hne : kind t ≠ fZero := by intro h; cases h
  show (if kind t = fZero then 4 else (kindOf? (kind t)).getD 5) = t
  simp [hne, kindOf?_kind]

def encBit (b : Bool) : FNode := if b then fOne else fZero

theorem encBit_inj {a b : Bool} (h : encBit a = encBit b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

def decBit (n : FNode) : Option Bool :=
  if n = fZero then some false else if n = fOne then some true else none

theorem decBit_encBit (b : Bool) : decBit (encBit b) = some b := by
  cases b
  · simp [encBit, decBit]
  · have : fOne ≠ fZero := by decide
    simp [encBit, decBit, this]

/-- A number: nothing for zero, and otherwise its lowest bit under the rest of it. This is
the position in a list and the payload of a whole number. It is the kernel's `index` in
binary, so that a long list's keys stay small, and two of them compare as their numbers do
(`Cid.cmp_pos_lt`). -/
def pos (n : Nat) : FNode :=
  if h : n = 0 then fZero else FNode.row (encBit (n % 2 == 1)) (pos (n / 2))
decreasing_by omega

theorem pos_zero : pos 0 = fZero := by rw [pos]; simp

theorem pos_succ {n : Nat} (h : n ≠ 0) : pos n = FNode.row (encBit (n % 2 == 1)) (pos (n / 2)) := by
  rw [pos]; simp [h]

def decPos : FNode → Option Nat
  | .mk .nil => some 0
  | .mk (.cons bit rest .nil) =>
    match decBit bit, decPos rest with
    | some b, some m => if m = 0 ∧ b = false then none else some (2 * m + if b then 1 else 0)
    | _, _ => none
  | .mk (.cons _ _ (.cons _ _ _)) => none

theorem decPos_pos (n : Nat) : decPos (pos n) = some n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; rw [pos_zero]; rfl
    · rw [pos_succ h]
      show (match decBit (encBit (n % 2 == 1)), decPos (pos (n / 2)) with
        | some b, some m => if m = 0 ∧ b = false then none else some (2 * m + if b then 1 else 0)
        | _, _ => none) = some n
      rw [decBit_encBit, ih (n / 2) (by omega)]
      by_cases hodd : n % 2 = 1
      · simp [hodd]; omega
      · have : n / 2 ≠ 0 := by omega
        simp [hodd, this]; omega

theorem pos_inj {a b : Nat} (h : pos a = pos b) : a = b := by
  have := congrArg decPos h
  rw [decPos_pos, decPos_pos] at this
  exact Option.some.inj this

/-- A row `(item, position)` for each item, counting from `i`. -/
def indexed : Nat → List FNode → List (FNode × FNode)
  | _, [] => []
  | i, x :: xs => (x, pos i) :: indexed (i + 1) xs

/-- The items of rows that are keyed by the positions from `i` on, in order. -/
def unindexed : Nat → List (FNode × FNode) → Option (List FNode)
  | _, [] => some []
  | i, (x, key) :: rest => if key = pos i then (unindexed (i + 1) rest).map (x :: ·) else none

theorem unindexed_indexed : ∀ (i : Nat) (xs : List FNode), unindexed i (indexed i xs) = some xs
  | _, [] => rfl
  | i, x :: xs => by simp [indexed, unindexed, unindexed_indexed (i + 1) xs]

/-- A list is a record keyed by position: the kernel's `indexedRecord` (`Kernel/List`),
with positions in binary. There is no other list. -/
def encList (xs : List FNode) : FNode := ofFRows (indexed 0 xs)

def decList (n : FNode) : Option (List FNode) := unindexed 0 (fRows n)

theorem decList_encList (xs : List FNode) : decList (encList xs) = some xs := by
  rw [decList, encList, fRows_ofFRows, unindexed_indexed]

theorem encList_inj {a b : List FNode} (h : encList a = encList b) : a = b := by
  have := congrArg decList h
  rw [decList_encList, decList_encList] at this
  exact Option.some.inj this

def encNat (n : Nat) : FNode := pos n

theorem map_inj {α β : Type} {f : α → β} (hf : ∀ {a b}, f a = f b → a = b) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_inj hf h.2]

theorem encNat_inj {a b : Nat} (h : encNat a = encNat b) : a = b := pos_inj h

def encStr (s : String) : FNode := encList (s.toList.map fun c => encNat c.toNat)

theorem encStr_inj {a b : String} (h : encStr a = encStr b) : a = b :=
  String.ext (map_inj (fun h => Char.toNat_inj.1 (encNat_inj h)) (encList_inj h))

def encInt (i : Int) : FNode := FNode.row (encBit (decide (i < 0))) (encNat i.natAbs)

theorem encInt_inj {a b : Int} (h : encInt a = encInt b) : a = b := by
  obtain ⟨hs, hn⟩ := row_inj h
  have hs := encBit_inj hs
  have hn := encNat_inj hn
  simp only [decide_eq_decide] at hs
  omega

/-- The name of the capability at a path. -/
def encPath (path : List String) : FNode := encList (path.map encStr)

theorem encPath_inj {a b : List String} (h : encPath a = encPath b) : a = b :=
  map_inj encStr_inj (encList_inj h)

/-! ## Terms -/

/-- A list from its rows: with no rows it is a scalar, so that it is not the empty object. -/
def arrNode : FRowList → FNode
  | .nil => tagged 4 fZero
  | rows => .mk rows

/-- The key of a field: the node of its name. -/
def keyOf (name : String) : FNode := tagged 3 (encStr name)

theorem keyOf_inj {a b : String} (h : keyOf a = keyOf b) : a = b := encStr_inj (tagged_inj h).2

mutual
  def enc : Term → FNode
    | .null => tagged 0 fZero
    | .bool b => tagged 1 (encBit b)
    | .int i => tagged 2 (encInt i)
    | .str s => tagged 3 (encStr s)
    | .arr items => arrNode (encItems 0 items)
    | .obj fields => .mk (encFields fields)
    | .ref path => tagged 6 (encPath path)
    | .box spec body => tagged 7 (FNode.row spec (enc body))
    | .frac m e => tagged 8 (FNode.row (encInt m) (encNat e))
  /-- A row `(item, position)` for each item, counting from `i`. -/
  def encItems : Nat → TermList → FRowList
    | _, .nil => .nil
    | i, .cons head tail => .cons (enc head) (pos i) (encItems (i + 1) tail)
  /-- A row `(value, key)` for each field. -/
  def encFields : TermFields → FRowList
    | .nil => .nil
    | .cons key value rest => .cons (enc value) (keyOf key) (encFields rest)
end

/-- The kind of a term: 4 for a list, 5 for an object. -/
def Term.tag : Term → Nat
  | .null => 0 | .bool _ => 1 | .int _ => 2 | .str _ => 3 | .arr _ => 4 | .obj _ => 5
  | .ref _ => 6 | .box _ _ => 7 | .frac _ _ => 8

/-- A term's kind can be read from its node. -/
theorem tagOf_enc : ∀ a : Term, tagOf (enc a) = a.tag
  | .null | .bool _ | .int _ | .str _ | .ref _ | .box _ _ | .frac _ _ => by
    simp only [enc, tagOf_tagged, Term.tag]
  | .arr .nil => by simp only [enc, encItems, arrNode, tagOf_tagged, Term.tag]
  | .arr (.cons _ _) => by simp [enc, encItems, arrNode, tagOf, Term.tag, pos_zero]
  | .obj .nil => rfl
  | .obj (.cons key _ _) => by
    have hne : keyOf key ≠ fZero := by intro h; cases h
    have hk : kindOf? (keyOf key) = none := rfl
    simp [enc, encFields, tagOf, Term.tag, hne, hk]

theorem arrNode_inj {a b : TermList} (h : arrNode (encItems 0 a) = arrNode (encItems 0 b)) :
    encItems 0 a = encItems 0 b := by
  cases a <;> cases b
  · rfl
  · simp only [encItems, arrNode, tagged, FNode.row, FNode.mk.injEq, FRowList.cons.injEq, pos_zero] at h
    exact absurd h.2.1 (by intro e; cases e)
  · simp only [encItems, arrNode, tagged, FNode.row, FNode.mk.injEq, FRowList.cons.injEq, pos_zero] at h
    exact absurd h.2.1 (by intro e; cases e)
  · simpa only [encItems, arrNode, FNode.mk.injEq] using h

mutual
  /-- No two terms are written as the same node. -/
  theorem enc_inj : ∀ {a b : Term}, enc a = enc b → a = b
    | .null, b, h => by
      cases b <;> first
        | rfl
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .bool x, b, h => by
      cases b <;> first
        | exact congrArg _ (encBit_inj (tagged_inj h).2)
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .int x, b, h => by
      cases b <;> first
        | exact congrArg _ (encInt_inj (tagged_inj h).2)
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .str x, b, h => by
      cases b <;> first
        | exact congrArg _ (encStr_inj (tagged_inj h).2)
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .arr x, b, h => by
      cases b <;> first
        | exact congrArg _ (encItems_inj 0 (arrNode_inj (by simpa only [enc] using h)))
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .obj x, b, h => by
      cases b <;> first
        | exact congrArg _ (encFields_inj (FNode.mk.inj h))
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .ref x, b, h => by
      cases b <;> first
        | exact congrArg _ (encPath_inj (tagged_inj h).2)
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .box s x, b, h => by
      cases b <;> first
        | (obtain ⟨hs, hx⟩ := row_inj (tagged_inj h).2; rw [hs, enc_inj hx])
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
    | .frac m e, b, h => by
      cases b <;> first
        | (obtain ⟨hm, he⟩ := row_inj (tagged_inj h).2; rw [encInt_inj hm, encNat_inj he])
        | exact absurd (by simpa [tagOf_enc, Term.tag] using congrArg tagOf h) id
  theorem encItems_inj : ∀ (i : Nat) {a b : TermList}, encItems i a = encItems i b → a = b
    | _, .nil, .nil, _ => rfl
    | _, .nil, .cons _ _, h => by simp only [encItems] at h; cases h
    | _, .cons _ _, .nil, h => by simp only [encItems] at h; cases h
    | i, .cons x xs, .cons y ys, h => by
      simp only [encItems, FRowList.cons.injEq] at h
      rw [enc_inj h.1, encItems_inj (i + 1) h.2.2]
  theorem encFields_inj : ∀ {a b : TermFields}, encFields a = encFields b → a = b
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _ _, h => by simp only [encFields] at h; cases h
    | .cons _ _ _, .nil, h => by simp only [encFields] at h; cases h
    | .cons k x xs, .cons l y ys, h => by
      simp only [encFields, FRowList.cons.injEq] at h
      rw [keyOf_inj h.2.1, enc_inj h.1, encFields_inj h.2.2]
end

/-! ## References step to values -/

/-- A reference, as it appears in a term and as the key of a variable's row. -/
def name (path : List String) : FNode := enc (.ref path)

theorem name_inj {a b : List String} (h : name a = name b) : a = b := by
  have := enc_inj h
  cases this
  rfl

/-- The environment a set of bound variables makes: one row `(value, name)` each. -/
def environment (bound : List (List String × FNode)) : FNode :=
  ofFRows (bound.map fun b => (b.2, name b.1))

/-- A reference to a bound variable steps to its value. -/
theorem ref_steps {bound : List (List String × FNode)} {path : List String} {value : FNode}
    (h : (path, value) ∈ bound) : Nonempty (FStep (environment bound) (name path) value) := by
  have hmem : (value, name path) ∈ fRows (environment bound) := by
    rw [environment, fRows_ofFRows]
    exact List.mem_map.2 ⟨(path, value), h, rfl⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hmem
  exact ⟨.hit ⟨i, hi⟩ e⟩

theorem fRows_row (l r : FNode) : fRows (FNode.row l r) = [(l, r)] := rfl

/-- And does so wherever it sits in a term: on the left of a row, -/
theorem ref_steps_left {bound : List (List String × FNode)} {path : List String} {value : FNode}
    (h : (path, value) ∈ bound) (r : FNode) :
    Nonempty (FStep (environment bound) (FNode.row (name path) r) (FNode.row value r)) := by
  obtain ⟨s⟩ := ref_steps h
  exact ⟨FStep.rowLeft (body := FNode.row (name path) r) ⟨0, by simp [fRows_row]⟩ rfl s⟩

/-- or on the right. -/
theorem ref_steps_right {bound : List (List String × FNode)} {path : List String} {value : FNode}
    (h : (path, value) ∈ bound) (l : FNode) :
    Nonempty (FStep (environment bound) (FNode.row l (name path)) (FNode.row l value)) := by
  obtain ⟨s⟩ := ref_steps h
  exact ⟨FStep.rowRight (body := FNode.row l (name path)) ⟨0, by simp [fRows_row]⟩ rfl s⟩

/-- A name with no row in the environment cannot be taken to anything by `hit`. -/
theorem unbound_no_row {bound : List (List String × FNode)} {path : List String}
    (h : ∀ b ∈ bound, b.1 ≠ path) (out : FNode) :
    (out, name path) ∉ fRows (environment bound) := by
  rw [environment, fRows_ofFRows]
  intro hmem
  obtain ⟨b, hb, heq⟩ := List.mem_map.1 hmem
  exact h b hb (name_inj (Prod.ext_iff.1 heq).2)

end Graphlang.Mesh.Data
