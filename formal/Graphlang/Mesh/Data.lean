import Graphlang.Kernel.Finite

/-!
# Data and references as nodes

What applications send is JSON. What the kernel evaluates is nodes. This file fixes how a
JSON value, possibly with references to capabilities inside it, is written as a node, and
proves that no two of them are written the same way (`enc_inj`). That is the mapping
`docs/protocol.md` section 3 left open.

A term is JSON with one more leaf: `ref path`, a reference to the capability at `path`.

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
    | str (s : String)
    | arr (items : TermList)
    | obj (fields : TermFields)
    /-- A reference to the capability at this path. -/
    | ref (path : List String)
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

def tagged (t : Nat) (x : FNode) : FNode := FNode.row (fIndex t) x

theorem tagged_inj {t u : Nat} {x y : FNode} (h : tagged t x = tagged u y) : t = u ∧ x = y :=
  ⟨fIndex_inj (row_inj h).1, (row_inj h).2⟩

def encBit (b : Bool) : FNode := if b then fOne else fZero

theorem encBit_inj {a b : Bool} (h : encBit a = encBit b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

def encList : List FNode → FNode
  | [] => fZero
  | x :: xs => FNode.row x (encList xs)

theorem encList_inj : ∀ {a b : List FNode}, encList a = encList b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    obtain ⟨h1, h2⟩ := row_inj h
    rw [h1, encList_inj h2]

/-- A number in binary, lowest bit first. -/
def natBits (n : Nat) : List Bool :=
  if h : n = 0 then [] else (n % 2 == 1) :: natBits (n / 2)
decreasing_by omega

def ofBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

theorem ofBits_natBits (n : Nat) : ofBits (natBits n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold natBits
    split
    · rename_i h; simp [ofBits, h]
    · rename_i h
      have := ih (n / 2) (by omega)
      simp only [ofBits, this]
      by_cases hodd : n % 2 = 1
      · simp [hodd]; omega
      · simp [hodd]; omega

theorem natBits_inj {a b : Nat} (h : natBits a = natBits b) : a = b := by
  rw [← ofBits_natBits a, ← ofBits_natBits b, h]

def encNat (n : Nat) : FNode := encList ((natBits n).map encBit)

theorem map_inj {α β : Type} {f : α → β} (hf : ∀ {a b}, f a = f b → a = b) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_inj hf h.2]

theorem encNat_inj {a b : Nat} (h : encNat a = encNat b) : a = b :=
  natBits_inj (map_inj encBit_inj (encList_inj h))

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

mutual
  def enc : Term → FNode
    | .null => tagged 0 fZero
    | .bool b => tagged 1 (encBit b)
    | .int i => tagged 2 (encInt i)
    | .str s => tagged 3 (encStr s)
    | .arr items => tagged 4 (encItems items)
    | .obj fields => tagged 5 (encFields fields)
    | .ref path => tagged 6 (encPath path)
  def encItems : TermList → FNode
    | .nil => fZero
    | .cons head tail => FNode.row (enc head) (encItems tail)
  def encFields : TermFields → FNode
    | .nil => fZero
    | .cons key value rest => FNode.row (FNode.row (encStr key) (enc value)) (encFields rest)
end

mutual
  /-- No two terms are written as the same node. -/
  theorem enc_inj : ∀ {a b : Term}, enc a = enc b → a = b
    | .null, b, h => by
      cases b <;> simp only [enc] at h <;> first | rfl | exact absurd (tagged_inj h).1 (by decide)
    | .bool x, b, h => by
      cases b <;> simp only [enc] at h <;>
        first | exact congrArg _ (encBit_inj (tagged_inj h).2) | exact absurd (tagged_inj h).1 (by decide)
    | .int x, b, h => by
      cases b <;> simp only [enc] at h <;>
        first | exact congrArg _ (encInt_inj (tagged_inj h).2) | exact absurd (tagged_inj h).1 (by decide)
    | .str x, b, h => by
      cases b <;> simp only [enc] at h <;>
        first | exact congrArg _ (encStr_inj (tagged_inj h).2) | exact absurd (tagged_inj h).1 (by decide)
    | .arr x, b, h => by
      cases b <;> simp only [enc] at h <;>
        first | exact congrArg _ (encItems_inj (tagged_inj h).2) | exact absurd (tagged_inj h).1 (by decide)
    | .obj x, b, h => by
      cases b <;> simp only [enc] at h <;>
        first | exact congrArg _ (encFields_inj (tagged_inj h).2) | exact absurd (tagged_inj h).1 (by decide)
    | .ref x, b, h => by
      cases b <;> simp only [enc] at h <;>
        first | exact congrArg _ (encPath_inj (tagged_inj h).2) | exact absurd (tagged_inj h).1 (by decide)
  theorem encItems_inj : ∀ {a b : TermList}, encItems a = encItems b → a = b
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _, h => by simp only [encItems] at h; cases h
    | .cons _ _, .nil, h => by simp only [encItems] at h; cases h
    | .cons x xs, .cons y ys, h => by
      simp only [encItems] at h
      obtain ⟨h1, h2⟩ := row_inj h
      rw [enc_inj h1, encItems_inj h2]
  theorem encFields_inj : ∀ {a b : TermFields}, encFields a = encFields b → a = b
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _ _, h => by simp only [encFields] at h; cases h
    | .cons _ _ _, .nil, h => by simp only [encFields] at h; cases h
    | .cons k x xs, .cons l y ys, h => by
      simp only [encFields] at h
      obtain ⟨h1, h2⟩ := row_inj h
      obtain ⟨hk, hv⟩ := row_inj h1
      rw [encStr_inj hk, enc_inj hv, encFields_inj h2]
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
