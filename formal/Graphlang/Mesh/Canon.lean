import Std.Data.HashMap
import Std.Data.TreeMap.Basic
import Graphlang.Mesh.Rows
import Graphlang.Kernel.Finite

/-!
# One form for each node

A node is a set of rows (`Mesh/Rows`), but `FNode` is a list of them, so one node can be
written as many lists. `canon` picks one: every row's two nodes in their own form first,
then the rows sorted with no repeats. Two lists with the same rows have the same form
(`canon_ext`), so the order rows were written in and how often each was written cannot be
told from it. That makes `canon a = canon b` the equality of nodes.

The order is by key and then value, each compared structurally (`cmp`). Any strict total
order would do; this one needs no hashing.
-/

namespace Graphlang.Mesh.Canon

open Fos.Core.Finite

/-! ## A total order on nodes -/

mutual
  def cmp : FNode → FNode → Ordering
    | .mk a, .mk b => cmpRows a b
  /-- Row by row, the key before the value. A list that runs out first is less. -/
  def cmpRows : FRowList → FRowList → Ordering
    | .nil, .nil => .eq
    | .nil, .cons _ _ _ => .lt
    | .cons _ _ _, .nil => .gt
    | .cons l r t, .cons l' r' t' => (cmp r r').then ((cmp l l').then (cmpRows t t'))
end

theorem then_eq_lt {a b : Ordering} : a.then b = .lt ↔ a = .lt ∨ (a = .eq ∧ b = .lt) := by
  cases a <;> simp [Ordering.then]

theorem then_eq_eq {a b : Ordering} : a.then b = .eq ↔ a = .eq ∧ b = .eq := by
  cases a <;> simp [Ordering.then]

theorem then_eq_gt {a b : Ordering} : a.then b = .gt ↔ a = .gt ∨ (a = .eq ∧ b = .gt) := by
  cases a <;> simp [Ordering.then]

mutual
  theorem cmp_refl : ∀ a : FNode, cmp a a = .eq
    | .mk a => by rw [cmp]; exact cmpRows_refl a
  theorem cmpRows_refl : ∀ a : FRowList, cmpRows a a = .eq
    | .nil => by rw [cmpRows]
    | .cons l r t => by rw [cmpRows, cmp_refl r, cmp_refl l, cmpRows_refl t]; rfl
end

mutual
  theorem cmp_eq : ∀ {a b : FNode}, cmp a b = .eq → a = b
    | .mk a, .mk b, h => by rw [cmp] at h; rw [cmpRows_eq h]
  theorem cmpRows_eq : ∀ {a b : FRowList}, cmpRows a b = .eq → a = b
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _ _, h => by rw [cmpRows] at h; cases h
    | .cons _ _ _, .nil, h => by rw [cmpRows] at h; cases h
    | .cons l r t, .cons l' r' t', h => by
      rw [cmpRows, then_eq_eq, then_eq_eq] at h
      rw [cmp_eq h.1, cmp_eq h.2.1, cmpRows_eq h.2.2]
end

mutual
  theorem cmp_swap : ∀ a b : FNode, cmp b a = (cmp a b).swap
    | .mk a, .mk b => by rw [cmp, cmp]; exact cmpRows_swap a b
  theorem cmpRows_swap : ∀ a b : FRowList, cmpRows b a = (cmpRows a b).swap
    | .nil, .nil => by rw [cmpRows]; rfl
    | .nil, .cons _ _ _ => by rw [cmpRows, cmpRows]; rfl
    | .cons _ _ _, .nil => by rw [cmpRows, cmpRows]; rfl
    | .cons l r t, .cons l' r' t' => by
      rw [cmpRows, cmpRows, cmp_swap r r', cmp_swap l l', cmpRows_swap t t']
      cases cmp r r' <;> cases cmp l l' <;> cases cmpRows t t' <;> rfl
end

mutual
  theorem cmp_trans : ∀ {a b c : FNode}, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
    | .mk a, .mk b, .mk c, h1, h2 => by
      rw [cmp] at h1 h2 ⊢
      exact cmpRows_trans h1 h2
  theorem cmpRows_trans : ∀ {a b c : FRowList},
      cmpRows a b = .lt → cmpRows b c = .lt → cmpRows a c = .lt
    | .nil, .nil, _, h1, _ => by rw [cmpRows] at h1; cases h1
    | .nil, .cons _ _ _, .nil, _, h2 => by rw [cmpRows] at h2; cases h2
    | .nil, .cons _ _ _, .cons _ _ _, _, _ => by rw [cmpRows]
    | .cons _ _ _, .nil, _, h1, _ => by rw [cmpRows] at h1; cases h1
    | .cons _ _ _, .cons _ _ _, .nil, _, h2 => by rw [cmpRows] at h2; cases h2
    | .cons l r t, .cons l' r' t', .cons l'' r'' t'', h1, h2 => by
      rw [cmpRows, then_eq_lt, then_eq_lt] at h1 h2 ⊢
      rcases h1 with hr | ⟨hr, hl | ⟨hl, ht⟩⟩
      · rcases h2 with hr' | ⟨hr', _⟩
        · exact .inl (cmp_trans hr hr')
        · rw [← cmp_eq hr']; exact .inl hr
      · rcases h2 with hr' | ⟨hr', hl' | ⟨hl', _⟩⟩
        · rw [cmp_eq hr]; exact .inl hr'
        · rw [cmp_eq hr]; exact .inr ⟨hr', .inl (cmp_trans hl hl')⟩
        · rw [cmp_eq hr, ← cmp_eq hl']; exact .inr ⟨hr', .inl hl⟩
      · rcases h2 with hr' | ⟨hr', hl' | ⟨hl', ht'⟩⟩
        · rw [cmp_eq hr]; exact .inl hr'
        · rw [cmp_eq hr, cmp_eq hl]; exact .inr ⟨hr', .inl hl'⟩
        · rw [cmp_eq hr, cmp_eq hl]; exact .inr ⟨hr', .inr ⟨hl', cmpRows_trans ht ht'⟩⟩
end

/-- Rows ordered by key, then by value. -/
def rowOrder : Rows.StrictOrder (FNode × FNode) where
  lt p q := (cmp p.2 q.2).then (cmp p.1 q.1) = .lt
  irrefl p := by simp [cmp_refl, Ordering.then]
  trans := by
    intro p q s h1 h2
    rw [then_eq_lt] at h1 h2 ⊢
    rcases h1 with h | ⟨h, h'⟩
    · rcases h2 with g | ⟨g, _⟩
      · exact .inl (cmp_trans h g)
      · rw [← cmp_eq g]; exact .inl h
    · rcases h2 with g | ⟨g, g'⟩
      · rw [cmp_eq h]; exact .inl g
      · rw [cmp_eq h]; exact .inr ⟨g, cmp_trans h' g'⟩
  total p q := by
    have swap2 := cmp_swap p.2 q.2
    have swap1 := cmp_swap p.1 q.1
    cases h2 : cmp p.2 q.2 with
    | lt => exact .inr (.inl (by simp [Ordering.then]))
    | gt => exact .inr (.inr (by simp [swap2, h2, Ordering.then]))
    | eq =>
      cases h1 : cmp p.1 q.1 with
      | lt => exact .inr (.inl (by simp [Ordering.then]))
      | gt => exact .inr (.inr (by simp [swap2, swap1, h2, h1, Ordering.then]))
      | eq => exact .inl (Prod.ext (cmp_eq h1) (cmp_eq h2))

instance : DecidableRel rowOrder.lt := fun p q =>
  inferInstanceAs (Decidable ((cmp p.2 q.2).then (cmp p.1 q.1) = .lt))

/-! ## The form -/

mutual
  /-- A node's one form: its rows' nodes in their forms, sorted, each once. -/
  def canon : FNode → FNode
    | .mk rows => ofFRows (Rows.canon rowOrder (canonRows rows))
  def canonRows : FRowList → List (FNode × FNode)
    | .nil => []
    | .cons l r t => (canon l, canon r) :: canonRows t
end

theorem canonRows_eq : ∀ rows : FRowList,
    canonRows rows = (frowListToList rows).map fun p => (canon p.1, canon p.2)
  | .nil => rfl
  | .cons l r t => by simp [canonRows, frowListToList, canonRows_eq t]

theorem canon_ofFRows (rs : List (FNode × FNode)) :
    canon (ofFRows rs) = ofFRows (Rows.canon rowOrder (rs.map fun p => (canon p.1, canon p.2))) := by
  have h := canonRows_eq (listToFRowList rs)
  have hl : frowListToList (listToFRowList rs) = rs := fRows_ofFRows rs
  rw [hl] at h
  show ofFRows (Rows.canon rowOrder (canonRows (listToFRowList rs))) = _
  rw [h]

/-- The rows of a node's form are the forms of its rows. -/
theorem mem_canon {n : FNode} {z : FNode × FNode} :
    z ∈ fRows (canon n) ↔ ∃ p ∈ fRows n, z = (canon p.1, canon p.2) := by
  cases n with
  | mk rows =>
    rw [canon, fRows_ofFRows, Rows.mem_canon, canonRows_eq]
    simp only [List.mem_map, fRows]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

/-- Nodes with the same rows, in whatever order and however often, have the same form. -/
theorem canon_ext {a b : List (FNode × FNode)} (h : ∀ z, z ∈ a ↔ z ∈ b) :
    canon (ofFRows a) = canon (ofFRows b) := by
  rw [canon_ofFRows, canon_ofFRows]
  refine congrArg ofFRows (Rows.canon_ext rowOrder fun z => ?_)
  simp only [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (h p).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, (h p).2 hp, rfl⟩

/-- Writing a row again changes nothing. -/
theorem canon_repeat (x : FNode × FNode) (rs : List (FNode × FNode)) :
    canon (ofFRows (x :: x :: rs)) = canon (ofFRows (x :: rs)) :=
  canon_ext fun z => by simp

/-- Nor does the order rows are written in. -/
theorem canon_swap (x y : FNode × FNode) (rs : List (FNode × FNode)) :
    canon (ofFRows (x :: y :: rs)) = canon (ofFRows (y :: x :: rs)) :=
  canon_ext fun z => by simp [or_left_comm]

/-- A node with at most one row, each of whose nodes is its own form, is its own form.
Scalars, keys and positions are all built this way. -/
theorem canon_row {l r : FNode} (hl : canon l = l) (hr : canon r = r) :
    canon (FNode.row l r) = FNode.row l r := by
  show ofFRows (Rows.canon rowOrder [(canon l, canon r)]) = _
  rw [hl, hr]; rfl

theorem canon_zero : canon fZero = fZero := rfl

/-- The same node. -/
def same (a b : FNode) : Bool := canon a == canon b

/-- Normalize nodes at the boundary, preserving every result and its hit events. -/
def stepResults (env x : FNode) : List TraceOut :=
  (steps (canon env) (canon x)).map fun (out, hits) => (canon out, hits)

theorem mem_stepResults_iff {env x value : FNode} {hits : List FHitEvent} :
    (value, hits) ∈ stepResults env x ↔
      ∃ out, canon out = value ∧
        ∃ s : FStep (canon env) (canon x) out, fstepEvents [] [] s = hits := by
  constructor
  · intro h
    obtain ⟨⟨out, events⟩, hm, he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨out, rfl, mem_steps_iff.mp hm⟩
  · rintro ⟨out, rfl, h⟩
    exact List.mem_map.mpr ⟨(out,hits), mem_steps_iff.mpr h, rfl⟩

/-- Only the host supplies implementations. A graph can select among those
    in its lexical scope, never turn a node into authority by itself. -/
abbrev Bindings (α : Type u) := List (FNode × α)

def project (graph key : FNode) : List FNode :=
  (evalStepMode .opaqueLookup [] [] graph key).map Prod.fst

/-- A modality is the relation of permitted multiplicities to (environment, slot).
    An absent dependency is unrestricted. In particular, zero is an observation. -/
def discharge {N : Type} [DecidableEq N] (checks : List (Nat × N × N))
    (events : List (Hit N)) : Bool :=
  checks.all fun (_,e,t) => checks.contains (countEnvSlot events e t,e,t)

theorem discharge_perm {N : Type} [DecidableEq N] (checks : List (Nat × N × N))
    {xs ys : List (Hit N)} (h : xs.Perm ys) : discharge checks xs = discharge checks ys := by
  have counts : ∀ e t, countEnvSlot xs e t = countEnvSlot ys e t :=
    fun e t => (h.filter (fun (ev : Hit N) => ev.env == e && ev.slot == t)).length_eq
  simp only [discharge, counts]

/-- Commuting independent steps preserves both shared choices and linear usage. -/
theorem schedule_admission (pfx : FScopePath) (stack : List FScopePath)
    {env a b : FNode} {x y : FReach env a b} (h : FTraceEq x y)
    (checks : List (Nat × FNode × FNode)) :
    let admit := fun events => checkCoherent events && discharge checks events
    admit (freachEvents pfx stack x) = admit (freachEvents pfx stack y) := by
  have perm := List.perm_iff_count.mpr (ftraceEq_preserves_evCount pfx stack h)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, checkCoherent_iff, IsCoherent, perm.mem_iff,
    discharge_perm checks perm]

theorem discharge_exact {N : Type} [DecidableEq N] (env slot : N) (n : Nat)
    (events : List (Hit N)) :
    discharge [(n,env,slot)] events = true ↔ countEnvSlot events env slot = n := by
  simp [discharge]

/-- An open root is the original judgment. Each grant is a graph projecting
    requests for its own host endpoint. No endpoint runs during evaluation. -/
structure Pending where
  scope : FNode
  term : FNode

def Pending.requests (q : Pending) (grants : List FNode) (run := stepResults) : List (List TraceOut) :=
  grants.map fun grant => run grant q.term

def Pending.resume (q : Pending) (rows : FNode) (run := stepResults) : List TraceOut :=
  run (ofFRows (fRows q.scope ++ fRows rows)) q.term

def observe (q : Pending) (run := stepResults) : Sum Pending (List TraceOut) :=
  match run q.scope q.term with
  | [] => .inl q
  | r :: rs => .inr (r :: rs)

theorem observe_pending_iff (q : Pending) :
    observe q = .inl q ↔ ∀ out, ¬ Nonempty (FStep (canon q.scope) (canon q.term) out) := by
  constructor
  · intro h out hs
    obtain ⟨s⟩ := hs
    have hm : (canon out, fstepEvents [] [] s) ∈ stepResults q.scope q.term :=
      mem_stepResults_iff.mpr ⟨out, rfl, s, rfl⟩
    unfold observe at h
    split at h
    · rename_i e
      simp [e] at hm
    · contradiction
  · intro h
    unfold observe
    split
    · rfl
    · rename_i r rs e
      obtain ⟨v, hits⟩ := r
      have hm : (v, hits) ∈ stepResults q.scope q.term := by simp [e]
      obtain ⟨out, _, s, _⟩ := mem_stepResults_iff.mp hm
      exact (h out ⟨s⟩).elim

example :
    canon (ofFRows [(fOne, fOne), (fZero, fOne), (fOne, fOne), (fOne, fZero)]) =
      ofFRows [(fOne, fZero), (fZero, fOne), (fOne, fOne)] := by decide

end Graphlang.Mesh.Canon

namespace Graphlang
open Fos.Core.Finite Mesh.Canon

/-- Postorder of the verified node closure. Offsets are local to this pack. -/
def unpack {m : Type → Type} [Monad m] {α : Type}
    (make : List (α × α) → m α) (text : String) : m (Option α) := do
  let mut nodes := #[]
  for line in text.trimAscii.toString.splitOn "
" do
    let mut rows := []
    unless line == "-" do
      for pair in line.splitOn " " do
        let [l,r] := pair.splitOn ":" | return none
        let some x := l.toNat?.bind (nodes[·]?) | return none
        let some y := r.toNat?.bind (nodes[·]?) | return none
        rows := (x,y) :: rows
    nodes := nodes.push (← make rows)
  return nodes.back?

def installStdlib {m : Type → Type} [Monad m] {α : Type} (make : List (α × α) → m α) :=
  unpack make (include_str ".." / ".." / ".lake" / "stdlib.rows")

def stdlib : FNode :=
  letI : Inhabited FNode := ⟨fZero⟩
  (Id.run (installStdlib (m := Id) (ofFRows ∘ Mesh.Rows.canon rowOrder))).get!

namespace Stdlib

/-- Cursors traverse in key order, optionally restricted to a single key.
    An index is the row's original position, including after a seek. -/
structure Access (m : Type → Type) (α σ : Type) where
  openRows : α → Option α → m σ
  next : σ → m (Option ((Nat × α × α) × σ))
  make : List (α × α) → m α
  hit : List (α × α) → α → List α
  loaded : Option (α → Option α → m (Option (List (α × α)))) := none

variable {m : Type → Type} [Monad m] {α σ : Type} [DecidableEq α]

namespace Access

def rows (s : Access m α σ) (h : α) : m (List (α × α)) := do
  if let some cached := s.loaded then
    if let some rs ← cached h none then return rs
  let mut cur ← s.openRows h none
  let mut rs := []
  while let some ((_,l,r),tail) ← s.next cur do
    rs := (l,r) :: rs
    cur := tail
  return rs.reverse

def fibre (s : Access m α σ) (h key : α) : m (List α) := do
  if let some cached := s.loaded then
    if let some rs ← cached h (some key) then return rs.map Prod.fst
  let mut cur ← s.openRows h (some key)
  let mut vs := []
  while let some ((_,l,r),tail) ← s.next cur do
    if r != key then break
    vs := l :: vs
    cur := tail
  return vs.reverse

def singleton? (s : Access m α σ) (h : α) : m (Option (α × α)) := do
  let some ((_,v,k),tail) ← s.next (← s.openRows h none) | return none
  if (← s.next tail).isSome then return none
  return some (v,k)

/-- The value projection of the kernel's hit-only mode, directly on links. -/
def lookup (rs : List (α × α)) (key : α) : List α :=
  rs.filterMap fun (v,k) => if k == key then some v else none

theorem lookup_eq_kernel (enc : α → FNode) (inj : ∀ x y, enc x = enc y → x = y)
    (rs : List (α × α)) (key : α) :
    (evalStepMode .opaqueLookup [] []
      (ofFRows (rs.map fun (v,k) => (enc v, enc k))) (enc key)).map Prod.fst =
      (lookup rs key).map enc := by
  rw [opaqueLookup_encoding_invariant enc inj]
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨v,k⟩ := p
    by_cases hk : k = key <;> simp [lookup, hk] at ih ⊢ <;> exact ih

/-- Only the singleton spine can be an index. No other descendants are read. -/
partial def index? (s : Access m α σ) (zero n : α) : m (Option Nat) := do
  if n == zero then return some 0
  let some (l,r) ← s.singleton? n | return none
  if l != zero then return none
  return (← s.index? zero r).map Nat.succ

def slot? (s : Access m α σ) (zero boundary n : α) : m (Option (Nat × α)) := do
  if n == zero || n == boundary then return none
  let some (d,k) ← s.singleton? n | return none
  if k == zero || k == boundary then return none
  let some depth ← s.index? zero d | return none
  if (← s.index? zero k).isSome then return none
  return some (depth,k)

/-- Resolve Parallel.reference through Parallel.push frames. Like Bound,
    require the declaration and a unique argument at the declaring depth.
    Retain the relative address in the substitution, including shadowing. -/
def bindings (s : Access m α σ) (zero env left : α) : m (Option α) := do
  let mut bindings := []
  let mut cur ← s.openRows left none
  while let some ((_,ty,ref),tail) ← s.next cur do
    cur := tail
    let some (depth,slot) ← s.singleton? ref | return none
    let some n ← s.index? zero depth | return none
    let mut frame := env
    for _ in [:n] do
      let some (_,outer) ← s.singleton? frame | return none
      frame := outer
    let some (pair,_) ← s.singleton? frame | return none
    let some (decls,args) ← s.singleton? pair | return none
    unless (← s.fibre decls slot).contains ty do return none
    let [value] ← s.fibre args slot | return none
    bindings := (value,ref) :: bindings
  return some (← s.make bindings)

/-- A rewrite can temporarily duplicate or permute rows. Until the result
    boundary, a chain must see precisely the list used by FStep.rowLeft/Right.
    Original nodes remain opaque. Only changed spines need temporary frames. -/
inductive Frame (α : Type) where
  | link (id : α)
  | edit (id : α) (rows : List (Frame α × Frame α))

def Frame.id : Frame α → α
  | .link h | .edit h _ => h

def Frame.exact : Frame α → Bool
  | .link _ => true
  | .edit .. => false

instance : BEq (Frame α) where
  beq
    | .link x, .link y => x == y
    | .edit x _, .edit y _ => x == y
    | _, _ => false

private def rebuild (s : Access m α σ) (rows : List (Frame α × Frame α)) : m (Frame α) := do
  let pairs := rows.map fun (l,r) => (l.id,r.id)
  let h ← s.make pairs
  if rows.all (fun (l,r) => l.exact && r.exact) then
    if (← s.rows h) == pairs then return .link h
  return .edit h rows

partial def scan {β : Type} [Nonempty β] (s : Access m α σ) (cur : σ)
    (visit : (Nat × α × α) → (Unit → m β) → m β) (done : Unit → m β) : m β := do
  let some (row,tail) ← s.next cur | return ← done ()
  visit row (fun _ => s.scan tail visit done)

/-- The FIFO holds suspended premises, never their results. Each sibling
    can still produce an answer before the next cursor position is read. -/
private inductive Work (m : Type → Type) (α : Type) : Type 1 where
  | read {γ : Type} (action : m γ) (resume : γ → Work m α)
  | later (child rest : Unit → Work m α)
  | answer (value : Trace α) (rest : Unit → Work m α)
  | error (msg : String)
  | end

private instance : Nonempty (Work m α) := ⟨.end⟩

private partial def scheduleRows (s : Access m α σ) (cur : σ)
    (visit : (Nat × α × α) → (Unit → Work m α) → Work m α)
    (done : Unit → Work m α) : Work m α :=
  .read (s.next cur) fun
    | none => done ()
    | some (row,tail) => visit row fun _ => scheduleRows s tail visit done

private def turn {β : Type} [Nonempty β] (work : Work m α)
    (front back : List (Unit → Work m α))
    (resume : Work m α → List (Unit → Work m α) → List (Unit → Work m α) → m β)
    (yield : Trace α → (Unit → m β) → m β) (done : Unit → m β)
    (fail : String → m β) : m β :=
  match work with
  | .read action k => do resume (k (← action)) front back
  | .answer value more => yield value (fun _ => resume (more ()) front back)
  | .later child more => resume (more ()) front (child :: back)
  | .error msg => fail msg
  | .end =>
    match front with
    | next :: rest => resume (next ()) rest back
    | [] => match back.reverse with
      | [] => done ()
      | next :: rest => resume (next ()) rest []

private partial def drain {β : Type} [Nonempty β] (work : Work m α)
    (front back : List (Unit → Work m α))
    (yield : Trace α → (Unit → m β) → m β) (done : Unit → m β)
    (fail : String → m β) : m β :=
  turn work front back (fun w f b => drain w f b yield done fail) yield done fail

-- Interpret a finite suspension tree independently of its scheduling.
private def traces : Work Id α → List (Trace α)
  | .read a k => traces (k a)
  | .later child rest => traces (child ()) ++ traces (rest ())
  | .answer w rest => w :: traces (rest ())
  | .error _ | .end => []

private def remaining (w : Work Id α) (front back : List (Unit → Work Id α)) :=
  traces w ++ (front ++ back.reverse).flatMap fun f => traces (f ())

-- The least relation closed under the executable turn. A failed read or
-- a consumer stopping early cannot certify an exhausted answer stream.
private abbrev Run (α : Type) :=
  Work Id α → List (Unit → Work Id α) → List (Unit → Work Id α) → List (Trace α) → Prop

private def finishes (w : Work Id α) (front back : List (Unit → Work Id α))
    (out : List (Trace α)) : Prop :=
  ∀ R : Run α, (∀ t f b xs, turn (m := Id) (β := List (Trace α) → Prop) t f b R
    (fun x more => fun ys => ∃ tail, ys = x :: tail ∧ more () tail)
    (fun _ ys => ys = []) (fun _ _ => False) xs → R t f b xs) → R w front back out

omit [DecidableEq α] in
private theorem drain_perm {w : Work Id α} {front back : List (Unit → Work Id α)}
    {out : List (Trace α)} (run : finishes w front back out) :
    out.Perm (remaining w front back) := by
  apply run (fun t f b xs => xs.Perm (remaining t f b))
  intro t f b xs h
  cases t with
  | error => exact False.elim h
  | read => exact h
  | answer x next =>
    obtain ⟨tail,rfl,ih⟩ := h
    exact List.Perm.cons x ih
  | later child rest =>
    apply List.Perm.trans h
    simp only [remaining, traces, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [← List.append_assoc _ _ (traces (child ())), ← List.append_assoc _ _ (traces (child ()))]
    exact List.perm_append_comm
  | «end» =>
    cases f with
    | cons => simpa [turn, remaining, traces] using h
    | nil =>
      cases eq : b.reverse with
      | nil => simp [turn, eq] at h; simp [remaining, traces, eq, h]
      | cons => simpa [turn, remaining, traces, eq] using h

/-- Each row (premises, rule) enables one FOS introduction. Empty premises
    recurse in this grammar. A nonempty child supplies its own rules. -/
private partial def derive (s : Access m α σ)
    (ops : Search (Pull (Work m α) (Frame α)) (Frame α))
    (one left right : α) (rules : List (α × α)) (p : FScopePath) (st : List FScopePath)
    (e x : Frame α) : Pull (Work m α) (Frame α) :=
  if e == ops.zero then ops.emit [] else
  let zero := ops.zero.id
  let hit := !(s.hit rules zero).isEmpty
  let identity := !(s.hit rules one).isEmpty
  let direct := if hit || identity then ops.direct p st e x hit identity else ops.emit []
  let descend := fun (key : α) q t a b =>
    (s.hit rules key).foldr (fun child rest =>
      ops.both (fun send stop => .later (fun _ =>
        .read (if child == zero then pure rules else s.rows child) fun next =>
          derive s ops one left right next q t a b send (fun _ => .end)) stop) fun _ => rest) (ops.emit [])
  ops.both direct fun _ =>
    let chain := if (s.hit rules ops.boundary.id).isEmpty then ops.emit []
      else ops.chain (descend ops.boundary.id) p st e x
    ops.both chain fun _ =>
      if x == ops.zero || ((s.hit rules left).isEmpty && (s.hit rules right).isEmpty) then ops.emit []
      else ops.below (fun q t =>
        descend (match q.getLast? with | some (.rowL _) => left | _ => right) q t e) p st x

/-- The consumer owns the continuation. Returning without calling it
    neither schedules the next branch nor reads its dependencies. -/
def search {β : Type} [Nonempty β] [Ord α] (s : Access m α σ) (embed : FNode → m α)
    (program : α) (env term : α)
    (yield : Trace α → (Unit → m β) → m β) (done : Unit → m β)
    (fail : String → m β) : m β := do
  let zero ← embed fZero
  let boundary ← embed scopeKey
  let one ← embed fOne
  let left ← embed (scopeNode fZero)
  let right ← embed (scopeNode fOne)
  let ops : Search (Pull (Work m α) (Frame α)) (Frame α) := pullWith (.link zero) (.link boundary)
    (fun h keys visit send stop => match h with
      | .edit _ rows => (enumRows 0 rows).foldr (fun x rest _ => visit x send rest) stop ()
      | .link n =>
        let run := fun key rest =>
          Work.read (s.openRows n key) fun cur =>
            scheduleRows s cur (fun (i,l,r) => visit (i,.link l,.link r) send) rest
        match keys with
        | none => run none stop
        | some (x,z) =>
          if !x.exact || x.id == z.id then run (some z.id) stop
          else if compare x.id z.id == .lt then
            run (some x.id) (fun _ => run (some z.id) stop)
          else run (some z.id) (fun _ => run (some x.id) stop))
    (fun hit h k =>
      if !hit then k none else
      .read (s.slot? zero boundary h.id) fun slot => k (slot.map fun (d,n) => (d,.link n)))
    (fun x i pair k => .read (do
      let rows ← match x with
        | .edit _ rows => pure rows
        | .link n => do pure ((← s.rows n).map fun (l,r) => (.link l,.link r))
      s.rebuild (rows.set i pair)) k)
  let start := scheduleRows s (← s.openRows program none) (fun (_,key,uses) rest =>
    .read (do
    let rules ← s.rows key
    let mut checks := []
    if uses != zero then
      let mut cur ← s.openRows uses none
      while let some ((_,count,dep),tail) ← s.next cur do
        let some n ← s.index? zero count | return Except.error "invalid multiplicity"
        let some (e,t) ← s.singleton? dep | return Except.error "invalid dependency"
        checks := (n,e,t) :: checks
        cur := tail
    return Except.ok (rules,checks)) fun
    | .error msg => .error msg
    | .ok (rules,checks) => derive s ops one left right rules [] [] (.link env) (.link term) (fun w next =>
      let hits : List (Hit α) := w.2.map fun h => ⟨h.actPath,h.env.id,h.slot.id,h.rowIdx⟩
      if discharge checks hits then
        Work.answer (w.1.id,hits) next
      else next ()) rest) (fun _ => .end)
  drain start [] [] yield done fail

abbrev Projection (m : Type → Type) (α : Type) [Ord α] :=
  (α → m (List α)) → StateT (Std.TreeMap α (List (α × α))) m (Option (List (α × α)))

/-- Guard before observing a mapping. Cache only the program rows demanded
    by this traversal, never the data that flowed through them. -/
def projection [Ord α] (s : Access m α σ) (relation : α) : m (Projection m α) := do
  -- Partition by exact guard identity. Preserve first appearance and the
  -- order of each fibre even when a provider interleaves its rows.
  let mut groups : Std.TreeMap α (List α) := ∅
  let mut order := []
  for (mapping,guard) in ← s.rows relation do
    let maps := groups.getD guard []
    if maps.isEmpty then order := guard :: order
    groups := groups.insert guard (mapping :: maps)
  let clauses ← order.reverse.mapM fun guard => do
    return ((groups.getD guard []).reverse, ← s.rows guard)
  return fun input => do
    let mut result := none
    for (maps,deps) in clauses do
      if ← liftM (deps.allM fun (a,b) => do
        let x ← input a
        let y ← input b
        return x.all y.contains && y.all x.contains) then
        for h in maps do
          let mapping ← match (← get).get? h with
            | some rs => pure rs
            | none => do
              let rs ← liftM (s.rows h)
              modify (·.insert h rs)
              pure rs
          let rows ← liftM (mapping.flatMapM fun (a,b) => do return (← input a).map (·,b))
          result := some (rows ++ result.getD [])
    return result

variable [Ord α]

inductive GroupResult (α : Type) where
  | streamed (more : Bool)
  | built (node : α)
  | missing (paths : List (List α))
  deriving Nonempty

/-- Merge the sorted input runs one key at a time. When consuming a stream
    neither past results nor past conflicts are retained. -/
def each (s : Access m α σ) (projectRows : Projection m α)
    (family : List (α × α)) (output : α) (byPair : Bool)
    (emit : Option (α → List (α × α) → Option (List α) → m Bool))
    (resolve : α → List (α × α) → Option (List α) → m (Except (List (List α)) (List α)))
    (only : Option α := none) : m (GroupResult α) := do
  if let (some keys, some send) := (only,emit) then
    let mut cache := ∅
    let mut cur ← s.openRows keys none
    let mut prev := none
    while let some ((_,_,k),tail) ← s.next cur do
      cur := tail
      if prev == some k then continue
      prev := some k
      let mut input := []
      for (source,col) in family do
        input := (← s.fibre source k).map (·,col) ++ input
      let (answer,loaded) ← projectRows (pure ∘ s.hit input) cache
      cache := loaded
      unless ← send k input (answer.map fun rs => (s.hit rs output).eraseDups) do
        return .streamed false
    return .streamed true
  -- Exact edits group by both sides. A key may have multiple values.
  let group := fun k v => (k, if byPair then v else k)
  let mut runs ← family.mapM fun (source,column) => do
    return (column,← s.next (← s.openRows source none))
  let mut rows := []
  let mut cache := ∅
  let mut missing : List (List α) := []
  repeat
    let mut key : Option (α × α) := none
    for (_,run) in runs do
      if let some ((_,v,k),_) := run then
        let g := group k v
        if key.all (fun prev => (if g.1 == prev.1 then compare g.2 prev.2 else compare g.1 prev.1) == .lt) then key := some g
    let some g := key | break
    let k := g.1
    let mut input := []
    let mut tails := []
    for (column,run) in runs do
      let mut cur := run
      while let some ((_,v,keyFound),rest) := cur do
        if group keyFound v != g then break
        input := (v,column) :: input
        cur ← s.next rest
      if cur.isSome then tails := (column,cur) :: tails
    runs := tails
    let (answer,loaded) ← projectRows (pure ∘ s.hit input) cache
    cache := loaded
    let values := answer.map (fun result => (s.hit result output).eraseDups)
    if let some send := emit then
      unless ← send k input values do return .streamed false
    else
      match ← resolve k input values with
      | .ok vs => rows := vs.map (·,k) ++ rows
      | .error [] => missing := [k] :: missing
      | .error subpaths => missing := (subpaths.map (k :: ·)).reverse ++ missing
  if emit.isSome then return .streamed true
  unless missing.isEmpty do return .missing missing.reverse
  return .built (← s.make rows)

partial def walk (s : Access m α σ) (projectRows : Projection m α)
    (tip base : α) (path : Option (α × (α → m Bool)) := none) : m (Option Bool) := do
  let mut cache := ∅
  let mut todo := [(tip,([] : List α))]
  let mut seen : Std.TreeMap α Unit := ∅
  while let (h,steps) :: rest := todo do
    if h == base then
      if let some (_,send) := path then
        for v in steps do unless ← send v do return some false
      return some true
    todo := rest
    unless seen.contains h do
      seen := seen.insert h ()
      let (answer,loaded) ← projectRows (s.fibre h) cache
      cache := loaded
      let mut parents := (answer.getD []).map Prod.fst
      if let some (origin,_) := path then
        if parents.isEmpty && h != origin then parents := [origin]
      let upcoming := if path.isSome then h :: steps else []
      todo := parents.map (·,upcoming) ++ todo
  return none

end Access
end Stdlib
namespace Store
open Mesh
private def number (bytes : ByteArray) : Nat :=
  bytes.foldl (fun n b => (n <<< 8) + b.toNat) 0

private def encode (rows : List (Nat × Nat)) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (64 * rows.length)
  for (l, r) in rows do
    for h in [l, r] do
      for i in [:4] do
        let chunk := (h >>> (64 * (3-i))).toUInt64
        for j in [:8] do bytes := bytes.push (chunk >>> (8 * (7-j)).toUInt64).toUInt8
  return bytes

variable {m : Type → Type} [Monad m]

private def word (n : Nat) := Id.run do
  let mut b := ByteArray.empty
  for i in [:8] do b := b.push (n >>> (8*(7-i))).toUInt8
  return b

/-- Hash the very same canonical rows for ordinary and compressed storage.
    Keep hashes as bytes throughout the recursion. -/
private def merkle (digest : ByteArray → m ByteArray) (empty : ByteArray)
    (n : Nat) (pair : Nat → ByteArray) (keep : Bool) : m (Nat × Array ByteArray) := do
  let rec build (lo hi : Nat) : StateT (Array ByteArray) m ByteArray := do
    if hi ≤ lo then return empty
    let i := (lo+hi)/2
    let record := pair i ++ (← build lo i) ++ (← build (i+1) hi)
    if keep then modify (·.set! i record)
    liftM (digest (word (hi-lo) ++ record))
  let (root,records) ← build 0 n (if keep then Array.replicate n ByteArray.empty else #[])
  return (number root,records)

/-- A dictionary of ordinary graph addresses, derived from the index and
    fixed-width bit records. No extra kind of value is introduced. -/
structure Alphabet where
  keys : Array (Nat × ByteArray) := #[]
  values : Array Nat := #[]
  codes : Std.TreeMap Nat UInt8 := ∅
  encoded : Array ByteArray := #[]
  deriving Inhabited

def byteRows (indices : List α) (zero one : α) (byte : UInt8) :=
  indices.zipIdx.map fun (key,i) => (if byte.toNat.testBit i then one else zero,key)

private def alphabet (digest : ByteArray → m ByteArray) (n : Nat) (known : Alphabet) : m Alphabet := do
  let empty ← digest ByteArray.empty
  let mut keys := known.keys
  if keys.isEmpty then keys := keys.push (number empty,empty)
  while keys.size < max 8 n do
    let key ← digest (word 1 ++ keys.back!.2 ++ empty ++ empty ++ empty)
    keys := keys.push (number key,key)
  if !known.values.isEmpty then return {known with keys}
  let mut dict : Alphabet := {keys}
  let positions := (keys.extract 0 8).toList.map Prod.fst
  -- The 256 byte records share most branches. Retain only the dictionary
  -- after construction, never a digest cache of user data.
  let shared : ByteArray → StateT (Std.HashMap ByteArray ByteArray) m ByteArray := fun block => do
    let cache ← getThe (Std.HashMap ByteArray ByteArray)
    if let some h := cache[block]? then return h
    let h ← liftM (digest block)
    modifyThe (Std.HashMap ByteArray ByteArray) (·.insert block h)
    return h
  let mut memo : Std.HashMap ByteArray ByteArray := ∅
  for b in [:256] do
    let pairs := (byteRows positions keys[0]!.1 keys[1]!.1 b.toUInt8).map Prod.swap
    let rows := (Rows.canon Rows.pairOrder pairs).toArray
    let ((v,_),next) ← (merkle (m := StateT _ m) shared empty rows.size (fun i => encode [rows[i]!]) false).run memo
    memo := next
    dict := {dict with values := dict.values.push v, codes := dict.codes.insert v b.toUInt8,
                       encoded := dict.encoded.push ((encode [(v,0)]).extract 0 32)}
  return dict

private initialize knownAlphabet : IO.Ref Alphabet ← IO.mkRef {}

/-- Both the native process and the reactor memoize the same immutable
    constructor addresses. No user data is cached here. -/
def dictionary (digest : ByteArray → m ByteArray) (lift : BaseIO Alphabet → m Alphabet)
    (n : Nat) : m Alphabet := do
  let prior ← lift knownAlphabet.get
  if prior.keys.size ≥ n then return prior
  let dict ← alphabet digest n prior
  lift (knownAlphabet.modifyGet fun current => (dict, if current.keys.size ≥ dict.keys.size then current else dict))

def Alphabet.ordered? (dict : Alphabet) (rows : List (Nat × Nat)) : Option (Array Nat) := do
  guard (dict.keys.size ≥ rows.length)
  let mut byKey : Std.HashMap Nat Nat := ∅
  for (v,k) in rows do byKey := byKey.insert k v
  let mut result := #[]
  for i in [:rows.length] do
    let v ← byKey[dict.keys[i]!.1]?
    result := result.push v
  return result

def Alphabet.octets? (dict : Alphabet) (items : Array Nat) : Option ByteArray := do
  let mut bytes := ByteArray.emptyWithCapacity items.size
  for v in items do
    let b ← dict.codes.get? v
    bytes := bytes.push b
  return bytes

private def marker := "GLBYTE02".toUTF8

-- A page holds a 16-byte header and up to 112 byte values. Above that,
-- retain the ordinary Merkle branch points to support authenticated seeks.
private def pages (n : Nat) := Id.run do
  let mut leaves := 1
  while n / leaves > 112 do leaves := 2*leaves
  return 2*leaves-1

private def ordered (dict : Alphabet) (n : Nat) :=
  (dict.keys.extract 0 n).qsort (fun a b => a.1 < b.1)

private def pack? (pairs : Array (Nat × Nat)) (dict : Alphabet)
    (keys : Array (Nat × ByteArray)) : Option ByteArray := do
  let mut data := ByteArray.emptyWithCapacity pairs.size
  for (key,v) in pairs, (k,_) in keys do
    guard (key == k)
    data := data.push (← dict.codes.get? v)
  return data

private def compact (data : ByteArray) (records : Array ByteArray) : ByteArray := Id.run do
  let header := marker ++ word data.size
  let rec emit (lo hi count : Nat) (out : ByteArray) : ByteArray :=
    if count ≤ 1 then
      out ++ header ++ data.extract lo hi ++ ByteArray.mk (Array.replicate (112-(hi-lo)) 0)
    else
      let i := (lo+hi)/2
      let left := emit lo i (count/2) out
      emit (i+1) hi (count/2) (left ++ header ++ records[i]!.extract 16 128)
  return emit 0 data.size (pages data.size) (ByteArray.emptyWithCapacity (128*pages data.size))

def canonicalPairs (rows : List (Nat × Nat)) :=
  (Rows.canon Rows.pairOrder (rows.map Prod.swap)).toArray

def treeOfPairs (digest : ByteArray → m ByteArray) (pairs : Array (Nat × Nat))
    (lookup : Nat → m Alphabet) (keep := true) : m (Nat × ByteArray) := do
  let empty ← digest ByteArray.empty
  if pairs.size > 1 then
    let small ← lookup 8
    if small.codes.contains pairs[0]!.2 then
      let dict ← lookup pairs.size
      let keys := ordered dict pairs.size
      if let some data := pack? pairs dict keys then
        let pair := fun i => keys[i]!.2 ++ dict.encoded[data[i]!.toNat]!
        let (root,records) ← merkle digest empty pairs.size pair (keep && pages pairs.size > 1)
        return (root,if keep then compact data records else ByteArray.empty)
  let (root,records) ← merkle digest empty pairs.size (fun i => encode [pairs[i]!]) keep
  if !keep then return (root,ByteArray.empty)
  return (root,records.foldl (· ++ ·) (ByteArray.emptyWithCapacity (128*pairs.size)))

def tree (digest : ByteArray → m ByteArray) (rows : List (Nat × Nat))
    (lookup : Nat → m Alphabet)
    (keep := true) : m (Nat × ByteArray) :=
  treeOfPairs digest (canonicalPairs rows) lookup keep

structure Packed where
  dict : Alphabet
  keys : Array (Nat × ByteArray)
  start : Nat
  count : Nat

inductive Task where
  | subtree (lo hi hash : Nat) (packed : Option Packed := none)
  | row (i v k : Nat)

abbrev Step := Option ((Nat × Nat × Nat) × List Task)

/-- Both hosts supply just a digest and positional reads. Authenticate the
    path to each answer before yielding it, leaving siblings suspended. -/
def advance (digest : ByteArray → m ByteArray) (read : Nat → m ByteArray)
    (bad : m Step) (empty lower upper : Nat) (stack : List Task)
    (lookup : Nat → m Alphabet) : m Step := do
  let mut work := stack
  while let task :: rest := work do
    work := rest
    match task with
    | .row i v k => return some ((i,v,k),rest)
    | .subtree lo endPos hash layout =>
      if endPos == lo then
        unless hash == empty do return ← bad
        continue
      let pos := layout.elim ((lo+endPos)/2) (fun p => p.start+p.count/2)
      let mut bytes ← read pos
      unless bytes.size == 128 do return ← bad
      let mut hi := endPos
      let mut packed := layout
      let normal ← if layout.isSome then pure false else pure (number (← digest (word (hi-lo) ++ bytes)) == hash)
      unless normal do
        unless bytes.extract 0 8 == marker do return ← bad
        let n := number (bytes.extract 8 16)
        if packed.isNone then
          unless lo == 0 && n > 1 && pages n == hi do return ← bad
          let dict ← lookup n
          packed := some ⟨dict,ordered dict n,0,hi⟩
          hi := n
        let some p := packed | return ← bad
        unless n == p.keys.size do return ← bad
        if p.count == 1 then
          let code := fun i => (bytes[16+i]!).toNat
          let pair := fun i => p.keys[lo+i]!.2 ++ p.dict.encoded[code i]!
          let (actual,_) ← merkle digest (← digest ByteArray.empty) (hi-lo) pair false
          unless actual == hash && bytes.extract (16+hi-lo) 128 == ByteArray.mk (Array.replicate (112-(hi-lo)) 0) do return ← bad
          for j in [:hi-lo] do
            let i := hi-1-j
            let k := p.keys[i]!.1
            if lower ≤ k && k < upper then work := .row i p.dict.values[code (i-lo)]! k :: work
          continue
        let key := p.keys[(lo+hi)/2]!.2.extract 0 16
        bytes := key ++ bytes.extract 16 128
        unless number (← digest (word (hi-lo) ++ bytes)) == hash do return ← bad
      let i := (lo+hi)/2
      let field := fun j => number (bytes.extract j (j+32))
      let k := field 0
      if k < upper then work := .subtree (i+1) hi (field 96) (packed.map fun p => {p with start := pos+1, count := p.count/2}) :: work
      if lower ≤ k && k < upper then work := .row i (field 32) k :: work
      if lower ≤ k then work := .subtree lo i (field 64) (packed.map fun p => {p with count := p.count/2}) :: work
  return none

def emptyHash (digest : ByteArray → m ByteArray) : m Nat := number <$> digest ByteArray.empty

/-- Version the interpretation of a published graph independently of its Merkle keys. -/
def dataVersion := (include_str "../../data.version").trimAscii.toString
/-- The version is shared by all children in a block. At a boundary it
    travels with each digest. Fixed width preserves the order of handles. -/
def cid (h : Nat) : String :=
  let digits := toString h
  dataVersion ++ "-" ++ String.ofList (List.replicate (78-digits.length) '0') ++ digits

def parseCid? (text : String) : Option (String × Nat) := do
  let [version,digits] := text.splitOn "-" | none
  guard (!version.isEmpty && version.toList.all Char.isAlphanum && digits.length == 78)
  let n ← digits.toNat?
  guard (n < 2^256)
  return (version,n)

def resolveCid (text : String) (handler : String → Nat → m Nat)
    (fail : String → m Nat) : m Nat := do
  let some (version,n) := parseCid? text | return ← fail "invalid address"
  if version == dataVersion then return n
  handler version n

def missingVersion (v : String) := s!"no handler in scope for data version {v}"

def headSize := 96 + dataVersion.toUTF8.size

def encodeHead (digest : ByteArray → m ByteArray) (key next : Nat) : m ByteArray := do
  let pair := dataVersion.toUTF8 ++ encode [(key,next)]
  return pair ++ (← digest pair)

def decodeHead (digest : ByteArray → m ByteArray) (key : Nat) (bytes : ByteArray) : m (Option Nat) := do
  let offset := dataVersion.toUTF8.size
  unless bytes.size == headSize && bytes.extract 0 offset == dataVersion.toUTF8 do return none
  let root := number (bytes.extract (offset+32) (offset+64))
  return if (← encodeHead digest key root) == bytes then some root else none

-- Binary storage frames use hex only across the reactor's string boundary.
def hex (bytes : ByteArray) : String := Id.run do
  if bytes.isEmpty then return "-"
  let digits := "0123456789abcdef".toUTF8
  let mut out := ByteArray.emptyWithCapacity (2 * bytes.size)
  for b in bytes do
    out := (out.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!
  return String.fromUTF8! out

def bytesOf? (text : String) : Option ByteArray := do
  if text == "-" then return ByteArray.empty
  let bytes := text.toUTF8
  if bytes.size % 2 != 0 then return ← none
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  let mut v := 1
  for b in bytes do
    let n := b.toNat
    if 48 ≤ n && n ≤ 57 then v := v*16+n-48
    else if 97 ≤ n && n ≤ 102 then v := v*16+n-87
    else return ← none
    if v ≥ 256 then
      out := out.push v.toUInt8
      v := 1
  return out

-- SQL is generated from validated addresses and hex bytes only. Every
-- operation returns one scalar for both a libpq client and psql.
namespace Postgres

def init := "BEGIN; " ++
  "DO $$ BEGIN PERFORM pg_advisory_xact_lock(hashtext('graphlang.init')); " ++
  "IF to_regclass('graphlang_nodes') IS NULL THEN " ++
  "CREATE TABLE graphlang_nodes (owner_id numeric(78), id numeric(78), PRIMARY KEY(owner_id,id), data bytea NOT NULL CHECK(octet_length(data)%128=0)); " ++
  "ALTER TABLE graphlang_nodes ALTER COLUMN data SET STORAGE EXTERNAL; " ++
  -- Existing unscoped data belongs to the host. A name in an old head
  -- cannot establish ownership on behalf of an authenticated account.
  "ELSIF NOT EXISTS (SELECT FROM pg_attribute WHERE attrelid='graphlang_nodes'::regclass AND attname='owner_id' AND NOT attisdropped) THEN " ++
  "ALTER TABLE graphlang_heads DROP CONSTRAINT graphlang_heads_id_fkey, DROP CONSTRAINT graphlang_heads_tip_fkey, DROP CONSTRAINT graphlang_heads_pkey, ADD owner_id numeric(78) NOT NULL DEFAULT 0; " ++
  "ALTER TABLE graphlang_nodes DROP CONSTRAINT graphlang_nodes_pkey, ADD owner_id numeric(78) NOT NULL DEFAULT 0; " ++
  "ALTER TABLE graphlang_nodes ADD PRIMARY KEY(owner_id,id), ALTER COLUMN owner_id DROP DEFAULT; " ++
  "ALTER TABLE graphlang_heads ADD PRIMARY KEY(owner_id,id), ALTER COLUMN owner_id DROP DEFAULT, " ++
  "ADD FOREIGN KEY(owner_id,id) REFERENCES graphlang_nodes, ADD FOREIGN KEY(owner_id,tip) REFERENCES graphlang_nodes; END IF; " ++
  "CREATE TABLE IF NOT EXISTS graphlang_heads (owner_id numeric(78), id numeric(78), PRIMARY KEY(owner_id,id), FOREIGN KEY(owner_id,id) REFERENCES graphlang_nodes, " ++
  s!"tip numeric(78) NOT NULL, FOREIGN KEY(owner_id,tip) REFERENCES graphlang_nodes, data bytea NOT NULL CHECK(octet_length(data)={headSize})); " ++
  "END $$; COMMIT; SELECT 'ok'"

def size (h : Nat) (owner : Nat := 0) := s!"SELECT COALESCE((SELECT octet_length(data)::text FROM graphlang_nodes WHERE owner_id={owner} AND id={h}),'-')"

def read (h i : Nat) (owner : Nat := 0) :=
  s!"SELECT COALESCE((SELECT encode(substring(data FROM {128*i+1} FOR 128),'hex') FROM graphlang_nodes WHERE owner_id={owner} AND id={h}),'-')"

def head (k : Nat) (owner : Nat := 0) := s!"SELECT COALESCE((SELECT encode(data,'hex') FROM graphlang_heads WHERE owner_id={owner} AND id={k}),'-')"

def bytes (b : ByteArray) := s!"decode('{if b.isEmpty then "" else hex b}','hex')"

def put (h : Nat) (block : ByteArray) (rows : List (Nat × Nat)) (owner : Nat := 0) : String :=
  let children := String.intercalate "," ((rows.flatMap fun (l,r) => [toString l,toString r]))
  let valid := if children.isEmpty then "TRUE" else
    s!"NOT EXISTS (SELECT FROM unnest(ARRAY[{children}]::numeric[]) AS child(n) WHERE NOT EXISTS (SELECT FROM graphlang_nodes WHERE owner_id={owner} AND id=child.n))"
  -- A freshly verified encoding of the same rows may occupy fewer pages.
  -- Replace the representation atomically without moving any reference.
  s!"WITH data AS (SELECT {bytes block} AS b), added AS (INSERT INTO graphlang_nodes (owner_id,id,data) SELECT {owner},{h},b FROM data WHERE {valid} " ++
    "ON CONFLICT (owner_id,id) DO UPDATE SET data=EXCLUDED.data WHERE octet_length(graphlang_nodes.data)>octet_length(EXCLUDED.data) RETURNING id) " ++
    s!"SELECT CASE WHEN EXISTS(SELECT FROM added) THEN 'ok' WHEN EXISTS(SELECT FROM graphlang_nodes,data WHERE owner_id={owner} AND id={h} AND graphlang_nodes.data=data.b) THEN 'ok' ELSE 'check' END"

def publish (key : Nat) (expected : Option ByteArray) (next : Nat) (data : ByteArray) (owner : Nat := 0) :=
  let action := match expected with
    | none => s!"INSERT INTO graphlang_heads (owner_id,id,tip,data) VALUES ({owner},{key},{next},{bytes data}) ON CONFLICT DO NOTHING"
    | some old => s!"UPDATE graphlang_heads SET tip={next},data={bytes data} WHERE owner_id={owner} AND id={key} AND data={bytes old}"
  s!"WITH changed AS ({action} RETURNING id) SELECT CASE WHEN EXISTS(SELECT FROM changed) THEN '+' ELSE '-' END"

end Postgres

/-- A pack appends a Merkle block, the changed path of a radix index, then a
    footer. An odd pointer denotes a footer, an even pointer an index page.
    The page before the last intact footer is the current root. -/
private def footer (digest : ByteArray → m ByteArray) (h start count pos : Nat) : m ByteArray := do
  let body := encode [(h,0)] ++ word start ++ word count ++ word pos ++ "GLPACK01".toUTF8
  return body ++ (← digest body)

private def leaf (digest : ByteArray → m ByteArray) (read : Nat → m ByteArray)
    (pos : Nat) : m (Option (Nat × Nat × Nat)) := do
  let b ← read pos
  if b.extract 88 96 != "GLPACK01".toUTF8 then return none
  let h := number (b.extract 0 32)
  let start := number (b.extract 64 72)
  let count := number (b.extract 72 80)
  if start + count >= pos || b != (← footer digest h start count pos) then return none
  return some (h,start,count)

private def digit (h d : Nat) := (h >>> (252-4*d)) % 16

def locate (digest : ByteArray → m ByteArray) (read : Nat → m ByteArray)
    (pages h : Nat) (bad : m (Option (Nat × Nat))) : m (Option (Nat × Nat)) := do
  let mut endPos := pages
  while endPos > 0 do
    if (← leaf digest read (endPos-1)).isSome then break
    endPos := endPos-1
  if endPos == 0 then return none
  let mut page := endPos-2
  for d in [:64] do
    let b ← read page
    let i := 8 * digit h d
    let ptr := number (b.extract i (i+8))
    if ptr == 0 then return none
    if ptr % 2 == 1 then
      if ptr/2 >= endPos then return ← bad
      let some (key,start,count) ← leaf digest read (ptr/2) | return ← bad
      return if h == key then some (start,count) else none
    if ptr/2-1 >= page then return ← bad
    page := ptr/2-1
  bad

def appendBlock (digest : ByteArray → m ByteArray) (read : Nat → m ByteArray)
    (size h : Nat) (block : ByteArray) (bad : m ByteArray) : m ByteArray := do
  let mut endPos := size / 128
  while endPos > 0 do
    if (← leaf digest read (endPos-1)).isSome then break
    endPos := endPos-1
  let blank := ByteArray.mk (Array.replicate 128 0)
  let patch := fun (b : ByteArray) (d ptr : Nat) =>
    let i := 8 * digit h d
    b.extract 0 i ++ word ptr ++ b.extract (i+8) 128
  let mut path := []
  let mut ptr := if endPos == 0 then 0 else 2*(endPos-1)
  for d in [:64] do
    if ptr % 2 == 1 then
      let some (old,_,_) ← leaf digest read (ptr/2) | return ← bad
      if old == h then return ← bad
      if digit old d != digit h d then
        let i := 8 * digit old d
        path := (blank.extract 0 i ++ word ptr ++ blank.extract (i+8) 128,d) :: path
        break
      path := (blank,d) :: path
    else
      let b ← if ptr == 0 then pure blank else read (ptr/2-1)
      path := (b,d) :: path
      let i := 8 * digit h d
      ptr := number (b.extract i (i+8))
      if ptr == 0 then break
  let start := (size+127)/128
  let count := block.size/128
  let pos := start+count+path.length
  let mut bytes := blank.extract 0 (128*start-size) ++ block
  ptr := 2*pos+1
  let mut page := start+count
  for (b,d) in path do
    bytes := bytes ++ patch b d ptr
    ptr := 2*(page+1)
    page := page+1
  return bytes ++ (← footer digest h start count pos)

end Store

/-! ### Formal Merge Semantics and Named Conflict Soundness/Completeness -/
namespace Merge

/-- Stated meaning of three-way merge at a single key:
    - if local and incoming agree (including both deleting), keep that result;
    - if only incoming changed from base, take incoming;
    - if only local changed from base, take local;
    - if all three differ, conflict (`none`). -/
def threeWayVal {α : Type} [DecidableEq α] (base localVal incoming : Option α) :
    Option (Option α) :=
  if localVal = incoming then some localVal
  else if base = localVal then some incoming
  else if base = incoming then some localVal
  else none

theorem threeWayVal_idem {α : Type} [DecidableEq α] (x : Option α) :
    threeWayVal x x x = some x := by
  simp [threeWayVal]

theorem threeWayVal_left_unchanged {α : Type} [DecidableEq α] (b i : Option α) :
    threeWayVal b b i = some i := by
  by_cases h : b = i <;> simp [threeWayVal, h]

theorem threeWayVal_right_unchanged {α : Type} [DecidableEq α] (b l : Option α) :
    threeWayVal b l b = some l := by
  by_cases h : l = b <;> simp [threeWayVal, h]

theorem threeWayVal_agree {α : Type} [DecidableEq α] (b x : Option α) :
    threeWayVal b x x = some x := by
  simp [threeWayVal]

theorem threeWayVal_comm {α : Type} [DecidableEq α] (b l i : Option α) :
    threeWayVal b l i = threeWayVal b i l := by
  unfold threeWayVal
  by_cases hli : l = i
  · subst hli; simp
  · have hil : i ≠ l := Ne.symm hli
    by_cases hbl : b = l
    · subst hbl; simp [hli, hil]
    · by_cases hbi : b = i
      · subst hbi; simp [hli, hil]
      · simp [hli, hil, hbl, hbi]

theorem threeWayVal_conflict_iff {α : Type} [DecidableEq α] (b l i : Option α) :
    threeWayVal b l i = none ↔ l ≠ i ∧ b ≠ l ∧ b ≠ i := by
  unfold threeWayVal
  by_cases hli : l = i
  · simp [hli]
  · by_cases hbl : b = l
    · simp [hli, hbl]
    · by_cases hbi : b = i
      · subst hbi; simp [hli, Ne.symm hli]
      · simp [hli, hbl, hbi]

inductive Rule where
  | threeWay
  | localOnly
  | incomingOnly
  deriving DecidableEq

def applyRule {α : Type} [DecidableEq α] (r : Rule) (b l i : Option α) :
    Option (Option α) :=
  match r with
  | .threeWay => threeWayVal b l i
  | .localOnly => some l
  | .incomingOnly => some i

theorem applyRule_localOnly {α : Type} [DecidableEq α] (b l i : Option α) :
    applyRule .localOnly b l i = some l := rfl

theorem applyRule_incomingOnly {α : Type} [DecidableEq α] (b l i : Option α) :
    applyRule .incomingOnly b l i = some i := rfl

/-- Exact model of multi-scope conflict accumulation for a key list `ks`:
    each key either resolves to `Except.ok v` or yields non-empty conflict paths
    `Except.error ps` (`[]` means conflict at `[k]`; `ps` lifts to `k :: p`). -/
def collectKeys {K V : Type} (step : K → Except (List (List K)) (Option V)) :
    List K → List (K × V) × List (List K)
  | [] => ([], [])
  | k :: ks =>
    let (rows, errs) := collectKeys step ks
    match step k with
    | .ok (some v) => ((k, v) :: rows, errs)
    | .ok none => (rows, errs)
    | .error [] => (rows, [k] :: errs)
    | .error subpaths => (rows, subpaths.map (k :: ·) ++ errs)

def finishKeys {K V : Type} (step : K → Except (List (List K)) (Option V)) (ks : List K) :
    Except (List (List K)) (List (K × V)) :=
  let (rows, errs) := collectKeys step ks
  if errs.isEmpty then .ok rows else .error errs

def conflictsOf {K V : Type} : Except (List (List K)) V → List (List K)
  | .ok _ => []
  | .error ps => ps

theorem collectKeys_errs_mem_iff {K V : Type}
    (step : K → Except (List (List K)) (Option V)) (ks : List K) (p : List K) :
    p ∈ (collectKeys step ks).2 ↔
      ∃ k ∈ ks,
        (step k = .error [] ∧ p = [k]) ∨
        (∃ subpaths, step k = .error subpaths ∧ subpaths ≠ [] ∧ ∃ sub ∈ subpaths, p = k :: sub) := by
  induction ks with
  | nil => simp [collectKeys]
  | cons k ks ih =>
    simp only [collectKeys]
    cases h : step k with
    | ok ov =>
      cases ov <;> simp [ih, h]
    | error sub =>
      cases sub with
      | nil =>
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨k', hk', hcase⟩)
          · exact ⟨k, Or.inl rfl, Or.inl ⟨h, rfl⟩⟩
          · exact ⟨k', Or.inr hk', hcase⟩
        · rintro ⟨k', (rfl | hk'), hcase⟩
          · rcases hcase with ⟨_, rfl⟩ | ⟨sp, hsp, hne, _⟩
            · exact Or.inl rfl
            · rw [h] at hsp; cases hsp; exact absurd rfl hne
          · exact Or.inr ⟨k', hk', hcase⟩
      | cons s ss =>
        simp only [List.mem_append, List.mem_map, ih]
        constructor
        · rintro (⟨sub, hsub, rfl⟩ | ⟨k', hk', hcase⟩)
          · exact ⟨k, List.mem_cons_self, Or.inr ⟨s :: ss, h, List.cons_ne_nil _ _, sub, hsub, rfl⟩⟩
          · exact ⟨k', List.mem_cons_of_mem _ hk', hcase⟩
        · rintro ⟨k', hk', hcase⟩
          rcases List.mem_cons.mp hk' with rfl | hk'
          · rcases hcase with ⟨hnil, _⟩ | ⟨sp, hsp, _, sub, hsub, rfl⟩
            · rw [h] at hnil; cases hnil
            · rw [h] at hsp; cases hsp; exact Or.inl ⟨sub, hsub, rfl⟩
          · exact Or.inr ⟨k', hk', hcase⟩

theorem collectKeys_errs_nonempty {K V : Type}
    (step : K → Except (List (List K)) (Option V)) (ks : List K) (p : List K)
    (hp : p ∈ (collectKeys step ks).2) : p ≠ [] := by
  rw [collectKeys_errs_mem_iff] at hp
  rcases hp with ⟨k, _, ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ <;> exact List.cons_ne_nil _ _

theorem finishKeys_ok_iff_no_conflicts {K V : Type}
    (step : K → Except (List (List K)) (Option V)) (ks : List K) :
    (∃ rows, finishKeys step ks = .ok rows) ↔ (collectKeys step ks).2 = [] := by
  unfold finishKeys
  cases h : collectKeys step ks with
  | mk rows errs =>
    cases errs <;> simp

theorem finishKeys_conflicts_eq {K V : Type}
    (step : K → Except (List (List K)) (Option V)) (ks : List K) :
    conflictsOf (finishKeys step ks) = (collectKeys step ks).2 := by
  unfold finishKeys conflictsOf
  cases h : collectKeys step ks with
  | mk rows errs =>
    cases errs <;> simp

/-- Soundness of merged key values when `finishKeys` succeeds: every `(k, v)` in
    the result satisfies `step k = .ok (some v)`. -/
theorem collectKeys_rows_sound {K V : Type}
    (step : K → Except (List (List K)) (Option V)) (ks : List K) (k : K) (v : V)
    (hm : (k, v) ∈ (collectKeys step ks).1) : k ∈ ks ∧ step k = .ok (some v) := by
  induction ks with
  | nil => simp [collectKeys] at hm
  | cons k' ks ih =>
    simp only [collectKeys] at hm
    cases h : step k' with
    | ok ov =>
      cases ov with
      | none =>
        simp only [h] at hm
        obtain ⟨hk, hs⟩ := ih hm
        exact ⟨List.mem_cons_of_mem _ hk, hs⟩
      | some v' =>
        simp only [h, List.mem_cons] at hm
        rcases hm with hEq | hm'
        · cases hEq; exact ⟨List.mem_cons_self, h⟩
        · obtain ⟨hk, hs⟩ := ih hm'
          exact ⟨List.mem_cons_of_mem _ hk, hs⟩
    | error sub =>
      cases sub <;> simp only [h] at hm
      · obtain ⟨hk, hs⟩ := ih hm; exact ⟨List.mem_cons_of_mem _ hk, hs⟩
      · obtain ⟨hk, hs⟩ := ih hm; exact ⟨List.mem_cons_of_mem _ hk, hs⟩

/-- Local-only rule never produces conflicts and preserves every `local` entry
    regardless of `base` or `incoming` mutations/deletions. -/
theorem finishKeys_localOnly_no_conflicts {K V : Type} [DecidableEq V]
    (base localMap incoming : K → Option V) (ks : List K) :
    let step := fun k => match applyRule .localOnly (base k) (localMap k) (incoming k) with
      | some v => Except.ok v
      | none => Except.error []
    conflictsOf (finishKeys step ks) = [] ∧
    (∀ k v, (k, v) ∈ (collectKeys step ks).1 ↔ k ∈ ks ∧ localMap k = some v) := by
  intro step
  have hstep : ∀ k, step k = Except.ok (localMap k) := fun k => rfl
  constructor
  · rw [finishKeys_conflicts_eq]
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [collectKeys, hstep]
      cases localMap k <;> exact ih
  · intro k v
    induction ks with
    | nil => simp [collectKeys]
    | cons k' ks ih =>
      simp only [collectKeys, hstep, List.mem_cons]
      cases hlk : localMap k' with
      | none =>
        simp only [ih]
        constructor
        · rintro ⟨hk, hv⟩; exact ⟨Or.inr hk, hv⟩
        · rintro ⟨rfl | hk, hv⟩
          · rw [hlk] at hv; cases hv
          · exact ⟨hk, hv⟩
      | some v' =>
        simp only [List.mem_cons, Prod.mk.injEq, ih]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hk, hv⟩)
          · exact ⟨Or.inl rfl, hlk⟩
          · exact ⟨Or.inr hk, hv⟩
        · rintro ⟨rfl | hk, hv⟩
          · rw [hlk] at hv; cases hv; exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨hk, hv⟩

/-- Exact correspondence between executable `GroupResult` strict mode (`mergeWith`)
    and report mode (`mergeReport` via `config[6]`). -/
def groupStrictOk {α : Type} : Stdlib.Access.GroupResult α → Option α
  | .built v => some v
  | _ => none

def groupReport {α : Type} : Stdlib.Access.GroupResult α → Option (Option α × List (List α))
  | .built v => some (some v, [])
  | .missing ps => some (none, ps)
  | .streamed _ => none

theorem groupResult_report_built_iff {α : Type} (r : Stdlib.Access.GroupResult α) (v : α) :
    groupReport r = some (some v, []) ↔ groupStrictOk r = some v := by
  cases r <;> simp [groupReport, groupStrictOk]

theorem groupResult_report_conflict_iff {α : Type} (r : Stdlib.Access.GroupResult α)
    (ps : List (List α)) :
    groupReport r = some (none, ps) ↔ r = .missing ps := by
  cases r <;> simp [groupReport]

end Merge
end Graphlang
