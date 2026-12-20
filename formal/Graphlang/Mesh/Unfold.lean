import Std.Data.HashMap
import Graphlang.Mesh.Step
import Graphlang.Mesh.Canon
import Graphlang.Mesh.Data

/-!
# Nodes unfolded on demand

An experiment, not what the instance runs.

Elsewhere a node is held as a whole tree (`FNode`). Here a node is a reference, and the
only thing done with a reference is to ask for its rows (`Nodes.rows`, which is `Source`
asked in a monad) or to make one from rows (`Nodes.ofRows`). The five rules are run over
that and nothing else (`steps`), so the evaluator does not know what stands behind a
reference:

- a whole tree, as before (`ofSource` at `Source.ofFNode`);
- a table in which a node is written once and referred to by its address (`Table`). Rows
  are kept as a set, so two references are equal exactly when the nodes are, and nothing
  is read until its rows are asked for;
- a definition (`defined`): a reference that names what answers for it and a state. Its
  rows are computed when asked. It may have no finite unfolding.

Over a `Source` with a `Builder`, whatever `steps` finds is a step of the one step relation
(`steps_sound`). That the table agrees with the kernel's evaluator on trees is checked on
the kernel's own examples below, not proved.

Left out: the kernel's hit events, and so coherence, budgets and linearity; `steps` gives
the nodes reached and not how.

A definition is identified by its name and state, so two definitions of the same rows are
different references. That they are the same node is not decided; it is claimed with
evidence that is checked (`checkSame`). The evidence is a node, and a hit takes it
(`steps_given`).
-/

namespace Graphlang.Mesh.Unfold

open Source

/-- What an evaluator may do with a reference. -/
structure Nodes (m : Type → Type) (A : Type) where
  rows : A → m (List (A × A))
  ofRows : List (A × A) → m A

section Eval

variable {m : Type → Type} [Monad m] {A : Type}

/-- Gather what `f` finds for each. -/
def each {α β : Type} (f : α → m (List β)) : List α → m (List β)
  | [] => pure []
  | a :: as => do
    let x ← f a
    let xs ← each f as
    pure (x ++ xs)

/-- Hit and id at a scope. `same` says when a key is what was asked for. -/
def top (N : Nodes m A) (same : A → A → Bool) (zero env x : A) : m (List A) := do
  let rs ← N.rows env
  pure (rs.flatMap fun p =>
    (if same p.2 x then [p.1] else []) ++ (if same p.1 zero && same p.2 zero then [x] else []))

/-- Chain at a scope, with `sub` for the two steps inside it. -/
def chain (N : Nodes m A) (sub : A → A → m (List A)) (env x : A) : m (List A) := do
  let rs ← N.rows env
  each (fun p => do
    let vs ← sub p.2 x
    each (fun v => sub p.1 v) vs) rs

/-- A step at what is asked, or in one of its rows, at most `depth` rows down. Only the
rows looked into are asked for. -/
def descend (N : Nodes m A) (stepEnv : A → A → m (List A)) (env : A) : Nat → A → m (List A)
  | 0, x => stepEnv env x
  | depth + 1, x => do
    let here ← stepEnv env x
    let rows ← N.rows x
    let below ← each (fun (p, k) => do
      let ls ← descend N stepEnv env depth p.1
      let lefts ← each (fun l' => do
        let n ← N.ofRows (rows.set k (l', p.2))
        pure [n]) ls
      let rs ← descend N stepEnv env depth p.2
      let rights ← each (fun r' => do
        let n ← N.ofRows (rows.set k (p.1, r'))
        pure [n]) rs
      pure (lefts ++ rights)) rows.zipIdx
    pure (here ++ below)

/-- Every node one step away, with chains nested at most `d` deep. -/
def steps (N : Nodes m A) (same : A → A → Bool) (zero : A) (depth : Nat) :
    Nat → A → A → m (List A)
  | 0, env, x => descend N (top N same zero) env depth x
  | d + 1, env, x =>
    descend N (fun e y => do
      let a ← top N same zero e y
      let b ← chain N (steps N same zero depth d) e y
      pure (a ++ b)) env depth x

/-- The nodes reached from which there is no step, within `fuel` steps. -/
def values [BEq A] (N : Nodes m A) (same : A → A → Bool) (zero : A) (depth d : Nat) (env : A) :
    Nat → A → m (List A)
  | 0, x => pure [x]
  | fuel + 1, x => do
    let next ← steps N same zero depth d env x
    if next.isEmpty then pure [x]
    else do
      let found ← each (values N same zero depth d env fuel) next
      pure found.eraseDups

end Eval

/-! ## Over a source, it is the step relation

`StepBy` is the five rules with the comparison in hit and id left open. With equality it is
the one step relation (`StepBy.step`). -/

section Sound

variable {A : Type}

inductive StepBy (S : Source A) (b : Builder S) (same : A → A → Prop) : A → A → A → Prop where
  | hit {env x key out : A} : (out, key) ∈ S.rows env → same key x → StepBy S b same env x out
  | id {env x l r : A} : (l, r) ∈ S.rows env → same l b.zero → same r b.zero →
      StepBy S b same env x x
  | chain {env head proj x v out : A} : (head, proj) ∈ S.rows env →
      StepBy S b same proj x v → StepBy S b same head v out → StepBy S b same env x out
  | rowLeft {env body l r l' : A} (k : Nat) : (S.rows body)[k]? = some (l, r) →
      StepBy S b same env l l' →
      StepBy S b same env body (b.ofRows ((S.rows body).set k (l', r)))
  | rowRight {env body l r r' : A} (k : Nat) : (S.rows body)[k]? = some (l, r) →
      StepBy S b same env r r' →
      StepBy S b same env body (b.ofRows ((S.rows body).set k (l, r')))

theorem StepBy.step {S : Source A} {b : Builder S} {env x out : A}
    (s : StepBy S b Eq env x out) : Step S b env x out := by
  induction s with
  | hit h e => subst e; exact .hit h
  | id h e₁ e₂ => subst e₁; subst e₂; exact .id h
  | chain h _ _ ih₁ ih₂ => exact .chain h ih₁ ih₂
  | rowLeft k h _ ih => exact .rowLeft k h ih
  | rowRight k h _ ih => exact .rowRight k h ih

/-- A weaker comparison allows every step a stronger one does. -/
theorem StepBy.mono {S : Source A} {b : Builder S} {same same' : A → A → Prop}
    (hs : ∀ a c, same a c → same' a c) {env x out : A} (s : StepBy S b same env x out) :
    StepBy S b same' env x out := by
  induction s with
  | hit h e => exact .hit h (hs _ _ e)
  | id h e₁ e₂ => exact .id h (hs _ _ e₁) (hs _ _ e₂)
  | chain h _ _ ih₁ ih₂ => exact .chain h ih₁ ih₂
  | rowLeft k h _ ih => exact .rowLeft k h ih
  | rowRight k h _ ih => exact .rowRight k h ih

/-- A source that can build, asked directly. -/
def ofSource (S : Source A) (b : Builder S) : Nodes Id A := ⟨S.rows, b.ofRows⟩

theorem each_id {α β : Type} (f : α → Id (List β)) :
    ∀ l : List α, Id.run (each f l) = l.flatMap fun a => Id.run (f a)
  | [] => rfl
  | a :: as => by
    have ih := each_id f as
    show Id.run (f a) ++ Id.run (each f as) = _
    rw [ih, List.flatMap_cons]

theorem mem_each {α β : Type} {f : α → Id (List β)} {l : List α} {y : β} :
    y ∈ Id.run (each f l) ↔ ∃ a ∈ l, y ∈ Id.run (f a) := by
  rw [each_id, List.mem_flatMap]

variable {S : Source A} {b : Builder S} {same : A → A → Bool}

local notation "By" same => fun a c => same a c = true

theorem top_sound {env x out : A} (h : out ∈ Id.run (top (ofSource S b) same b.zero env x)) :
    StepBy S b (By same) env x out := by
  have h' : out ∈ (S.rows env).flatMap fun p =>
      (if same p.2 x then [p.1] else []) ++
        (if same p.1 b.zero && same p.2 b.zero then [x] else []) := h
  obtain ⟨⟨l, r⟩, hp, ho⟩ := List.mem_flatMap.1 h'
  rcases List.mem_append.1 ho with ho | ho
  · by_cases hx : same r x = true
    · simp only [hx, ite_true, List.mem_singleton] at ho
      subst ho
      exact .hit hp hx
    · simp [hx] at ho
  · by_cases hz : (same l b.zero && same r b.zero) = true
    · simp only [hz, ite_true, List.mem_singleton] at ho
      subst ho
      have hz' := Bool.and_eq_true_iff.1 hz
      exact .id hp hz'.1 hz'.2
    · simp [hz] at ho

theorem descend_sound {stepEnv : A → A → Id (List A)} {env : A}
    (hEnv : ∀ y out, out ∈ Id.run (stepEnv env y) → StepBy S b (By same) env y out) :
    ∀ (depth : Nat) (x out : A),
      out ∈ Id.run (descend (ofSource S b) stepEnv env depth x) → StepBy S b (By same) env x out
  | 0, x, out, h => hEnv x out h
  | depth + 1, x, out, h => by
    have h' : out ∈ Id.run (stepEnv env x) ++
        Id.run (each (fun (pk : (A × A) × Nat) =>
          (do
            let ls ← descend (ofSource S b) stepEnv env depth pk.1.1
            let lefts ← each (fun l' => (pure [b.ofRows ((S.rows x).set pk.2 (l', pk.1.2))] : Id _)) ls
            let rs ← descend (ofSource S b) stepEnv env depth pk.1.2
            let rights ← each (fun r' => (pure [b.ofRows ((S.rows x).set pk.2 (pk.1.1, r'))] : Id _)) rs
            pure (lefts ++ rights) : Id (List A))) (S.rows x).zipIdx) := h
    rcases List.mem_append.1 h' with h' | h'
    · exact hEnv x out h'
    · obtain ⟨⟨⟨l, r⟩, k⟩, hk, ho⟩ := mem_each.1 h'
      have hrow : (S.rows x)[k]? = some (l, r) := List.mem_zipIdx_iff_getElem?.1 hk
      have ho' : out ∈
          Id.run (each (fun l' => (pure [b.ofRows ((S.rows x).set k (l', r))] : Id _))
            (Id.run (descend (ofSource S b) stepEnv env depth l))) ++
          Id.run (each (fun r' => (pure [b.ofRows ((S.rows x).set k (l, r'))] : Id _))
            (Id.run (descend (ofSource S b) stepEnv env depth r))) := ho
      rcases List.mem_append.1 ho' with ho' | ho'
      · obtain ⟨l', hl, e⟩ := mem_each.1 ho'
        have e' : out = b.ofRows ((S.rows x).set k (l', r)) := List.mem_singleton.1 e
        subst e'
        exact .rowLeft k hrow (descend_sound hEnv depth l l' hl)
      · obtain ⟨r', hr, e⟩ := mem_each.1 ho'
        have e' : out = b.ofRows ((S.rows x).set k (l, r')) := List.mem_singleton.1 e
        subst e'
        exact .rowRight k hrow (descend_sound hEnv depth r r' hr)

theorem chain_sound {sub : A → A → Id (List A)}
    (hSub : ∀ e y out, out ∈ Id.run (sub e y) → StepBy S b (By same) e y out) {env x out : A}
    (h : out ∈ Id.run (chain (ofSource S b) sub env x)) : StepBy S b (By same) env x out := by
  have h' : out ∈ Id.run (each (fun (p : A × A) =>
      (do
        let vs ← sub p.2 x
        each (fun v => sub p.1 v) vs : Id (List A))) (S.rows env)) := h
  obtain ⟨⟨head, proj⟩, hp, ho⟩ := mem_each.1 h'
  have ho' : out ∈ Id.run (each (fun v => sub head v) (Id.run (sub proj x))) := ho
  obtain ⟨v, hv, hout⟩ := mem_each.1 ho'
  exact .chain hp (hSub _ _ _ hv) (hSub _ _ _ hout)

/-- Whatever is found is a step by the comparison given. -/
theorem steps_by (depth : Nat) : ∀ (d : Nat) (env x out : A),
    out ∈ Id.run (steps (ofSource S b) same b.zero depth d env x) →
      StepBy S b (By same) env x out
  | 0, env, x, out, h => descend_sound (fun _ _ => top_sound) depth x out h
  | d + 1, env, x, out, h => by
    refine descend_sound (stepEnv := fun e y => do
      let a ← top (ofSource S b) same b.zero e y
      let c ← chain (ofSource S b) (steps (ofSource S b) same b.zero depth d) e y
      pure (a ++ c)) (fun y o ho => ?_) depth x out h
    have ho' : o ∈ Id.run (top (ofSource S b) same b.zero env y) ++
        Id.run (chain (ofSource S b) (steps (ofSource S b) same b.zero depth d) env y) := ho
    rcases List.mem_append.1 ho' with ho' | ho'
    · exact top_sound ho'
    · exact chain_sound (fun e y o => steps_by depth d e y o) ho'

/-- Comparing references, whatever is found is a step of the one step relation. -/
theorem steps_sound [DecidableEq A] (depth d : Nat) (env x out : A)
    (h : out ∈ Id.run (steps (ofSource S b) (· == ·) b.zero depth d env x)) :
    Step S b env x out :=
  ((steps_by depth d env x out h).mono fun _ _ e => beq_iff_eq.1 e).step

end Sound

/-! ## Equal by a proof

References are compared as references, so two that stand for the same node can differ: two
definitions of the same rows, or a definition and a table entry. Nothing here decides
whether they are the same. Instead the claim is made with its evidence: a list of pairs
said to be equal, in which the rows of each pair match up to the pairs listed. Checking
that is finite even when the nodes are not, and a list that passes is a bisimulation, the
kernel's equality (`checkSame_sound`). -/

section Same

variable {A : Type} [DecidableEq A]

def related (pairs : List (A × A)) (a b : A) : Bool := a == b || pairs.contains (a, b)

/-- Every row on one side has a row on the other that it is related to. -/
def covered (pairs : List (A × A)) (ra rb : List (A × A)) : Bool :=
  ra.all fun p => rb.any fun q => related pairs p.1 q.1 && related pairs p.2 q.2

/-- Whether the pairs are evidence for themselves. -/
def checkSame (S : Source A) (pairs : List (A × A)) : Bool :=
  pairs.all fun ab =>
    covered pairs (S.rows ab.1) (S.rows ab.2) &&
      (S.rows ab.2).all fun q => (S.rows ab.1).any fun p =>
        related pairs p.1 q.1 && related pairs p.2 q.2

/-- Pairs that pass are equal as the kernel means it. -/
theorem checkSame_sound {S : Source A} {pairs : List (A × A)} (h : checkSame S pairs = true)
    {a b : A} (hab : (a, b) ∈ pairs) : Fos.Core.Bisim S.coalgebra a b := by
  refine ⟨fun a b => related pairs a b = true, ?_, by simp [related, hab]⟩
  intro (a : A) (b : A) hr
  have hr' : a = b ∨ (a, b) ∈ pairs := by
    simpa only [related, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using hr
  rcases hr' with rfl | hm
  · have self : ∀ x : A, related pairs x x = true := fun x => by
      show (x == x || pairs.contains (x, x)) = true
      rw [beq_self_eq_true, Bool.true_or]
    exact ⟨fun l r hl => ⟨l, r, hl, self l, self r⟩, fun l r hl => ⟨l, r, hl, self l, self r⟩⟩
  · have hp := List.all_eq_true.1 h (a, b) hm
    simp only [covered, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hp
    obtain ⟨h1, h2⟩ := hp
    constructor
    · intro l r hl
      obtain ⟨q, hq, e1, e2⟩ := h1 (l, r) hl
      exact ⟨q.1, q.2, hq, e1, e2⟩
    · intro l r hl
      obtain ⟨p, hp, e1, e2⟩ := h2 (l, r) hl
      exact ⟨p.1, p.2, hp, e1, e2⟩

/-! ### The evidence is a node, and a hit takes it

The pairs are the rows of a node, so evidence is kept, sent and held like anything else.
Given such a node, a key is what was asked for when the two are the same reference or a
pair of the evidence. Every hit then matched a key equal to what was asked
(`steps_given`). -/

/-- The pairs of an evidence node, if they pass. -/
def evidence (S : Source A) (ev : A) : Option (List (A × A)) :=
  if checkSame S (S.rows ev) then some (S.rows ev) else none

theorem related_bisim {S : Source A} {ev : A} {pairs : List (A × A)}
    (h : evidence S ev = some pairs) {a c : A} (hr : related pairs a c = true) :
    Fos.Core.Bisim S.coalgebra a c := by
  unfold evidence at h
  split at h
  · rename_i hc
    cases h
    have hr' : a = c ∨ (a, c) ∈ S.rows ev := by
      simpa only [related, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using hr
    rcases hr' with rfl | hm
    · exact Fos.Core.bisim_refl _ _
    · exact checkSame_sound hc hm
  · cases h

/-- With evidence, whatever is found is a step in which each key hit is equal, as the
kernel means it, to what was asked. -/
theorem steps_given {S : Source A} {b : Builder S} {ev : A} {pairs : List (A × A)}
    (h : evidence S ev = some pairs) (depth d : Nat) (env x out : A)
    (hs : out ∈ Id.run (steps (ofSource S b) (related pairs) b.zero depth d env x)) :
    StepBy S b (Fos.Core.Bisim S.coalgebra) env x out :=
  (steps_by depth d env x out hs).mono fun _ _ e => related_bisim h e

end Same

/-! ## A table of shared nodes, and definitions

A reference is a number. An even one is an address in the table. An odd one is a
definition: the name of what answers for it, and a state. -/

open Fos.Core.Finite

def held (address : Nat) : Nat := 2 * address

def defined (name state : Nat) : Nat := 2 * encodePair name state + 1

/-- What answers for definitions: the rows at a name and state. -/
abbrev Definitions := Nat → Nat → List (Nat × Nat)

/-- Each node once, by address. The first is the node with no rows. -/
structure Table where
  nodes : Array (List (Nat × Nat)) := #[[]]
  address : Std.HashMap (List (Nat × Nat)) Nat := Std.HashMap.ofList [([], 0)]

namespace Table

/-- The rows at a reference. -/
def rows (defs : Definitions) (t : Table) (ref : Nat) : List (Nat × Nat) :=
  if ref % 2 == 0 then t.nodes.getD (ref / 2) []
  else
    let (name, state) := decodePair (ref / 2)
    defs name state

/-- The reference to a node with these rows. Rows are kept as a set, so the same node is
the same reference however its rows were written. -/
def intern (rs : List (Nat × Nat)) : StateM Table Nat := do
  let rs := Rows.canon Rows.pairOrder rs
  let t ← get
  match t.address[rs]? with
  | some a => pure (held a)
  | none =>
    let a := t.nodes.size
    set ({ nodes := t.nodes.push rs, address := t.address.insert rs a } : Table)
    pure (held a)

def asNodes (defs : Definitions) : Nodes (StateM Table) Nat :=
  ⟨fun ref => do return rows defs (← get) ref, intern⟩

mutual
  /-- Write a tree into the table. What is in it twice is written once. -/
  def put : FNode → StateM Table Nat
    | .mk rl => do intern (← putRows rl)
  def putRows : FRowList → StateM Table (List (Nat × Nat))
    | .nil => pure []
    | .cons l r rest => do
      let a ← put l
      let c ← put r
      return (a, c) :: (← putRows rest)
end

/-- The tree at a reference, as far down as `fuel` reaches. -/
def tree (defs : Definitions) (t : Table) : Nat → Nat → FNode
  | 0, _ => fZero
  | fuel + 1, ref =>
    ofFRows ((rows defs t ref).map fun (l, r) => (tree defs t fuel l, tree defs t fuel r))

/-- A cyclic table as a definition: the rows of a state are its rows there, each a state
of the same definition. This is the form of a definition that can be written down. -/
def ofGraph (name : Nat) (g : List (Nat × List (Nat × Nat))) (state : Nat) : List (Nat × Nat) :=
  ((g.lookup state).getD []).map fun (l, r) => (defined name l, defined name r)

end Table

/-! ## Checked against the kernel

The kernel's three programs that read one slot four times (`ws1`, `ws2`, `ws3`): the nodes
one step away, found over the table and written back as trees, are the ones the kernel's
evaluator finds on trees. -/

section Checks

def noDefs : Definitions := fun _ _ => []

mutual
  def size : FNode → Nat
    | .mk rl => sizeRows rl + 1
  def sizeRows : FRowList → Nat
    | .nil => 0
    | .cons l r rest => size l + size r + sizeRows rest
end

/-- The trees one step from `x` under `env`, found over the table. -/
def viaTable (d : Nat) (env x : FNode) : List FNode :=
  let run : StateM Table (List Nat) := do
    let e ← Table.put env
    let a ← Table.put x
    steps (Table.asNodes noDefs) (· == ·) (held 0) (size x) d e a
  let (found, t) := run {}
  found.map fun ref => Canon.canon (Table.tree noDefs t (size env + size x + 1) ref)

/-- The same by the kernel's evaluator. -/
def viaKernel (d : Nat) (env x : FNode) : List FNode :=
  (evalStepData d [] [] env x).map fun w => Canon.canon w.1

def sameSet (a b : List FNode) : Bool := a.all b.contains && b.all a.contains

#guard sameSet (viaTable 1 ws1 prog1) (viaKernel 1 ws1 prog1)
#guard sameSet (viaTable 1 ws2 prog2) (viaKernel 1 ws2 prog2)
#guard sameSet (viaTable 1 ws3 prog3) (viaKernel 1 ws3 prog3)
#guard sameSet (viaTable 1 authEnv authReq) (viaKernel 1 authEnv authReq)
#guard !(viaTable 1 ws1 prog1).isEmpty

-- A text of 20,000 characters is 20,000 rows over a few hundred shared nodes.
#guard
  let (_, t) := (Table.put (Data.encStr (String.ofList (List.replicate 20000 'a')))) {}
  t.nodes.size < 20100

/-! ### A node with no finite unfolding

`omega` has one row, `(one, omega)`. It is two entries of a table, and a reference. -/

def omegaTable : List (Nat × List (Nat × Nat)) := [(1, [(0, 0)]), (2, [(1, 2)])]

def omegaDefs : Definitions := fun name state =>
  if name == 0 then Table.ofGraph 0 omegaTable state else []

def omega : Nat := defined 0 2

-- Its rows are `(one, omega)`: itself, not a copy.
#guard Table.rows omegaDefs {} omega = [(defined 0 1, omega)]

-- A scope that answers `omega` when asked for the empty node. A node holding the empty
-- node beside `omega` steps to one holding `omega` twice, and `omega` is never unfolded
-- past the two rows down that were asked for.
#guard
  let run : StateM Table (Nat × Nat × List Nat) := do
    let env ← Table.intern [(omega, held 0)]
    let x ← Table.intern [(held 0, omega)]
    let want ← Table.intern [(omega, omega)]
    return (x, want, ← steps (Table.asNodes omegaDefs) (· == ·) (held 0) 2 0 env x)
  let ((_, want, found), _) := run {}
  found.contains want

/-- A definition given by a function: state `n` has one row, to state `n + 1`. A walk of
any length stays inside it, and nothing is written to the table. -/
def countDefs : Definitions := fun name state =>
  if name == 0 then [(defined 0 (state + 1), held 0)] else []

#guard
  let walk := (List.range 1000).foldl
    (fun ref _ => ((Table.rows countDefs {} ref).head?.map (·.1)).getD ref) (defined 0 0)
  walk = defined 0 1000

/-! ### Two definitions of one node

`omega` again, written with its row unrolled once: state 3 has the row `(one, 4)` and
state 4 the row `(one, 3)`. The references differ and the node is the same; the evidence
is three pairs. A claim that `omega` is the empty node has no evidence. -/

def twoDefs : Definitions := fun name state =>
  if name == 0 then Table.ofGraph 0 omegaTable state
  else if name == 1 then Table.ofGraph 1 [(1, [(0, 0)]), (3, [(1, 4)]), (4, [(1, 3)])] state
  else []

def twoSource : Source Nat := ⟨Table.rows twoDefs {}⟩

#guard omega != defined 1 3
#guard checkSame twoSource
  [(omega, defined 1 3), (omega, defined 1 4), (defined 0 1, defined 1 1), (defined 0 0, defined 1 0)]
#guard !checkSame twoSource [(omega, held 0)]
#guard !checkSame twoSource [(omega, defined 1 3)]

/-! ### A hit by evidence

A scope answers under the unrolled `omega`. Asked for the other `omega` it has nothing,
until it is given the evidence, which is a node in the table. -/

def givenEvidence (withEvidence : Bool) : Bool :=
  let run : StateM Table Bool := do
    let answer ← Table.intern [(held 0, held 0)]
    let env ← Table.intern [(answer, defined 1 3)]
    let ev ← Table.intern
      [(omega, defined 1 3), (omega, defined 1 4), (defined 0 1, defined 1 1), (defined 0 0, defined 1 0)]
    let t ← get
    -- Evidence is read with the key first: a row `(asked, key)` says the key is `asked`.
    let pairs := ((evidence ⟨Table.rows twoDefs t⟩ ev).getD []).map fun p => (p.2, p.1)
    let same := if withEvidence then related pairs else (· == ·)
    return (← steps (Table.asNodes twoDefs) same (held 0) 0 0 env omega).contains answer
  (run {}).1

#guard givenEvidence true
#guard !givenEvidence false

end Checks

end Graphlang.Mesh.Unfold
