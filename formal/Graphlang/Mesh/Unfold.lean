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
different references. Whether two nodes are equal is not decided by comparing what they
unfold to. As in the kernel, an equation is a claim, and it holds in a scope by a proof
that is checked ("Claims and their proofs").
-/

namespace Graphlang.Mesh.Unfold

open Source

/-- What an evaluator may do with a reference. -/
structure Nodes (m : Type → Type) (A : Type) where
  rows : A → m (List (A × A))
  ofRows : List (A × A) → m A

section Eval

variable {m : Type → Type} [Monad m] {A : Type} [BEq A]

/-- Gather what `f` finds for each. -/
def each {α β : Type} (f : α → m (List β)) : List α → m (List β)
  | [] => pure []
  | a :: as => do
    let x ← f a
    let xs ← each f as
    pure (x ++ xs)

/-- Hit and id at a scope. -/
def top (N : Nodes m A) (zero env x : A) : m (List A) := do
  let rs ← N.rows env
  pure (rs.flatMap fun p =>
    (if p.2 == x then [p.1] else []) ++ (if p.1 == zero && p.2 == zero then [x] else []))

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
def steps (N : Nodes m A) (zero : A) (depth : Nat) : Nat → A → A → m (List A)
  | 0, env, x => descend N (top N zero) env depth x
  | d + 1, env, x =>
    descend N (fun e y => do
      let a ← top N zero e y
      let b ← chain N (steps N zero depth d) e y
      pure (a ++ b)) env depth x

/-- The nodes reached from which there is no step, within `fuel` steps. -/
def values (N : Nodes m A) (zero : A) (depth d : Nat) (env : A) : Nat → A → m (List A)
  | 0, x => pure [x]
  | fuel + 1, x => do
    let next ← steps N zero depth d env x
    if next.isEmpty then pure [x]
    else do
      let found ← each (values N zero depth d env fuel) next
      pure found.eraseDups

end Eval

/-! ## Over a source, it is the one step relation -/

section Sound

variable {A : Type} [DecidableEq A]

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

variable {S : Source A} {b : Builder S}

theorem top_sound {env x out : A} (h : out ∈ Id.run (top (ofSource S b) b.zero env x)) :
    Step S b env x out := by
  have h' : out ∈ (S.rows env).flatMap fun p =>
      (if p.2 == x then [p.1] else []) ++
        (if p.1 == b.zero && p.2 == b.zero then [x] else []) := h
  obtain ⟨⟨l, r⟩, hp, ho⟩ := List.mem_flatMap.1 h'
  rcases List.mem_append.1 ho with ho | ho
  · by_cases hx : r = x
    · subst hx
      simp at ho
      subst ho
      exact .hit hp
    · simp [hx] at ho
  · by_cases hz : l = b.zero ∧ r = b.zero
    · obtain ⟨rfl, rfl⟩ := hz
      simp at ho
      subst ho
      exact .id hp
    · have : (l == b.zero && r == b.zero) = false := by
        simpa [Bool.and_eq_false_iff] using fun e => (not_and.1 hz e)
      simp [this] at ho

omit [DecidableEq A] in
theorem descend_sound {stepEnv : A → A → Id (List A)} {env : A}
    (hEnv : ∀ y out, out ∈ Id.run (stepEnv env y) → Step S b env y out) :
    ∀ (depth : Nat) (x out : A),
      out ∈ Id.run (descend (ofSource S b) stepEnv env depth x) → Step S b env x out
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

omit [DecidableEq A] in
theorem chain_sound {sub : A → A → Id (List A)}
    (hSub : ∀ e y out, out ∈ Id.run (sub e y) → Step S b e y out) {env x out : A}
    (h : out ∈ Id.run (chain (ofSource S b) sub env x)) : Step S b env x out := by
  have h' : out ∈ Id.run (each (fun (p : A × A) =>
      (do
        let vs ← sub p.2 x
        each (fun v => sub p.1 v) vs : Id (List A))) (S.rows env)) := h
  obtain ⟨⟨head, proj⟩, hp, ho⟩ := mem_each.1 h'
  have ho' : out ∈ Id.run (each (fun v => sub head v) (Id.run (sub proj x))) := ho
  obtain ⟨v, hv, hout⟩ := mem_each.1 ho'
  exact .chain hp (hSub _ _ _ hv) (hSub _ _ _ hout)

/-- Whatever is found is a step. -/
theorem steps_sound (depth : Nat) : ∀ (d : Nat) (env x out : A),
    out ∈ Id.run (steps (ofSource S b) b.zero depth d env x) → Step S b env x out
  | 0, env, x, out, h => descend_sound (fun _ _ => top_sound) depth x out h
  | d + 1, env, x, out, h => by
    refine descend_sound (stepEnv := fun e y => do
      let a ← top (ofSource S b) b.zero e y
      let c ← chain (ofSource S b) (steps (ofSource S b) b.zero depth d) e y
      pure (a ++ c)) (fun y o ho => ?_) depth x out h
    have ho' : o ∈ Id.run (top (ofSource S b) b.zero env y) ++
        Id.run (chain (ofSource S b) (steps (ofSource S b) b.zero depth d) env y) := ho
    rcases List.mem_append.1 ho' with ho' | ho'
    · exact top_sound ho'
    · exact chain_sound (fun e y o => steps_sound depth d e y o) ho'

end Sound

/-! ## Claims and their proofs

This is the kernel's `Certificate`, over references. A row `(out, inp)` of a claim says
that `inp` reaches `out` by steps in a scope: the right implies the left. An equation
between `a` and `b` is the claim with the rows `(b, a)` and `(a, b)`.

A proof gives a path for each row of the claim. A path is the node the kernel's
`Certificate.encode` makes: no rows when there is nothing left to do, and otherwise one
row, the node stepped to and the rest of the path. Checking replays it: each node named
must be one step from the last. Nothing is searched for and nothing is unfolded that the
steps do not ask for. A path that replays is a chain of steps (`replay_sound`); that a
proof which passes has such a path for every row of the claim is checked by example only. -/

section Certificate

variable {m : Type → Type} [Monad m] {A : Type} [BEq A]

/-- Whether `path` leads from `a` to `c` by steps in `env`. -/
def replay (N : Nodes m A) (zero : A) (depth d : Nat) (env : A) : Nat → A → A → A → m Bool
  | 0, _, _, _ => pure false
  | fuel + 1, a, c, path => do
    let rows ← N.rows path
    match rows with
    | [] => pure (a == c)
    | [(mid, rest)] => do
      let next ← steps N zero depth d env a
      if next.contains mid then replay N zero depth d env fuel mid c rest else pure false
    | _ => pure false

/-- Whether `paths` has, for each row `(out, inp)` of the claim, a path from `inp` to
`out`. Its rows are `(row, path)`, where `row` is the node with the one row claimed. -/
def proves (N : Nodes m A) (zero : A) (depth d fuel : Nat) (env claim paths : A) : m Bool := do
  let wanted ← N.rows claim
  let given ← N.rows paths
  let found ← each (fun (goal : A × A) => do
    let tried ← each (fun (entry : A × A) => do
      let row ← N.rows entry.1
      if row == [goal] then
        return [← replay N zero depth d env fuel goal.2 goal.1 entry.2]
      else return []) given
    return [tried.contains true]) wanted
  return found.all id

end Certificate

section CertificateSound

variable {A : Type} [DecidableEq A] {S : Source A} {b : Builder S}

/-- Reached by steps. -/
inductive Reach (S : Source A) (b : Builder S) (env : A) : A → A → Prop where
  | refl (a : A) : Reach S b env a a
  | step {a mid c : A} : Step S b env a mid → Reach S b env mid c → Reach S b env a c

theorem replay_sound (depth d : Nat) (env : A) : ∀ (fuel : Nat) (a c path : A),
    Id.run (replay (ofSource S b) b.zero depth d env fuel a c path) = true → Reach S b env a c
  | 0, _, _, _, h => by cases h
  | fuel + 1, a, c, path, h => by
    have e : Id.run (replay (ofSource S b) b.zero depth d env (fuel + 1) a c path) =
        (match S.rows path with
        | [] => a == c
        | [(mid, rest)] =>
          if (Id.run (steps (ofSource S b) b.zero depth d env a)).contains mid then
            Id.run (replay (ofSource S b) b.zero depth d env fuel mid c rest)
          else false
        | _ => false) := by
      show Id.run (match S.rows path with
        | [] => (pure (a == c) : Id Bool)
        | [(mid, rest)] => (do
          let next ← steps (ofSource S b) b.zero depth d env a
          if next.contains mid then replay (ofSource S b) b.zero depth d env fuel mid c rest
          else pure false : Id Bool)
        | _ => pure false) = _
      split <;> rfl
    have h' := e ▸ h
    split at h'
    · rw [beq_iff_eq.1 h']
      exact .refl _
    · split at h'
      · rename_i hmid
        exact .step (steps_sound depth d env a _ (List.contains_iff_mem.1 hmid))
          (replay_sound depth d env fuel _ c _ h')
      · cases h'
    · cases h'

end CertificateSound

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
    steps (Table.asNodes noDefs) (held 0) (size x) d e a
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
    return (x, want, ← steps (Table.asNodes omegaDefs) (held 0) 2 0 env x)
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
state 4 the row `(one, 3)`. The references differ. -/

def twoDefs : Definitions := fun name state =>
  if name == 0 then Table.ofGraph 0 omegaTable state
  else if name == 1 then Table.ofGraph 1 [(1, [(0, 0)]), (3, [(1, 4)]), (4, [(1, 3)])] state
  else []

#guard omega != defined 1 3

/-! ### An equation and its proof

The scope says that the two `omega`s step to each other. The equation between them is the
claim with both rows. The proof has a path for each; with one path missing it does not
pass, and neither does a path through a node that is not a step away. -/

#guard
  let other := defined 1 3
  let run : StateM Table (Bool × Bool × Bool) := do
    let N := Table.asNodes twoDefs
    let scope ← Table.intern [(other, omega), (omega, other)]
    let claim ← Table.intern [(other, omega), (omega, other)]
    let forward ← Table.intern [(other, omega)]
    let back ← Table.intern [(omega, other)]
    let toOther ← Table.intern [(other, held 0)]
    let toOmega ← Table.intern [(omega, held 0)]
    let proof ← Table.intern [(forward, toOther), (back, toOmega)]
    let half ← Table.intern [(forward, toOther)]
    let wrong ← Table.intern [(forward, toOmega), (back, toOmega)]
    return (← proves N (held 0) 0 0 4 scope claim proof,
      ← proves N (held 0) 0 0 4 scope claim half,
      ← proves N (held 0) 0 0 4 scope claim wrong)
  (run {}).1 == (true, false, false)

end Checks

end Graphlang.Mesh.Unfold
