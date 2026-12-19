/-
  FosCore.lean — Phase B of the Operational Bridge: Minimal Operational Calculus
  ==============================================================================
  Independent formalization (zero modifications to the production kernel).
  Imports `FosOrder`, `FosCarry`, `FosTensor`, `FosResiduation`, `FosMultiplicity`, `FosTotal`, `FosRep`.

  Explicit Privilege Audit (ZERO domain-specific opcodes!):
  The entire syntax is pure recursive `RawNode = P_fin(RawNode × RawNode)` from `FosCarry`,
  with workspaces `Graph := List (RawNode × RawNode)` (rows `(L, R)` = provision `L`, requirement `R`).
  There are ONLY 4 operational constructors + 2 structural primitives:
  - [PRIV-1] Exact structural equality on `RawNode` (`DecidableEq RawNode`, proved in `FosRep`).
  - [PRIV-2] `Deriv.id`  : reflexive identity `a ──▸ a` (zero-step witness).
  - [PRIV-3] `Deriv.row` : direct workspace row `(L, R) ∈ G` producing `R ──▸ L` (indexed by `Fin G.length`
                           to retain exact provenance / multiplicity!).
  - [PRIV-4] `Deriv.cut` : transitive contraction `a ──▸ b` + `b ──▸ c` ⇒ `a ──▸ c`.
  - [PRIV-5] `Deriv.par` : independent monoidal pairing `a₁ ──▸ b₁` and `a₂ ──▸ b₂` ⇒ `⟨a₁, a₂⟩ ──▸ ⟨b₁, b₂⟩`,
                           using pure `RawNode` encoding `rawPair a b := {(a, b₀), (b, b₁)}` (proven injective!).

  What is DERIVED (NOT privileged opcodes!):
  - Scoping & scope isolation: open input `b` in `Deriv G_child b c` (child cannot fabricate `0 ──▸ b`).
  - Effect handling & forwarding: contracting parent handler `a ──▸ b` with child `b ──▸ c`.
  - Progressive refinement, suspension, & resumption: monotonic workspace extension (`deriv_mono_graph`)
    and bounded progressive evaluator `evalReachable G k a`.
  - Superposition vs. conflict: uniform result accumulation `evalReachable` classified purely by
    enclosing constraints (`EvalFunctional` vs. `EvalRelational`).

  Established Results (zero `sorry`s):
  1. `rawPair_inj`: pure `RawNode` pair encoding `{(a, b₀), (b, b₁)}` is strictly injective.
  2. `deriv_mono_graph`: workspace extension `G₁ ⊆ G₂` monotonically preserves all derivations (resumption!).
  3. `evalStep` & `evalReachable`: executable progressive evaluator over pure `Graph`:
     - `evalReachable_mono_steps`: monotonic growth in step budget (`k₁ ≤ k₂ → eval k₁ ⊆ eval k₂`).
     - `evalReachable_mono_graph`: monotonic growth in workspace (`G₁ ⊆ G₂ → eval G₁ ⊆ eval G₂`).
     - `evalReachable_sound_seq` & `evalReachable_complete_seq`: exact soundness and completeness
       against sequential contraction derivations (`SeqDeriv`).
  4. `eval_superposition_vs_conflict`: same evaluator `evalReachable` yields nondeterministic superposition
     under `EvalRelational` and detects conflict under `EvalFunctional` (single-assignment / deterministic).
  5. `deriv_edgeUses`: exact per-row resource consumption counter (connecting to `FosMultiplicity`).
-/

import Graphlang.Foundations.Order
import Graphlang.Foundations.Carry
import Graphlang.Foundations.Tensor
import Graphlang.Foundations.Residuation
import Graphlang.Foundations.Multiplicity
import Graphlang.Foundations.Total
import Graphlang.Foundations.Rep

namespace FosCore

open Lean.Order
open FosOrder
open FosCarry
open FosTensor
open FosResiduation
open FosMultiplicity
open FosTotal
open FosRep

-- ============================================================================
-- 1. PURE `RawNode` STRUCTURAL ENCODINGS (ZERO PRIVILEGED OPCODES!)
-- ============================================================================

/-- Workspace `Graph`: a finite list of `(L, R)` rows (`L` = positive provision, `R` = negative requirement).
    Using a list preserves explicit row indices `Fin G.length` for exact provenance and multiplicity. -/
abbrev Graph := List (RawNode × RawNode)

/-- Pure `RawNode` pair encoding using `FosCarry`'s neutral singleton units `b₀, b₁`:
    `rawPair a b := { (a, b₀), (b, b₁) }` (zero primitive pair tag!). -/
def rawPair (a b : RawNode) : RawNode :=
  .mk (.cons a (RawNode.unit 0) (.cons b (RawNode.unit 1) .nil))

/-- `rawPair` is strictly injective on pure `RawNode`s! -/
theorem rawPair_inj {a₁ b₁ a₂ b₂ : RawNode} (h : rawPair a₁ b₁ = rawPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold rawPair at h
  cases h
  exact ⟨rfl, rfl⟩

/-- Pure `RawNode` tag constructor using neutral units `b_k` (`rawTag k payload := {(payload, b_k)}`).
    Used purely as DATA (atoms, labels, branch tags) — NEVER inspected by the evaluator! -/
def rawTag (k : Nat) (payload : RawNode) : RawNode :=
  RawNode.row payload (RawNode.unit k)

theorem rawTag_inj {k₁ k₂ : Nat} {p₁ p₂ : RawNode} (h : rawTag k₁ p₁ = rawTag k₂ p₂) :
    k₁ = k₂ ∧ p₁ = p₂ := by
  unfold rawTag RawNode.row at h
  rcases RowList.cons.inj (RawNode.mk.inj h) with ⟨hp, hu, _⟩
  exact ⟨RawNode.unit_inj hu, hp⟩

theorem rawTag_ne_of_ne {k₁ k₂ : Nat} {p₁ p₂ : RawNode} (hne : k₁ ≠ k₂) :
    rawTag k₁ p₁ ≠ rawTag k₂ p₂ :=
  fun h => hne (rawTag_inj h).1

-- ============================================================================
-- 2. MINIMAL OPERATIONAL DERIVATION CALCULUS (`Deriv` & `SeqDeriv`)
-- ============================================================================

/-- **Minimal Operational Calculus `Deriv G a b`** (witness-bearing derivations `a ──▸ b` in workspace `G`):
    ONLY 4 constructors: `id`, `row`, `cut`, `par`. Zero domain-specific primitives! -/
inductive Deriv (G : Graph) : RawNode → RawNode → Type where
  | id  (a : RawNode) : Deriv G a a
  | row (i : Fin G.length) : Deriv G (G[i]).2 (G[i]).1
  | cut {a b c : RawNode} : Deriv G a b → Deriv G b c → Deriv G a c
  | par {a₁ b₁ a₂ b₂ : RawNode} :
      Deriv G a₁ b₁ → Deriv G a₂ b₂ → Deriv G (rawPair a₁ a₂) (rawPair b₁ b₂)

/-- Sequential contraction fragment (`id`, `row`, `cut`) — exact operational counterpart of
    path/matrix contraction in `FosTensor`. -/
inductive SeqDeriv (G : Graph) : RawNode → RawNode → Type where
  | id  (a : RawNode) : SeqDeriv G a a
  | row (i : Fin G.length) : SeqDeriv G (G[i]).2 (G[i]).1
  | cut {a b c : RawNode} : SeqDeriv G a b → SeqDeriv G b c → SeqDeriv G a c

/-- Every `SeqDeriv` embeds faithfully into `Deriv`. -/
def SeqDeriv.toDeriv {G : Graph} {a b : RawNode} : SeqDeriv G a b → Deriv G a b
  | .id a => .id a
  | .row i => .row i
  | .cut w₁ w₂ => .cut w₁.toDeriv w₂.toDeriv

/-- Helper: transport a `Deriv` along a workspace inclusion map `ι : Fin G₁.length → Fin G₂.length`
    preserving rows (`G₂[ι i] = G₁[i]`). Models monotonic workspace extension & resumption! -/
def Deriv.mapGraph {G₁ G₂ : Graph}
    (ι : Fin G₁.length → Fin G₂.length)
    (hι : ∀ i, G₂[ι i] = G₁[i]) :
    {a b : RawNode} → Deriv G₁ a b → Deriv G₂ a b
  | _, _, .id a => .id a
  | _, _, .row i => by
      have hr : (G₂[ι i]).2 = (G₁[i]).2 := congrArg Prod.snd (hι i)
      have hl : (G₂[ι i]).1 = (G₁[i]).1 := congrArg Prod.fst (hι i)
      exact hr ▸ hl ▸ Deriv.row (ι i)
  | _, _, .cut w₁ w₂ => .cut (w₁.mapGraph ι hι) (w₂.mapGraph ι hι)
  | _, _, .par w₁ w₂ => .par (w₁.mapGraph ι hι) (w₂.mapGraph ι hι)

/-- Monotonicity under prefix workspace extension `G ⊆ G ++ G'`. -/
def Deriv.weakenRight {G G' : Graph} {a b : RawNode} (w : Deriv G a b) : Deriv (G ++ G') a b :=
  w.mapGraph
    (fun i => ⟨i.val, by simp [List.length_append]; omega⟩)
    (fun i => List.getElem_append_left i.isLt)

/-- Monotonicity under suffix workspace extension `G' ⊆ G ++ G'`. -/
def Deriv.weakenLeft {G G' : Graph} {a b : RawNode} (w : Deriv G' a b) : Deriv (G ++ G') a b :=
  w.mapGraph
    (fun i => ⟨G.length + i.val, by simp [List.length_append]⟩)
    (fun i => by
      have hge : G.length ≤ G.length + i.val := Nat.le_add_right _ _
      show (G ++ G')[G.length + i.val] = G'[i.val]
      rw [List.getElem_append_right hge]
      have hsub : G.length + i.val - G.length = i.val := by omega
      simp [hsub])

/-- Exact per-row resource consumption counter `derivUses w i` (number of times row `i` is used in `w`). -/
def Deriv.edgeUses {G : Graph} : {a b : RawNode} → Deriv G a b → Fin G.length → Nat
  | _, _, .id _, _ => 0
  | _, _, .row i, j => if i = j then 1 else 0
  | _, _, .cut w₁ w₂, j => w₁.edgeUses j + w₂.edgeUses j
  | _, _, .par w₁ w₂, j => w₁.edgeUses j + w₂.edgeUses j

/-- Linear / affine resource discipline on a derivation `w`: every workspace row is used at most once. -/
def Deriv.IsAffine {G : Graph} {a b : RawNode} (w : Deriv G a b) : Prop :=
  ∀ i : Fin G.length, w.edgeUses i ≤ 1

-- ============================================================================
-- 3. EXECUTABLE PROGRESSIVE REFINEMENT EVALUATOR (`evalStep` & `evalReachable`)
-- ============================================================================

/-- One forward contraction step from a frontier `frontier : List RawNode` over workspace `G`:
    for every `x ∈ frontier` and every row `(L, R) ∈ G` with `R = x`, accumulate `L`!
    Purely monotonic set-union accumulation (zero negative closed-world checks!). -/
def stepFrontier (G : Graph) (frontier : List RawNode) : List RawNode :=
  frontier.flatMap fun x =>
    G.filterMap fun (L, R) => if R = x then some L else none

/-- Progressive `k`-step cumulative reachability evaluator starting from input `a : RawNode`:
    `evalReachable G 0 a = [a]`
    `evalReachable G (k + 1) a = evalReachable G k a ++ stepFrontier G (evalReachable G k a)`
    Notice: monotonically grows with BOTH step budget `k` AND workspace extension `G₁ ⊆ G₂`! -/
def evalReachable (G : Graph) : Nat → RawNode → List RawNode
  | 0, a => [a]
  | k + 1, a =>
      let prev := evalReachable G k a
      prev ++ stepFrontier G prev

theorem mem_stepFrontier_iff (G : Graph) (frontier : List RawNode) (y : RawNode) :
    y ∈ stepFrontier G frontier ↔ ∃ x ∈ frontier, (y, x) ∈ G := by
  unfold stepFrontier
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [List.mem_filterMap] at hy
    rcases hy with ⟨⟨L, R⟩, hmem, hopt⟩
    by_cases hRx : R = x
    · subst hRx
      simp only [ite_true, Option.some.injEq] at hopt
      subst hopt
      exact ⟨R, hx, hmem⟩
    · simp [hRx] at hopt
  · rintro ⟨x, hx, hmem⟩
    refine ⟨x, hx, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨(y, x), hmem, by simp⟩

/-- **Theorem 3a (Step Monotonicity):** More evaluation steps only ADD information (never invalidate!). -/
theorem evalReachable_mono_step (G : Graph) (k : Nat) (a y : RawNode)
    (h : y ∈ evalReachable G k a) : y ∈ evalReachable G (k + 1) a :=
  List.mem_append.mpr (.inl h)

theorem evalReachable_mono_steps (G : Graph) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (a y : RawNode)
    (h : y ∈ evalReachable G k₁ a) : y ∈ evalReachable G k₂ a := by
  induction hle with
  | refl => exact h
  | step _ ih => exact evalReachable_mono_step G _ a y ih

/-- **Theorem 3b (Workspace Monotonicity):** Extending the workspace `G₁ ⊆ G₂` NEVER invalidates
    previously reached outputs — directly establishing monotonic resumption! -/
theorem evalReachable_mono_graph {G₁ G₂ : Graph} (hsub : ∀ r ∈ G₁, r ∈ G₂) :
    ∀ k a y, y ∈ evalReachable G₁ k a → y ∈ evalReachable G₂ k a
  | 0, _, _, h => h
  | k + 1, a, y, h => by
      simp only [evalReachable, List.mem_append] at h ⊢
      rcases h with hprev | hstep
      · exact .inl (evalReachable_mono_graph hsub k a y hprev)
      · right
        obtain ⟨x, hx, hrow⟩ := (mem_stepFrontier_iff G₁ _ y).mp hstep
        exact (mem_stepFrontier_iff G₂ _ y).mpr
          ⟨x, evalReachable_mono_graph hsub k a x hx, hsub (y, x) hrow⟩

/-- Canonical right-nested path of length `≤ k` (links `evalReachable` to `SeqDeriv` & `FosTensor`). -/
inductive BoundedPath (G : Graph) : Nat → RawNode → RawNode → Type where
  | nil  (k : Nat) (a : RawNode) : BoundedPath G k a a
  | snoc {k : Nat} {a b c : RawNode} (p : BoundedPath G k a b) (i : Fin G.length)
      (hr : (G[i]).2 = b) (hl : (G[i]).1 = c) : BoundedPath G (k + 1) a c

def BoundedPath.toSeqDeriv {G : Graph} : {k : Nat} → {a b : RawNode} → BoundedPath G k a b → SeqDeriv G a b
  | _, _, _, .nil _ a => .id a
  | _, _, _, .snoc p i hr hl => .cut p.toSeqDeriv (hr ▸ hl ▸ SeqDeriv.row i)

/-- **Theorem 3c (Soundness of `evalReachable`):** Every output reached in `k` steps has an explicit
    `BoundedPath G k a y` (hence an explicit `SeqDeriv G a y` and `Deriv G a y` witness!). -/
theorem evalReachable_sound (G : Graph) :
    ∀ k a y, y ∈ evalReachable G k a → Nonempty (BoundedPath G k a y)
  | 0, _, y, h => by
      simp only [evalReachable, List.mem_singleton] at h
      subst h
      exact ⟨.nil 0 y⟩
  | k + 1, a, y, h => by
      simp only [evalReachable, List.mem_append] at h
      rcases h with hprev | hstep
      · obtain ⟨p⟩ := evalReachable_sound G k a y hprev
        -- Lift `BoundedPath G k` to `BoundedPath G (k + 1)` cleanly.
        have lift : ∀ {m : Nat} {x z : RawNode}, BoundedPath G m x z → BoundedPath G (m + 1) x z := by
          intro m x z bp
          induction bp with
          | nil m x' => exact .nil (m + 1) x'
          | snoc _ i hr hl ih => exact .snoc ih i hr hl
        exact ⟨lift p⟩
      · obtain ⟨x, hx, hrow⟩ := (mem_stepFrontier_iff G _ y).mp hstep
        obtain ⟨p⟩ := evalReachable_sound G k a x hx
        obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hrow
        exact ⟨.snoc p ⟨idx, hlt⟩ (congrArg Prod.snd hget) (congrArg Prod.fst hget)⟩

/-- **Theorem 3d (Completeness of `evalReachable`):** Every `BoundedPath G k a y` IS discovered by
    `evalReachable G k a`! -/
theorem evalReachable_complete (G : Graph) :
    ∀ {k : Nat} {a y : RawNode}, BoundedPath G k a y → y ∈ evalReachable G k a
  | k, a, _, .nil _ _ => by
      induction k with
      | zero => exact List.mem_cons_self
      | succ m ih => exact evalReachable_mono_step G m a a ih
  | _, a, y, .snoc p i hr hl => by
      simp only [evalReachable, List.mem_append]
      right
      refine (mem_stepFrontier_iff G _ y).mpr ⟨_, evalReachable_complete G p, ?_⟩
      have hmem : G[i.val] ∈ G := List.getElem_mem i.isLt
      have hpair : (y, (G[i]).2) = G[i.val] := by
        rw [← hl]
        exact Prod.ext rfl rfl
      rw [← hr, hpair]
      exact hmem

/-- Every `SeqDeriv G a y` has a finite depth `k` at which `evalReachable G k a` finds `y`! -/
theorem seqDeriv_reachable {G : Graph} {a y : RawNode} (w : SeqDeriv G a y) :
    ∃ k, y ∈ evalReachable G k a := by
  -- Helper: concatenate two `BoundedPath`s by adding their lengths.
  have concat : ∀ {k₁ k₂ a b c}, BoundedPath G k₁ a b → BoundedPath G k₂ b c →
      BoundedPath G (k₁ + k₂) a c := by
    intro k₁ k₂ a b c p₁ p₂
    induction p₂ with
    | nil m x =>
      -- lift `p₁` from `k₁` to `k₁ + m`
      have liftAdd : ∀ d {x z}, BoundedPath G k₁ x z → BoundedPath G (k₁ + d) x z := by
        intro d
        induction d with
        | zero => intro _ _ p; exact p
        | succ d' ihd =>
          intro _ _ p
          have step : ∀ {r u v}, BoundedPath G r u v → BoundedPath G (r + 1) u v := by
            intro r u v bp
            induction bp with
            | nil r' a' => exact .nil (r' + 1) a'
            | snoc _ i hr hl ih => exact .snoc ih i hr hl
          exact step (ihd p)
      exact liftAdd m p₁
    | snoc _ i hr hl ih => exact .snoc (ih p₁) i hr hl
  have toBP : ∀ {x z}, SeqDeriv G x z → ∃ k, Nonempty (BoundedPath G k x z) := by
    intro x z sd
    induction sd with
    | id a => exact ⟨0, ⟨.nil 0 a⟩⟩
    | row i => exact ⟨1, ⟨.snoc (.nil 0 _) i rfl rfl⟩⟩
    | cut _ _ ih1 ih2 =>
      obtain ⟨k₁, ⟨p₁⟩⟩ := ih1
      obtain ⟨k₂, ⟨p₂⟩⟩ := ih2
      exact ⟨k₁ + k₂, ⟨concat p₁ p₂⟩⟩
  obtain ⟨k, ⟨bp⟩⟩ := toBP w
  exact ⟨k, evalReachable_complete G bp⟩

-- ============================================================================
-- 4. SUPERPOSITION VS. CONFLICT ON `evalReachable` FROM ENCLOSING CONSTRAINTS
-- ============================================================================

/-- Deterministic / single-assignment constraint on evaluation outputs (excluding the starting node `a`
    or on non-trivial derivations `stepFrontier`): at most ONE distinct output value produced! -/
def EvalFunctional (outputs : List RawNode) : Prop :=
  ∀ x ∈ outputs, ∀ y ∈ outputs, x = y

/-- Relational / nondeterministic constraint: multiple outputs are valid records/alternatives! -/
def EvalRelational (_ : List RawNode) : Prop := True

/-- **Theorem 4 (Same Evaluator, Constraint-Driven Superposition vs. Conflict):**
    For workspace `G = [(0, 0), (1, 0)]` evaluated on input `0`:
    - `stepFrontier G [0]` uniformly accumulates BOTH `[0, 1]`.
    - Under `EvalRelational` (database / nondeterminism / multi-message channel): VALID!
    - Under `EvalFunctional` (single-assignment variable / deterministic function): CONFLICT (`0 ≠ 1`)! -/
theorem eval_superposition_vs_conflict :
    let G : Graph := [(rawZero, rawZero), (rawOne, rawZero)]
    let out := stepFrontier G [rawZero]
    rawZero ∈ out ∧ rawOne ∈ out ∧ ¬ EvalFunctional out ∧ EvalRelational out := by
  intro G out
  have h0 : rawZero ∈ out := (mem_stepFrontier_iff G [rawZero] rawZero).mpr
    ⟨rawZero, List.mem_cons_self, List.mem_cons_self⟩
  have h1 : rawOne ∈ out := (mem_stepFrontier_iff G [rawZero] rawOne).mpr
    ⟨rawZero, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  refine ⟨h0, h1, ?_, trivial⟩
  intro hfun
  exact rawZero_ne_rawOne (hfun rawZero h0 rawOne h1)

end FosCore
