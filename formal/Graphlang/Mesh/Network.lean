/-!
# Imports between nodes

A node answers a request from what it holds itself and from the modules it imports. Imports
have a direction, and a request goes to the modules it names and nowhere else: what comes
back was held by a node that can be reached along imports (`ask_from`).

A node asks onward with no more than it was asked with, narrowed by its own limit, so
nothing that comes back is outside what the first asker was allowed (`ask_within`).

Whether asking can go round in a loop is a fact about the imports and not about a request.
When every import goes strictly downhill by some rank, asking settles: past the node's rank,
more steps change nothing (`ask_settles`). Without that, it need not (`loop_grows`). Peers
that keep a group's state do not import each other; each imports the group, and the group's
rule says how its members' answers are combined (`combine`).

What a node offers on a path follows from which handlers are there. Replay, query,
transactions and merge are built from history, so they are offered exactly when history
is, unless something supplies them itself (`offers`).
-/

namespace Graphlang.Mesh

/-- Nodes, what each imports, what each holds, the limit each puts on what it asks onward
for, and the rule by which each combines its own answer (first) with its imports' answers. -/
structure Net (N A : Type) where
  imports : N → List N
  own : N → List A
  limit : N → A → Bool
  combine : N → List (List A) → List A

namespace Net
variable {N A : Type}

/-- A rule for combining answers makes nothing up. -/
def Sound (net : Net N A) : Prop :=
  ∀ n xs a, a ∈ net.combine n xs → ∃ x ∈ xs, a ∈ x

/-- Ask a node, allowing `may`, for at most `fuel` steps along imports. -/
def ask (net : Net N A) : Nat → (A → Bool) → N → List A
  | 0, _, _ => []
  | fuel + 1, may, n =>
    net.combine n ((net.own n).filter may ::
      (net.imports n).map (net.ask fuel (fun a => may a && net.limit n a)))

/-- Nothing comes back that the asker was not allowed, however far the request travelled. -/
theorem ask_within (net : Net N A) (h : net.Sound) :
    ∀ (fuel : Nat) (may : A → Bool) (n : N) (a : A), a ∈ net.ask fuel may n → may a = true
  | 0, _, _, _, ha => by simp [ask] at ha
  | fuel + 1, may, n, a, ha => by
    obtain ⟨x, hx, hax⟩ := h n _ a ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (List.mem_filter.mp hax).2
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      have := ask_within net h fuel _ m a hax
      exact (Bool.and_eq_true _ _ ▸ this).1

/-- One node is reached from another along imports. -/
inductive Reaches (net : Net N A) : N → N → Prop where
  | here (n : N) : Reaches net n n
  | step {n m k : N} : m ∈ net.imports n → Reaches net m k → Reaches net n k

/-- An answer was held by a node the request could reach. No other node was asked. -/
theorem ask_from (net : Net N A) (h : net.Sound) :
    ∀ (fuel : Nat) (may : A → Bool) (n : N) (a : A), a ∈ net.ask fuel may n →
      ∃ m, net.Reaches n m ∧ a ∈ net.own m
  | 0, _, _, _, ha => by simp [ask] at ha
  | fuel + 1, may, n, a, ha => by
    obtain ⟨x, hx, hax⟩ := h n _ a ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n, .here n, (List.mem_filter.mp hax).1⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, hak⟩ := ask_from net h fuel _ m a hax
      exact ⟨k, .step hm hk, hak⟩

/-- Every import goes strictly downhill: there are no loops. -/
def Ranked (net : Net N A) (rank : N → Nat) : Prop :=
  ∀ n m, m ∈ net.imports n → rank m < rank n

/-- Without loops, asking settles: any two step counts past a node's rank give one answer. -/
theorem ask_settles (net : Net N A) {rank : N → Nat} (h : net.Ranked rank) :
    ∀ (fuel fuel' : Nat) (may : A → Bool) (n : N), rank n < fuel → rank n < fuel' →
      net.ask fuel may n = net.ask fuel' may n
  | 0, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | fuel + 1, fuel' + 1, may, n, h1, h2 => by
    simp only [ask]
    congr 2
    apply List.map_congr_left
    intro m hm
    have := h n m hm
    exact ask_settles net h fuel fuel' _ m (by omega) (by omega)

/-- Two nodes that import each other, each holding its own name. -/
def loop : Net Bool Bool where
  imports := fun n => [!n]
  own := fun n => [n]
  limit := fun _ _ => true
  combine := fun _ xs => xs.flatten

/-- With a loop, every further step brings back more. -/
theorem loop_grows :
    (loop.ask 1 (fun _ => true) true).length < (loop.ask 2 (fun _ => true) true).length ∧
    (loop.ask 2 (fun _ => true) true).length < (loop.ask 3 (fun _ => true) true).length := by
  decide

end Net

/-! ## What a node offers -/

inductive Interface where
  | history | live | replay | query | transact | merge
  deriving DecidableEq, Repr

/-- The functionalities that are built from history. -/
def Interface.fromHistory : Interface → Bool
  | .replay | .query | .transact | .merge => true
  | .history | .live => false

/-- What is offered on a path, given which interfaces have a handler there. -/
def offers (supplied : Interface → Bool) (i : Interface) : Bool :=
  supplied i || (i.fromHistory && supplied .history)

/-- A handler for history is enough for everything built from it. -/
theorem offers_of_history {supplied : Interface → Bool} (h : supplied .history = true)
    {i : Interface} (hi : i.fromHistory = true) : offers supplied i = true := by
  simp [offers, h, hi]

/-- On a path with no history, a request for replay, query, a transaction or a merge is
refused unless something there handles it itself. -/
theorem refused_without_history {supplied : Interface → Bool} (h : supplied .history = false)
    {i : Interface} (hi : supplied i = false) : offers supplied i = false := by
  simp [offers, h, hi]

/-- A live subscription needs no store. -/
theorem offers_live (supplied : Interface → Bool) : offers supplied .live = supplied .live := by
  simp [offers, Interface.fromHistory]

end Graphlang.Mesh
