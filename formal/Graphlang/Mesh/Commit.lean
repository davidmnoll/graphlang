import Graphlang.Mesh.Sources
import Graphlang.Mesh.View
import Graphlang.Store.StateProofs

/-!
# Commits

A commit, over the interface: the source afterwards agrees with the source before on
everything that was already there. That is all a reader needs. Views opened before the
commit still stand where they stood, and whatever was typed is still typed, so a query
answered before a commit is still a right answer about the version it was asked of.

This is stated for any `Source` (`Extends`, `Closed`) and then shown of pudding's store:
its `Good` logs are closed, growing one is an extension, and `makeCommit` is such a growth.
Versions and history are data in the same source. A commit is a node whose rows lead, by
the keys `state` and `previous`, to the version it holds and the commit before it, so
history is walked with the same handle as everything else.

pudding's own theorems about what a commit and a merge *mean* (`commit_exact`, `todo_merge`)
are unchanged and are about the same store.
-/

namespace Graphlang.Mesh.Source

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-- `S'` has the same rows as `S` wherever `dom` holds. -/
def Extends (S S' : Source A) (dom : A → Prop) : Prop := ∀ a, dom a → S'.rows a = S.rows a

/-- Rows inside `dom` lead only to `dom`. -/
def Closed (S : Source A) (dom : A → Prop) : Prop :=
  ∀ a, dom a → ∀ p ∈ S.rows a, dom p.1 ∧ dom p.2

theorem isUnit_extend {S S' : Source A} {dom : A → Prop} (ext : Extends S S' dom)
    (closed : Closed S dom) {T : A} (hT : dom T) : S'.isUnit T = S.isUnit T := by
  unfold isUnit
  rw [ext T hT]
  split
  · rename_i l r h
    have := closed T hT (l, r) (by simp [h])
    rw [ext l this.1, ext r this.2]
  · rfl

/-- A walk that worked before still works, and ends in the same place. -/
theorem walk_extend {S S' : Source A} {dom : A → Prop} (ext : Extends S S' dom)
    (closed : Closed S dom) : ∀ (ks : List A) {a b : A}, dom a → S.walk a ks = some b →
      S'.walk a ks = some b
  | [], _, _, _, h => h
  | k :: ks, a, b, ha, h => by
    simp only [walk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨c, hc, hw⟩ := h
    refine ⟨c, by simpa [step?, under, ext a ha] using hc, ?_⟩
    exact walk_extend ext closed ks (closed a ha _ (step?_row hc)).1 hw

/-- What was typed is still typed. -/
theorem Inhabits.extend {S S' : Source A} {dom : A → Prop} (ext : Extends S S' dom)
    (closed : Closed S dom) {rd : A → Reading A} {T w : A} (hT : dom T) (hw : dom w)
    (h : Inhabits S rd T w) : Inhabits S' rd T w := by
  obtain ⟨R, hR, hTw⟩ := h
  refine ⟨fun T w => R T w ∧ dom T ∧ dom w, ?_, hTw, hT, hw⟩
  rintro T w ⟨hTw, hT, hw⟩
  rcases hR T w hTw with h | ⟨hne, hm⟩
  · exact .inl (by rw [isUnit_extend ext closed hT]; exact h)
  · refine .inr ⟨by rw [ext T hT]; exact hne, ?_⟩
    rw [ext T hT, ext w hw]
    cases hr : rd T with
    | product =>
      simp only [hr] at hm ⊢
      intro p hp
      obtain ⟨q, hq, hk, hq'⟩ := hm p hp
      exact ⟨q, hq, hk, hq', (closed T hT p hp).1, (closed w hw q hq).1⟩
    | sum =>
      simp only [hr] at hm ⊢
      obtain ⟨v, k, hrw, p, hp, hk, hq'⟩ := hm
      exact ⟨v, k, hrw, p, hp, hk, hq', (closed T hT p hp).1,
        (closed w hw (v, k) (by simp [hrw])).1⟩
    | base p => simpa only [hr] using hm

/-! ## pudding's store -/

open PuddingDB PuddingDB.Log PuddingDB.Log.Model PuddingDB.Repo

/-- What a log already holds: every atom, and every offset in use. -/
def stored (s : Model) : Link → Prop
  | .atom _ => True
  | .at i => (s.objects i).isSome = true

theorem stored_of_valid {s : Model} {x : Stored} (h : s.Valid x) : stored s x.link := by
  unfold Model.Valid Model.hash? at h
  unfold stored
  split
  · trivial
  · rename_i i heq
    rw [heq] at h
    cases ho : s.objects i <;> simp_all

/-- A good log's nodes lead only to what it holds. -/
theorem closed_of_good {s : Model} (good : s.Good) : Closed (ofModel s) (stored s) := by
  intro a ha p hp
  cases a with
  | atom _ => simp [ofModel] at hp
  | «at» i =>
    simp only [ofModel] at hp
    split at hp
    · rename_i h edges ho
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      obtain ⟨_, parts, valid, rfl, _⟩ := good.node i h edges ho
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      exact ⟨stored_of_valid (valid q hq).2, stored_of_valid (valid q hq).1⟩
    · simp at hp

/-- A log that has only grown is an extension. -/
theorem extends_of_le {s t : Model} (le : s.Le t) : Extends (ofModel s) (ofModel t) (stored s) := by
  intro a ha
  cases a with
  | atom _ => rfl
  | «at» i =>
    simp only [stored, Option.isSome_iff_exists] at ha
    obtain ⟨o, ho⟩ := ha
    simp [ofModel, ho, le i o ho]

section
variable {layout : Layout} {s t : Model} {head : Option Commit} {old : State}
  {author message : String} {changes : List Change} {moves : List Move} {base : Option Link}
  {r : Stored}

/-- A commit leaves every earlier walk where it was. -/
theorem commit_keeps_walks (good : s.Good) (start : HoldsHead s head old)
    (made : makeCommit (store layout) head author message changes moves base s = .ok (r, t))
    {a b : Link} {ks : List Link} (ha : stored s a) (h : (ofModel s).walk a ks = some b) :
    (ofModel t).walk a ks = some b :=
  walk_extend (extends_of_le (meets_makeCommit start good r t made).2.1) (closed_of_good good)
    ks ha h

/-- A commit leaves everything that was typed, typed. -/
theorem commit_keeps_types (good : s.Good) (start : HoldsHead s head old)
    (made : makeCommit (store layout) head author message changes moves base s = .ok (r, t))
    {rd : Link → Reading Link} {T w : Link} (hT : stored s T) (hw : stored s w)
    (h : Inhabits (ofModel s) rd T w) : Inhabits (ofModel t) rd T w :=
  h.extend (extends_of_le (meets_makeCommit start good r t made).2.1) (closed_of_good good) hT hw

end

/-! ## Versions and history are data -/

/-- A node pudding says holds named children has, for each one, a row to that child whose
key is the name. -/
theorem fields_are_rows {s : Model} {link : Link} {fields : Fields}
    (h : s.HoldsFields link fields) {name : Merkle.Atom} {child : Stored}
    (hf : (name, child) ∈ fields) :
    ∃ key, s.atomAt? key = some name ∧ (child.link, key) ∈ (ofModel s).rows link := by
  obtain ⟨i, hash, links, parts, rfl, found, perm, rfl, all⟩ := h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hf
  refine ⟨p.1.link, ?_, ?_⟩
  · rw [(all p hp).2.2.1, hpe]
  · simp only [ofModel, found, List.mem_map]
    refine ⟨(p.1.link, p.2.2.link), perm.mem_iff.2 (List.mem_map.2 ⟨p, hp, rfl⟩), ?_⟩
    simp [hpe]

/-- A commit is a node. Its version is one step away by the key `state`, and the commit it
followed is one step away by the key `previous`. -/
theorem commit_is_node {s : Model} {c : Commit} (h : HoldsCommit s c) :
    (∃ key, s.atomAt? key = some (info "state") ∧ (c.state.link, key) ∈ (ofModel s).rows c.link) ∧
    ∀ prev, c.previous = some prev →
      ∃ key, s.atomAt? key = some (info "previous") ∧ (prev, key) ∈ (ofModel s).rows c.link := by
  obtain ⟨author, message, previous, base, _, fields, _, _, hprev, _⟩ := h
  refine ⟨fields_are_rows fields (by simp [commitFields]), fun prev hp => ?_⟩
  rw [hprev] at hp
  cases previous with
  | none => cases hp
  | some st =>
    cases hp
    exact fields_are_rows fields (by simp [commitFields])

end Graphlang.Mesh.Source
