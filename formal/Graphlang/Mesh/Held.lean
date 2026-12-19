import Graphlang.Mesh.Handle
import Graphlang.Mesh.View

/-!
# One handle

`Mesh/Handle` is a grant and a path; `Mesh/View` is a place in a source and the keys walked
to get there. They are the same handle. Protocol paths are made of the data's own keys
(`Seg.key`), so the path a view has walked *is* the path of a protocol handle, and:

- stepping a view by a key steps its protocol handle by that key (`handle_step`);
- a view's protocol handle is derived from the one it was opened with, so it inherits
  confinement, attenuation and revocation from `Mesh/Handle` (`handle_derived`);
- reading through that handle is the protocol's `fetch` (`fetch_path`);
- a peer serving a source answers a fetch with exactly what some view derived from the
  granted root sees, and nothing else (`serve_iff_view`).
-/

namespace Graphlang.Mesh

set_option linter.unusedSectionVars false

variable {A : Type} [DecidableEq A]

/-- A path of keys, as a protocol path. -/
def keys (p : List A) : Path A := p.map .key

/-- The keys of a protocol path, if it has no reserved tag in it. -/
def unkeys : Path A → Option (List A)
  | [] => some []
  | .key k :: p => (unkeys p).map (k :: ·)
  | .tag _ :: _ => none

@[simp] theorem keys_nil : keys ([] : List A) = [] := rfl
@[simp] theorem keys_cons (k : A) (p : List A) : keys (k :: p) = .key k :: keys p := rfl
@[simp] theorem keys_append (p q : List A) : keys (p ++ q) = keys p ++ keys q := by
  simp [keys]

@[simp] theorem unkeys_keys : ∀ p : List A, unkeys (keys p) = some p
  | [] => rfl
  | k :: p => by simp [unkeys, unkeys_keys p]

theorem unkeys_some : ∀ {p : Path A} {ks : List A}, unkeys p = some ks → p = keys ks
  | [], _, h => by cases h; rfl
  | .key k :: p, _, h => by
    simp only [unkeys, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    simp [unkeys_some hks]
  | .tag _ :: _, _, h => by cases h

/-- What a peer holding `S` answers to a path down from the root `r`: the rows where the
path leads, if it leads anywhere. -/
def Source.serve (S : Source A) (r : A) (p : Path A) : Option (List (A × A)) :=
  (unkeys p).bind fun ks => (S.walk r ks).map S.rows

namespace View

/-- The protocol handle of a view, given the handle its root was opened with. -/
def handle (h : Handle A) (v : View A) : Handle A := h.walk (keys v.path)

@[simp] theorem handle_open (h : Handle A) (r : A) : (View.open r).handle h = h := rfl

theorem walk_snoc' (h : Handle A) : ∀ (p : Path A) (s : Seg A),
    h.walk (p ++ [s]) = (h.walk p).step s
  | [], _ => rfl
  | t :: p, s => by simp [Handle.walk, walk_snoc' (h.step t) p s]

/-- Stepping a view by a key steps its protocol handle by that key. -/
theorem handle_step {S : Source A} (h : Handle A) {v v' : View A} {k : A}
    (hs : v.step S k = some v') : v'.handle h = (v.handle h).step (.key k) := by
  simp only [View.step, Option.map_eq_some_iff] at hs
  obtain ⟨b, _, rfl⟩ := hs
  simp [handle, walk_snoc']

/-- So it never has more reach or authority than the handle the root was opened with. -/
theorem handle_derived (h : Handle A) (v : View A) : Handle.Derived h (v.handle h) :=
  Handle.Derived.refl.walk _

/-- Reading through a view is the protocol's `fetch`: a goal on `node/` followed by the
keys the view has walked. -/
theorem fetch_path {H N : Type} (h : Handle A) (v : View A) (body : N) (prev : H) :
    ((v.handle (h.step (.tag .node))).read body prev : Envelope A H N).path =
        h.pos ++ (Op.fetch (keys v.path) body).encode.1 ∧
      ((v.handle (h.step (.tag .node))).read body prev : Envelope A H N).verb =
        (Op.fetch (keys v.path) body).encode.2.1 := by
  simp [handle, Handle.read, Handle.send, Handle.step, Op.encode]

/-- Anything a walk reaches, a derived view reaches. -/
theorem Derived.extend {S : Source A} {r : A} : ∀ (ks : List A) {v : View A} {a : A},
    Derived S r v → S.walk v.here ks = some a → Derived S r ⟨v.root, v.path ++ ks, a⟩
  | [], v, a, d, h => by
    simp only [Source.walk, Option.some.injEq] at h
    subst h
    simpa using d
  | k :: ks, v, a, d, h => by
    simp only [Source.walk, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hw⟩ := h
    have d' : Derived S r ⟨v.root, v.path ++ [k], b⟩ := d.step (k := k) (by simp [View.step, hb])
    simpa using Derived.extend ks d' (by exact hw)

/-- A peer answers a fetch with exactly what some view derived from the granted root sees. -/
theorem serve_iff_view {S : Source A} {r : A} {p : Path A} {rows : List (A × A)} :
    S.serve r p = some rows ↔
      ∃ v, Derived S r v ∧ p = keys v.path ∧ rows = v.rows S := by
  constructor
  · intro h
    simp only [Source.serve, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, a, ha, rfl⟩ := h
    exact ⟨⟨r, ks, a⟩, by simpa [View.open] using Derived.extend ks Derived.opened ha,
      unkeys_some hks, rfl⟩
  · rintro ⟨v, d, rfl, rfl⟩
    simp [Source.serve, d.reach.2, View.rows]

end View

end Graphlang.Mesh
