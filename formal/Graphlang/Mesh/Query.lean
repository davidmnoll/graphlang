/-!
# Querying across peers

The first way an application uses graphlang: as a store it asks questions of, where the
answer may come from any peer that is willing to serve the asker. A peer decides what it
serves; an address or a query on its own obtains nothing.

Sources: fos `Link.read(requester, path)` and `serves(requester)`, robo1 prefix
subscription over the fact store, pudding socket `query` with scope limits. What a single
store answers is `View.mem_select` and `Fixpoint.solve` in `Graphlang.Store`.
-/

namespace Graphlang.Mesh

structure Peer (W Q N : Type) where
  serves : W → Q → Bool
  answer : Q → List N

variable {W Q N : Type}

def meshQuery (peers : List (Peer W Q N)) (who : W) (q : Q) : List N :=
  peers.flatMap (fun p => if p.serves who q then p.answer q else [])

/-- An answer comes from some peer that both holds it and serves this asker. -/
theorem mem_meshQuery {peers : List (Peer W Q N)} {who : W} {q : Q} {n : N} :
    n ∈ meshQuery peers who q ↔ ∃ p ∈ peers, p.serves who q = true ∧ n ∈ p.answer q := by
  simp only [meshQuery, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hn⟩
    by_cases hs : p.serves who q = true
    · simp only [hs, ↓reduceIte] at hn; exact ⟨p, hp, hs, hn⟩
    · simp only [hs] at hn; cases hn
  · rintro ⟨p, hp, hs, hn⟩
    exact ⟨p, hp, by simp only [hs, ↓reduceIte]; exact hn⟩

/-- If nobody serves the asker, nothing comes back. -/
theorem meshQuery_unserved {peers : List (Peer W Q N)} {who : W} {q : Q}
    (h : ∀ p ∈ peers, p.serves who q = false) : meshQuery peers who q = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro n hn
  obtain ⟨p, hp, hs, _⟩ := mem_meshQuery.1 hn
  rw [h p hp] at hs; cases hs

/-- Joining a peer to the mesh only adds answers. -/
theorem meshQuery_mono {peers : List (Peer W Q N)} (p : Peer W Q N) {who : W} {q : Q} {n : N}
    (h : n ∈ meshQuery peers who q) : n ∈ meshQuery (p :: peers) who q := by
  obtain ⟨p', hp', hs, hn⟩ := mem_meshQuery.1 h
  exact mem_meshQuery.2 ⟨p', List.mem_cons_of_mem _ hp', hs, hn⟩

/-- The order in which peers are asked does not change what is found. -/
theorem meshQuery_perm {peers peers' : List (Peer W Q N)}
    (h : ∀ p, p ∈ peers ↔ p ∈ peers') {who : W} {q : Q} {n : N} :
    n ∈ meshQuery peers who q ↔ n ∈ meshQuery peers' who q := by
  simp only [mem_meshQuery]
  exact ⟨fun ⟨p, hp, r⟩ => ⟨p, (h p).1 hp, r⟩, fun ⟨p, hp, r⟩ => ⟨p, (h p).2 hp, r⟩⟩

end Graphlang.Mesh
