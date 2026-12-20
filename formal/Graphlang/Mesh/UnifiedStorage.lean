import Graphlang.Store.Model
import Graphlang.Mesh.Sources
import Graphlang.Mesh.Stored
import Graphlang.Mesh.Types

/-!
# The store as a source of rows

pudding's `Log.Model` answers "what are the rows here?" (`Source.ofModel`). Growing it by
appending leaves the rows of everything already stored as they were (`ofModel_le_rows`),
and with them every typing over stored links (`ofModel_le_preserves_inhabits`). A stored
node with no repeated edge has the hash of its rows as a set (`model_node_setHash_eq`).

The kernel has no store of its own: persistence is something done with the graph, not part
of it.
-/

namespace Graphlang.Mesh.UnifiedStorage

open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Stored
open Graphlang.Mesh.Rows

/-- If two sources agree on the rows of a set of nodes closed under rows, whatever is typed
over one within that set is typed over the other. -/
theorem inhabits_of_agree_on {A : Type} [DecidableEq A] {S S' : Source A}
    {rd : A → Reading A} (Dom : A → Prop)
    (hagree : ∀ a, Dom a → S'.rows a = S.rows a)
    (hclosed : ∀ a l r, Dom a → (l, r) ∈ S.rows a → Dom l ∧ Dom r)
    {T w : A} (hDomT : Dom T) (hDomw : Dom w)
    (h : Source.Inhabits S rd T w) :
    Source.Inhabits S' rd T w := by
  obtain ⟨R, hR, hTw⟩ := h
  refine ⟨fun T w => Dom T ∧ Dom w ∧ R T w, ?_, ⟨hDomT, hDomw, hTw⟩⟩
  rintro T' w' ⟨hdT, hdw, hr⟩
  have hrowT := hagree T' hdT
  have hroww := hagree w' hdw
  rcases hR T' w' hr with hu | ⟨hne, hm⟩
  · left
    unfold Source.isUnit at hu ⊢
    rw [hrowT]
    cases hT : S.rows T' with
    | nil => simp [hT] at hu
    | cons p rest =>
      cases rest with
      | nil =>
        obtain ⟨l, r⟩ := p
        have ⟨hdl, hdr⟩ := hclosed T' l r hdT (by rw [hT]; exact List.mem_cons_self)
        dsimp only
        rw [hagree l hdl, hagree r hdr]
        simpa [hT] using hu
      | cons _ _ => simp [hT] at hu
  · refine .inr ⟨by rw [hrowT]; exact hne, ?_⟩
    cases hrd : rd T' with
    | product =>
      simp only [hrd] at hm
      intro p hp
      rw [hrowT] at hp
      obtain ⟨q, hq, hk, hrq⟩ := hm p hp
      have hpDom := (hclosed T' p.1 p.2 hdT hp).1
      have hqDom := (hclosed w' q.1 q.2 hdw hq).1
      exact ⟨q, by rw [hroww]; exact hq, hk, hpDom, hqDom, hrq⟩
    | sum =>
      simp only [hrd] at hm
      obtain ⟨v, k, hw, p, hp, hk, hrp⟩ := hm
      have hpDom := (hclosed T' p.1 p.2 hdT hp).1
      have hvDom := (hclosed w' v k hdw (by rw [hw]; exact List.mem_cons_self)).1
      exact ⟨v, k, by rw [hroww]; exact hw, p, by rw [hrowT]; exact hp, hk, hpDom, hvDom, hrp⟩
    | base p =>
      simp only [hrd] at hm
      exact hm

/-! ## The store's model -/

open PuddingDB.Log

/-- A link exists in a `PuddingDB.Log.Model` (inline atoms always exist; `.at i` exists when
`s.objects i` is `some _`). -/
def LinkPresent (s : Model) : Link → Prop
  | .atom _ => True
  | .at i => (s.objects i).isSome

/-- Under append-only growth `Model.Le s t`, `Source.ofModel` agrees on every link already present
in `s`. -/
theorem ofModel_le_rows {s t : Model} (le : s.Le t) {x : Link} (hp : LinkPresent s x) :
    (ofModel t).rows x = (ofModel s).rows x := by
  cases x with
  | atom _ => rfl
  | «at» i =>
    cases ho : s.objects i with
    | none => simp [LinkPresent, ho] at hp
    | some o =>
      have ho' := le i o ho
      simp [ofModel, ho, ho']

/-- Every link reachable from a valid object in a `Good` pudding log model is itself present. -/
theorem good_link_closed {s : Model} (good : s.Good) :
    ∀ x l r, LinkPresent s x → (l, r) ∈ (ofModel s).rows x →
      LinkPresent s l ∧ LinkPresent s r := by
  intro x l r _ hmem
  cases x with
  | atom _ => simp [ofModel] at hmem
  | «at» i =>
    cases ho : s.objects i with
    | none => simp [ofModel, ho] at hmem
    | some o =>
      cases o with
      | atom _ => simp [ofModel, ho] at hmem
      | node h edges =>
        simp only [ofModel, ho, List.mem_map] at hmem
        obtain ⟨⟨e1, e2⟩, he, hpair⟩ := hmem
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        obtain ⟨_, parts, hvalid, hedges, _⟩ := good.node i h edges ho
        rw [hedges, List.mem_map] at he
        obtain ⟨⟨p1, p2⟩, hp, hpEq⟩ := he
        simp only [Prod.mk.injEq] at hpEq
        obtain ⟨hp1, hp2⟩ := hpEq
        obtain ⟨hv1, hv2⟩ := hvalid (p1, p2) hp
        have validPresent : ∀ st : Stored, s.Valid st → LinkPresent s st.link := by
          intro st hv
          cases hl : st.link with
          | atom _ => trivial
          | «at» j =>
            unfold Model.Valid Model.hash? at hv
            rw [hl] at hv
            cases hj : s.objects j with
            | none => simp [hj] at hv
            | some _ => simp [LinkPresent, hj]
        exact ⟨hp2 ▸ validPresent p2 hv2, hp1 ▸ validPresent p1 hv1⟩

/-- **Theorem (Pudding Store Growth Preserves All Existing `Source.Inhabits` Typings):**
    Whenever pudding's log grows monotonically (`Model.Le s t`, e.g., via `putAtom`, `putNode`,
    or commits), every existing `Source.Inhabits` typing over `Source.ofModel s` remains valid
    in `Source.ofModel t`! -/
theorem ofModel_le_preserves_inhabits {s t : Model} (good : s.Good) (le : s.Le t)
    {rd : Link → Reading Link} {T w : Link}
    (hT : LinkPresent s T) (hw : LinkPresent s w)
    (h : Source.Inhabits (ofModel s) rd T w) :
    Source.Inhabits (ofModel t) rd T w :=
  inhabits_of_agree_on (LinkPresent s) (fun _ hp => ofModel_le_rows le hp)
    (good_link_closed good) hT hw h

/-- **Theorem (Pudding `Model` Node Hash Agrees with `Mesh/Stored.setHash`):**
    For any valid stored node in `PuddingDB.Log.Model` whose edge hash pairs have no duplicates,
    its stored Merkle hash equals `Mesh.Stored.setHash` — unifying `Store/Model.lean` with
    `Mesh/Stored.lean`'s set-canonical row rule. -/
theorem model_node_setHash_eq {s : Model} (good : s.Good) {i : Nat} {h : PuddingDB.Merkle.Hash}
    {edges : List Edge} (ho : s.objects i = some (.node h edges))
    (hnd : ∀ parts : List (Stored × Stored),
      edges = parts.map (fun p => (p.1.link, p.2.link)) →
      (parts.map fun p => (p.1.hash, p.2.hash)).Nodup) :
    ∃ pairs : List PuddingDB.Merkle.Pair,
      pairs.length = edges.length ∧ h = setHash pairs := by
  obtain ⟨_, parts, _, hedges, hhash⟩ := good.node i h edges ho
  refine ⟨parts.map fun p => (p.1.hash, p.2.hash), by simp [hedges], ?_⟩
  rw [setHash_eq_nodeHash (hnd parts hedges), hhash]

end Graphlang.Mesh.UnifiedStorage
