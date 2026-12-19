import Graphlang.Kernel.Storage
import Graphlang.Store.Lens
import Graphlang.Store.Model
import Graphlang.Mesh.Sources
import Graphlang.Mesh.Stored
import Graphlang.Mesh.Types

/-!
# Unified storage and lenses across Kernel, Mesh, and Store

Closes the open duplication noted in `docs/consolidation.md` ("Two store interfaces and two
lens definitions (`Store/Store`, `Store/Lens` from pudding; `Kernel/Storage` from fos) now sit
side by side"):

1. **One lens hierarchy (`LawfulLens` ↔ `PuddingDB.Lens`).**
   - Every total `Fos.Core.Storage.LawfulLens S A` embeds faithfully into a partial
     `PuddingDB.Lens S A` (`toPuddingLens`), preserving `id` and `comp` (`toPuddingLens_id`,
     `toPuddingLens_comp`), so kernel row lenses (`rowLeftLens`, `rowRightLens`) compose
     directly with pudding's `Format.lens`.
   - Conversely, every total, put-idempotent `PuddingDB.Lens` induces a `Fos.Core.Storage.LawfulLens`
     (`toLawfulLens`).

2. **One storage-as-`Source` view (`graphStoreSource` ↔ `Source.ofModel` ↔ `Mesh/Stored.setStore`).**
   - Any `Fos.Core.Storage.GraphStore S H` at state `s` is a `Mesh.Source H` (`graphStoreSource`),
     just as `PuddingDB.Log.Model` is a `Mesh.Source Link` (`Source.ofModel`).
   - Writing new nodes to ANY lawful `GraphStore` (or `Stored.setStore`) preserves the rows of
     every existing handle (`graphStore_put_preserves_rows`) and preserves every `Source.Inhabits`
     typing over stored handles (`graphStore_put_preserves_inhabits`).
   - Symmetrically, any append-only growth `Model.Le s t` of pudding's `Log.Model` preserves
     rows (`ofModel_le_rows`) and every `Source.Inhabits` typing over stored links
     (`ofModel_le_preserves_inhabits`).
   - When a valid stored node in `PuddingDB.Log.Model` has no duplicate edge hashes, its Merkle
     hash coincides with `Mesh.Stored.setHash` (`model_node_setHash_eq`).
-/

namespace Graphlang.Mesh.UnifiedStorage

open Fos.Core.Storage
open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Stored
open Graphlang.Mesh.Rows

/-! ## 1. Unifying `Kernel/Storage.LawfulLens` and `Store/Lens.Lens` -/

/-- Embed any total `Fos.Core.Storage.LawfulLens S A` into a partial `PuddingDB.Lens S A`
with an explicit `create` constructor. -/
def toPuddingLensWithCreate {S A : Type} (l : LawfulLens S A)
    (create : A → Option S) (hcreate : ∀ a s, create a = some s → l.get s = a) :
    PuddingDB.Lens S A where
  get s := some (l.get s)
  put a s := some (l.set s a)
  create := create
  get_put s a h := by
    simp only [Option.some.injEq] at h
    rw [← h, l.set_get]
  put_get s s' a h := by
    simp only [Option.some.injEq] at h
    rw [← h, l.get_set]
  create_get a s h := by
    rw [hcreate a s h]

/-- Embed any total `Fos.Core.Storage.LawfulLens S A` into a partial `PuddingDB.Lens S A`. -/
def toPuddingLens {S A : Type} (l : LawfulLens S A) : PuddingDB.Lens S A :=
  toPuddingLensWithCreate l (fun _ => none) (fun _ _ h => by cases h)

/-- Functoriality on identity: `lensId` maps to `PuddingDB.Lens.id` on `get` and `put`. -/
theorem toPuddingLens_id (S : Type) (s a : S) :
    (toPuddingLens (lensId S)).get s = PuddingDB.Lens.id.get s ∧
    (toPuddingLens (lensId S)).put a s = PuddingDB.Lens.id.put a s :=
  ⟨rfl, rfl⟩

/-- Functoriality on composition: `lensComp l₁ l₂` maps to `PuddingDB.Lens.comp` on `get` and `put`. -/
theorem toPuddingLens_comp {S A B : Type} (l₁ : LawfulLens S A) (l₂ : LawfulLens A B)
    (s : S) (b : B) :
    (toPuddingLens (lensComp l₁ l₂)).get s =
      ((toPuddingLens l₁).comp (toPuddingLens l₂)).get s ∧
    (toPuddingLens (lensComp l₁ l₂)).put b s =
      ((toPuddingLens l₁).comp (toPuddingLens l₂)).put b s :=
  ⟨rfl, rfl⟩

/-- Conversely, any total, put-total, put-idempotent `PuddingDB.Lens` induces a `LawfulLens`. -/
def toLawfulLens {S A : Type} (l : PuddingDB.Lens S A)
    (getT : S → A) (hget : ∀ s, l.get s = some (getT s))
    (putT : S → A → S) (hput : ∀ s a, l.put a s = some (putT s a))
    (hputPut : ∀ s a b, putT (putT s a) b = putT s b) :
    LawfulLens S A where
  get := getT
  set := putT
  get_set s a := by
    have h := l.put_get s (putT s a) a (hput s a)
    rw [hget] at h
    exact Option.some.inj h
  set_get s := by
    have h := l.get_put s (getT s) (hget s)
    rw [hput] at h
    exact Option.some.inj h
  set_set := hputPut

/-- Kernel row endpoint lenses lifted into `PuddingDB.Lens`, composable with file formats. -/
def rowLeftPuddingLens : PuddingDB.Lens (Fos.Core.Finite.FNode × Fos.Core.Finite.FNode)
    Fos.Core.Finite.FNode :=
  toPuddingLens rowLeftLens

def rowRightPuddingLens : PuddingDB.Lens (Fos.Core.Finite.FNode × Fos.Core.Finite.FNode)
    Fos.Core.Finite.FNode :=
  toPuddingLens rowRightLens

/-! ## 2. Every `GraphStore` snapshot is a `Mesh.Source` -/

/-- View any `Fos.Core.Storage.GraphStore` snapshot `s` as a `Mesh.Source H`. -/
def graphStoreSource {S H : Type} (st : GraphStore S H) (s : S) : Source H where
  rows h := (st.getRows s h).getD []

/-- Writing `rs` to `Stored.setStore o st` yields a handle whose `Source` rows are the
canonical sorted set `canon o rs` (independent of write order or duplicate rows). -/
theorem setStore_source_canon {S H : Type} [DecidableEq H]
    (o : StrictOrder (H × H)) [DecidableRel o.lt]
    {st : GraphStore S H} (law : LawfulStore st) (s : S) (rs : List (H × H)) :
    let st' := setStore o st
    let (s', h) := st'.putRows s rs
    (graphStoreSource st' s').rows h = canon o rs := by
  dsimp only [graphStoreSource]
  rw [setStore_get_put o law s rs]
  rfl

/-- Writing to ANY lawful `GraphStore` leaves the `Source` rows of every previously stored
handle untouched. -/
theorem graphStore_put_preserves_rows {S H : Type} {st : GraphStore S H} (law : LawfulStore st)
    (s : S) (rs : List (H × H)) {h : H} {rs' : List (H × H)}
    (hget : st.getRows s h = some rs') :
    (graphStoreSource st (st.putRows s rs).1).rows h = (graphStoreSource st s).rows h := by
  simp only [graphStoreSource, law.get_put_mono s rs h rs' hget, hget]

/-- Helper: if two `Source`s agree on `rows` over a closed subset of nodes `Dom` (every node
reached from `Dom` stays in `Dom` and has identical rows), then `Source.Inhabits` is preserved
from `S` to `S'`. -/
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

/-- A handle `h` is closed in a `GraphStore` snapshot `s` if it is present and every referenced
child handle is also present (normal DAG invariant for stored nodes). -/
def ClosedStore {S H : Type} (st : GraphStore S H) (s : S) : Prop :=
  ∀ h rs l r, st.getRows s h = some rs → (l, r) ∈ rs →
    (st.getRows s l).isSome ∧ (st.getRows s r).isSome

/-- **Theorem (Lawful `GraphStore` Writes Preserve All Existing Typings):**
    In any closed lawful `GraphStore` (including `logStore`, `addrStore`, and `Stored.setStore`),
    writing new rows never invalidates any existing `Source.Inhabits` typing! -/
theorem graphStore_put_preserves_inhabits {S H : Type} [DecidableEq H]
    {st : GraphStore S H} (law : LawfulStore st)
    (s : S) (hclosed : ClosedStore st s) (rs : List (H × H))
    {rd : H → Reading H} {T w : H}
    (hT : (st.getRows s T).isSome) (hw : (st.getRows s w).isSome)
    (h : Source.Inhabits (graphStoreSource st s) rd T w) :
    Source.Inhabits (graphStoreSource st (st.putRows s rs).1) rd T w := by
  apply inhabits_of_agree_on (fun a => (st.getRows s a).isSome)
  · intro a ha
    cases hget : st.getRows s a with
    | none => simp [hget] at ha
    | some rs' => exact graphStore_put_preserves_rows law s rs hget
  · intro a l r ha hmem
    cases hget : st.getRows s a with
    | none => simp [hget] at ha
    | some rs' =>
      simp only [graphStoreSource, hget, Option.getD_some] at hmem
      exact hclosed a rs' l r hget hmem
  · exact hT
  · exact hw
  · exact h

/-! ## 3. Bridging `PuddingDB.Log.Model` to `Source`, `Inhabits`, and `Mesh/Stored.setHash` -/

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
