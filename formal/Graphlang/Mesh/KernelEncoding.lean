import Graphlang.Mesh.Sources
import Graphlang.Mesh.Data
import Graphlang.Mesh.Chain
import Graphlang.Mesh.Stream
import Graphlang.Mesh.Group
import Graphlang.Mesh.ModalSystem
import Graphlang.Kernel.String

/-!
# Mesh Protocols Encoded Directly as Kernel Rows (`Source.ofFNode`)

Closes the main remaining formal item in `docs/consolidation.md` ("Stating streams, grants,
chains and modalities as kernel rows, and proving those encodings agree with the models here"):

Every `Mesh` protocol abstraction is encoded purely as an `FNode` (finite set of ordered pairs
`(L, R)` under `Source.ofFNode`) using `Data.enc` keys, with exact refinement theorems:

1. **Grants & Attenuation (`grantNode`, `grantNarrowNode`):**
   - `grantNode_permits_iff`: reading row lookup under `Source.ofFNode` agrees with path membership.
   - `grantNode_narrow_iff`: narrowing two grants is exact row intersection (cannot widen).
2. **Causal Hash Chains (`chainNode`):**
   - `chainNode_head_eq` and `chainNode_seen_iff`: `"head"` and `"seen"` rows uniquely recover
     `ChainState String`.
   - `chainNode_admit_refines`: admitting a message via `Mesh.Chain.admit` updates `"head"` and
     retains every previously `"seen"` hash as a row in the kernel node.
3. **Streams (`streamUnfoldNode`, `streamTakeNode`):**
   - `streamTakeNode_exact`: walking `"head"`/`"tail"` rows in `Source.ofFNode` recovers
     `Producer.take n s` bit-for-bit.
   - `streamTakeNode_bisim`: bisimilar streams produce identical kernel row walks at every depth.
4. **Groups & Quorums (`groupNode`):**
   - `groupNode_member_iff` & `groupNode_threshold_eq`: members and quorum threshold are read
     directly off kernel rows.
   - `groupNode_quorum_agreement`: two quorums checked against `groupNode g` agree on every
     honest proposal (refining `Mesh.Group.group_quorum_agreement`).
5. **Substructural Modalities (`modeNode`, `modeOfNode`):**
   - `modeOfNode_modeNode`: `linear`, `affine`, `relevant`, and `unrestricted` round-trip
     faithfully through pure kernel rows (`"weaken"` / `"contract"`).
-/

namespace Graphlang.Mesh.KernelEncoding

open Fos.Core.Finite
open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Modal
open Graphlang.Mesh.Group

/-! ## Helper key/value encodings in `FNode` -/

abbrev encStr (s : String) : FNode := Data.enc (.str s)
abbrev encNat (n : Nat) : FNode := Data.enc (.int (Int.ofNat n))

theorem encStr_inj {a b : String} (h : encStr a = encStr b) : a = b := by
  have h1 := Data.enc_inj h
  cases h1
  rfl

theorem encNat_inj {a b : Nat} (h : encNat a = encNat b) : a = b := by
  have h1 := Data.enc_inj h
  cases h1
  rfl

private theorem ofFNode_rows_ofFRows (rs : List (FNode × FNode)) :
    Source.ofFNode.rows (ofFRows rs) = rs := by
  simp [Source.ofFNode, fRows_ofFRows]

private theorem mem_ofFNode_under_ofFRows {rs : List (FNode × FNode)} {v k : FNode} :
    v ∈ Source.ofFNode.under (ofFRows rs) k ↔ (v, k) ∈ rs := by
  rw [Source.mem_under, ofFNode_rows_ofFRows]

private theorem under_ofFRows_eq {rs : List (FNode × FNode)} {k : FNode} :
    Source.ofFNode.under (ofFRows rs) k =
      rs.filterMap fun p => if p.2 = k then some p.1 else none := by
  simp [Source.under, ofFNode_rows_ofFRows]

/-! ## 1. Grants and Attenuation as Kernel Rows -/

def allowVal : FNode := encStr "allow"

/-- Encode a finite allow-list grant as kernel rows `(allowVal, encStr path)`. -/
def grantNode (allowed : List String) : FNode :=
  ofFRows (allowed.map fun p => (allowVal, encStr p))

/-- Check whether a kernel grant node permits path `p`. -/
def grantPermits (g : FNode) (p : String) : Bool :=
  (Source.ofFNode.under g (encStr p)).contains allowVal

/-- Attenuate (narrow) two kernel grant nodes by intersecting their rows. -/
def grantNarrow (g₁ g₂ : FNode) : FNode :=
  ofFRows ((Source.ofFNode.rows g₁).filter fun row => (Source.ofFNode.rows g₂).contains row)

theorem grantNode_permits_iff (allowed : List String) (p : String) :
    grantPermits (grantNode allowed) p = true ↔ p ∈ allowed := by
  unfold grantPermits grantNode
  rw [List.contains_iff_exists_mem_beq]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    simp only [beq_iff_eq] at hbeq
    subst hbeq
    rw [mem_ofFNode_under_ofFRows] at hx
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hx
    simp only [Prod.mk.injEq] at heq
    exact encStr_inj heq.2 ▸ hq
  · intro hp
    refine ⟨allowVal, ?_, beq_self_eq_true _⟩
    rw [mem_ofFNode_under_ofFRows]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩

/-- Attenuation in kernel rows is exact permission intersection: it can never widen a grant. -/
theorem grantNode_narrow_iff (a b : List String) (p : String) :
    grantPermits (grantNarrow (grantNode a) (grantNode b)) p = true ↔ p ∈ a ∧ p ∈ b := by
  unfold grantPermits grantNarrow grantNode
  rw [List.contains_iff_exists_mem_beq]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    simp only [beq_iff_eq] at hbeq
    subst hbeq
    rw [mem_ofFNode_under_ofFRows, ofFNode_rows_ofFRows, ofFNode_rows_ofFRows, List.mem_filter] at hx
    obtain ⟨ha, hb⟩ := hx
    rw [List.contains_iff_exists_mem_beq] at hb
    obtain ⟨y, hy, hyEq⟩ := hb
    simp only [beq_iff_eq] at hyEq
    subst hyEq
    obtain ⟨qa, hqa, heqa⟩ := List.mem_map.mp ha
    obtain ⟨qb, hqb, heqb⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at heqa heqb
    exact ⟨encStr_inj heqa.2 ▸ hqa, encStr_inj heqb.2 ▸ hqb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨allowVal, ?_, beq_self_eq_true _⟩
    rw [mem_ofFNode_under_ofFRows, ofFNode_rows_ofFRows, ofFNode_rows_ofFRows, List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨p, ha, rfl⟩, ?_⟩
    rw [List.contains_iff_exists_mem_beq]
    exact ⟨(allowVal, encStr p), List.mem_map.mpr ⟨p, hb, rfl⟩, beq_self_eq_true _⟩

theorem grantNarrow_attenuates (a b : List String) (p : String) :
    grantPermits (grantNarrow (grantNode a) (grantNode b)) p = true →
      grantPermits (grantNode a) p = true ∧ grantPermits (grantNode b) p = true := by
  rw [grantNode_narrow_iff, grantNode_permits_iff, grantNode_permits_iff]
  exact id

/-! ## 2. Causal Hash Chains (`Mesh/Chain`) as Kernel Rows -/

abbrev headKey : FNode := encStr "head"
abbrev seenKey : FNode := encStr "seen"

private theorem headKey_ne_seenKey : headKey ≠ seenKey := fun h =>
  absurd (encStr_inj h) (by decide)

/-- Encode a `ChainState String` as kernel rows:
- `(encStr st.head, headKey)`
- `(encStr h, seenKey)` for every `h ∈ st.seen`. -/
def chainNode (st : ChainState String) : FNode :=
  ofFRows ((encStr st.head, headKey) :: st.seen.map fun h => (encStr h, seenKey))

theorem chainNode_head_eq (st : ChainState String) :
    Source.ofFNode.under (chainNode st) headKey = [encStr st.head] := by
  unfold chainNode
  rw [under_ofFRows_eq]
  simp only [List.filterMap_cons, ↓reduceIte]
  have hnil : (st.seen.map fun h => (encStr h, seenKey)).filterMap
      (fun p => if p.2 = headKey then some p.1 else none) = [] := by
    induction st.seen with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      have hne : seenKey ≠ headKey := headKey_ne_seenKey.symm
      simp [hne, ih]
  rw [hnil]

theorem chainNode_seen_iff (st : ChainState String) (h : String) :
    encStr h ∈ Source.ofFNode.under (chainNode st) seenKey ↔ h ∈ st.seen := by
  unfold chainNode
  rw [mem_ofFNode_under_ofFRows]
  simp only [List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro (⟨_, hks⟩ | hm)
    · exact False.elim (headKey_ne_seenKey hks.symm)
    · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at heq
      exact encStr_inj heq.1 ▸ hx
  · intro hh
    exact Or.inr (List.mem_map.mpr ⟨h, hh, rfl⟩)

/-- Delivering a message `m` extending `st.head` updates the `"head"` row to `hash m` and
preserves all previously seen hashes (adding `hash m` to `"seen"`). -/
theorem chainNode_deliver_refines {B : Type} (hash : Msg String B → String)
    (st : ChainState String) (m : Msg String B)
    (hprev : m.prev = st.head) (hfresh : hash m ∉ st.seen) :
    let (st', res) := Graphlang.Mesh.admit hash st m
    res = .accepted ∧
    Source.ofFNode.under (chainNode st') headKey = [encStr (hash m)] ∧
    (∀ h, encStr h ∈ Source.ofFNode.under (chainNode st') seenKey ↔ h = hash m ∨ h ∈ st.seen) := by
  simp only [Graphlang.Mesh.admit, hfresh, hprev, ↓reduceIte]
  refine ⟨trivial, chainNode_head_eq _, fun h => ?_⟩
  rw [chainNode_seen_iff]
  simp [List.mem_cons]

/-! ## 3. Streams (`Mesh/Stream`) as Kernel Rows -/

abbrev tailKey : FNode := encStr "tail"

private theorem headKey_ne_tailKey : headKey ≠ tailKey := fun h =>
  absurd (encStr_inj h) (by decide)

/-- Unfold `n` steps of a `Producer String` into nested kernel rows:
- empty node `fZero` when ended or fuel exhausted,
- `ofFRows [(encStr a, headKey), (rest, tailKey)]` when emitting `a`. -/
def streamUnfoldNode (p : Producer String) : Nat → p.State → FNode
  | 0, _ => fZero
  | n + 1, s =>
    match p.next s with
    | none => fZero
    | some (a, s') => ofFRows [(encStr a, headKey), (streamUnfoldNode p n s', tailKey)]

/-- Walk `n` steps of a kernel stream node via `Source.ofFNode.under` on `"head"` / `"tail"`,
returning the encoded item `FNode`s. -/
def streamTakeNode : Nat → FNode → List FNode
  | 0, _ => []
  | n + 1, node =>
    match Source.ofFNode.under node headKey, Source.ofFNode.under node tailKey with
    | [v], [rest] => v :: streamTakeNode n rest
    | _, _ => []

/-- Walking the kernel row encoding for `n` steps recovers `(p.take n s).map encStr` bit-for-bit. -/
theorem streamTakeNode_exact (p : Producer String) :
    ∀ (n : Nat) (s : p.State), streamTakeNode n (streamUnfoldNode p n s) = (p.take n s).map encStr
  | 0, _ => rfl
  | n + 1, s => by
    unfold streamUnfoldNode Producer.take
    cases hnext : p.next s with
    | none =>
      unfold streamTakeNode
      simp [Source.under, Source.ofFNode, fZero, fRows, frowListToList]
    | some pair =>
      obtain ⟨a, s'⟩ := pair
      unfold streamTakeNode
      have hh : Source.ofFNode.under
          (ofFRows [(encStr a, headKey), (streamUnfoldNode p n s', tailKey)]) headKey = [encStr a] := by
        rw [under_ofFRows_eq]
        simp [headKey_ne_tailKey.symm]
      have ht : Source.ofFNode.under
          (ofFRows [(encStr a, headKey), (streamUnfoldNode p n s', tailKey)]) tailKey =
          [streamUnfoldNode p n s'] := by
        rw [under_ofFRows_eq]
        simp [headKey_ne_tailKey]
      rw [hh, ht]
      exact congrArg (encStr a :: ·) (streamTakeNode_exact p n s')

/-- Bisimilar streams yield identical kernel row walks at every finite depth `n`. -/
theorem streamTakeNode_bisim {p q : Producer String} {s : p.State} {t : q.State}
    (hb : Producer.Bisim p q s t) (n : Nat) :
    streamTakeNode n (streamUnfoldNode p n s) = streamTakeNode n (streamUnfoldNode q n t) := by
  rw [streamTakeNode_exact, streamTakeNode_exact, Producer.bisim_iff_take.mp hb n]

/-! ## 4. Groups and Quorums (`Mesh/Group`) as Kernel Rows -/

abbrev memberKey : FNode := encStr "member"
abbrev thresholdKey : FNode := encStr "threshold"

private theorem thresholdKey_ne_memberKey : thresholdKey ≠ memberKey := fun h =>
  absurd (encStr_inj h) (by decide)

/-- Encode a quorum group (`members`, `threshold`) directly as kernel rows:
- `(encNat threshold, thresholdKey)`
- `(encStr m, memberKey)` for every `m ∈ members`. -/
def groupNode (members : List String) (threshold : Nat) : FNode :=
  ofFRows ((encNat threshold, thresholdKey) :: members.map fun m => (encStr m, memberKey))

theorem groupNode_threshold_eq (members : List String) (threshold : Nat) :
    Source.ofFNode.under (groupNode members threshold) thresholdKey = [encNat threshold] := by
  unfold groupNode
  rw [under_ofFRows_eq]
  simp only [List.filterMap_cons, ↓reduceIte]
  have hnil : (members.map fun m => (encStr m, memberKey)).filterMap
      (fun p => if p.2 = thresholdKey then some p.1 else none) = [] := by
    induction members with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      have hne : memberKey ≠ thresholdKey := thresholdKey_ne_memberKey.symm
      simp [hne, ih]
  rw [hnil]

theorem groupNode_member_iff (members : List String) (threshold : Nat) (m : String) :
    encStr m ∈ Source.ofFNode.under (groupNode members threshold) memberKey ↔ m ∈ members := by
  unfold groupNode
  rw [mem_ofFNode_under_ofFRows]
  simp only [List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro (⟨_, htm⟩ | hm)
    · exact False.elim (thresholdKey_ne_memberKey htm.symm)
    · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at heq
      exact encStr_inj heq.1 ▸ hx
  · intro hm
    exact Or.inr (List.mem_map.mpr ⟨m, hm, rfl⟩)

/-- **Theorem (Quorum Agreement Over Kernel-Encoded Groups):**
Any two threshold certificates over the members stored under `memberKey` in `groupNode ms k`
intersect at an honest member and agree on the committed value (refining
`Mesh.Group.group_quorum_agreement`). -/
theorem groupNode_quorum_agreement {V : Type} (ms : List String) (f k : Nat)
    (isByz : String → Bool) (hByz : ms.countP isByz ≤ f)
    (voteRecord : Nat → String → V → Prop)
    (hHonestSingle : ∀ r m v₁ v₂,
      encStr m ∈ Source.ofFNode.under (groupNode ms k) memberKey →
      isByz m = false → voteRecord r m v₁ → voteRecord r m v₂ → v₁ = v₂)
    (hThresh : 2 * k > ms.length + f)
    {c₁ c₂ : GroupCert String V} (hRound : c₁.round = c₂.round)
    (h₁ : ValidThresholdCert ms k voteRecord c₁)
    (h₂ : ValidThresholdCert ms k voteRecord c₂) :
    c₁.val = c₂.val :=
  group_quorum_agreement ms f k isByz hByz voteRecord
    (fun r m v₁ v₂ hm => hHonestSingle r m v₁ v₂ ((groupNode_member_iff ms k m).mpr hm))
    hThresh hRound h₁ h₂

/-! ## 5. Substructural Modalities (`StructuralRules`) as Kernel Rows -/

abbrev weakenKey : FNode := encStr "weaken"
abbrev contractKey : FNode := encStr "contract"

private theorem weakenKey_ne_contractKey : weakenKey ≠ contractKey := fun h =>
  absurd (encStr_inj h) (by decide)

/-- Encode any substructural modality (`linear`, `affine`, `relevant`, `unrestricted`) as pure
kernel rows (`(fOne, weakenKey)` if weakening allowed, `(fOne, contractKey)` if contraction allowed). -/
def modeNode (r : StructuralRules) : FNode :=
  ofFRows ((if r.weaken then [(fOne, weakenKey)] else []) ++
           (if r.contract then [(fOne, contractKey)] else []))

/-- Decode a substructural modality directly from its kernel rows. -/
def modeOfNode (n : FNode) : StructuralRules :=
  { weaken := !(Source.ofFNode.under n weakenKey).isEmpty
    contract := !(Source.ofFNode.under n contractKey).isEmpty }

/-- Exact round-trip for all four modalities in the substructural diamond. -/
theorem modeOfNode_modeNode (r : StructuralRules) : modeOfNode (modeNode r) = r := by
  cases r with
  | mk w c =>
    cases w <;> cases c <;>
    · simp [modeOfNode, modeNode, under_ofFRows_eq, weakenKey_ne_contractKey, weakenKey_ne_contractKey.symm]

end Graphlang.Mesh.KernelEncoding
