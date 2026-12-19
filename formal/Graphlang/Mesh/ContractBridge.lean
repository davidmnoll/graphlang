import Graphlang.Mesh.Contract
import Graphlang.Mesh.ModalDependent
import Graphlang.Mesh.Sources
import Graphlang.Mesh.Data

/-!
# Bridging robo1 nominal contracts (`Mesh/Contract`) into `MDep` (`Mesh/ModalDependent`)

Compiles any robo1 nominal telescope contract (`List Field` with indexed identities) into a
modal dependent product over `Source.ofFNode` where every field is marked `StructuralRules.linear`
(exact one witness per declared field, no omission or duplication).

Proves exact equivalence (`contract_mdep_iff`): for any duplicate-free field telescope,
`Contract.validate env fields ws` succeeds **if and only if** `MDep.check` accepts the compiled
witness record — unifying robo1's nominal contracts and fos/mesh's modal dependent checker into
one checking mechanism (`MDep.check`).
-/

namespace Graphlang.Mesh.ContractBridge

open Fos.Core.Finite
open Graphlang.Mesh
open Graphlang.Mesh.Source
open Graphlang.Mesh.Modal
open Graphlang.Mesh.Data

/-- Encode a nominal contract witness `{type, id, indices}` as an `FNode`. -/
def encWitness (w : Witness) : FNode :=
  ofFRows [
    (encStr w.type, fIndex 0),
    (encStr w.id, fIndex 1),
    (encList (w.indices.map encStr), fIndex 2)
  ]

theorem encWitness_inj {w₁ w₂ : Witness} (h : encWitness w₁ = encWitness w₂) : w₁ = w₂ := by
  have hr := congrArg fRows h
  simp only [encWitness, fRows_ofFRows, List.cons.injEq, Prod.mk.injEq, and_true] at hr
  obtain ⟨ht, hi, hix⟩ := hr
  cases w₁; cases w₂
  simp only [Witness.mk.injEq]
  exact ⟨encStr_inj ht, encStr_inj hi, map_inj encStr_inj (encList_inj hix)⟩

/-- Encode a field's type tag as an `FNode` (distinct from `fZero` and from any root type). -/
def fieldTypeTag (name : String) : FNode :=
  FNode.row fOne (encStr name)

theorem fieldTypeTag_inj {a b : String} (h : fieldTypeTag a = fieldTypeTag b) : a = b :=
  encStr_inj (row_inj h).2

/-- The compiled modal product type node for a non-empty contract telescope. -/
def contractTypeNode (fields : List Field) : FNode :=
  ofFRows (fields.map fun f => (fieldTypeTag f.name, encStr f.name))

/-- The compiled witness record node `(encWitness wᵢ, encStr fᵢ.name)`. -/
def contractRecordNode (fields : List Field) (ws : List Witness) : FNode :=
  ofFRows ((fields.zip ws).map fun (f, w) => (encWitness w, encStr f.name))

/-- Accumulate the prefix environments along a telescope `(env_0, f_0, w_0), ...` so each field's
dependent indices resolve against all earlier fields. -/
def prefixEnvs (env : Env) : List Field → List Witness → List (String × Field × Option (List String))
  | [], _ => []
  | _, [] => []
  | f :: fs, w :: ws =>
    (f.name, f, expected env f) :: prefixEnvs ((f.name, w) :: env) fs ws

/-- Check a single encoded witness node against a field's nominal type and expected indices. -/
def matchFieldNode (f : Field) (exp : Option (List String)) (n : FNode) : Bool :=
  match fRows n with
  | [(tyNode, _), (_, _), (idxNode, _)] =>
    match exp with
    | some idxs => tyNode == encStr f.type && idxNode == encList (idxs.map encStr)
    | none => false
  | _ => false

theorem matchFieldNode_encWitness (f : Field) (exp : Option (List String)) (w : Witness) :
    matchFieldNode f exp (encWitness w) = true ↔ w.type = f.type ∧ exp = some w.indices := by
  unfold matchFieldNode encWitness
  rw [fRows_ofFRows]
  cases exp with
  | none => simp
  | some idxs =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
    constructor
    · rintro ⟨ht, hi⟩
      exact ⟨encStr_inj ht, (map_inj encStr_inj (encList_inj hi)).symm⟩
    · rintro ⟨ht, hi⟩
      rw [ht, hi]
      exact ⟨rfl, rfl⟩

/-- The modal dependent reading for a compiled contract telescope:
- `contractTypeNode fields` is a `.product` (unrestricted outer record),
- every `fieldTypeTag name` is a linear `.base` check enforcing `w.type = f.type ∧ expected env f = some w.indices`. -/
def contractReading (env : Env) (fields : List Field) (ws : List Witness) (n : FNode) :
    MReading FNode :=
  if n == contractTypeNode fields then
    .plain .product false StructuralRules.unrestricted
  else
    let tbl := prefixEnvs env fields ws
    match tbl.find? (fun e => fieldTypeTag e.1 == n) with
    | some (_, f, exp) => .plain (.base (matchFieldNode f exp)) false StructuralRules.linear
    | none => .plain (.base fun _ => false) false StructuralRules.linear

/-- Every field in a compiled contract record is marked `StructuralRules.linear` (exact 1 witness
per field name, preventing both omission and duplicate field entries). -/
def contractFieldMode (_fs : List FNode) (_n : FNode) : StructuralRules :=
  StructuralRules.linear

private theorem filterMap_zip_under {fields : List Field} {ws : List Witness}
    (hlen : fields.length = ws.length) (hnd : (fields.map (·.name)).Nodup)
    {i : Nat} (hi : i < fields.length) :
    Source.ofFNode.under (contractRecordNode fields ws) (encStr fields[i].name) =
      [encWitness (ws[i]'(hlen ▸ hi))] := by
  induction fields generalizing ws i with
  | nil => simp at hi
  | cons f fs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hlen' : fs.length = ws'.length := by simp at hlen; exact hlen
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnot, hnd'⟩ := hnd
      cases i with
      | zero =>
        simp only [Source.under, Source.ofFNode, contractRecordNode, List.zip_cons_cons,
          List.map_cons, fRows_ofFRows, List.filterMap_cons, List.getElem_cons_zero, ↓reduceIte]
        have hnil : ((fs.zip ws').map fun p => (encWitness p.2, encStr p.1.name)).filterMap
            (fun p => if p.2 = encStr f.name then some p.1 else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          rw [List.mem_map] at hp
          obtain ⟨⟨f', w'⟩, hmem, rfl⟩ := hp
          have hf' : f' ∈ fs := (List.of_mem_zip hmem).1
          have hne : f'.name ≠ f.name := fun heq => hnot (heq ▸ List.mem_map.2 ⟨f', hf', rfl⟩)
          have hne' : encStr f'.name ≠ encStr f.name := fun heq => hne (encStr_inj heq)
          simp [hne']
        rw [hnil]
      | succ i' =>
        have hi' : i' < fs.length := by simp at hi; omega
        have hfne : f.name ≠ fs[i'].name := fun heq =>
          hnot (heq ▸ List.mem_map.2 ⟨fs[i'], List.getElem_mem hi', rfl⟩)
        have hne' : encStr f.name ≠ encStr fs[i'].name := fun heq => hfne (encStr_inj heq)
        have hsub := ih hlen' hnd' hi'
        simp only [Source.under, Source.ofFNode, contractRecordNode, List.zip_cons_cons,
          List.map_cons, fRows_ofFRows, List.filterMap_cons, List.getElem_cons_succ,
          hne', ↓reduceIte] at hsub ⊢
        exact hsub

private theorem find_prefixEnvs_at {env : Env} {fields : List Field} {ws : List Witness}
    (hlen : fields.length = ws.length) (hnd : (fields.map (·.name)).Nodup)
    {f : Field} {exp : Option (List String)}
    (hmem : (f.name, f, exp) ∈ prefixEnvs env fields ws) :
    (prefixEnvs env fields ws).find? (fun e => fieldTypeTag e.1 == fieldTypeTag f.name) =
      some (f.name, f, exp) := by
  induction fields generalizing env ws with
  | nil => simp [prefixEnvs] at hmem
  | cons hd tl ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hlen' : tl.length = ws'.length := by simp at hlen; exact hlen
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnot, hnd'⟩ := hnd
      simp only [prefixEnvs, List.mem_cons, List.find?_cons] at hmem ⊢
      rcases hmem with heq | htail
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨h1, rfl, rfl⟩ := heq
        simp
      · have hne : hd.name ≠ f.name := by
          intro heq
          have hfin : ∀ (e : Env) (fs : List Field) (ws : List Witness) (x : String × Field × Option (List String)),
              x ∈ prefixEnvs e fs ws → x.1 ∈ fs.map (·.name) := by
            intro e fs
            induction fs generalizing e with
            | nil => intro ws x hx; simp [prefixEnvs] at hx
            | cons a as iha =>
              intro ws x hx
              cases ws with
              | nil => simp [prefixEnvs] at hx
              | cons b bs =>
                simp only [prefixEnvs, List.mem_cons, List.map_cons] at hx ⊢
                rcases hx with rfl | hrest
                · exact .inl rfl
                · exact .inr (iha _ _ _ hrest)
          exact hnot (heq ▸ hfin _ tl ws' (f.name, f, exp) htail)
        have htagNe : (fieldTypeTag hd.name == fieldTypeTag f.name) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun h => hne (fieldTypeTag_inj h)
        rw [htagNe]
        exact ih hlen' hnd' htail

private theorem fieldTypeTag_ne_contractTypeNode (fields : List Field) (name : String) :
    fieldTypeTag name ≠ contractTypeNode fields := by
  intro heq
  have hr := congrArg fRows heq
  rw [contractTypeNode, fRows_ofFRows] at hr
  simp only [fieldTypeTag, FNode.row, fRows, frowListToList] at hr
  cases fields with
  | nil => simp at hr
  | cons f fs =>
    cases fs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at hr
      have h1 := congrArg fRows hr.1.1
      simp [fOne, FNode.row, fRows, frowListToList] at h1
      have h2 := congrArg fRows h1.1
      simp [fZero, fRows, frowListToList] at h2
    | cons _ _ =>
      simp at hr

private theorem contractTypeNode_not_isUnit (fields : List Field) :
    Source.ofFNode.isUnit (contractTypeNode fields) = false := by
  simp only [Source.isUnit, Source.ofFNode, contractTypeNode, fRows_ofFRows]
  cases fields with
  | nil => rfl
  | cons f fs =>
    cases fs with
    | nil =>
      simp [fieldTypeTag, FNode.row, fRows, frowListToList]
    | cons _ _ => rfl

private theorem fieldTypeTag_not_isUnit (name : String) :
    Source.ofFNode.isUnit (fieldTypeTag name) = false := by
  unfold Source.isUnit Source.ofFNode fieldTypeTag
  simp [FNode.row, fRows, frowListToList, fOne]

/-- Clean `Nodup` version of `validate` ↔ `prefixEnvs` pointwise check. -/
private theorem validate_isSome_iff_nodup (env : Env) :
    ∀ (fields : List Field) (ws : List Witness) (hlen : fields.length = ws.length),
      (fields.map (·.name)).Nodup →
      ((validate env fields ws).isSome = true ↔
        ∀ i (hi : i < fields.length),
          let f := fields[i]
          let w := ws[i]'(hlen ▸ hi)
          ∃ exp, (prefixEnvs env fields ws).find? (fun e => fieldTypeTag e.1 == fieldTypeTag f.name) =
              some (f.name, f, exp) ∧
            w.type = f.type ∧ exp = some w.indices)
  | [], [], _, _ => by simp [validate]
  | f :: fs, w :: ws, hlen, hnd => by
    have hlen' : fs.length = ws.length := by simp at hlen; exact hlen
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    have ih := validate_isSome_iff_nodup ((f.name, w) :: env) fs ws hlen' hnd'
    constructor
    · intro hval i hi
      simp only [validate] at hval
      split at hval
      · rename_i hc
        cases i with
        | zero =>
          refine ⟨expected env f, ?_, hc.1, hc.2⟩
          simp [prefixEnvs]
        | succ i' =>
          have hi' : i' < fs.length := by simp at hi; omega
          obtain ⟨exp, hfind, ht, hix⟩ := ih.mp hval i' hi'
          have hne : f.name ≠ fs[i'].name := fun heq =>
            hnot (heq ▸ List.mem_map.2 ⟨fs[i'], List.getElem_mem hi', rfl⟩)
          have htagNe : (fieldTypeTag f.name == fieldTypeTag fs[i'].name) = false := by
            simp only [beq_eq_false_iff_ne]
            exact fun h => hne (fieldTypeTag_inj h)
          refine ⟨exp, ?_, ht, hix⟩
          simp only [List.getElem_cons_succ, prefixEnvs, List.find?_cons, htagNe]
          exact hfind
      · simp at hval
    · intro hall
      obtain ⟨exp0, hfind0, ht0, hix0⟩ := hall 0 (by simp)
      simp only [List.getElem_cons_zero, prefixEnvs, List.find?_cons, beq_self_eq_true,
        Option.some.injEq, Prod.mk.injEq] at hfind0
      have hexp0 : expected env f = exp0 := hfind0.2.2
      have hok : w.type = f.type ∧ expected env f = some w.indices := ⟨ht0, hexp0.trans hix0⟩
      simp only [validate, hok]
      apply ih.mpr
      intro i' hi'
      obtain ⟨exp, hfind, ht, hix⟩ := hall (i' + 1) (by simp; omega)
      have hne : f.name ≠ fs[i'].name := fun heq =>
        hnot (heq ▸ List.mem_map.2 ⟨fs[i'], List.getElem_mem hi', rfl⟩)
      have htagNe : (fieldTypeTag f.name == fieldTypeTag fs[i'].name) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun h => hne (fieldTypeTag_inj h)
      simp only [List.getElem_cons_succ, prefixEnvs, List.find?_cons, htagNe] at hfind
      exact ⟨exp, hfind, ht, hix⟩

/-- **Main Bridge Theorem (Robo1 Nominal Contracts = Modal Dependent Products in `MDep`):**
    For any non-empty contract telescope `fields` with distinct field names and witnesses `ws`
    of matching length:
    `Contract.validate env fields ws` succeeds **if and only if** `MDep.check` accepts the
    compiled witness record against the compiled linear modal product type! -/
theorem contract_mdep_iff (env : Env) (fields : List Field) (ws : List Witness)
    (hne : fields ≠ []) (hlen : fields.length = ws.length) (hnd : (fields.map (·.name)).Nodup) :
    (validate env fields ws).isSome = true ↔
      MDep.check Source.ofFNode (contractReading env fields ws) (fun _ _ => false)
        contractFieldMode 2 [] (contractTypeNode fields) (contractRecordNode fields ws) = true := by
  rw [validate_isSome_iff_nodup env fields ws hlen hnd]
  have hnotUnit := contractTypeNode_not_isUnit fields
  have hrowsEq : Source.ofFNode.rows (contractTypeNode fields) =
      fields.map (fun f => (fieldTypeTag f.name, encStr f.name)) := by
    simp [Source.ofFNode, contractTypeNode, fRows_ofFRows]
  have hrowsNe : (Source.ofFNode.rows (contractTypeNode fields)).isEmpty = false := by
    rw [hrowsEq]
    cases fields with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  unfold MDep.check
  simp only [MDep.resolveAll, contractReading, beq_self_eq_true, ↓reduceIte,
    List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, hnotUnit]
  rw [hrowsNe, hrowsEq]
  simp only [Bool.not_false, Bool.true_and, contractFieldMode, StructuralRules.linear,
    Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_map]
  constructor
  · intro hall p hp
    obtain ⟨f, hf, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨exp, hfind, ht, hix⟩ := hall i hi
    dsimp only
    rw [filterMap_zip_under hlen hnd hi]
    have hneRoot : (fieldTypeTag fields[i].name == contractTypeNode fields) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fieldTypeTag_ne_contractTypeNode fields fields[i].name
    have hnotUnitF := fieldTypeTag_not_isUnit fields[i].name
    unfold MDep.check
    simp only [MDep.resolveAll, contractReading, hneRoot, Bool.false_eq_true, ↓reduceIte,
      hfind, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, hnotUnitF]
    have hrowsF : (Source.ofFNode.rows (fieldTypeTag fields[i].name)).isEmpty = false := by
      simp [Source.ofFNode, fieldTypeTag, FNode.row, fRows, frowListToList]
    simp only [hrowsF, Bool.not_false, Bool.true_and]
    exact (matchFieldNode_encWitness fields[i] exp (ws[i]'(hlen ▸ hi))).mpr ⟨ht, hix⟩
  · intro hall i hi
    have hfi := hall (fieldTypeTag fields[i].name, encStr fields[i].name)
      ⟨fields[i], List.getElem_mem hi, rfl⟩
    dsimp only at hfi
    rw [filterMap_zip_under hlen hnd hi] at hfi
    have hneRoot : (fieldTypeTag fields[i].name == contractTypeNode fields) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fieldTypeTag_ne_contractTypeNode fields fields[i].name
    have hnotUnitF := fieldTypeTag_not_isUnit fields[i].name
    unfold MDep.check at hfi
    simp only [MDep.resolveAll, contractReading, hneRoot, Bool.false_eq_true, ↓reduceIte] at hfi
    cases hfnd : (prefixEnvs env fields ws).find? (fun e => fieldTypeTag e.1 == fieldTypeTag fields[i].name) with
    | none =>
      rw [hfnd] at hfi
      simp [hnotUnitF] at hfi
    | some entry =>
      obtain ⟨nm, f', exp⟩ := entry
      have hfindMem := List.mem_of_find?_eq_some hfnd
      have hpred := List.find?_some hfnd
      simp only [beq_iff_eq] at hpred
      have hnm : nm = fields[i].name := fieldTypeTag_inj hpred
      subst hnm
      -- `f' = fields[i]` because `fields` has distinct names
      have hfeq : f' = fields[i] := by
        have haux : ∀ (e : Env) (fs : List Field) (ws' : List Witness),
            (fs.map (·.name)).Nodup →
            ∀ (k : String) (x : Field) (ex : Option (List String)),
              (k, x, ex) ∈ prefixEnvs e fs ws' →
              ∀ (y : Field), y ∈ fs → y.name = k → x = y := by
          intro e fs
          induction fs generalizing e with
          | nil => intro _ _ _ _ _ hm; simp [prefixEnvs] at hm
          | cons a as iha =>
            intro ws' hnd0 k x ex hm y hy hname
            cases ws' with
            | nil => simp [prefixEnvs] at hm
            | cons b bs =>
              rw [List.map_cons, List.nodup_cons] at hnd0
              simp only [prefixEnvs, List.mem_cons] at hm
              rcases hm with heq | hrest
              · simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl, _⟩ := heq
                rcases List.mem_cons.mp hy with rfl | hy'
                · rfl
                · exact absurd (hname ▸ List.mem_map.2 ⟨y, hy', rfl⟩) hnd0.1
              · rcases List.mem_cons.mp hy with rfl | hy'
                · have hfin : ∀ (e1 : Env) (fs1 : List Field) (ws1 : List Witness)
                      (z : String × Field × Option (List String)),
                      z ∈ prefixEnvs e1 fs1 ws1 → z.1 ∈ fs1.map (·.name) := by
                    intro e1 fs1
                    induction fs1 generalizing e1 with
                    | nil => intro _ _ hz; simp [prefixEnvs] at hz
                    | cons c cs ihc =>
                      intro ws1 z hz
                      cases ws1 with
                      | nil => simp [prefixEnvs] at hz
                      | cons d ds =>
                        simp only [prefixEnvs, List.mem_cons, List.map_cons] at hz ⊢
                        rcases hz with rfl | hz'
                        · exact .inl rfl
                        · exact .inr (ihc _ _ _ hz')
                  exact absurd (hname ▸ hfin _ as bs _ hrest) hnd0.1
                · exact iha _ bs hnd0.2 k x ex hrest y hy' hname
        exact haux env fields ws hnd fields[i].name f' exp hfindMem fields[i] (List.getElem_mem hi) rfl
      subst hfeq
      rw [hfnd] at hfi
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, hnotUnitF,
        Bool.and_eq_true, Bool.not_eq_true'] at hfi
      obtain ⟨ht, hix⟩ := (matchFieldNode_encWitness fields[i] exp (ws[i]'(hlen ▸ hi))).mp hfi.2
      exact ⟨exp, rfl, ht, hix⟩

/-- Corollary: every contract accepted by `Contract.validate` coinductively inhabits the compiled
modal dependent product (`MDep.Inhabits`). -/
theorem contract_validate_inhabits (env : Env) (fields : List Field) (ws : List Witness)
    (hne : fields ≠ []) (hlen : fields.length = ws.length) (hnd : (fields.map (·.name)).Nodup)
    (h : (validate env fields ws).isSome = true) :
    MDep.Inhabits Source.ofFNode (contractReading env fields ws) (fun _ _ => false)
      contractFieldMode [] (contractTypeNode fields) (contractRecordNode fields ws) :=
  MDep.check_sound ((contract_mdep_iff env fields ws hne hlen hnd).mp h)

end Graphlang.Mesh.ContractBridge
