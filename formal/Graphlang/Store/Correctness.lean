import Graphlang.Store.Value

/-! What structural matching means, and a proof that the matcher implements exactly that. -/

namespace PuddingDB

/-- `Matches schema shape value` defines when a value has the structure of one shape in a schema. -/
inductive Matches (schema : Schema) : Nat → Value → Prop where
  | any {shape value} (h : schema.shapes[shape]? = some .any) : Matches schema shape value
  | str {shape s} (h : schema.shapes[shape]? = some .str) : Matches schema shape (.str s)
  | int {shape n} (h : schema.shapes[shape]? = some .int) : Matches schema shape (.int n)
  | nat {shape n} (h : schema.shapes[shape]? = some .nat) (nonneg : 0 ≤ n) : Matches schema shape (.int n)
  | seq {shape item items} (h : schema.shapes[shape]? = some (.seq item))
      (each : ∀ v ∈ items, Matches schema item v) : Matches schema shape (.seq items)
  | ctor {shape ctors name args entry} (pick : String × Nat → String × Value)
      (h : schema.shapes[shape]? = some (.sum ctors))
      (found : ctors.find? (·.1 == name) = some entry)
      (fields : ∀ fl ∈ entry.2, pick fl ∈ args ∧ (pick fl).1 = fl.1)
      (each : ∀ fl ∈ entry.2, Matches schema fl.2 (pick fl).2) : Matches schema shape (.ctor name args)

theorem accepts_of_matches {schema : Schema} {shape : Nat} {value : Value}
    (h : Matches schema shape value) : schema.accepts shape value = true := by
  induction h with
  | any h => unfold Schema.accepts; simp [h]
  | str h => unfold Schema.accepts; simp [h]
  | int h => unfold Schema.accepts; simp [h]
  | nat h nonneg => unfold Schema.accepts; simp [h, nonneg]
  | seq h _ ih =>
    unfold Schema.accepts
    simp only [h]
    rw [Array.all_eq_true_iff_forall_mem]
    rintro ⟨v, hv⟩ _
    exact ih v hv
  | ctor pick h found fields _ ih =>
    unfold Schema.accepts
    simp only [h, found]
    rw [Array.all_eq_true_iff_forall_mem]
    intro fl hfl
    rw [Array.any_eq_true']
    exact ⟨⟨pick fl, (fields fl hfl).1⟩, Array.mem_attach _ _, by simp [(fields fl hfl).2, ih fl hfl]⟩

theorem matches_of_accepts {schema : Schema} (value : Value) (shape : Nat)
    (h : schema.accepts shape value = true) : Matches schema shape value := by
  have smaller : ∀ w n, sizeOf w < sizeOf value → schema.accepts n w = true → Matches schema n w :=
    fun w n _ hw => matches_of_accepts w n hw
  unfold Schema.accepts at h
  split at h
  · exact .any ‹_›
  · exact .str ‹_›
  · exact .int ‹_›
  · exact .nat ‹_› (of_decide_eq_true h)
  · rename_i item items hs
    rw [Array.all_eq_true_iff_forall_mem] at h
    refine .seq hs fun v hv => smaller v item ?_ (h ⟨v, hv⟩ (Array.mem_attach _ _))
    have := Array.sizeOf_lt_of_mem hv
    first
      | (simp; omega)
      | (subst_vars; simp; omega)
  · rename_i ctors name args hs
    split at h
    · contradiction
    · rename_i key fields found
      rw [Array.all_eq_true_iff_forall_mem] at h
      have step : ∀ fl ∈ fields, ∃ arg ∈ args, arg.1 = fl.1 ∧ schema.accepts fl.2 arg.2 = true := by
        intro fl hfl
        have := h fl hfl
        rw [Array.any_eq_true'] at this
        obtain ⟨⟨arg, harg⟩, _, hok⟩ := this
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨arg, harg, hok.1, hok.2⟩
      let test : String × Nat → String × Value → Bool :=
        fun fl arg => arg.1 == fl.1 && schema.accepts fl.2 arg.2
      have picked : ∀ fl ∈ fields, ∃ arg, args.find? (test fl) = some arg := by
        intro fl hfl
        obtain ⟨arg, harg, hn, hok⟩ := step fl hfl
        have : (args.find? (test fl)).isSome = true := by
          rw [Array.find?_isSome]
          exact ⟨arg, harg, by simp [test, hn, hok]⟩
        exact Option.isSome_iff_exists.1 this
      refine .ctor (fun fl => (args.find? (test fl)).getD ("", .str "")) hs found ?_ ?_
      · intro fl hfl
        obtain ⟨arg, hfind⟩ := picked fl hfl
        have hp := Array.find?_some hfind
        simp only [test, Bool.and_eq_true, beq_iff_eq] at hp
        simp only [hfind, Option.getD_some]
        exact ⟨Array.mem_of_find?_eq_some hfind, hp.1⟩
      · intro fl hfl
        obtain ⟨arg, hfind⟩ := picked fl hfl
        have hp := Array.find?_some hfind
        simp only [test, Bool.and_eq_true, beq_iff_eq] at hp
        have harg := Array.mem_of_find?_eq_some hfind
        have inArgs := Array.sizeOf_lt_of_mem harg
        have inPair : sizeOf arg.2 < sizeOf arg := by cases arg; simp; omega
        have result : Matches schema fl.2 arg.2 := by
          refine smaller arg.2 fl.2 ?_ hp.2
          first
            | (simp; omega)
            | (subst_vars; simp; omega)
        simpa [hfind] using result
  · contradiction
termination_by sizeOf value
decreasing_by assumption

/-- The matcher accepts a value exactly when the definition says it matches. -/
theorem accepts_iff_matches {schema : Schema} {shape : Nat} {value : Value} :
    schema.accepts shape value = true ↔ Matches schema shape value :=
  ⟨matches_of_accepts value shape, accepts_of_matches⟩

/-- The one empty sequence matches every sequence type, whatever its item type. -/
theorem empty_matches_every_sequence {schema : Schema} {shape item : Nat}
    (h : schema.shapes[shape]? = some (.seq item)) : Matches schema shape (.seq #[]) :=
  .seq h (by simp)

end PuddingDB
