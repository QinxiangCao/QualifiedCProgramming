import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_extra_zero

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem residual_choices (a : List Int)
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (fuel : Nat) : ∀ chosen : Int → Prop,
    (∀ j, chosen j → 0 ≤ j ∧ j < Zlength a) →
    ∃ final : Int → Prop, (∀ j, final j → 0 ≤ j ∧ j < Zlength a) ∧
      (Set.ncard {j : Int | final j} : Int) ≤ (Set.ncard {j : Int | chosen j} : Int)+fuel ∧
      (Set.ncard {i : Int | ChoiceEdge a final i} : Int) ≤
        max 0 ((Set.ncard {i : Int | ChoiceEdge a chosen i} : Int)-fuel) := by
  induction fuel with
  | zero =>
    intro chosen hb
    refine ⟨chosen,hb,by omega,?_⟩
    omega
  | succ fuel ih =>
    intro chosen hb
    by_cases hzero : Set.ncard {i : Int | ChoiceEdge a chosen i}=0
    · refine ⟨chosen,hb,by omega,?_⟩
      rw [hzero]
      omega
    · obtain ⟨q,hq,hnot,hreduce⟩ := extra_zero_reduces hn hnon (by omega : 0 < Set.ncard {i : Int | ChoiceEdge a chosen i})
      let next : Int → Prop := fun j => chosen j ∨ j=q
      have hnext : ∀ j, next j → 0 ≤ j ∧ j < Zlength a := by
        intro j hj
        rcases hj with hc | he
        · exact hb j hc
        · simpa only [he] using hq
      obtain ⟨final,hfinal,hcount,hsad⟩ := ih next hnext
      have hfinite : {j : Int | chosen j}.Finite := (Set.finite_Ico 0 (Zlength a)).subset (fun j hj => hb j hj)
      have he : {j : Int | next j}=insert q {j : Int | chosen j} := by
        ext j
        exact or_comm
      have hc : (Set.ncard {j : Int | next j} : Int)=(Set.ncard {j : Int | chosen j} : Int)+1 := by
        rw [he,Set.ncard_insert_of_notMem (s:={j : Int | chosen j}) hnot hfinite]
        omega
      refine ⟨final,hfinal,?_,?_⟩
      · omega
      · change Set.ncard {i : Int | ChoiceEdge a next i} < Set.ncard {i : Int | ChoiceEdge a chosen i} at hreduce
        omega

theorem residual_attainable {a result : List Int} {used sad remaining : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (hf : SimplifiedExams a used result) (hs : ExamSadness result sad)
    (hr : 0 ≤ remaining) :
    ∃ final out, SimplifiedExams a (used+remaining) final ∧ ExamSadness final out ∧ out ≤ max 0 (sad-remaining) := by
  obtain ⟨chosen,hb,hc,hl,hv⟩ := hf
  have hold : sad=(Set.ncard {i : Int | ChoiceEdge a chosen i} : Int) := (materialize_sadness hl hv).mp hs
  have he : {j : Int | (0 ≤ j ∧ j < Zlength a) ∧ chosen j}={j : Int | chosen j} := by
    ext j
    exact ⟨fun h => h.2,fun h => ⟨hb j h,h⟩⟩
  rw [he] at hc
  obtain ⟨choice,hbound,hcount,hsad⟩ := residual_choices a hn hnon remaining.toNat chosen hb
  obtain ⟨final,hfl,hfv⟩ := materialize_choice a choice
  refine ⟨final,(Set.ncard {i : Int | ChoiceEdge a choice i} : Int),?_,(materialize_sadness hfl hfv).mpr rfl,?_⟩
  · refine ⟨choice,hbound,?_,hfl,hfv⟩
    have he' : {j : Int | (0 ≤ j ∧ j < Zlength a) ∧ choice j}={j : Int | choice j} := by
      ext j
      exact ⟨fun h => h.2,fun h => ⟨hbound j h,h⟩⟩
    rw [he']
    omega
  · omega

end
end CF00P089
