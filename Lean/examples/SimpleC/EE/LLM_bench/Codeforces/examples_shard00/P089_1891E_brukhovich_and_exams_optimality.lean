import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_competitor_blocks
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_closed_charge
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_sublist_exchange
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_upper

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem canonical_greedy_lower {a lengths sorted other : List Int} {base pairs k use next remaining sadness out other_sad : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hbase : ExamSadness a base) (hp : PairSavingsPrefix a (Zlength a) pairs)
    (hc : CanonicalInteriorOneRunPrefix a (Zlength a) lengths)
    (hk : 1 ≤ k ∧ k ≤ Zlength a) (hperm : Permutation lengths sorted) (hinc : ListLib.increasing sorted)
    (hu : MinValue k pairs use)
    (hg : GreedyBlockState sorted next (k-use) (base-2*use) remaining sadness)
    (hstop : next=Zlength sorted ∨ remaining < Znth next sorted 0)
    (hf : FinalBudgetResult remaining sadness out)
    (hother : SimplifiedExams a k other) (hothersad : ExamSadness other other_sad) : out ≤ other_sad := by
  have hp0 : 0 ≤ pairs := by obtain ⟨_,_,he⟩ := prefix_witness hp; omega
  have hu' : 0 ≤ use ∧ use ≤ pairs ∧ use ≤ k := by unfold MinValue at hu; omega
  have hr := greedy_remaining_nonnegative (by omega) hg
  have hout := greedy_final_formula hg hr hf
  have hnonneg := sadness_nonnegative hothersad
  by_cases hsmall : k ≤ pairs
  · have huse : use=k := by unfold MinValue at hu; omega
    have hcoarse := candidate_coarse_lower hn hbase hother hothersad
    have hnext := hg.1.1
    rw [hout]
    omega
  · have huse : use=pairs := by unfold MinValue at hu; omega
    obtain ⟨chosen,hbounded,hcount,hlen,hvalues⟩ := hother
    have hvalue := (materialize_sadness hlen hvalues).mp hothersad
    have hpartition := sadness_partition (chosen:=chosen) hn hbase
    have hremoved := removed_choices_closed_bound a chosen
    have hbonus := closed_bonus_bound a chosen
    obtain ⟨selected,hsub,hfull,hcost⟩ := competitor_full_blocks chosen hc hperm
    have hpair_bound := prefix_max_bound hp (pairish_selection a chosen)
    have hpos_lengths := (canonical_joint_prefix hp hbase hc).2.2.2.1
    have hpos_sorted : Forall (fun len => 1 ≤ len) sorted := by
      apply Forall.iff_forall_mem.mpr
      intro len hlen
      exact (Forall.iff_forall_mem.mp hpos_lengths) len (hperm.mem_iff.mpr hlen)
    have hpcost : (Set.ncard {i : Int | Pairish a chosen i} : Int)+ListLib.sum selected ≤ k := by omega
    have hexchange := stopped_greedy_sublist_exchange hinc hpos_sorted ⟨hu'.1,hu'.2.2⟩ hg hstop
      (show 0 ≤ (Set.ncard {i : Int | Pairish a chosen i} : Int) ∧ (Set.ncard {i : Int | Pairish a chosen i} : Int) ≤ use by omega)
      hsub hpcost
    rw [hout]
    omega

theorem canonical_joint_certificate {a lengths : List Int} {base pairs : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (hbase : ExamSadness a base) (hp : PairSavingsPrefix a (Zlength a) pairs)
    (hc : CanonicalInteriorOneRunPrefix a (Zlength a) lengths) :
    ExamJointOptimizationCertificate a base pairs lengths := by
  refine ⟨canonical_joint_prefix hp hbase hc,?_⟩
  intro k sorted use next remaining sadness out hk hperm hinc hu hg hstop hf
  obtain ⟨result,result_sad,hresult,hsad,hupper⟩ := canonical_greedy_upper hn hnon hbase hp hc hk hperm hu hg hf
  have hlower := canonical_greedy_lower hn hbase hp hc hk hperm hinc hu hg hstop hf hresult hsad
  have he : result_sad=out := by omega
  refine ⟨result,hresult,?_,?_⟩
  · simpa only [he] using hsad
  · intro other other_sad hother hothersad
    exact canonical_greedy_lower hn hbase hp hc hk hperm hinc hu hg hstop hf hother hothersad

theorem canonical_certificate_nil {a : List Int} {base pairs : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (hbase : CoprimeEdgePrefixCount a (Zlength a-1) base)
    (hp : PairSavingsPrefix a (Zlength a) pairs) :
    CanonicalExamBlockCollectionCertificate a base pairs [] := by
  intro future hprofile
  exact canonical_joint_certificate hn hnon (coprime_full hbase) hp hprofile

end
end CF00P089
