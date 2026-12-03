import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_coarse_bound
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_joint_profile

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem pair_removed_iff {a : List Int} {chosen : Int → Prop} (i : Int)
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hp : PairCenterSelection a (Zlength a) chosen) :
    RemovedEdge a chosen i ↔ chosen i ∨ chosen (i+1) := by
  constructor
  · exact removed_endpoint
  · intro hc
    rcases hc with hl | hr
    · have hv := hp.1 i hl
      refine ⟨hv.2.2.2.2.2,?_⟩
      intro he
      have hg := he.2
      simp only [if_pos hl] at hg
      by_cases hr : chosen (i+1)
      · rw [if_pos hr] at hg
        exact (by decide : Z.gcd 0 0 ≠ 1) hg
      · rw [if_neg hr,gcd_zero_left_nonnegative (hn (i+1) (by have := hv.1; omega))] at hg
        exact hv.2.2.2.1 hg
    · have hv := hp.1 (i+1) hr
      have hedge : AdjacentCoprime a i := by simpa only [Int.add_sub_cancel] using hv.2.2.2.2.1
      refine ⟨hedge,?_⟩
      intro he
      have hg := he.2
      simp only [if_pos hr] at hg
      by_cases hl : chosen i
      · rw [if_pos hl] at hg
        exact (by decide : Z.gcd 0 0 ≠ 1) hg
      · rw [if_neg hl,gcd_zero_right_nonnegative (hn i (by have := hedge.1; omega))] at hg
        have hn1 : Znth i a 0 ≠ 1 := by simpa only [Int.add_sub_cancel] using hv.2.1
        exact hn1 hg

theorem pair_phase_attainable {a : List Int} {base savings count : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hb : ExamSadness a base) (hp : PairSavingsPrefix a (Zlength a) savings)
    (hc : 0 ≤ count ∧ count ≤ savings) :
    ∃ result, SimplifiedExams a count result ∧ ExamSadness result (base-2*count) := by
  obtain ⟨chosen,hchosen,hcount⟩ := pair_exact_subselection hp hc
  obtain ⟨result,hl,hv⟩ := materialize_choice a chosen
  have hbounded : ∀ i, chosen i → 0 ≤ i ∧ i < Zlength a := by
    intro i hi
    have hh := (hchosen.1 i hi).1
    omega
  have hcard : (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int)=count := by
    have he : {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i}={i : Int | chosen i} := by
      ext i
      exact ⟨fun h => h.2,fun h => ⟨hbounded i h,h⟩⟩
    rw [he]
    exact hcount
  refine ⟨result,⟨chosen,hbounded,by rw [hcard],hl,hv⟩,?_⟩
  obtain ⟨edges,hef,hem,hes,hecard⟩ := pair_edge_set hchosen
  have he : {i : Int | RemovedEdge a chosen i}=edges := by
    ext i
    exact (pair_removed_iff i hn hchosen).trans (hem i).symm
  have hpart := sadness_partition (chosen:=chosen) hn hb
  rw [he] at hpart
  apply (materialize_sadness hl hv).mpr
  omega

theorem pair_phase_optimum {a : List Int} {base savings k : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hb : ExamSadness a base) (hp : PairSavingsPrefix a (Zlength a) savings)
    (hk : 0 ≤ k ∧ k ≤ savings) : Spec k a (base-2*k) := by
  obtain ⟨result,hf,hs⟩ := pair_phase_attainable hn hb hp hk
  exact evidence_spec ⟨result,hf,hs,fun other sad ho hso => candidate_coarse_lower hn hb ho hso⟩

end
end CF00P089
