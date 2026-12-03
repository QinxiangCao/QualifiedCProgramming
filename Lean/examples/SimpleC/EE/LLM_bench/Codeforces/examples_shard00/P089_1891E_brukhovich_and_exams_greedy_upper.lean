import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_structured_phase
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_block_order
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_residual
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_formula

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem canonical_greedy_upper {a lengths sorted : List Int} {base pairs k use next remaining sadness out : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0)
    (hnon : ∃ j, (0 ≤ j ∧ j < Zlength a) ∧ Znth j a 0 ≠ 1)
    (hbase : ExamSadness a base) (hp : PairSavingsPrefix a (Zlength a) pairs)
    (hc : CanonicalInteriorOneRunPrefix a (Zlength a) lengths)
    (hk : 1 ≤ k ∧ k ≤ Zlength a) (hperm : Permutation lengths sorted)
    (hu : MinValue k pairs use)
    (hg : GreedyBlockState sorted next (k-use) (base-2*use) remaining sadness)
    (hf : FinalBudgetResult remaining sadness out) :
    ∃ result result_sad, SimplifiedExams a k result ∧ ExamSadness result result_sad ∧ result_sad ≤ out := by
  have hp0 : 0 ≤ pairs := by obtain ⟨_,_,he⟩ := prefix_witness hp; omega
  have hu' : 0 ≤ use ∧ use ≤ pairs ∧ use ≤ k := by unfold MinValue at hu; omega
  obtain ⟨centres,hcentres,hcount⟩ := pair_exact_subselection hp ⟨hu'.1,hu'.2.1⟩
  obtain ⟨blocks,hmap,hnd,hblocks⟩ := canonical_ordered_blocks hc hperm
  let selected := blocks.take next.toNat
  have hbsel : ∀ b ∈ selected, InteriorOneBlock a b.1 b.2 := by
    intro b hb
    exact hblocks b (List.mem_of_mem_take hb)
  have hndsel : (selected.map Prod.fst).Nodup := by
    change ((blocks.take next.toNat).map Prod.fst).Nodup
    rw [List.map_take]
    exact hnd.sublist (List.take_sublist _ _)
  have hlenmap : selected.map (fun b => b.2-b.1)=sublist 0 next sorted := by
    change (blocks.take next.toNat).map (fun b => b.2-b.1)=_
    rw [List.map_take,hmap]
    simp only [sublist,Int.toNat_zero,List.drop_zero]
  have hbenefitmap : selected.map (fun b => b.2-b.1+1)=(sublist 0 next sorted).map (fun len => len+1) := by
    rw [←hlenmap,List.map_map]
    rfl
  obtain ⟨initial,hinitial,hsad⟩ := structured_phase_attainable hn hbase hcentres hcount hbsel hndsel
  rw [hlenmap] at hinitial
  rw [hbenefitmap] at hsad
  have hcost : use+ListLib.sum (sublist 0 next sorted)+remaining=k := by have := hg.2.1; omega
  have hvalue : base-2*use-ListLib.sum ((sublist 0 next sorted).map (fun len => len+1))=sadness := hg.2.2.1.symm
  rw [hvalue] at hsad
  have hr := greedy_remaining_nonnegative (by omega) hg
  obtain ⟨result,result_sad,hresult,hresult_sad,hupper⟩ := residual_attainable hn hnon hinitial hsad hr
  rw [hcost] at hresult
  refine ⟨result,result_sad,hresult,hresult_sad,?_⟩
  unfold FinalBudgetResult at hf
  omega

end
end CF00P089
