import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_counting

namespace CF00P089
open AUXLib
noncomputable section

theorem nth_member {xs : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength xs) : Znth i xs 0 ∈ xs := by
  have hn : i.toNat < xs.length := by change 0 ≤ i ∧ i < (xs.length : Int) at hi; omega
  simp only [Znth,List.getD,List.getElem?_eq_getElem hn,Option.getD_some]
  exact List.getElem_mem hn

theorem sorted_positive {blocks sorted : List Int} {base pairs i : Int}
    (hs : OptimizationSafetyBounds base pairs blocks) (hp : Permutation blocks sorted)
    (hi : 0 ≤ i ∧ i < Zlength sorted) : 1 ≤ Znth i sorted 0 :=
  (Forall.iff_forall_mem.mp hs.2.1) _ (hp.mem_iff.mpr (nth_member hi))

theorem greedy_sad_upper {blocks sorted : List Int} {base pairs use i budget remaining sad : Int}
    (hs : OptimizationSafetyBounds base pairs blocks) (hp : Permutation blocks sorted)
    (hu : 0 ≤ use) (hg : GreedyBlockState sorted i budget (base-2*use) remaining sad) :
    sad ≤ base := by
  have hn : 0 ≤ ListLib.sum ((sublist 0 i sorted).map (fun x => x+1)) := by
    apply sum_nonnegative
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have ht : sublist 0 i sorted=sorted.take i.toNat := by
      simp only [sublist,Int.toNat_zero,List.drop_zero]
    rw [ht] at hx
    have hpv := (Forall.iff_forall_mem.mp hs.2.1) x (hp.mem_iff.mpr (List.mem_of_mem_take hx))
    omega
  have hv := hg.2.2.1
  omega

theorem summary_result {values blocks sorted : List Int} {base pairs k use i remaining sad out : Int}
    (hs : ExamOptimizationSummary values base pairs blocks)
    (hk : 1 ≤ k ∧ k ≤ Zlength values) (hp : Permutation blocks sorted)
    (hi : AUXLib.ListLib.increasing sorted) (hu : MinValue k pairs use)
    (hg : GreedyBlockState sorted i (k-use) (base-2*use) remaining sad)
    (hstop : i=Zlength sorted ∨ remaining < Znth i sorted 0)
    (hf : FinalBudgetResult remaining sad out) : Spec k values out :=
  hs.2.2.2 k sorted use i remaining sad out hk hp hi hu hg hstop hf

end
end CF00P089
