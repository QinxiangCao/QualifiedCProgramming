import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_edges

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem pair_prefix_bounds {a : List Int} {hi savings : Int} (hi0 : 0 ≤ hi)
    (h : PairSavingsPrefix a hi savings) : 0 ≤ savings ∧ savings ≤ hi := by
  rcases h with ⟨chosen,hsel,he⟩
  dsimp only at he
  have hsub : {j : Int | (1 ≤ j ∧ j < hi-1) ∧ chosen j} ⊆ Set.Ico 0 hi := by
    intro j hj
    have := hj.1
    exact ⟨by omega,by omega⟩
  have hc := Set.ncard_le_ncard hsub (Set.finite_Ico 0 hi)
  have hl : (Set.ncard (Set.Ico 0 hi) : Int)=hi := by
    simpa only [sub_zero] using interval_card hi0
  omega

theorem pair_scan_bounds {a : List Int} {hi committed pending savings : Int}
    (hi0 : 0 ≤ hi) (h : PairSavingsScan a hi committed pending savings) :
    0 ≤ savings ∧ savings ≤ hi := pair_prefix_bounds hi0 h.2.2

end
end CF00P089
