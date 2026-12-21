import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal
import AUXLib.MonotonicList
set_option maxHeartbeats 200000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_entail_wit_1
  right
  intro text n PreH1 PreH2 PreH3 PreH4 state hh
  have hb := gap_bounds text 0 (by omega)
  have he : n-1=n-1-EqualGapTwoCount text 0 := by omega
  exact ⟨he,hb.2,hb.1,hh.2⟩

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_entail_wit_2_1
  right
  intro text n i answer PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 state hh
  have ha : Znth i (text++[0]) 0=Znth i text 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤i ∧ i<Zlength text;omega)
  have hb : Znth (i+2) (text++[0]) 0=Znth (i+2) text 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤i+2 ∧ i+2<Zlength text;omega)
  rw [ha,hb] at PreH1
  have he := gap_step_eq text i PreH7 PreH1
  have hl := gap_bounds text (i+1) (by omega)
  have hp : 1≤answer-1 ∧ answer-1=n-1-EqualGapTwoCount text (i+1) := by omega
  exact ⟨hp.1,hp.2,hl.2,hl.1,hh.2⟩

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_entail_wit_2_2
  right
  intro text n i answer PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 state hh
  have ha : Znth i (text++[0]) 0=Znth i text 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤i ∧ i<Zlength text;omega)
  have hb : Znth (i+2) (text++[0]) 0=Znth (i+2) text 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤i+2 ∧ i+2<Zlength text;omega)
  rw [ha,hb] at PreH1
  have he := gap_step_ne text i PreH7 PreH1
  have hl := gap_bounds text (i+1) (by omega)
  have hp : answer=n-1-EqualGapTwoCount text (i+1) := by omega
  exact ⟨hp,hl.2,hl.1,hh.2⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal.solver_return_wit_1
  right
  intro text n i answer PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 state hh
  have hi : i=Zlength text-2 := by omega
  have ha : answer=Zlength text-1-EqualGapTwoCount text (Zlength text-2) := by rw [hi] at PreH10;omega
  have hs : Spec text answer := by
    rw [ha]
    exact removal_spec_count text PreH2 ((Forall_Znth _ 0 text).mpr PreH4)
  exact ⟨hs,hh.2⟩
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_proof_manual
