import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal.solver_entail_wit_1 := by
  right
  intro groups_data n capacity H1 H2 H3 H4 H5 H6 state hh
  have hp : GreedyPrefixState (sublist 0 0 groups_data) capacity 1 0 := by
    left
    exact ⟨sublist_same groups_data 0,rfl,rfl⟩
  exact ⟨hp,hh.2⟩

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal.solver_entail_wit_2_1 := by
  right
  intro groups_data n capacity i buses used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  have hp := greedy_overflow_step groups_data capacity buses used i (by omega) (H7 i (by omega)) H1 H15
  refine ⟨?_,hh.2⟩
  simpa only [Int.zero_add] using hp

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal.solver_entail_wit_2_2 := by
  right
  intro groups_data n capacity i buses used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 state hh
  exact ⟨greedy_fit_step groups_data capacity buses used i (by omega) (H7 i (by omega)) H1 H15,hh.2⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_goal.solver_return_wit_1 := by
  right
  intro groups_data n capacity i buses used H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 state hh
  have hi : i=Zlength groups_data := by omega
  rw [sublist_self groups_data i hi] at H14
  have hp : Spec capacity groups_data buses := by
    rcases H14 with ⟨he,hb,hu⟩|⟨cuts,hg,hc,hu⟩
    · rw [he] at H2
      change 1≤(0:Int) at H2
      omega
    · have h := greedy_optimal groups_data capacity cuts H6 hg
      rw [show Zlength cuts-1=buses by omega] at h
      exact h
  exact ⟨hp,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P015_435A_queue_on_bus_stop_proof_manual
