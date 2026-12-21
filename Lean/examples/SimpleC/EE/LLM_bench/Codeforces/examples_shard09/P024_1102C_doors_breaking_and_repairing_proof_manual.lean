import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal.solver_entail_wit_1 := by
  right
  pre_process

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal.solver_entail_wit_2_1 := by
  right
  pre_process
  rw [weak_door_count_sublist_succ_le__count_transitions x durability i (by omega) PreH1,← PreH16]
  entailer!

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal.solver_entail_wit_2_2 := by
  right
  pre_process
  rw [weak_door_count_sublist_succ_gt__count_transitions x durability i (by omega) PreH1,← PreH16]
  entailer!

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal.solver_return_wit_1 := by
  right
  pre_process
  have hi : i=Zlength durability := by omega
  rw [hi,weak_door_count_sublist_full__return_specs] at PreH15
  have hs : Spec x y durability (Z.quot (cnt+1) 2) := by
    unfold Spec
    rw [if_neg (by omega),← PreH15]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  entailer!

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_goal.solver_return_wit_2 := by
  right
  pre_process
  have hs : Spec x y durability n := by
    unfold Spec
    rw [if_pos (by omega)]
    exact PreH9
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_proof_manual
