import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual

open SimpleC.SL.CNotation

private theorem roleIndexBounds (n p idx : Int) (lo : 0 ≤ idx) (hi : idx < n * p)
    (hn : 2 ≤ n) (hn' : n ≤ 100000) (hp : p ≤ 7) :
    idx ≤ 9223372036854775807 ∧ -9223372036854775808 ≤ idx := by
  have hnp := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ n by omega)
  omega

set_option maxHeartbeats 1000000 in
theorem proof_of_solver_safety_wit_65 [programVariables : CEnv] : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_65 (programVariables := programVariables) := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_safety_wit_65
  intro _ _ _ _ _ _ n p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ person _ _ _
  intro lo hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hn' _ hp
  intros
  intro state hh
  have hb := roleIndexBounds n p (person * p + j) lo hi hn hn' hp
  exact ⟨hb.1, hb.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
