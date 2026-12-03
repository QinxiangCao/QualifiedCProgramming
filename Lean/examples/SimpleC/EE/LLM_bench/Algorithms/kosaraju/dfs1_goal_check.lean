import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual

namespace SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal_check

open SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto
open SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual

def VC_Correctness : SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal.VC_Correct where
  proof_of_dfs1_safety_wit_1 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_1
  proof_of_dfs1_safety_wit_2 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_2
  proof_of_dfs1_safety_wit_3 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_3
  proof_of_dfs1_safety_wit_4 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_4
  proof_of_dfs1_safety_wit_5 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_5
  proof_of_dfs1_safety_wit_6 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_6
  proof_of_dfs1_safety_wit_7 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_7
  proof_of_dfs1_safety_wit_8 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_8
  proof_of_dfs1_safety_wit_9 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_9
  proof_of_dfs1_safety_wit_10 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_safety_wit_10
  proof_of_dfs1_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_1
  proof_of_dfs1_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_2
  proof_of_dfs1_partial_solve_wit_3 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_3
  proof_of_dfs1_partial_solve_wit_4 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_4
  proof_of_dfs1_partial_solve_wit_5 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_5
  proof_of_dfs1_partial_solve_wit_6 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_6
  proof_of_dfs1_partial_solve_wit_7 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_auto.proof_of_dfs1_partial_solve_wit_7
  proof_of_dfs1_entail_wit_1 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_entail_wit_1
  proof_of_dfs1_entail_wit_2 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_entail_wit_2
  proof_of_dfs1_entail_wit_3_1 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_entail_wit_3_1
  proof_of_dfs1_entail_wit_3_2 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_entail_wit_3_2
  proof_of_dfs1_return_wit_1 := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_return_wit_1
  proof_of_dfs1_partial_solve_wit_6_pure := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_partial_solve_wit_6_pure
  proof_of_dfs1_low_level_spec_entail_bind_spec := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_low_level_spec_entail_bind_spec
  proof_of_dfs1_low_level_spec_entail_high_level_spec := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_proof_manual.proof_of_dfs1_low_level_spec_entail_high_level_spec

end SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_goal_check
