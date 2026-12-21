import SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto
import SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual

namespace SimpleC.EE.LLM_bench.Engineering.string.memory_goal_check

open SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto
open SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Engineering.string.memory_goal.VC_Correct (programVariables := programVariables) where
  proof_of_memcpy_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memcpy_safety_wit_1
  proof_of_memcpy_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memcpy_safety_wit_2
  proof_of_memcpy_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memcpy_safety_wit_3
  proof_of_memcpy_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memcpy_partial_solve_wit_1
  proof_of_memcpy_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memcpy_partial_solve_wit_2
  proof_of_memmove_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_1
  proof_of_memmove_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_2
  proof_of_memmove_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_3
  proof_of_memmove_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_4
  proof_of_memmove_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_5
  proof_of_memmove_safety_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_6
  proof_of_memmove_safety_wit_7 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_7
  proof_of_memmove_safety_wit_8 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_8
  proof_of_memmove_safety_wit_9 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_9
  proof_of_memmove_safety_wit_10 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_10
  proof_of_memmove_safety_wit_11 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_11
  proof_of_memmove_safety_wit_12 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_safety_wit_12
  proof_of_memmove_entail_wit_2_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_entail_wit_2_2
  proof_of_memmove_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_1
  proof_of_memmove_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_2
  proof_of_memmove_partial_solve_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_3
  proof_of_memmove_partial_solve_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_4
  proof_of_memmove_partial_solve_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_5
  proof_of_memmove_partial_solve_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_6
  proof_of_memmove_partial_solve_wit_7 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_7
  proof_of_memmove_partial_solve_wit_8 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memmove_partial_solve_wit_8
  proof_of_memset_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memset_safety_wit_1
  proof_of_memset_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memset_safety_wit_2
  proof_of_memset_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memset_safety_wit_3
  proof_of_memset_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_auto.proof_of_memset_partial_solve_wit_1
  proof_of_memcpy_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memcpy_entail_wit_1
  proof_of_memcpy_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memcpy_entail_wit_2
  proof_of_memcpy_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memcpy_return_wit_1
  proof_of_memmove_entail_wit_1_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_1_1
  proof_of_memmove_entail_wit_1_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_1_2
  proof_of_memmove_entail_wit_2_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_2_1
  proof_of_memmove_entail_wit_3_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_3_1
  proof_of_memmove_entail_wit_3_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_3_2
  proof_of_memmove_entail_wit_4_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_4_1
  proof_of_memmove_entail_wit_4_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_4_2
  proof_of_memmove_entail_wit_5_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_5_1
  proof_of_memmove_entail_wit_5_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_5_2
  proof_of_memmove_entail_wit_6_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_6_1
  proof_of_memmove_entail_wit_6_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_entail_wit_6_2
  proof_of_memmove_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_return_wit_1
  proof_of_memmove_return_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_return_wit_2
  proof_of_memmove_return_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_return_wit_3
  proof_of_memmove_return_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memmove_return_wit_4
  proof_of_memset_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memset_entail_wit_1
  proof_of_memset_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memset_entail_wit_2
  proof_of_memset_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.memory_proof_manual.proof_of_memset_return_wit_1

end SimpleC.EE.LLM_bench.Engineering.string.memory_goal_check
