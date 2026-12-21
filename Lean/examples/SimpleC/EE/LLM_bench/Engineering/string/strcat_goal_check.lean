import SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto
import SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual

namespace SimpleC.EE.LLM_bench.Engineering.string.strcat_goal_check

open SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto
open SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Engineering.string.strcat_goal.VC_Correct (programVariables := programVariables) where
  proof_of_strcat_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_1
  proof_of_strcat_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_2
  proof_of_strcat_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_4
  proof_of_strcat_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_5
  proof_of_strcat_safety_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_6
  proof_of_strcat_safety_wit_7 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_7
  proof_of_strcat_safety_wit_9 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_9
  proof_of_strcat_safety_wit_10 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_10
  proof_of_strcat_safety_wit_11 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_safety_wit_11
  proof_of_strcat_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_partial_solve_wit_1
  proof_of_strcat_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strcat_partial_solve_wit_2
  proof_of_strncat_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_1
  proof_of_strncat_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_2
  proof_of_strncat_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_3
  proof_of_strncat_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_4
  proof_of_strncat_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_5
  proof_of_strncat_safety_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_6
  proof_of_strncat_safety_wit_7 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_7
  proof_of_strncat_safety_wit_8 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_8
  proof_of_strncat_safety_wit_9 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_9
  proof_of_strncat_safety_wit_10 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_10
  proof_of_strncat_safety_wit_11 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_safety_wit_11
  proof_of_strncat_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_partial_solve_wit_1
  proof_of_strncat_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_auto.proof_of_strncat_partial_solve_wit_2
  proof_of_strcat_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_safety_wit_3
  proof_of_strcat_safety_wit_8 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_safety_wit_8
  proof_of_strcat_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_entail_wit_1
  proof_of_strcat_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_entail_wit_2
  proof_of_strcat_entail_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_entail_wit_3
  proof_of_strcat_entail_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_entail_wit_4
  proof_of_strcat_entail_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_entail_wit_5
  proof_of_strcat_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strcat_return_wit_1
  proof_of_strncat_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strncat_entail_wit_1
  proof_of_strncat_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strncat_entail_wit_2
  proof_of_strncat_entail_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strncat_entail_wit_3
  proof_of_strncat_entail_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strncat_entail_wit_4
  proof_of_strncat_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strncat_return_wit_1
  proof_of_strncat_return_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcat_proof_manual.proof_of_strncat_return_wit_2

end SimpleC.EE.LLM_bench.Engineering.string.strcat_goal_check
