import SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto
import SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual

namespace SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal_check

open SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto
open SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal.VC_Correct (programVariables := programVariables) where
  proof_of_strcpy_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_safety_wit_1
  proof_of_strcpy_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_safety_wit_2
  proof_of_strcpy_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_safety_wit_3
  proof_of_strcpy_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_safety_wit_4
  proof_of_strcpy_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_safety_wit_5
  proof_of_strcpy_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_partial_solve_wit_1
  proof_of_strcpy_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strcpy_partial_solve_wit_2
  proof_of_strncpy_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_1
  proof_of_strncpy_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_2
  proof_of_strncpy_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_3
  proof_of_strncpy_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_4
  proof_of_strncpy_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_5
  proof_of_strncpy_safety_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_6
  proof_of_strncpy_safety_wit_7 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_safety_wit_7
  proof_of_strncpy_partial_solve_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_partial_solve_wit_1
  proof_of_strncpy_partial_solve_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_auto.proof_of_strncpy_partial_solve_wit_2
  proof_of_strcpy_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strcpy_entail_wit_1
  proof_of_strcpy_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strcpy_entail_wit_2
  proof_of_strcpy_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strcpy_return_wit_1
  proof_of_strncpy_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strncpy_entail_wit_1
  proof_of_strncpy_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strncpy_entail_wit_2
  proof_of_strncpy_entail_wit_3_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strncpy_entail_wit_3_1
  proof_of_strncpy_entail_wit_3_2 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strncpy_entail_wit_3_2
  proof_of_strncpy_entail_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strncpy_entail_wit_4
  proof_of_strncpy_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcpy_proof_manual.proof_of_strncpy_return_wit_1

end SimpleC.EE.LLM_bench.Engineering.string.strcpy_goal_check
