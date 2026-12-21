import SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto
import SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual

namespace SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal_check

open SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto
open SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal.VC_Correct (programVariables := programVariables) where
  proof_of_strcmp_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strcmp_safety_wit_1
  proof_of_strcmp_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strcmp_safety_wit_2
  proof_of_strcmp_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strcmp_safety_wit_3
  proof_of_strcmp_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strcmp_safety_wit_4
  proof_of_strncmp_safety_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_1
  proof_of_strncmp_safety_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_2
  proof_of_strncmp_safety_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_3
  proof_of_strncmp_safety_wit_4 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_4
  proof_of_strncmp_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_5
  proof_of_strncmp_safety_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_6
  proof_of_strncmp_safety_wit_7 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_7
  proof_of_strncmp_safety_wit_8 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_auto.proof_of_strncmp_safety_wit_8
  proof_of_strcmp_safety_wit_5 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strcmp_safety_wit_5
  proof_of_strcmp_safety_wit_6 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strcmp_safety_wit_6
  proof_of_strcmp_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strcmp_entail_wit_1
  proof_of_strcmp_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strcmp_entail_wit_2
  proof_of_strcmp_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strcmp_return_wit_1
  proof_of_strcmp_return_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strcmp_return_wit_2
  proof_of_strncmp_safety_wit_9 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_safety_wit_9
  proof_of_strncmp_safety_wit_10 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_safety_wit_10
  proof_of_strncmp_entail_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_entail_wit_1
  proof_of_strncmp_entail_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_entail_wit_2
  proof_of_strncmp_return_wit_1 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_return_wit_1
  proof_of_strncmp_return_wit_2 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_return_wit_2
  proof_of_strncmp_return_wit_3 := SimpleC.EE.LLM_bench.Engineering.string.strcmp_proof_manual.proof_of_strncmp_return_wit_3

end SimpleC.EE.LLM_bench.Engineering.string.strcmp_goal_check
