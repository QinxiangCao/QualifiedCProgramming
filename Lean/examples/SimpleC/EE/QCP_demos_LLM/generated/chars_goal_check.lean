import SimpleC.EE.QCP_demos_LLM.generated.chars_proof_auto
import SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual

namespace SimpleC.EE.QCP_demos_LLM.generated.chars_goal_check

open SimpleC.EE.QCP_demos_LLM.generated.chars_proof_auto
open SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.chars_goal.VC_Correct (programVariables := programVariables) where
  proof_of_chars_initialize_safety_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_auto.proof_of_chars_initialize_safety_wit_1
  proof_of_chars_initialize_safety_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_auto.proof_of_chars_initialize_safety_wit_2
  proof_of_chars_initialize_safety_wit_3 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_auto.proof_of_chars_initialize_safety_wit_3
  proof_of_chars_initialize_partial_solve_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_auto.proof_of_chars_initialize_partial_solve_wit_1
  proof_of_chars_initialize_entail_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual.proof_of_chars_initialize_entail_wit_1
  proof_of_chars_initialize_entail_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual.proof_of_chars_initialize_entail_wit_2
  proof_of_chars_initialize_return_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.chars_proof_manual.proof_of_chars_initialize_return_wit_1

end SimpleC.EE.QCP_demos_LLM.generated.chars_goal_check
