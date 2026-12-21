import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto
import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal_check

open SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto
open SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.VC_Correct (programVariables := programVariables) where
  proof_of_insert_safety_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto.proof_of_insert_safety_wit_1
  proof_of_insert_safety_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto.proof_of_insert_safety_wit_2
  proof_of_insert_safety_wit_3 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto.proof_of_insert_safety_wit_3
  proof_of_insert_safety_wit_4 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto.proof_of_insert_safety_wit_4
  proof_of_insert_partial_solve_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_auto.proof_of_insert_partial_solve_wit_1
  proof_of_insert_entail_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_entail_wit_1
  proof_of_insert_entail_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_entail_wit_2
  proof_of_insert_entail_wit_3_1 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_entail_wit_3_1
  proof_of_insert_entail_wit_3_2 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_entail_wit_3_2
  proof_of_insert_return_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_return_wit_1
  proof_of_insert_return_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_return_wit_2
  proof_of_insert_low_level_spec_entail_high_level_spec := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual.proof_of_insert_low_level_spec_entail_high_level_spec

end SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal_check
