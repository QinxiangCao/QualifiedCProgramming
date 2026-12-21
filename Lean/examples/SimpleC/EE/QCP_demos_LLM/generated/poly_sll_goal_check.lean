import SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_auto
import SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_manual

namespace SimpleC.EE.QCP_demos_LLM.generated.poly_sll_goal_check

open SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_auto
open SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.poly_sll_goal.VC_Correct (programVariables := programVariables) where
  proof_of_reverse_safety_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_auto.proof_of_reverse_safety_wit_1
  proof_of_reverse_entail_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_auto.proof_of_reverse_entail_wit_1
  proof_of_reverse_entail_wit_3 := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_auto.proof_of_reverse_entail_wit_3
  proof_of_reverse_entail_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_manual.proof_of_reverse_entail_wit_2
  proof_of_reverse_entail_wit_4 := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_manual.proof_of_reverse_entail_wit_4
  proof_of_reverse_return_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.poly_sll_proof_manual.proof_of_reverse_return_wit_1

end SimpleC.EE.QCP_demos_LLM.generated.poly_sll_goal_check
