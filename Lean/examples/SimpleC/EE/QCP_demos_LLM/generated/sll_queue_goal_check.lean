import SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_auto
import SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual

namespace SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal_check

open SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_auto
open SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal.VC_Correct (programVariables := programVariables) where
  proof_of_enqueue_partial_solve_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_auto.proof_of_enqueue_partial_solve_wit_1
  proof_of_dequeue_partial_solve_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_auto.proof_of_dequeue_partial_solve_wit_1
  proof_of_init_empty_queue_partial_solve_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_auto.proof_of_init_empty_queue_partial_solve_wit_1
  proof_of_init_empty_queue_partial_solve_wit_2 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_auto.proof_of_init_empty_queue_partial_solve_wit_2
  proof_of_enqueue_entail_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual.proof_of_enqueue_entail_wit_1
  proof_of_enqueue_return_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual.proof_of_enqueue_return_wit_1
  proof_of_dequeue_entail_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual.proof_of_dequeue_entail_wit_1
  proof_of_dequeue_return_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual.proof_of_dequeue_return_wit_1
  proof_of_init_empty_queue_return_wit_1 := SimpleC.EE.QCP_demos_LLM.generated.sll_queue_proof_manual.proof_of_init_empty_queue_return_wit_1

end SimpleC.EE.QCP_demos_LLM.generated.sll_queue_goal_check
