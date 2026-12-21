import SimpleC.EE.QCP_demos_tutorial.swap_simple2_proof_auto
import SimpleC.EE.QCP_demos_tutorial.swap_simple2_proof_manual

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple2_goal_check

open SimpleC.EE.QCP_demos_tutorial.swap_simple2_proof_auto
open SimpleC.EE.QCP_demos_tutorial.swap_simple2_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple2_goal.VC_Correct (programVariables := programVariables) where
  proof_of_swap_int_pair_partial_solve_wit_1 := SimpleC.EE.QCP_demos_tutorial.swap_simple2_proof_auto.proof_of_swap_int_pair_partial_solve_wit_1
  proof_of_swap_int_pair_return_wit_1 := SimpleC.EE.QCP_demos_tutorial.swap_simple2_proof_manual.proof_of_swap_int_pair_return_wit_1

end SimpleC.EE.QCP_demos_tutorial.swap_simple2_goal_check
