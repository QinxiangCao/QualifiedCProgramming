import SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto
import SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual

namespace SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal_check

open SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto
open SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.VC_Correct (programVariables := programVariables) where
  proof_of_div_test_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto.proof_of_div_test_safety_wit_1
  proof_of_div_test_safety_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto.proof_of_div_test_safety_wit_2
  proof_of_div_test_safety_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto.proof_of_div_test_safety_wit_3
  proof_of_div_test_safety_wit_4 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto.proof_of_div_test_safety_wit_4
  proof_of_div_test_safety_wit_5 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto.proof_of_div_test_safety_wit_5
  proof_of_div_test_safety_wit_6 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto.proof_of_div_test_safety_wit_6
  proof_of_div_test_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual.proof_of_div_test_return_wit_1
  proof_of_div_test_return_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual.proof_of_div_test_return_wit_2
  proof_of_div_test_return_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual.proof_of_div_test_return_wit_3

end SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal_check
