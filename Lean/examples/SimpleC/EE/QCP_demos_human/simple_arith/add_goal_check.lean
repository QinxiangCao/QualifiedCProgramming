import SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto
import SimpleC.EE.QCP_demos_human.simple_arith.add_proof_manual

namespace SimpleC.EE.QCP_demos_human.simple_arith.add_goal_check

open SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto
open SimpleC.EE.QCP_demos_human.simple_arith.add_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.VC_Correct (programVariables := programVariables) where
  proof_of_add_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add_safety_wit_1
  proof_of_add_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add_return_wit_1
  proof_of_slow_add_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_safety_wit_1
  proof_of_slow_add_safety_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_safety_wit_2
  proof_of_slow_add_safety_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_safety_wit_3
  proof_of_slow_add_safety_wit_4 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_safety_wit_4
  proof_of_slow_add_safety_wit_5 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_safety_wit_5
  proof_of_slow_add_entail_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_entail_wit_1
  proof_of_slow_add_entail_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_entail_wit_2
  proof_of_slow_add_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_slow_add_return_wit_1
  proof_of_add1_1_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_1_safety_wit_1
  proof_of_add1_1_safety_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_1_safety_wit_2
  proof_of_add1_1_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_1_return_wit_1
  proof_of_add1_2_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_2_safety_wit_1
  proof_of_add1_2_safety_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_2_safety_wit_2
  proof_of_add1_2_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_2_return_wit_1
  proof_of_add1_3_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_3_safety_wit_1
  proof_of_add1_3_safety_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_3_safety_wit_2
  proof_of_add1_3_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto.proof_of_add1_3_return_wit_1

end SimpleC.EE.QCP_demos_human.simple_arith.add_goal_check
