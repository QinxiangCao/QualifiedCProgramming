import SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto
import SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_manual

namespace SimpleC.EE.QCP_demos_human.simple_arith.max3_goal_check

open SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto
open SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_manual

def VC_Correctness : SimpleC.EE.QCP_demos_human.simple_arith.max3_goal.VC_Correct where
  proof_of_max3_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto.proof_of_max3_return_wit_1
  proof_of_max3_return_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto.proof_of_max3_return_wit_2
  proof_of_max3_return_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto.proof_of_max3_return_wit_3
  proof_of_max3_return_wit_4 := SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto.proof_of_max3_return_wit_4

end SimpleC.EE.QCP_demos_human.simple_arith.max3_goal_check
