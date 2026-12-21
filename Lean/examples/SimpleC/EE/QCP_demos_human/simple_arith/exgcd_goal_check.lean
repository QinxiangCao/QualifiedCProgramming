import SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto
import SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual

namespace SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal_check

open SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto
open SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal.VC_Correct (programVariables := programVariables) where
  proof_of_exgcd_safety_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_1
  proof_of_exgcd_safety_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_2
  proof_of_exgcd_safety_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_3
  proof_of_exgcd_safety_wit_4 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_4
  proof_of_exgcd_safety_wit_5 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_5
  proof_of_exgcd_safety_wit_6 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_6
  proof_of_exgcd_safety_wit_7 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_7
  proof_of_exgcd_safety_wit_8 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_8
  proof_of_exgcd_safety_wit_9 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_9
  proof_of_exgcd_safety_wit_10 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_10
  proof_of_exgcd_safety_wit_11 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_11
  proof_of_exgcd_safety_wit_12 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_12
  proof_of_exgcd_safety_wit_13 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_13
  proof_of_exgcd_safety_wit_14 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_14
  proof_of_exgcd_safety_wit_17 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_17
  proof_of_exgcd_safety_wit_20 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_safety_wit_20
  proof_of_exgcd_partial_solve_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_partial_solve_wit_1
  proof_of_exgcd_partial_solve_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_partial_solve_wit_2
  proof_of_exgcd_partial_solve_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_partial_solve_wit_3
  proof_of_exgcd_partial_solve_wit_4 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_auto.proof_of_exgcd_partial_solve_wit_4
  proof_of_exgcd_safety_wit_15 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_safety_wit_15
  proof_of_exgcd_safety_wit_16 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_safety_wit_16
  proof_of_exgcd_safety_wit_18 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_safety_wit_18
  proof_of_exgcd_safety_wit_19 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_safety_wit_19
  proof_of_exgcd_return_wit_1 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_return_wit_1
  proof_of_exgcd_return_wit_2 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_return_wit_2
  proof_of_exgcd_return_wit_3 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_return_wit_3
  proof_of_exgcd_return_wit_4 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_return_wit_4
  proof_of_exgcd_return_wit_5 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_return_wit_5
  proof_of_exgcd_return_wit_6 := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_return_wit_6
  proof_of_exgcd_partial_solve_wit_4_pure := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_partial_solve_wit_4_pure
  proof_of_exgcd_Proof_entail_Inter := SimpleC.EE.QCP_demos_human.simple_arith.exgcd_proof_manual.proof_of_exgcd_Proof_entail_Inter

end SimpleC.EE.QCP_demos_human.simple_arith.exgcd_goal_check
