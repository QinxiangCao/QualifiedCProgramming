import SimpleC.EE.QCP_demos_human.eval_proof_auto
import SimpleC.EE.QCP_demos_human.eval_proof_manual

namespace SimpleC.EE.QCP_demos_human.eval_goal_check

open SimpleC.EE.QCP_demos_human.eval_proof_auto
open SimpleC.EE.QCP_demos_human.eval_proof_manual

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

def VC_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.eval_goal.VC_Correct (programVariables := programVariables) where
  proof_of_eval_safety_wit_1 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_1
  proof_of_eval_safety_wit_2 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_2
  proof_of_eval_safety_wit_3 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_3
  proof_of_eval_safety_wit_4 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_4
  proof_of_eval_safety_wit_5 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_5
  proof_of_eval_safety_wit_6 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_6
  proof_of_eval_safety_wit_7 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_7
  proof_of_eval_safety_wit_8 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_8
  proof_of_eval_safety_wit_9 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_9
  proof_of_eval_safety_wit_10 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_10
  proof_of_eval_safety_wit_11 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_11
  proof_of_eval_safety_wit_12 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_12
  proof_of_eval_safety_wit_14 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_14
  proof_of_eval_safety_wit_16 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_16
  proof_of_eval_safety_wit_18 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_18
  proof_of_eval_safety_wit_20 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_20
  proof_of_eval_safety_wit_22 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_22
  proof_of_eval_safety_wit_23 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_23
  proof_of_eval_safety_wit_24 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_24
  proof_of_eval_safety_wit_25 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_25
  proof_of_eval_safety_wit_26 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_26
  proof_of_eval_safety_wit_27 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_27
  proof_of_eval_safety_wit_29 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_29
  proof_of_eval_safety_wit_30 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_safety_wit_30
  proof_of_eval_partial_solve_wit_1 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_1
  proof_of_eval_partial_solve_wit_2 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_2
  proof_of_eval_partial_solve_wit_3 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_3
  proof_of_eval_partial_solve_wit_4 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_4
  proof_of_eval_partial_solve_wit_5 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_5
  proof_of_eval_partial_solve_wit_6 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_6
  proof_of_eval_partial_solve_wit_7 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_7
  proof_of_eval_partial_solve_wit_8 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_8
  proof_of_eval_partial_solve_wit_9 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_9
  proof_of_eval_partial_solve_wit_10 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_10
  proof_of_eval_partial_solve_wit_11 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_11
  proof_of_eval_partial_solve_wit_12 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_12
  proof_of_eval_partial_solve_wit_13 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_13
  proof_of_eval_partial_solve_wit_14 := SimpleC.EE.QCP_demos_human.eval_proof_auto.proof_of_eval_partial_solve_wit_14
  proof_of_eval_safety_wit_13 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_13
  proof_of_eval_safety_wit_15 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_15
  proof_of_eval_safety_wit_17 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_17
  proof_of_eval_safety_wit_19 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_19
  proof_of_eval_safety_wit_21 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_21
  proof_of_eval_safety_wit_28 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_28
  proof_of_eval_safety_wit_31 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_31
  proof_of_eval_safety_wit_32 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_safety_wit_32
  proof_of_eval_return_wit_1 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_1
  proof_of_eval_return_wit_2 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_2
  proof_of_eval_return_wit_3 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_3
  proof_of_eval_return_wit_4 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_4
  proof_of_eval_return_wit_5 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_5
  proof_of_eval_return_wit_6 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_6
  proof_of_eval_return_wit_7 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_7
  proof_of_eval_return_wit_8 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_8
  proof_of_eval_return_wit_9 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_9
  proof_of_eval_return_wit_10 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_10
  proof_of_eval_return_wit_11 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_11
  proof_of_eval_return_wit_12 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_12
  proof_of_eval_return_wit_13 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_13
  proof_of_eval_return_wit_14 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_14
  proof_of_eval_return_wit_15 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_15
  proof_of_eval_return_wit_16 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_16
  proof_of_eval_return_wit_17 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_17
  proof_of_eval_return_wit_18 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_18
  proof_of_eval_return_wit_19 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_19
  proof_of_eval_return_wit_20 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_20
  proof_of_eval_return_wit_21 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_21
  proof_of_eval_return_wit_22 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_22
  proof_of_eval_return_wit_23 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_23
  proof_of_eval_return_wit_24 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_24
  proof_of_eval_return_wit_25 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_25
  proof_of_eval_return_wit_26 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_26
  proof_of_eval_return_wit_27 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_27
  proof_of_eval_return_wit_28 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_return_wit_28
  proof_of_eval_partial_solve_wit_6_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_6_pure
  proof_of_eval_partial_solve_wit_7_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_7_pure
  proof_of_eval_partial_solve_wit_8_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_8_pure
  proof_of_eval_partial_solve_wit_9_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_9_pure
  proof_of_eval_partial_solve_wit_10_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_10_pure
  proof_of_eval_partial_solve_wit_11_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_11_pure
  proof_of_eval_partial_solve_wit_13_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_13_pure
  proof_of_eval_partial_solve_wit_14_pure := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_partial_solve_wit_14_pure
  proof_of_eval_which_implies_wit_1 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_which_implies_wit_1
  proof_of_eval_which_implies_wit_2 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_which_implies_wit_2
  proof_of_eval_which_implies_wit_3 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_which_implies_wit_3
  proof_of_eval_which_implies_wit_4 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_which_implies_wit_4
  proof_of_eval_which_implies_wit_5 := SimpleC.EE.QCP_demos_human.eval_proof_manual.proof_of_eval_which_implies_wit_5

end SimpleC.EE.QCP_demos_human.eval_goal_check
