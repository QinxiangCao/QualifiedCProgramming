import SimpleC.EE.eval_strategy_proof
import SimpleC.EE.eval_proof_auto
import SimpleC.EE.eval_proof_manual

namespace SimpleC.EE.eval_goal_check
open eval_goal
open SimpleC.SL.CommonAssertion SimpleC.SL.SeparationLogic
local instance eval_goal_checkSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

def VC_Correctness : VC_Correct where
  eval_strategy0_correctness := SimpleC.EE.eval_strategy0_correctness
  eval_strategy1_correctness := SimpleC.EE.eval_strategy1_correctness
  proof_of_eval_safety_wit_1 := eval_proof_auto.proof_of_eval_safety_wit_1
  proof_of_eval_safety_wit_2 := eval_proof_auto.proof_of_eval_safety_wit_2
  proof_of_eval_safety_wit_3 := eval_proof_auto.proof_of_eval_safety_wit_3
  proof_of_eval_safety_wit_4 := eval_proof_auto.proof_of_eval_safety_wit_4
  proof_of_eval_safety_wit_5 := eval_proof_auto.proof_of_eval_safety_wit_5
  proof_of_eval_safety_wit_6 := eval_proof_auto.proof_of_eval_safety_wit_6
  proof_of_eval_safety_wit_7 := eval_proof_auto.proof_of_eval_safety_wit_7
  proof_of_eval_safety_wit_8 := eval_proof_auto.proof_of_eval_safety_wit_8
  proof_of_eval_safety_wit_9 := eval_proof_auto.proof_of_eval_safety_wit_9
  proof_of_eval_safety_wit_10 := eval_proof_auto.proof_of_eval_safety_wit_10
  proof_of_eval_safety_wit_11 := eval_proof_auto.proof_of_eval_safety_wit_11
  proof_of_eval_safety_wit_12 := eval_proof_auto.proof_of_eval_safety_wit_12
  proof_of_eval_safety_wit_13 := eval_proof_manual.proof_of_eval_safety_wit_13
  proof_of_eval_safety_wit_14 := eval_proof_auto.proof_of_eval_safety_wit_14
  proof_of_eval_safety_wit_15 := eval_proof_manual.proof_of_eval_safety_wit_15
  proof_of_eval_safety_wit_16 := eval_proof_auto.proof_of_eval_safety_wit_16
  proof_of_eval_safety_wit_17 := eval_proof_manual.proof_of_eval_safety_wit_17
  proof_of_eval_safety_wit_18 := eval_proof_auto.proof_of_eval_safety_wit_18
  proof_of_eval_safety_wit_19 := eval_proof_manual.proof_of_eval_safety_wit_19
  proof_of_eval_safety_wit_20 := eval_proof_auto.proof_of_eval_safety_wit_20
  proof_of_eval_safety_wit_21 := eval_proof_manual.proof_of_eval_safety_wit_21
  proof_of_eval_safety_wit_22 := eval_proof_auto.proof_of_eval_safety_wit_22
  proof_of_eval_safety_wit_23 := eval_proof_auto.proof_of_eval_safety_wit_23
  proof_of_eval_safety_wit_24 := eval_proof_auto.proof_of_eval_safety_wit_24
  proof_of_eval_safety_wit_25 := eval_proof_auto.proof_of_eval_safety_wit_25
  proof_of_eval_safety_wit_26 := eval_proof_auto.proof_of_eval_safety_wit_26
  proof_of_eval_safety_wit_27 := eval_proof_auto.proof_of_eval_safety_wit_27
  proof_of_eval_safety_wit_28 := eval_proof_manual.proof_of_eval_safety_wit_28
  proof_of_eval_safety_wit_29 := eval_proof_auto.proof_of_eval_safety_wit_29
  proof_of_eval_safety_wit_30 := eval_proof_auto.proof_of_eval_safety_wit_30
  proof_of_eval_safety_wit_31 := eval_proof_manual.proof_of_eval_safety_wit_31
  proof_of_eval_safety_wit_32 := eval_proof_manual.proof_of_eval_safety_wit_32
  proof_of_eval_entail_wit_1 := eval_proof_manual.proof_of_eval_entail_wit_1
  proof_of_eval_entail_wit_2 := eval_proof_manual.proof_of_eval_entail_wit_2
  proof_of_eval_entail_wit_3 := eval_proof_manual.proof_of_eval_entail_wit_3
  proof_of_eval_entail_wit_4 := eval_proof_manual.proof_of_eval_entail_wit_4
  proof_of_eval_entail_wit_5 := eval_proof_manual.proof_of_eval_entail_wit_5
  proof_of_eval_return_wit_1 := eval_proof_manual.proof_of_eval_return_wit_1
  proof_of_eval_return_wit_2 := eval_proof_manual.proof_of_eval_return_wit_2
  proof_of_eval_return_wit_3 := eval_proof_manual.proof_of_eval_return_wit_3
  proof_of_eval_return_wit_4 := eval_proof_manual.proof_of_eval_return_wit_4
  proof_of_eval_return_wit_5 := eval_proof_manual.proof_of_eval_return_wit_5
  proof_of_eval_return_wit_6 := eval_proof_manual.proof_of_eval_return_wit_6
  proof_of_eval_return_wit_7 := eval_proof_manual.proof_of_eval_return_wit_7
  proof_of_eval_return_wit_8 := eval_proof_manual.proof_of_eval_return_wit_8
  proof_of_eval_return_wit_9 := eval_proof_manual.proof_of_eval_return_wit_9
  proof_of_eval_return_wit_10 := eval_proof_manual.proof_of_eval_return_wit_10
  proof_of_eval_return_wit_11 := eval_proof_manual.proof_of_eval_return_wit_11
  proof_of_eval_return_wit_12 := eval_proof_manual.proof_of_eval_return_wit_12
  proof_of_eval_return_wit_13 := eval_proof_manual.proof_of_eval_return_wit_13
  proof_of_eval_return_wit_14 := eval_proof_manual.proof_of_eval_return_wit_14
  proof_of_eval_return_wit_15 := eval_proof_manual.proof_of_eval_return_wit_15
  proof_of_eval_return_wit_16 := eval_proof_manual.proof_of_eval_return_wit_16
  proof_of_eval_return_wit_17 := eval_proof_manual.proof_of_eval_return_wit_17
  proof_of_eval_return_wit_18 := eval_proof_manual.proof_of_eval_return_wit_18
  proof_of_eval_return_wit_19 := eval_proof_manual.proof_of_eval_return_wit_19
  proof_of_eval_return_wit_20 := eval_proof_manual.proof_of_eval_return_wit_20
  proof_of_eval_return_wit_21 := eval_proof_manual.proof_of_eval_return_wit_21
  proof_of_eval_return_wit_22 := eval_proof_manual.proof_of_eval_return_wit_22
  proof_of_eval_return_wit_23 := eval_proof_manual.proof_of_eval_return_wit_23
  proof_of_eval_return_wit_24 := eval_proof_manual.proof_of_eval_return_wit_24
  proof_of_eval_return_wit_25 := eval_proof_manual.proof_of_eval_return_wit_25
  proof_of_eval_return_wit_26 := eval_proof_manual.proof_of_eval_return_wit_26
  proof_of_eval_return_wit_27 := eval_proof_manual.proof_of_eval_return_wit_27
  proof_of_eval_return_wit_28 := eval_proof_manual.proof_of_eval_return_wit_28
  proof_of_eval_partial_solve_wit_1 := eval_proof_auto.proof_of_eval_partial_solve_wit_1
  proof_of_eval_partial_solve_wit_2_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_2_pure
  proof_of_eval_partial_solve_wit_2 := eval_proof_auto.proof_of_eval_partial_solve_wit_2
  proof_of_eval_partial_solve_wit_3_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_3_pure
  proof_of_eval_partial_solve_wit_3 := eval_proof_auto.proof_of_eval_partial_solve_wit_3
  proof_of_eval_partial_solve_wit_4_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_4_pure
  proof_of_eval_partial_solve_wit_4 := eval_proof_auto.proof_of_eval_partial_solve_wit_4
  proof_of_eval_partial_solve_wit_5_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_5_pure
  proof_of_eval_partial_solve_wit_5 := eval_proof_auto.proof_of_eval_partial_solve_wit_5
  proof_of_eval_partial_solve_wit_6_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_6_pure
  proof_of_eval_partial_solve_wit_6 := eval_proof_auto.proof_of_eval_partial_solve_wit_6
  proof_of_eval_partial_solve_wit_7_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_7_pure
  proof_of_eval_partial_solve_wit_7 := eval_proof_auto.proof_of_eval_partial_solve_wit_7
  proof_of_eval_partial_solve_wit_8_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_8_pure
  proof_of_eval_partial_solve_wit_8 := eval_proof_auto.proof_of_eval_partial_solve_wit_8
  proof_of_eval_partial_solve_wit_9_pure := eval_proof_manual.proof_of_eval_partial_solve_wit_9_pure
  proof_of_eval_partial_solve_wit_9 := eval_proof_auto.proof_of_eval_partial_solve_wit_9

end SimpleC.EE.eval_goal_check
