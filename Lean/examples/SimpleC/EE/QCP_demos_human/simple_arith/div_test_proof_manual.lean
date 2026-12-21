import SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


theorem proof_of_div_test_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    simp only [SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib.Pos_Div, if_neg PreH2, if_neg (show ¬ Z.quot (a*b) c < 0 by omega)]
    try entailer_with (omega)


theorem proof_of_div_test_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    simp only [SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib.Pos_Div, if_neg PreH2, if_pos PreH1]
    try entailer_with (omega)


theorem proof_of_div_test_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    simp [SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib.Pos_Div]
    try entailer_with (omega)


theorem proof_of_div_test_return_wit_1 : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_return_wit_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    simp only [SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib.Pos_Div, if_neg PreH2, if_neg (show ¬ Z.quot (a*b) c < 0 by omega)]
    try entailer_with (omega)


theorem proof_of_div_test_return_wit_2 : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_return_wit_2 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    simp only [SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib.Pos_Div, if_neg PreH2, if_pos PreH1]
    try entailer_with (omega)


theorem proof_of_div_test_return_wit_3 : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_return_wit_3 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    simp [SimpleC.EE.QCP_demos_LLM.simple_arith.PDiv_lib.Pos_Div]
    try entailer_with (omega)


end SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_manual
