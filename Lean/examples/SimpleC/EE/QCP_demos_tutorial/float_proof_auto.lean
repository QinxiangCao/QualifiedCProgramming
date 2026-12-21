import SimpleC.EE.QCP_demos_tutorial.float_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.float_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.float_goal.float_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_float_identity_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_identity_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_one_from_int_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_one_from_int_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_one_from_int_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_one_from_int_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_int_to_float_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.int_to_float_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_one_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_one_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_identity_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_identity_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_literals_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_literals_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_literals_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_literals_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_literal_addition_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_literal_addition_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_literal_addition_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_literal_addition_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_add_literal_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_add_literal_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_add_int_literal_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_add_int_literal_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_add_int_literal_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_add_int_literal_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_add_literal_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_add_literal_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_literal_arithmetic_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_literal_arithmetic_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_literal_arithmetic_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_literal_arithmetic_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_neg_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_neg_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_neg_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_neg_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_sub_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_sub_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_sub_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_sub_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_mul_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_mul_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_mul_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_mul_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_div_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_div_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_div_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_div_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_mixed_expression_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_mixed_expression_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_mixed_expression_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_mixed_expression_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_add_sub_chain_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_add_sub_chain_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_mul_add_chain_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_mul_add_chain_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_literal_mul_exact_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_literal_mul_exact_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_literal_div_exact_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_literal_div_exact_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_sub_self_zero_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_sub_self_zero_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_sub_self_zero_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_sub_self_zero_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_sub_self_zero_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_sub_self_zero_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_div_self_one_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_div_self_one_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_div_self_one_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_div_self_one_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_div_self_one_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_div_self_one_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_neg_involution_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_neg_involution_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_neg_involution_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_neg_involution_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_neg_involution_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_neg_involution_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_lt_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_lt_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_lt_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_lt_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_lt_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_lt_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_lt_branch_return_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_lt_branch_return_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_ne_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_ne_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_ne_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_ne_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_ne_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_ne_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_float_ne_branch_return_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.float_ne_branch_return_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_eq_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_eq_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_eq_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_eq_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_eq_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_eq_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_eq_branch_return_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_eq_branch_return_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_ge_branch_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_ge_branch_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_ge_branch_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_ge_branch_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_ge_branch_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_ge_branch_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_double_ge_branch_return_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.float_goal.double_ge_branch_return_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.float_proof_auto
