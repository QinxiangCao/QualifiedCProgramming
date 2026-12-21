import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.pos_int_pair_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


example : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_2_split_goal_1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_2_split_goal_1
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "a")) 4 4 ∧ valid_signed_value 4 x0 := by assumption
    have hb : (-2147483648 : Int) ≤ x0 ∧ x0 < 2147483648 := hs.2
    change _ ≤ (2147483647 : Int)
    omega

example : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_2_split_goal_2 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_2_split_goal_2
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "a")) 4 4 ∧ valid_signed_value 4 x0 := by assumption
    have hb : (-2147483648 : Int) ≤ x0 ∧ x0 < 2147483648 := hs.2
    change _ ≤ (2147483647 : Int)
    omega

example : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_4_split_goal_1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_4_split_goal_1
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "b")) 4 4 ∧ valid_signed_value 4 y0 := by assumption
    have hb : (-2147483648 : Int) ≤ y0 ∧ y0 < 2147483648 := hs.2
    change _ ≤ (2147483647 : Int)
    omega

example : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_4_split_goal_2 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_4_split_goal_2
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "b")) 4 4 ∧ valid_signed_value 4 y0 := by assumption
    have hb : (-2147483648 : Int) ≤ y0 ∧ y0 < 2147483648 := hs.2
    change _ ≤ (2147483647 : Int)
    omega

example : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_return_wit_1_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_return_wit_1_split_goal_spatial
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals
    have hx0 : x0 = x - y := by omega
    simp only [hx0, PreH1] at *
    entailer_with (omega)


theorem proof_of_slow_sub_safety_wit_2 : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_2 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_2
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "a")) 4 4 ∧ valid_signed_value 4 x0 := by assumption
    have hb : (-2147483648 : Int) ≤ x0 ∧ x0 < 2147483648 := hs.2
    change _ ≤ (2147483647 : Int)
    omega

theorem proof_of_slow_sub_safety_wit_4 : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_4 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_4
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "b")) 4 4 ∧ valid_signed_value 4 y0 := by assumption
    have hb : (-2147483648 : Int) ≤ y0 ∧ y0 < 2147483648 := hs.2
    change _ ≤ (2147483647 : Int)
    omega

theorem proof_of_slow_sub_return_wit_1 : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_return_wit_1
  simp only [store_pos_int_pair]
  LLM_pre_process (omega)
  all_goals
    have hx0 : x0 = x - y := by omega
    simp only [hx0, PreH1] at *
    entailer_with (omega)


end SimpleC.EE.QCP_demos_tutorial.pos_int_pair_proof_manual
