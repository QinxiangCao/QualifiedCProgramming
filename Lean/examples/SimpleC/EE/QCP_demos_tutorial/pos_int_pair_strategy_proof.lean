import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance pos_int_pairStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


theorem pos_int_pair_strategy0_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy0 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy0
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy1_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy1
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy2_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy2 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy2
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy3_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy3 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy3
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy4_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy4 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy4
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy6_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy6 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy6
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy8_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy8 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy8
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy9_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy9 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy9
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy10_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy10 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy10
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy11_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy11 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy11
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy12_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy12 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy12
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "a")) 4 4 ∧ valid_signed_value 4 x := by assumption
    have hb : (-2147483648 : Int) ≤ x ∧ x < 2147483648 := hs.2
    change x ≤ (2147483647 : Int)
    omega

theorem pos_int_pair_strategy13_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy13 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy13
  letI : CEnv := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals
    have hs : valid_object SacContext.arch (&((p # "int_pair") ->ₛ "b")) 4 4 ∧ valid_signed_value 4 y := by assumption
    have hb : (-2147483648 : Int) ≤ y ∧ y < 2147483648 := hs.2
    change y ≤ (2147483647 : Int)
    omega

theorem pos_int_pair_strategy5_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy5 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy5
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

theorem pos_int_pair_strategy7_correctness : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy7 := by
  unfold SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_goal.pos_int_pair_strategy7
  simp only [store_pos_int_pair, store_pos_int_pair_x_only, store_pos_int_pair_y_only]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))
  all_goals exact naive_C_Rules.store_bytes_Z_undef_store_bytes _ _ _

end SimpleC.EE.QCP_demos_tutorial.pos_int_pair_strategy_proof
