import SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.bst_delete_rec2_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_base_lib

attribute [local simp] AUXLib.int_setoidEq_iff AUXLib.int_setoidNe_iff


theorem proof_of_get_pre_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH14]
  entailer_with (exact PreH10)

theorem proof_of_get_pre_return_wit_1_split_goal_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH14]
  entailer_with (exact PreH8)

theorem proof_of_get_pre_return_wit_1_split_goal_3 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_3 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH14]
  entailer_with (exact PreH7)

theorem proof_of_get_pre_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  rw [PreH14]
  change _ |-- store_ptb retval t ((find_pre l0 t_k t_v_2 r0).pt ++ [RH t_key t_value t_left])
  rw [PreH9]
  sep_apply (store_ptb_RH t t_v t_v_left t_key t_value t_left PreH16 (by omega))
  sep_apply (store_ptb_app retval (tree_right_addr t_v) t t_pt [RH t_key t_value t_left])
  entailer!

theorem proof_of_get_pre_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_3 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_3 := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_4 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_4 := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  entailer!

theorem proof_of_delete_return_wit_5_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_return_wit_5_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  rw [PreH20, PreH14]
  have heq : x = p_key := by omega
  rw [heq]
  simp only [tree_delete', make_tree, lt_self_iff_false, ite_false, ite_true]
  rw [PreH7, PreH8, PreH9, PreH10]
  sep_apply (store_ptb_store_tree (tree_left_addr b_v) retval retval_v_left t_pt ret_left)
  Intros pl
  sep_apply (store_tree_make_tree b_v retval_v_key retval_v_value pl p_right (combine_tree t_pt ret_left) r0 PreH21 (by omega))
  entailer!

theorem proof_of_get_pre_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_1 := by
  aggressive_pre_process
  all_goals first
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_spatial
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_1
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_2
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_3

theorem proof_of_get_pre_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_return_wit_2 := by
  aggressive_pre_process
  all_goals first
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_spatial
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_1
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_2
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_3
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_4

theorem proof_of_delete_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_return_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v tr PreH1)
  pureIntros
  subst tr
  Exists b_v
  simp only [tree_delete', empty, tree_delete', store_tree]
  subst b_v
  entailer!

theorem proof_of_delete_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_return_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr
  Exists b_v
  sep_apply (store_tree_make_tree b_v p_key p_value b_v_2 p_right (tree_delete' x l0) r0 PreH5 (by omega))
  simp only [tree_delete', make_tree, tree_delete', if_pos PreH1]
  entailer!

theorem proof_of_delete_return_wit_3 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_return_wit_3 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr
  Exists b_v
  have hnlt : ¬x < p_key := by omega
  have hne : x ≠ p_key := by omega
  sep_apply (store_tree_make_tree b_v p_key p_value p_left b_v_2 l0 (tree_delete' x r0) PreH6 (by omega))
  simp only [tree_delete', make_tree, tree_delete', AUXLib.int_setoidEq_iff, if_neg hnlt, if_neg hne]
  entailer!

theorem proof_of_delete_return_wit_4 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_return_wit_4 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero p_left l0 PreH1)
  pureIntros
  subst tr l0
  have hxy : x = p_key := by omega
  subst x
  Exists p_right
  simp only [tree_delete', make_tree, tree_delete', empty, tree_pre_merge, AUXLib.int_setoidEq_iff, eq_self, BinaryTree.tree_pre_merge, lt_self_iff_false, ite_false, ite_true]
  entailer!

theorem proof_of_delete_return_wit_5 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_return_wit_5 := by
  aggressive_pre_process
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial

theorem proof_of_delete_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_low_level_spec_entail_high_level_spec := by
  pre_process
  Intros root
  unfold Bst.store_map
  Intros tr
  Exists tr root
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros newroot
  Exists newroot (tree_delete' x tr)
  entailer!
  · exact delete'_Abs tr m x (by assumption) (by assumption)
  · exact delete'_SearchTree tr x (by assumption)

theorem proof_of_get_pre_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero t_v_right)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_delete_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero p)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_delete_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_which_implies_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero p_left)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

end SimpleC.EE.QCP_demos_human.bst_delete_rec2_proof_manual
