import SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_base_lib

open SimpleC.EE.QCP_demos_LLM
attribute [local simp] AUXLib.int_setoidEq_iff AUXLib.int_setoidNe_iff

theorem proof_of_get_pre_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH18]
  entailer_with (exact PreH10)

theorem proof_of_get_pre_return_wit_1_split_goal_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH18]
  entailer_with (exact PreH8)

theorem proof_of_get_pre_return_wit_1_split_goal_3 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_3 := by
  LLM_pre_process (first | omega | int_auto)
  rw [PreH18]
  entailer_with (exact PreH7)

theorem proof_of_get_pre_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  rw [PreH18]
  change _ |-- store_ptb retval t ((find_pre l0 t_k t_v_2 r0).pt ++ [RH t_key t_value t_left])
  rw [PreH9]
  sep_apply (store_ptb_RH t t_v t_v_left t_key t_value t_left PreH12 (by omega))
  sep_apply (store_ptb_app retval (tree_right_addr t_v) t t_pt [RH t_key t_value t_left])
  entailer!

theorem proof_of_get_pre_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_3 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_3 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_4 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_4 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  pureIntros
  subst t_right
  entailer_with (rfl)

theorem proof_of_get_pre_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero t_v_right t_right PreH1)
  entailer!

theorem proof_of_delete_return_wit_5_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_return_wit_5_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  rw [PreH18, PreH22]
  have heq : x = p_key := by omega
  rw [heq]
  simp only [tree_delete', make_tree, lt_self_iff_false, ite_false, ite_true]
  rw [PreH7, PreH8, PreH9, PreH10]
  sep_apply (store_ptb_store_tree (tree_left_addr p) retval retval_v_left t_pt ret_left)
  Intros pl
  rw [← PreH12]
  sep_apply (store_tree_make_tree p retval_v_key retval_v_value pl p_right (combine_tree t_pt ret_left) r0 PreH13 (by omega))
  entailer!

theorem proof_of_get_pre_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_entail_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero t_v_right t_right PreH1)
  Intros l k v r pl pr
  Exists t_v t_v_right l r k v t_v_left pl pr
  entailer!

theorem proof_of_get_pre_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_1 := by
  aggressive_pre_process
  all_goals first
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_spatial
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_1
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_2
    | Goal_apply proof_of_get_pre_return_wit_1_split_goal_3

theorem proof_of_get_pre_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.get_pre_return_wit_2 := by
  aggressive_pre_process
  all_goals first
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_spatial
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_1
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_2
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_3
    | Goal_apply proof_of_get_pre_return_wit_2_split_goal_4

theorem proof_of_delete_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_entail_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v tr PreH1)
  Intros l k v r pl pr
  Exists b_v l r k v pl pr
  entailer!

theorem proof_of_delete_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_entail_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero p_left l0 PreH1)
  Intros tl k v tright pl pr
  Exists b_v p_key l0 r0 tl tright k v p_value p_right p_left pl pr
  entailer!

theorem proof_of_delete_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_return_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v tr PreH1)
  pureIntros
  subst tr
  Exists b_v
  simp only [tree_delete', empty, tree_delete', store_tree]
  subst b_v
  entailer!

theorem proof_of_delete_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_return_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr b_v
  Exists p
  sep_apply (store_tree_make_tree p p_key p_value b_v_2 p_right (tree_delete' x l0) r0 PreH3 (by omega))
  simp only [tree_delete', make_tree, tree_delete', if_pos PreH1]
  entailer!

theorem proof_of_delete_return_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_return_wit_3 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr b_v
  Exists p
  have hnlt : ¬x < p_key := by omega
  have hne : x ≠ p_key := by omega
  sep_apply (store_tree_make_tree p p_key p_value p_left b_v_2 l0 (tree_delete' x r0) PreH4 (by omega))
  simp only [tree_delete', make_tree, tree_delete', AUXLib.int_setoidEq_iff, if_neg hnlt, if_neg hne]
  entailer!

theorem proof_of_delete_return_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_return_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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

theorem proof_of_delete_return_wit_5 : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_return_wit_5 := by
  aggressive_pre_process
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial

theorem proof_of_delete_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_goal.delete_low_level_spec_entail_high_level_spec := by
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

end SimpleC.EE.QCP_demos_LLM.generated.bst_delete_rec2_proof_manual
