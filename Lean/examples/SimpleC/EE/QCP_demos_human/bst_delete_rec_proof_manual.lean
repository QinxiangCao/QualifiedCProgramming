import SimpleC.EE.QCP_demos_human.bst_delete_rec_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.bst_delete_rec_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_base_lib

attribute [local simp] AUXLib.int_setoidEq_iff AUXLib.int_setoidNe_iff


theorem proof_of_delete_return_wit_5_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_return_wit_5_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst tr
  have hxy : x = p_key := by omega
  subst x
  sep_apply (store_tree_make_tree retval retval_key retval_value retval_left p_right tr_ret_left r0 PreH4 (by omega))
  sep_apply (store_combine p_left retval pt_2 (make_tree tr_ret_left retval_key retval_value r0))
  simp only [tree_delete, make_tree, BinaryTree.delete, AUXLib.int_setoidEq_iff, eq_self, lt_self_iff_false, ite_false, ite_true]
  change _ |-- store_tree p_left (tree_pre_merge l0 r0)
  rw [PreH5]
  entailer!

theorem proof_of_get_pre_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.get_pre_return_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_pt_RH t_right t t_left t_key t_value l0 PreH10 (by omega))
  sep_apply (store_pt_app retval t_right t pt_2 [RH t_key t_value l0])
  Exists (pt_2 ++ [RH t_key t_value l0]) tr_ret_left retval_value retval_key retval_right retval_left
  entailer!
  intro tr0
  rw [PreH9]
  rw [← combine_tree_pt_assoc [RH t_key t_value l0] pt_2]
  change make_tree l0 t_key t_value (tree_pre_merge r0 tr0) =
    make_tree l0 t_key t_value (combine_tree pt_2 (make_tree tr_ret_left retval_key retval_value tr0))
  rw [PreH2]

theorem proof_of_get_pre_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.get_pre_return_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero t_right r0 PreH1)
  pureIntros
  Exists ([] : partial_tree) l0 t_value t_key t_right t_left
  simp only [store_pt]
  entailer!
  intro tr0
  subst tr r0
  rfl

theorem proof_of_delete_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_return_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v tr PreH1)
  pureIntros
  subst tr
  Exists b_v
  simp only [tree_delete, empty, BinaryTree.delete, store_tree]
  subst b_v
  entailer!

theorem proof_of_delete_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_return_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr
  Exists b_v
  sep_apply (store_tree_make_tree b_v p_key p_value b_v_2 p_right (tree_delete x l0) r0 PreH5 (by omega))
  simp only [tree_delete, make_tree, BinaryTree.delete, if_pos PreH1]
  entailer!

theorem proof_of_delete_return_wit_3 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_return_wit_3 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr
  Exists b_v
  have hnlt : ¬x < p_key := by omega
  have hne : x ≠ p_key := by omega
  sep_apply (store_tree_make_tree b_v p_key p_value p_left b_v_2 l0 (tree_delete x r0) PreH6 (by omega))
  simp only [tree_delete, make_tree, BinaryTree.delete, AUXLib.int_setoidEq_iff, if_neg hnlt, if_neg hne]
  entailer!

theorem proof_of_delete_return_wit_4 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_return_wit_4 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero p_left l0 PreH1)
  pureIntros
  subst tr l0
  have hxy : x = p_key := by omega
  subst x
  Exists p_right
  simp only [tree_delete, make_tree, BinaryTree.delete, empty, tree_pre_merge, AUXLib.int_setoidEq_iff, eq_self, BinaryTree.tree_pre_merge, lt_self_iff_false, ite_false, ite_true]
  entailer!

theorem proof_of_delete_return_wit_5 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_return_wit_5 := by
  aggressive_pre_process
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial


theorem proof_of_delete_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_low_level_spec_entail_high_level_spec := by
  pre_process
  Intros root
  unfold Bst.store_map
  Intros tr
  Exists tr root
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros newroot
  Exists newroot (tree_delete x tr)
  entailer!
  · exact delete_Abs tr m x (by assumption) (by assumption)
  · exact delete_SearchTree tr x (by assumption)

theorem proof_of_get_pre_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.get_pre_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero t)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_delete_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_delete_rec_goal.delete_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_delete_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero p)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

end SimpleC.EE.QCP_demos_human.bst_delete_rec_proof_manual
