import SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_base_lib

attribute [local simp] AUXLib.int_setoidEq_iff AUXLib.int_setoidNe_iff

theorem proof_of_insert_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_insert_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_entail_wit_1 := by
  right
  intro tr x value PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_insert_entail_wit_1_split_goal_1 tr x value PreH1 PreH2 state hs
    | exact (proof_of_insert_entail_wit_1_split_goal_1 tr x value PreH1 PreH2 state hs).2
    | exact proof_of_insert_entail_wit_1_split_goal_1 tr x value PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insert_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_entail_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v tr0 PreH1)
  Intros l k v r pl pr
  Exists pt0 tr0 l r b_v k v pl pr
  entailer!

theorem proof_of_insert_entail_wit_3_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_entail_wit_3_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v
  sep_apply (store_ptb_LH b_2 p p_right p_key p_value r0 (by simpa [NULL] using PreH5) (by omega))
  sep_apply (store_ptb_app (tree_left_addr p) b_2 b [LH p_key p_value r0] pt0)
  Exists (LH p_key p_value r0 :: pt0) l0 p_left
  entailer!
  rw [PreH9] at PreH6
  simpa [combine_tree, tree_insert, make_tree, AUXLib.BinaryTree.insert, PreH1] using PreH6

theorem proof_of_insert_entail_wit_3_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_entail_wit_3_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v
  sep_apply (store_ptb_RH b_2 p p_left p_key p_value l0 (by simpa [NULL] using PreH6) (by omega))
  sep_apply (store_ptb_app (tree_right_addr p) b_2 b [RH p_key p_value l0] pt0)
  Exists (RH p_key p_value l0 :: pt0) r0 p_right
  entailer!
  rw [PreH10] at PreH7
  have hnlt : ¬x < p_key := by omega
  have hne : x ≠ p_key := by omega
  simpa [combine_tree, tree_insert, make_tree, AUXLib.BinaryTree.insert, hnlt, hne] using PreH7

theorem proof_of_insert_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_return_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  have heq : p_key = x := by omega
  subst p_key tr0 p
  have hins : tree_insert x value (make_tree l0 x p_value r0) = make_tree l0 x value r0 := by
    simp [tree_insert, make_tree, AUXLib.BinaryTree.insert]
  rw [hins] at PreH7
  sep_apply (store_tree_make_tree b_v x value p_left p_right l0 r0 (by omega) (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v pt0 (make_tree l0 x value r0))
  Intros q
  Exists q
  rw [PreH7]
  entailer!

theorem proof_of_insert_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_return_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v tr0 PreH2)
  pureIntros
  subst tr0
  sep_apply (store_tree_size_1 retval x value PreH1 (by omega))
  sep_apply (store_ptb_store_tree b b_2 retval pt0 (make_tree empty x value empty))
  Intros q
  Exists q
  change combine_tree pt0 (make_tree empty x value empty) = tree_insert x value tr at PreH5
  rw [PreH5]
  entailer!

theorem proof_of_insert_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.generated.bst_insert_goal.insert_low_level_spec_entail_high_level_spec := by
  LLM_pre_process (first | omega | int_auto)
  unfold Bst.store_map
  Intros b_v tr
  Exists tr b_v
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros root
  Exists root (tree_insert x value tr)
  entailer!
  all_goals first
    | exact insert_SearchTree tr x value (by assumption)
    | exact insert_Abs tr m x value (by assumption) (by assumption)

end SimpleC.EE.QCP_demos_LLM.generated.bst_insert_proof_manual
