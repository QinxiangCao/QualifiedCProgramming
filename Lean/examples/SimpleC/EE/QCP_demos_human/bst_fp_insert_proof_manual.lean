import SimpleC.EE.QCP_demos_human.bst_fp_insert_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.bst_fp_insert_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_fp_lib

attribute [local simp] AUXLib.int_setoidEq_iff AUXLib.int_setoidNe_iff


theorem proof_of_insert_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_insert_entail_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_entail_wit_1 := by
  right
  intro tr x value PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_insert_entail_wit_1_split_goal_1 tr x value PreH1 PreH2 state hs
    | exact (proof_of_insert_entail_wit_1_split_goal_1 tr x value PreH1 PreH2 state hs).2
    | exact proof_of_insert_entail_wit_1_split_goal_1 tr x value PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insert_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_return_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst tr0
  have heq : x = b_v_key := by omega
  have hins : tree_insert x value (make_tree l0 b_v_key b_v_value r0) = make_tree l0 b_v_key value r0 := by
    simp only [tree_insert, make_tree, AUXLib.BinaryTree.insert, heq, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  rw [hins] at PreH7
  sep_apply (store_tree_make_tree b_v b_v_key value b_v_left b_v_right fa l0 r0 (by omega) (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0 (make_tree l0 b_v_key value r0))
  Intros root
  Exists root
  rw [PreH7]
  entailer!

theorem proof_of_insert_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_return_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v fa tr0 PreH2)
  pureIntros
  subst tr0
  sep_apply (store_tree_size_1 retval fa x value PreH1 (by omega))
  sep_apply (store_ptb_store_tree b b_2 retval fa 0 pt0 (make_tree empty x value empty))
  Intros root
  Exists root
  change combine_tree pt0 (make_tree empty x value empty) = tree_insert x value tr at PreH3
  rw [PreH3]
  entailer!

theorem proof_of_insert_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_low_level_spec_entail_high_level_spec := by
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

theorem proof_of_insert_entail_wit_2_1 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_entail_wit_2_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_ptb_LH b_2 b_v b_v_right fa b_v_key b_v_value r0 (by simpa only [NULL] using PreH5) (by omega))
  sep_apply (store_ptb_app (tree_left_addr b_v) b_2 b b_v fa 0 [LH b_v_key b_v_value r0] pt0)
  Exists (LH b_v_key b_v_value r0 :: pt0) l0 b_v_left
  entailer!
  rw [PreH4] at PreH6
  simpa only [combine_tree, tree_insert, make_tree, AUXLib.BinaryTree.insert, if_pos PreH1] using PreH6

theorem proof_of_insert_entail_wit_2_2 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_entail_wit_2_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_ptb_RH b_2 b_v b_v_left fa b_v_key b_v_value l0 (by simpa only [NULL] using PreH6) (by omega))
  sep_apply (store_ptb_app (tree_right_addr b_v) b_2 b b_v fa 0 [RH b_v_key b_v_value l0] pt0)
  Exists (RH b_v_key b_v_value l0 :: pt0) r0 b_v_right
  entailer!
  rw [PreH5] at PreH7
  have hnlt : ¬x < b_v_key := by omega
  have hne : x ≠ b_v_key := by omega
  simpa only [combine_tree, tree_insert, make_tree, AUXLib.BinaryTree.insert, AUXLib.int_setoidEq_iff, if_neg hnlt, if_neg hne] using PreH7

theorem proof_of_insert_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_insert_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

end SimpleC.EE.QCP_demos_human.bst_fp_insert_proof_manual
