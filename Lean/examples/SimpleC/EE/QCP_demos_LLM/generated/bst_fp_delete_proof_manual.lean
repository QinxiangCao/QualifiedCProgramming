import SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_fp_lib

open SimpleC.EE.QCP_demos_LLM

theorem proof_of_replace_min_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_replace_min_entail_wit_1_split_goal_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_entail_wit_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_Delete_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_replace_min_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_entail_wit_1 := by
  right
  intro tr k ptr b_v PreH1 PreH2 PreH3 PreH4 state hs
  repeat' first
    | exact proof_of_replace_min_entail_wit_1_split_goal_1 tr k ptr b_v PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_replace_min_entail_wit_1_split_goal_1 tr k ptr b_v PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_replace_min_entail_wit_1_split_goal_1 tr k ptr b_v PreH1 PreH2 PreH3 PreH4
    | exact proof_of_replace_min_entail_wit_1_split_goal_2 tr k ptr b_v PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_replace_min_entail_wit_1_split_goal_2 tr k ptr b_v PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_replace_min_entail_wit_1_split_goal_2 tr k ptr b_v PreH1 PreH2 PreH3 PreH4
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_replace_min_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_entail_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v fa tr0 PreH5)
  Intros tl kk vv rr pl pr
  Exists pt0 tr0 tl rr b_v kk fa vv pl pr
  entailer!

theorem proof_of_replace_min_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_entail_wit_3 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v_right b_v r0 PreH1)
  Intros tl kk vv rr pl pr
  Exists pt0 tr0 l0 r0 tl rr b_v b_v_left b_v_key b_v_father b_v_value b_v_right kk vv b_v pl pr
  entailer!

theorem proof_of_replace_min_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_entail_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  cases l0 with
  | empty =>
    simp only [store_tree, empty]
    Intros
    exfalso
    exact PreH1 (by assumption)
  | make_tree ll lk lv lr =>
    subst b_v_father tr0
    sep_apply (store_ptb_LH b_2 b_v b_v_right fa b_v_key b_v_value r0 PreH6 (by omega))
    sep_apply (store_ptb_app (tree_left_addr b_v) b_2 b b_v fa ptr [LH b_v_key b_v_value r0] pt0)
    Exists (LH b_v_key b_v_value r0 :: pt0) (make_tree ll lk lv lr) b_v_left
    entailer!
    all_goals simp_all only [combine_tree, make_tree, min_key, min_value, delete_min, BinaryTree.min_node, BinaryTree.delete_min]

theorem proof_of_replace_min_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_return_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v_father
  sep_apply (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0 r0 PreH13 (by omega))
  rw [← PreH16]
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa ptr pt0 tr0)
  Intros root
  Exists b_v_key b_v_value root
  sep_apply (store_tree_zero b_v_left b_v l1 PreH7)
  pureIntros
  subst l1
  rw [PreH12] at PreH3 PreH4 PreH8
  simp only [min_key, min_value, delete_min, make_tree, empty, BinaryTree.min_node, BinaryTree.delete_min] at PreH3 PreH4 PreH8
  change delete_min tr = combine_tree pt0 tr0 at PreH8
  change min_key k tr = b_v_key at PreH3
  change min_value v tr = b_v_value at PreH4
  rw [PreH8]
  entailer!

theorem proof_of_replace_min_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.replace_min_return_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v_right b_v r0 PreH1)
  sep_apply (store_tree_zero b_v_left b_v l0 PreH2)
  pureIntros
  subst r0 l0 b_v_right
  have hz : (b_2 # Ptr |-> (0 : Int)) |-- (b_2 # Ptr |-> (0 : Int)) ** store_tree 0 fa empty := by
    simp only [store_tree, empty]
    entailer!
  sep_apply hz
  sep_apply (store_ptb_store_tree b b_2 0 fa ptr pt0 empty)
  Intros root
  Exists b_v_key b_v_value root
  rw [PreH12] at PreH5 PreH6 PreH8
  simp only [min_key, min_value, delete_min, make_tree, empty, BinaryTree.min_node, BinaryTree.delete_min] at PreH5 PreH6 PreH8
  change delete_min tr = combine_tree pt0 empty at PreH8
  change min_key k tr = b_v_key at PreH5
  change min_value v tr = b_v_value at PreH6
  rw [PreH8]
  entailer!

theorem proof_of_Delete_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_1 := by
  right
  intro tr x PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_Delete_entail_wit_1_split_goal_1 tr x PreH1 PreH2 state hs
    | exact (proof_of_Delete_entail_wit_1_split_goal_1 tr x PreH1 PreH2 state hs).2
    | exact proof_of_Delete_entail_wit_1_split_goal_1 tr x PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_Delete_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v fa tr0 PreH1)
  Intros tl kk vv rr pl pr
  Exists pt0 tr0 tl rr b_v kk fa vv pl pr
  entailer!

theorem proof_of_Delete_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_3 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v_left b_v l0 PreH1)
  Intros tl kk vv rr pl pr
  Exists pt0 tr0 l0 r0 tl rr b_v b_v_right b_v_key b_v_father b_v_value b_v_left kk b_v vv pl pr
  entailer!

theorem proof_of_Delete_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_not_zero b_v_right b_v r0 PreH1)
  Intros tl kk vv rr pl pr
  Exists pt0 tr0 l0 r0 tl rr b_v b_v_left b_v_key b_v_father b_v_value b_v_right kk b_v vv pl pr
  entailer!

theorem proof_of_Delete_entail_wit_5 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_5 := by
  left
  pre_process
  cases l0 with
  | empty =>
    simp only [store_tree, empty]
    Intros
    exfalso
    exact PreH1 (by assumption)
  | make_tree ll lk lv lr =>
    cases r0 with
    | empty =>
      simp only [store_tree, empty]
      Intros pl pr
      exfalso
      exact PreH2 (by assumption)
    | make_tree rl rk rv rr =>
      Exists pt0 tr0 (make_tree ll lk lv lr) (make_tree rl rk rv rr) ll lk lv lr rl rk rv rr b_v b_v_key b_v_father b_v_value b_v_left b_v_right
      entailer!

theorem proof_of_Delete_entail_wit_6_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_6_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v_father
  sep_apply (store_ptb_LH b_2 b_v b_v_right fa b_v_key b_v_value r0 PreH2 (by omega))
  sep_apply (store_ptb_app (tree_left_addr b_v) b_2 b b_v fa 0 [LH b_v_key b_v_value r0] pt0)
  Exists (LH b_v_key b_v_value r0 :: pt0) l0 b_v_left
  entailer!
  subst tr0
  have hnlt : ¬b_v_key < b_v_key := by omega
  have hne : x ≠ b_v_key := by omega
  simpa only [combine_tree, tree_delete, make_tree, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, if_pos PreH1, if_neg hne] using PreH3

theorem proof_of_Delete_entail_wit_6_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_entail_wit_6_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v_father
  sep_apply (store_ptb_RH b_2 b_v b_v_left fa b_v_key b_v_value l0 PreH3 (by omega))
  sep_apply (store_ptb_app (tree_right_addr b_v) b_2 b b_v fa 0 [RH b_v_key b_v_value l0] pt0)
  Exists (RH b_v_key b_v_value l0 :: pt0) r0 b_v_right
  entailer!
  subst tr0
  have hnlt : ¬b_v_key < b_v_key := by omega
  have hne : x ≠ b_v_key := by omega
  have hge : ¬x < b_v_key := by omega
  simpa only [combine_tree, tree_delete, make_tree, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, if_pos PreH1, if_neg hne, if_neg hge] using PreH4

theorem proof_of_Delete_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_return_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v fa tr0 PreH1)
  pureIntros
  subst tr0 b_v
  rw [← PreH2]
  simp only [tree_delete, empty, BinaryTree.swap_delete]
  have hz : (b_2 # Ptr |-> (0 : Int)) |-- (b_2 # Ptr |-> (0 : Int)) ** store_tree 0 fa empty := by
    simp only [store_tree, empty]
    entailer!
  sep_apply hz
  sep_apply (store_ptb_store_tree b b_2 0 fa 0 pt0 empty)
  Intros root
  Exists root
  entailer!

theorem proof_of_Delete_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_return_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v_father
  sep_apply (store_tree_make_tree b_v ptr_key ptr_value b_v_left b_v_2 fa l1 (delete_min tr0) PreH5 (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0 (make_tree l1 ptr_key ptr_value (delete_min tr0)))
  Intros root
  Exists root
  rw [← PreH8, PreH12]
  have heq : x = b_v_key := by omega
  rw [heq, PreH13, PreH14, PreH1, PreH2, PreH14]
  simp only [tree_delete, make_tree, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  have hk := min_key_as_min_node b_v_key b_v_value tr0_left tr0_key tr0_value tr0_right
  have hv := min_value_as_min_node b_v_key b_v_value tr0_left tr0_key tr0_value tr0_right
  simp only [make_tree] at hk hv
  rw [hk, hv]
  simp only [delete_min]
  entailer!

theorem proof_of_Delete_return_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_return_wit_3 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v_father
  sep_apply (store_tree_zero b_v_left b_v l1 PreH3)
  pureIntros
  sep_apply (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0 r0 PreH11 (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa 0 pt0 (make_tree l0 b_v_right_key b_v_right_value r0))
  Intros root
  Exists root
  rw [← PreH6, PreH10, PreH15]
  subst l1
  have heq : x = b_v_key := by omega
  rw [heq]
  simp only [tree_delete, make_tree, empty, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  entailer!

theorem proof_of_Delete_return_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_return_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst b_v_father
  sep_apply (store_tree_zero b_v_right b_v r1 PreH3)
  pureIntros
  sep_apply (store_tree_make_tree b_v_left b_v_left_key b_v_left_value b_v_left_left b_v_left_right fa l0 r0 PreH11 (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v_left fa 0 pt0 (make_tree l0 b_v_left_key b_v_left_value r0))
  Intros root
  Exists root
  rw [← PreH6, PreH10, PreH15]
  subst r1
  have heq : x = b_v_key := by omega
  rw [heq]
  simp only [tree_delete, make_tree, empty, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  entailer!

theorem proof_of_Delete_return_wit_5 : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_return_wit_5 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v_left b_v l0 PreH1)
  sep_apply (store_tree_zero b_v_right b_v r0 PreH2)
  pureIntros
  subst l0 r0 b_v_left
  rw [← PreH6, PreH10]
  have heq : x = b_v_key := by omega
  rw [heq]
  simp only [tree_delete, make_tree, empty, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  have hz : (b_2 # Ptr |-> (0 : Int)) |-- (b_2 # Ptr |-> (0 : Int)) ** store_tree 0 fa empty := by
    simp only [store_tree, empty]
    entailer!
  sep_apply hz
  sep_apply (store_ptb_store_tree b b_2 0 fa 0 pt0 empty)
  Intros root
  Exists root
  entailer!

theorem proof_of_Delete_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_goal.Delete_low_level_spec_entail_high_level_spec := by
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

end SimpleC.EE.QCP_demos_LLM.generated.bst_fp_delete_proof_manual
