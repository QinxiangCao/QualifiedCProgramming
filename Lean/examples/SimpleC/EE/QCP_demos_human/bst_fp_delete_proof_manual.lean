import SimpleC.EE.QCP_demos_human.bst_fp_delete_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.bst_fp_delete_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_fp_lib



theorem proof_of_replace_min_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_replace_min_entail_wit_1_split_goal_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_entail_wit_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_Delete_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_replace_min_entail_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_entail_wit_1 := by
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

theorem proof_of_replace_min_entail_wit_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_entail_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  cases l0 with
  | empty =>
    simp only [store_tree, empty]
    Intros
    exfalso
    exact PreH1 (by assumption)
  | make_tree ll lk lv lr =>
    subst tr0
    sep_apply (store_ptb_LH b_2 b_v_2 b_v_right fa b_v_key b_v_value r0 PreH8 (by omega))
    sep_apply (store_ptb_app (tree_left_addr b_v_2) b_2 b b_v_2 fa ptr [LH b_v_key b_v_value r0] pt0)
    Exists (LH b_v_key b_v_value r0 :: pt0) (.make_tree ll lk lv lr) b_v_left
    entailer!
    all_goals simp_all only [combine_tree, make_tree, min_key, min_value, delete_min, BinaryTree.min_node, BinaryTree.delete_min]

theorem proof_of_replace_min_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_return_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0_2 r0_2 PreH4 (by omega))
  rw [← PreH3]
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa ptr pt0 r0)
  Intros root
  Exists b_v_key b_v_value root
  sep_apply (store_tree_zero b_v_left b_v_2 l0 PreH5)
  pureIntros
  subst l0
  rw [PreH8] at PreH10 PreH11 PreH13
  simp only [min_key, min_value, delete_min, make_tree, empty, BinaryTree.min_node, BinaryTree.delete_min] at PreH10 PreH11 PreH13
  change delete_min tr = combine_tree pt0 r0 at PreH13
  change min_key k tr = b_v_key at PreH10
  change min_value v tr = b_v_value at PreH11
  rw [PreH13]
  entailer!

theorem proof_of_replace_min_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_return_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v_right b_v_2 r0 PreH1)
  sep_apply (store_tree_zero b_v_left b_v_2 l0 PreH2)
  pureIntros
  subst r0 l0 b_v_right
  have hz : (b_2 # Ptr |-> (0 : Int)) |-- (b_2 # Ptr |-> (0 : Int)) ** store_tree 0 fa empty := by
    simp only [store_tree, empty]
    entailer!
  sep_apply hz
  sep_apply (store_ptb_store_tree b b_2 0 fa ptr pt0 empty)
  Intros root
  Exists b_v_key b_v_value root
  rw [PreH5] at PreH7 PreH8 PreH10
  simp only [min_key, min_value, delete_min, make_tree, empty, BinaryTree.min_node, BinaryTree.delete_min] at PreH7 PreH8 PreH10
  change delete_min tr = combine_tree pt0 empty at PreH10
  change min_key k tr = b_v_key at PreH7
  change min_value v tr = b_v_value at PreH8
  rw [PreH10]
  entailer!

theorem proof_of_Delete_entail_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_entail_wit_1 := by
  right
  intro tr x PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_Delete_entail_wit_1_split_goal_1 tr x PreH1 PreH2 state hs
    | exact (proof_of_Delete_entail_wit_1_split_goal_1 tr x PreH1 PreH2 state hs).2
    | exact proof_of_Delete_entail_wit_1_split_goal_1 tr x PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_Delete_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_return_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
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

theorem proof_of_Delete_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_return_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  cases l0 with
  | empty =>
    simp only [store_tree, empty]
    Intros
    exfalso
    exact PreH8 (by assumption)
  | make_tree ll lk lv lr =>
    subst r0 tr0
    sep_apply (store_tree_make_tree b_v ptr_key ptr_value b_v_left b_v_2 fa
      (.make_tree ll lk lv lr) (delete_min (make_tree l0_2 b_v_right_key b_v_right_value r0_2)) PreH15 (by omega))
    sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0
      (make_tree (.make_tree ll lk lv lr) ptr_key ptr_value
        (delete_min (make_tree l0_2 b_v_right_key b_v_right_value r0_2))))
    Intros root
    Exists root
    rw [← PreH16]
    have heq : x = b_v_key := by omega
    rw [heq, PreH1, PreH2]
    simp only [tree_delete, make_tree, BinaryTree.swap_delete,
      AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
    have hk := min_key_as_min_node b_v_key b_v_value l0_2 b_v_right_key b_v_right_value r0_2
    have hv := min_value_as_min_node b_v_key b_v_value l0_2 b_v_right_key b_v_right_value r0_2
    simp only [make_tree] at hk hv
    rw [hk, hv]
    simp only [delete_min]
    entailer!

theorem proof_of_Delete_return_wit_3 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_return_wit_3 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v_left b_v l0 PreH5)
  pureIntros
  sep_apply (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0_2 r0_2 PreH6 (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa 0 pt0 (make_tree l0_2 b_v_right_key b_v_right_value r0_2))
  Intros root
  Exists root
  rw [← PreH13, PreH11, PreH3]
  subst l0
  have heq : x = b_v_key := by omega
  rw [heq]
  simp only [tree_delete, make_tree, empty, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  entailer!

theorem proof_of_Delete_return_wit_4 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_return_wit_4 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v_right b_v r0 PreH5)
  pureIntros
  sep_apply (store_tree_make_tree b_v_left b_v_left_key b_v_left_value b_v_left_left b_v_left_right fa l0_2 r0_2 PreH4 (by omega))
  sep_apply (store_ptb_store_tree b b_2 b_v_left fa 0 pt0 (make_tree l0_2 b_v_left_key b_v_left_value r0_2))
  Intros root
  Exists root
  rw [← PreH12, PreH10, PreH3]
  subst r0
  have heq : x = b_v_key := by omega
  rw [heq]
  simp only [tree_delete, make_tree, empty, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, lt_self_iff_false, eq_self, ite_false, ite_true]
  entailer!

theorem proof_of_Delete_return_wit_5 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_return_wit_5 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_tree_zero b_v_left b_v l0 PreH1)
  sep_apply (store_tree_zero b_v_right b_v r0 PreH2)
  pureIntros
  subst l0 r0 b_v_left
  rw [← PreH9, PreH7]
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

theorem proof_of_Delete_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_low_level_spec_entail_high_level_spec := by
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

theorem proof_of_replace_min_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_replace_min_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.replace_min_which_implies_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v_right)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_Delete_entail_wit_2_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_entail_wit_2_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_ptb_LH b_2 b_v b_v_right fa b_v_key b_v_value r0 PreH5 (by omega))
  sep_apply (store_ptb_app (tree_left_addr b_v) b_2 b b_v fa 0 [LH b_v_key b_v_value r0] pt0)
  Exists (LH b_v_key b_v_value r0 :: pt0) l0 b_v_left
  entailer!
  subst tr0
  have hnlt : ¬b_v_key < b_v_key := by omega
  have hne : x ≠ b_v_key := by omega
  simpa only [combine_tree, tree_delete, make_tree, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, if_pos PreH1, if_neg hne] using PreH6

theorem proof_of_Delete_entail_wit_2_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_entail_wit_2_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (store_ptb_RH b_2 b_v b_v_left fa b_v_key b_v_value l0 PreH6 (by omega))
  sep_apply (store_ptb_app (tree_right_addr b_v) b_2 b b_v fa 0 [RH b_v_key b_v_value l0] pt0)
  Exists (RH b_v_key b_v_value l0 :: pt0) r0 b_v_right
  entailer!
  subst tr0
  have hnlt : ¬b_v_key < b_v_key := by omega
  have hne : x ≠ b_v_key := by omega
  have hge : ¬x < b_v_key := by omega
  simpa only [combine_tree, tree_delete, make_tree, BinaryTree.swap_delete, AUXLib.int_setoidEq_iff, if_pos PreH1, if_neg hne, if_neg hge] using PreH7

theorem proof_of_Delete_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_Delete_which_implies_wit_2 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_which_implies_wit_2 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v_left)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_Delete_which_implies_wit_3 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_which_implies_wit_3 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v_right)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

theorem proof_of_Delete_which_implies_wit_4 : SimpleC.EE.QCP_demos_human.bst_fp_delete_goal.Delete_which_implies_wit_4 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_fp_delete_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b_v_right)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

end SimpleC.EE.QCP_demos_human.bst_fp_delete_proof_manual
