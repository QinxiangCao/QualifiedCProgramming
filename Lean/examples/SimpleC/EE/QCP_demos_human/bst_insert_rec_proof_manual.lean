import SimpleC.EE.QCP_demos_human.bst_insert_rec_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.bst_insert_rec_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.bst_base_lib

attribute [local simp] AUXLib.int_setoidEq_iff AUXLib.int_setoidNe_iff


theorem proof_of_insert_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  have heq : x = b_key := by omega
  subst x
  simp [tree_insert, make_tree, AUXLib.BinaryTree.insert, store_tree]
  Exists b_left b_right
  entailer!

theorem proof_of_insert_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  have hnlt : ¬x < b_key := by omega
  have hne : x ≠ b_key := by omega
  simp [tree_insert, make_tree, AUXLib.BinaryTree.insert, hnlt, hne, store_tree]
  Exists b_left retval
  entailer!

theorem proof_of_insert_return_wit_3_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_3_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  have hlt : x < b_key := by omega
  simp [tree_insert, make_tree, AUXLib.BinaryTree.insert, hlt, store_tree]
  Exists retval b_right
  entailer!

theorem proof_of_insert_return_wit_4_split_goal_spatial : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_4_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (store_tree_zero b tr (by omega))
  pureIntros
  subst_vars
  simp [tree_insert, make_tree, empty, AUXLib.BinaryTree.insert, store_tree]
  Exists (0 : Int) (0 : Int)
  entailer!

theorem proof_of_insert_return_wit_1 : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_1 := by
  right
  intro tr b x value l0 r0 b_key b_value b_left b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
  repeat' first
    | exact proof_of_insert_return_wit_1_split_goal_spatial tr b x value l0 r0 b_key b_value b_left b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
    | exact (proof_of_insert_return_wit_1_split_goal_spatial tr b x value l0 r0 b_key b_value b_left b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs).2
    | exact proof_of_insert_return_wit_1_split_goal_spatial tr b x value l0 r0 b_key b_value b_left b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insert_return_wit_2 : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_2 := by
  right
  intro tr b x value tr_2 retval l0 b_key b_value b_left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
  repeat' first
    | exact proof_of_insert_return_wit_2_split_goal_spatial tr b x value tr_2 retval l0 b_key b_value b_left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
    | exact (proof_of_insert_return_wit_2_split_goal_spatial tr b x value tr_2 retval l0 b_key b_value b_left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs).2
    | exact proof_of_insert_return_wit_2_split_goal_spatial tr b x value tr_2 retval l0 b_key b_value b_left PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insert_return_wit_3 : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_3 := by
  right
  intro tr b x value tr_2 retval r0 b_key b_value b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
  repeat' first
    | exact proof_of_insert_return_wit_3_split_goal_spatial tr b x value tr_2 retval r0 b_key b_value b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs
    | exact (proof_of_insert_return_wit_3_split_goal_spatial tr b x value tr_2 retval r0 b_key b_value b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 state hs).2
    | exact proof_of_insert_return_wit_3_split_goal_spatial tr b x value tr_2 retval r0 b_key b_value b_right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insert_return_wit_4 : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_return_wit_4 := by
  right
  intro tr b x value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_insert_return_wit_4_split_goal_spatial tr b x value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_insert_return_wit_4_split_goal_spatial tr b x value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_insert_return_wit_4_split_goal_spatial tr b x value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insert_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_low_level_spec_entail_high_level_spec := by
  LLM_pre_process (first | omega | int_auto)
  unfold Bst.store_map
  Intros tr
  Exists tr
  entailer!
  Intros_r retval
  apply Automation.apply_sepcon_adjoint_rule
  Exists (tree_insert x value tr)
  entailer!
  all_goals first
    | exact insert_SearchTree tr x value (by assumption)
    | exact insert_Abs tr m x value (by assumption) (by assumption)

theorem proof_of_insert_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.bst_insert_rec_goal.insert_which_implies_wit_1 := by
  letI : SimpleC.SL.CNotation.CEnv :=
    SimpleC.EE.QCP_demos_human.bst_insert_rec_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  right
  pre_process
  sep_apply (store_tree_not_zero b)
  all_goals try assumption
  Intros tl k v tr pl pr
  Exists tl tr k v pl pr
  entailer!

end SimpleC.EE.QCP_demos_human.bst_insert_rec_proof_manual
