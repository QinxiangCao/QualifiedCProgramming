From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_rec_c_program.
#[local] Existing Instance bst_insert_rec_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_rec_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_rec_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_insert_return_wit_1_split_goal_spatial : insert_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr. simpl tree_insert.
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  subst x.
  pose proof (store_tree_make_tree b b_key value0 b_left b_right l0 r0
    ltac:(lia) ltac:(split; int_auto)) as Hfold.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hfold.
  cancel (store_tree b_left l0).
  cancel (store_tree b_right r0).
  cancel.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_insert_return_wit_2_split_goal_spatial : insert_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr. simpl tree_insert.
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  pose proof (store_tree_make_tree b b_key b_value b_left retval l0 (tree_insert x value0 r0)
    ltac:(lia) ltac:(split; int_auto)) as Hfold.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hfold.
  cancel (store_tree b_left l0).
  cancel (store_tree retval (tree_insert x value0 r0)).
  cancel.
Qed.

Lemma proof_of_insert_return_wit_2 : insert_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_insert_return_wit_3_split_goal_spatial : insert_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr. simpl tree_insert.
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  pose proof (store_tree_make_tree b b_key b_value retval b_right (tree_insert x value0 l0) r0
    ltac:(lia) ltac:(split; int_auto)) as Hfold.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hfold.
  cancel (store_tree retval (tree_insert x value0 l0)).
  cancel (store_tree b_right r0).
  cancel.
Qed.

Lemma proof_of_insert_return_wit_3 : insert_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_insert_return_wit_4_split_goal_spatial : insert_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero b tr PreH5).
  Intros_p Hempty. subst tr. simpl tree_insert.
  pose proof (store_tree_size_1 retval x value0
    ltac:(lia) ltac:(split; int_auto)) as Hfold.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hfold.
  cancel ((retval + 0)%Z # Int |-> x).
  cancel ((retval + 4)%Z # Int |-> value0).
  cancel ((retval + 8)%Z # Ptr |-> 0).
  cancel.
Qed.

Lemma proof_of_insert_return_wit_4 : insert_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_insert_which_implies_wit_1 : insert_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b tr0 PreH1).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl l).
    cancel (store_tree pr r).
    cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  split_pure_spatial.
  - cancel (store_tree b tr).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Exists (tree_insert x value0 tr).
    split_pure_spatial.
    + cancel (store_tree retval (tree_insert x value0 tr)).
    + split_pures; dump_pre_spatial.
      * apply insert_SearchTree; assumption.
      * apply insert_Abs; assumption.
  - split_pures; dump_pre_spatial; int_auto.
Qed.





