From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec_c_program.
#[local] Existing Instance bst_delete_rec_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_get_pre_entail_wit_1 : get_pre_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct tr as [| tree_l k_val v_val tree_r].
  - simpl. Intros_p Hzero. contradiction.
  - simpl. Intros pl pr.
    Exists tree_l tree_r k_val v_val pl pr.
    repeat (split_pure_spatial || split_pures).
    + repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((t + 0)%Z # Int |-> k_val).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((t + 4)%Z # Int |-> v_val).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((t + 8)%Z # Ptr |-> pl).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((t + 12)%Z # Ptr |-> pr).
      cancel (store_tree pl tree_l).
      cancel (store_tree pr tree_r).
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact (proj1 H0).
    + dump_pre_spatial. exact (proj2 H0).
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_1 : get_pre_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (pt_2 ++ RH t_key t_value l0 :: nil) tr_ret_left retval_value retval_key retval_right retval_left.
  repeat (split_pure_spatial || split_pures).
  - repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((retval + 4)%Z # Int |-> retval_value).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((retval + 0)%Z # Int |-> retval_key).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((retval + 12)%Z # Ptr |-> retval_right).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((retval + 8)%Z # Ptr |-> retval_left).
    cancel (store_tree retval_left tr_ret_left).
    pose proof (store_pt_RH t_right t t_left t_key t_value l0) as Hlayout1.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout1.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. split; assumption.
    + sep_apply_l_atomic (store_pt_app retval t_right t pt_2 (RH t_key t_value l0 :: nil)).
      cancel.
  - dump_pre_spatial. exact PreH1.
  - dump_pre_spatial. intro tr_ret_right.
    rewrite PreH10. simpl. rewrite combine_tree_make_tree, PreH2. reflexivity.
  - dump_pre_spatial. exact PreH3.
  - dump_pre_spatial. exact PreH4.
  - dump_pre_spatial. exact PreH5.
Qed.

Lemma proof_of_get_pre_return_wit_2 : get_pre_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (store_tree_zero t_right r0).
  - dump_pre_spatial. exact PreH1.
  - Intros_p Hr0.
    Exists (@nil half_tree) l0 t_value t_key t_right t_left.
    repeat (split_pure_spatial || split_pures).
    + repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((t + 4)%Z # Int |-> t_value).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((t + 0)%Z # Int |-> t_key).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((t + 12)%Z # Ptr |-> t_right).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((t + 8)%Z # Ptr |-> t_left).
      cancel (store_tree t_left l0).
      simpl. split_pure_spatial.
      * cancel.
      * dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. subst tr r0. simpl. intros. reflexivity.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
Qed.

Lemma proof_of_delete_entail_wit_1 : delete_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct tr as [| tree_l k_val v_val tree_r].
  - simpl. Intros_p Hzero. contradiction.
  - simpl. Intros pl pr.
    Exists b_v tree_l tree_r k_val v_val pl pr.
    repeat (split_pure_spatial || split_pures).
    + cancel (b # Ptr |-> b_v).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b_v + 0)%Z # Int |-> k_val).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b_v + 4)%Z # Int |-> v_val).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b_v + 8)%Z # Ptr |-> pl).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b_v + 12)%Z # Ptr |-> pr).
      cancel (store_tree pl tree_l).
      cancel (store_tree pr tree_r).
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_delete_return_wit_1_split_goal_1 : delete_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_delete_return_wit_1 : delete_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst b_v. destruct tr.
  - Exists 0. cbn [tree_delete]. cancel.
  - cbn [store_tree]. Intros pl pr. unfold NULL in *. contradiction.
Qed.

Lemma proof_of_delete_return_wit_2_split_goal_spatial : delete_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr.
  assert (Hdel: tree_delete x (make_tree l0 p_key p_value r0)
    = make_tree (tree_delete x l0) p_key p_value r0).
  { simpl. destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try lia; reflexivity. }
  rewrite Hdel.
  subst b_v.
  pose proof (store_tree_make_tree p p_key p_value b_v_2 p_right
    (tree_delete x l0) r0) as Hlayout2.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout2.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - cancel.
Qed.

Lemma proof_of_delete_return_wit_2 : delete_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_delete_return_wit_3_split_goal_spatial : delete_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr.
  assert (Hdel: tree_delete x (make_tree l0 p_key p_value r0)
    = make_tree l0 p_key p_value (tree_delete x r0)).
  { simpl. destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try lia; reflexivity. }
  rewrite Hdel.
  subst b_v.
  pose proof (store_tree_make_tree p p_key p_value p_left b_v_2
    l0 (tree_delete x r0)) as Hlayout3.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout3.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - cancel.
Qed.

Lemma proof_of_delete_return_wit_3 : delete_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_1 : delete_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p_left tr. assert (x = p_key) by lia. subst x.
  destruct l0.
  - cbn [store_tree]. Intros_p Hnull. dump_pre_spatial.
    cbn [tree_delete]. destruct (Key.dec p_key p_key) as [[Hlt | Hgt] | Heq]; try lia. reflexivity.
  - cbn [store_tree]. Intros pl pr. unfold NULL in *. contradiction.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_spatial : delete_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p_left. destruct l0.
  - cbn [store_tree]. Intros_p Hnull. cancel.
  - cbn [store_tree]. Intros pl pr. unfold NULL in *. contradiction.
Qed.

Lemma proof_of_delete_return_wit_4 : delete_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_delete_return_wit_4_split_goal_spatial.
  - Goal_apply proof_of_delete_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_delete_return_wit_5_split_goal_spatial : delete_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hx : x = p_key) by lia.
  rewrite PreH16, Hx. simpl.
  destruct (Key.dec p_key p_key) as [[Hlt | Hgt] | Heq]; try lia.
  rewrite (PreH5 r0).
  pose proof (store_tree_make_tree retval retval_key retval_value retval_left p_right tr_ret_left r0) as Hlayout4.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout4.
  - dump_pre_spatial. exact PreH4.
  - dump_pre_spatial. split; assumption.
  - sep_apply_l_atomic (store_combine p_left retval pt_2 (make_tree tr_ret_left retval_key retval_value r0)).
    cancel.
Qed.

Lemma proof_of_delete_return_wit_5 : delete_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_delete_low_level_spec_entail_high_level_spec : delete_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros bv.
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  Exists bv.
  split_pure_spatial.
  - cancel (store_tree bv tr).
    cancel (b # Ptr |-> bv).
    apply derivable1_wand_sepcon_adjoint.
    Intros bv_out.
    Exists bv_out.
    unfold Bst.store_map.
    Exists (tree_delete x tr).
    repeat (split_pure_spatial || split_pures).
    + cancel (b # Ptr |-> bv_out).
      cancel (store_tree bv_out (tree_delete x tr)).
    + dump_pre_spatial.
      apply delete_SearchTree.
      assumption.
    + dump_pre_spatial.
      apply delete_Abs; assumption.
  - split_pures; dump_pre_spatial; assumption.
Qed.

