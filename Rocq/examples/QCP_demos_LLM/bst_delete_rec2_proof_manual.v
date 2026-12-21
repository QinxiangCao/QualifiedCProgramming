From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec2_c_program.
#[local] Existing Instance bst_delete_rec2_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec2_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_delete_rec2_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_get_pre_entail_wit_1 : get_pre_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero t_v_right t_right PreH1).
  Intros l0 tk tv r0 pl pr.
  Exists t_v t_v_right l0 r0 tk tv t_v_left pl pr.
  split_pure_spatial.
  - repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
    repeat progress cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_1 : get_pre_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite PreH18. cbn [find_pre]. exact PreH10.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_2 : get_pre_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite PreH18. cbn [find_pre]. exact PreH8.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_3 : get_pre_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite PreH18. cbn [find_pre]. exact PreH7.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_spatial : get_pre_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH18. cbn [find_pre pt]. rewrite PreH9.
  pose proof (store_ptb_RH t t_v t_v_left t_key t_value t_left PreH12 ltac:(lia)) as Hlayout1.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout1.
  pose proof (store_ptb_app retval (&(t_v # struct "tree" ->ₛ "right")) t t_pt (RH t_key t_value t_left :: nil)) as HpathLayout1.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic HpathLayout1.
  repeat progress cancel.
Qed.

Lemma proof_of_get_pre_return_wit_1 : get_pre_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_get_pre_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_get_pre_return_wit_1_split_goal_1.
  - Goal_apply proof_of_get_pre_return_wit_1_split_goal_2.
  - Goal_apply proof_of_get_pre_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_1 : get_pre_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty. dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_2 : get_pre_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty. dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_3 : get_pre_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty. dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_4 : get_pre_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty. dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_spatial : get_pre_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty. repeat progress cancel.
Qed.

Lemma proof_of_get_pre_return_wit_2 : get_pre_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_get_pre_return_wit_2_split_goal_spatial t_left t_key t_right t_v t_v_right PreH1 PreH2 PreH3 PreH4).
  - Goal_apply proof_of_get_pre_return_wit_2_split_goal_1.
  - Goal_apply proof_of_get_pre_return_wit_2_split_goal_2.
  - Goal_apply proof_of_get_pre_return_wit_2_split_goal_3.
  - Goal_apply proof_of_get_pre_return_wit_2_split_goal_4.
Qed.

Lemma proof_of_delete_entail_wit_1 : delete_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v tr PreH1).
  Intros tl k v tright pl pr.
  
  Exists b_v tl tright k v pl pr.
  split_pure_spatial.
  - cancel (b # Ptr |-> b_v).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b_v + 0)%Z # Int |-> k).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b_v + 4)%Z # Int |-> v).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b_v + 8)%Z # Ptr |-> pl).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b_v + 12)%Z # Ptr |-> pr).
    cancel (store_tree pl tl).
    cancel (store_tree pr tright).
  - split_pures; dump_pre_spatial; try lia; assumption.
Qed.

Lemma proof_of_delete_entail_wit_2 : delete_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero p_left l0 PreH1).
  Intros tl k v tright pl pr.
  
  Exists b_v p_key l0 r0 tl tright k v p_value p_right p_left pl pr.
  split_pure_spatial.
  - cancel (b # Ptr |-> b_v).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((p + 0)%Z # Int |-> p_key).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((p + 4)%Z # Int |-> p_value).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((p + 8)%Z # Ptr |-> p_left).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((p + 12)%Z # Ptr |-> p_right).
    cancel (store_tree p_right r0).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((p_left + 0)%Z # Int |-> k).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((p_left + 4)%Z # Int |-> v).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((p_left + 8)%Z # Ptr |-> pl).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((p_left + 12)%Z # Ptr |-> pr).
    cancel (store_tree pl tl).
    cancel (store_tree pr tright).
  - split_pures; dump_pre_spatial; try lia; assumption.
Qed.

Lemma proof_of_delete_return_wit_1_split_goal_1 : delete_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_delete_return_wit_1 : delete_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero b_v tr PreH1).
  Intros_p Htr.
  subst b_v tr.
  Exists 0.
  cancel (b # Ptr |-> 0).
  simpl.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_delete_return_wit_2_split_goal_spatial : delete_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH9, <- PreH5.
  cbn [tree_delete'].
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try (exfalso; unfold Key.lt, Key.eq in *; lia).
  pose proof (store_tree_make_tree p p_key p_value b_v_2 p_right (tree_delete' x l0) r0 PreH6 ltac:(lia)) as Hlayout2.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hlayout2.
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((p + 0)%Z # Int |-> p_key).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((p + 4)%Z # Int |-> p_value).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((p + 8)%Z # Ptr |-> b_v_2).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((p + 12)%Z # Ptr |-> p_right).
  cancel (store_tree b_v_2 (tree_delete' x l0)).
  cancel (store_tree p_right r0).
Qed.

Lemma proof_of_delete_return_wit_2 : delete_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_delete_return_wit_3_split_goal_spatial : delete_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH10, <- PreH6.
  cbn [tree_delete'].
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try (exfalso; unfold Key.lt, Key.eq in *; lia).
  pose proof (store_tree_make_tree p p_key p_value p_left b_v_2 l0 (tree_delete' x r0) PreH7 ltac:(lia)) as Hlayout3.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hlayout3.
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((p + 0)%Z # Int |-> p_key).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((p + 4)%Z # Int |-> p_value).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((p + 8)%Z # Ptr |-> p_left).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((p + 12)%Z # Ptr |-> b_v_2).
  cancel (store_tree p_left l0).
  cancel (store_tree b_v_2 (tree_delete' x r0)).
Qed.

Lemma proof_of_delete_return_wit_3 : delete_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_1 : delete_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero p_left l0 PreH1).
  Intros_p Hl.
  dump_pre_spatial.
  rewrite PreH8, Hl.
  simpl.
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try lia.
  reflexivity.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_spatial : delete_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero p_left l0 PreH1).
  Intros_p Hl.
  cancel.
Qed.

Lemma proof_of_delete_return_wit_4 : delete_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_delete_return_wit_4_split_goal_spatial.
  - Goal_apply proof_of_delete_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_delete_return_wit_5_split_goal_spatial : delete_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH18, PreH22. cbn [tree_delete'].
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try (unfold Key.lt in *; lia).
  rewrite PreH7, PreH8, PreH9, PreH10.
  sep_apply_l_atomic (store_ptb_store_tree (&(p # struct "tree" ->ₛ "left")) retval retval_v_left t_pt ret_left).
  Intros pleft.
  rewrite <- PreH12.
  pose proof (store_tree_make_tree p retval_v_key retval_v_value pleft p_right (combine_tree t_pt ret_left) r0 PreH13 ltac:(lia)) as Hlayout4.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_r_atomic Hlayout4.
  repeat progress cancel.
Qed.

Lemma proof_of_delete_return_wit_5 : delete_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_delete_low_level_spec_entail_high_level_spec : delete_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros b_root.
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  Exists b_root.
  split_pure_spatial.
  - cancel (store_tree b_root tr).
    cancel (b # Ptr |-> b_root).
    apply derivable1_wand_sepcon_adjoint.
    Intros b_returned.
    Exists b_returned.
    unfold Bst.store_map.
    Exists (tree_delete' x tr).
    repeat (split_pure_spatial || split_pures).
    + cancel (b # Ptr |-> b_returned).
      cancel (store_tree b_returned (tree_delete' x tr)).
    + dump_pre_spatial.
      apply delete'_SearchTree.
      assumption.
    + dump_pre_spatial.
      apply delete'_Abs; assumption.
  - split_pures; dump_pre_spatial; assumption.
Qed.

