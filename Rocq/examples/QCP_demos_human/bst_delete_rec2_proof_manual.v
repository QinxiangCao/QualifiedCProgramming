From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_delete_rec2_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_delete_rec2_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_get_pre_return_wit_1_split_goal_1 : get_pre_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite PreH14. simpl. assumption.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_2 : get_pre_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite PreH14. simpl. assumption.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_3 : get_pre_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite PreH14. simpl. assumption.
Qed.

Lemma proof_of_get_pre_return_wit_1_split_goal_spatial : get_pre_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH14. simpl. rewrite PreH9.
  sep_apply_l_atomic (store_ptb_RH t t_v t_v_left t_key t_value t_left).
  - dump_pre_spatial. exact PreH16.
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic (store_ptb_app retval (&(t_v # "tree" ->ₛ "right")) t t_pt (RH t_key t_value t_left :: nil)).
    cancel.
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
  Intros_p Hempty.
  dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_2 : get_pre_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty.
  dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_3 : get_pre_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty.
  dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_4 : get_pre_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty.
  dump_pre_spatial. rewrite Hempty. reflexivity.
Qed.

Lemma proof_of_get_pre_return_wit_2_split_goal_spatial : get_pre_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero t_v_right t_right PreH1).
  Intros_p Hempty.
  cancel.
Qed.

Lemma proof_of_get_pre_return_wit_2 : get_pre_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_get_pre_return_wit_2_split_goal_spatial t_left t_key t_right t_v t_v_right PreH1 PreH2 PreH3 PreH4).
  - Goal_apply (proof_of_get_pre_return_wit_2_split_goal_1 t_left t_key t_value t_right t_v t_v_right PreH1 PreH2 PreH3 PreH4).
  - Goal_apply (proof_of_get_pre_return_wit_2_split_goal_2 t_left t_key t_value t_right t_v t_v_right PreH1 PreH2 PreH3 PreH4).
  - Goal_apply (proof_of_get_pre_return_wit_2_split_goal_3 t_left t_key t_value t_right t_v t_v_right PreH1 PreH2 PreH3 PreH4).
  - Goal_apply (proof_of_get_pre_return_wit_2_split_goal_4 t_left t_key t_value t_right t_v t_v_right PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_get_pre_which_implies_wit_1 : get_pre_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_not_zero t_v_right t_right ltac:(lia)).
  Intros ll kk vv rr pl pr.
  Exists ll rr kk vv pl pr.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_delete_return_wit_1_split_goal_1 : delete_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_delete_return_wit_1 : delete_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero b_v tr ltac:(lia)).
  Intros.
  subst tr b_v.
  Exists 0.
  cbn [tree_delete' store_tree].
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_delete_return_wit_2_split_goal_spatial : delete_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr.
  cbn [tree_delete'].
  destruct (Key.dec x p_key); try destruct s; try Key.order.
  cbn [store_tree].
  Exists b_v_2 p_right.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; unfold NULL; lia].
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
  cbn [tree_delete'].
  destruct (Key.dec x p_key); try destruct s; try Key.order.
  cbn [store_tree].
  Exists p_left b_v_2.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; unfold NULL; lia].
Qed.

Lemma proof_of_delete_return_wit_3 : delete_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_1 : delete_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero p_left l0 ltac:(lia)).
  Intros.
  subst l0 tr.
  dump_pre_spatial.
  cbn [tree_delete'].
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  reflexivity.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_spatial : delete_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero p_left l0 ltac:(lia)).
  Intros.
  normalize. cancel.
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
  subst tr l0.
  assert (Hx : x = p_key) by lia. subst x.
  assert (Hdel : tree_delete' p_key
      (make_tree (make_tree l0' p_l_k p_l_v r0') p_key p_value r0) =
      make_tree (combine_tree t_pt ret_left) retval_v_key retval_v_value r0).
  { simpl. destruct (Key.dec p_key p_key) as [[Hlt | Hgt] | Heq]; try lia.
    rewrite PreH7, PreH8, PreH9, PreH10. reflexivity. }
  rewrite Hdel.
  sep_apply_l_atomic (store_ptb_store_tree (&(b_v # "tree" ->ₛ "left"))
    retval retval_v_left t_pt ret_left).
  Intros p_root.
  sep_apply_l_atomic (store_tree_make_tree b_v retval_v_key retval_v_value
    p_root p_right (combine_tree t_pt ret_left) r0).
  - dump_pre_spatial. exact PreH21.
  - dump_pre_spatial. lia.
  - cancel.
Qed.

Lemma proof_of_delete_return_wit_5 : delete_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_delete_which_implies_wit_1 : delete_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_not_zero p tr ltac:(lia)).
  Intros ll kk vv rr pl pr.
  Exists ll rr kk vv pl pr.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_delete_which_implies_wit_2 : delete_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_not_zero p_left l0 ltac:(lia)).
  Intros ll kk vv rr pl pr.
  Exists ll rr kk vv pl pr.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; lia.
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

