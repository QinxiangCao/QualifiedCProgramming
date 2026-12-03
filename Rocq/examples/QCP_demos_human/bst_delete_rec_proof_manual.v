From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_delete_rec_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_delete_rec_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_get_pre_return_wit_1 : get_pre_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (pt_2 ++ (RH t_key t_value l0 :: nil)) tr_ret_left retval_value retval_key retval_right retval_left.
  repeat (split_pure_spatial || split_pures).
  - cancel (&(retval # "tree" ->ₛ "value") # Int |-> retval_value).
    cancel (&(retval # "tree" ->ₛ "key") # Int |-> retval_key).
    cancel (&(retval # "tree" ->ₛ "right") # Ptr |-> retval_right).
    cancel (&(retval # "tree" ->ₛ "left") # Ptr |-> retval_left).
    cancel (store_tree retval_left tr_ret_left).
    sep_apply_l_atomic (store_pt_RH t_right t t_left t_key t_value l0).
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. split; [exact PreH7 | exact PreH8].
    + sep_apply_l_atomic (store_pt_app retval t_right t pt_2 (RH t_key t_value l0 :: nil)).
      cancel.
  - dump_pre_spatial. exact PreH1.
  - dump_pre_spatial. intros tr0.
    rewrite PreH9, combine_tree_make_tree. simpl.
    rewrite PreH2. reflexivity.
  - dump_pre_spatial. exact PreH3.
  - dump_pre_spatial. exact PreH4.
  - dump_pre_spatial. exact PreH5.
Qed.

Lemma proof_of_get_pre_return_wit_2 : get_pre_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (store_tree_zero t_right r0 PreH1).
  Intros_p Hr0.
  Exists (@nil half_tree) l0 t_value t_key t_right t_left.
  repeat (split_pure_spatial || split_pures).
  - simpl store_pt.
    split_pure_spatial.
    + cancel (&(t # "tree" ->ₛ "value") # Int |-> t_value).
      cancel (&(t # "tree" ->ₛ "key") # Int |-> t_key).
      cancel (&(t # "tree" ->ₛ "right") # Ptr |-> t_right).
      cancel (&(t # "tree" ->ₛ "left") # Ptr |-> t_left).
      cancel.
    + dump_pre_spatial. reflexivity.
  - dump_pre_spatial. exact PreH5.
  - dump_pre_spatial. rewrite PreH4, Hr0. intros tr0. reflexivity.
  - dump_pre_spatial. exact PreH1.
  - dump_pre_spatial. exact PreH2.
  - dump_pre_spatial. exact PreH3.
Qed.

Lemma proof_of_get_pre_which_implies_wit_1 : get_pre_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero t tr PreH1).
  Intros l0 k v r0 pl pr.
  Exists l0 r0 k v pl pr.
  split_pure_spatial.
  - cbn [poly_store poly_undef_store]. sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_delete_return_wit_1_split_goal_1 : delete_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_delete_return_wit_1 : delete_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero b_v tr PreH1).
  Intros_p Htr.
  subst tr.
  Exists b_v.
  simpl.
  split_pure_spatial.
  - cbn [poly_store poly_undef_store]. sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_delete_return_wit_2_split_goal_spatial : delete_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr.
  cbn [tree_delete].
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try (unfold Key.lt, Key.eq in *; lia).
  sep_apply_r_atomic (store_tree_make_tree b_v p_key p_value b_v_2 p_right
    (tree_delete x l0) r0 ltac:(lia) ltac:(lia)).
  repeat progress cancel.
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
  cbn [tree_delete].
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try (unfold Key.lt, Key.eq in *; lia).
  sep_apply_r_atomic (store_tree_make_tree b_v p_key p_value p_left b_v_2
    l0 (tree_delete x r0) ltac:(lia) ltac:(lia)).
  repeat progress cancel.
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
  rewrite PreH6, Hl.
  simpl.
  destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try lia.
  reflexivity.
Qed.

Lemma proof_of_delete_return_wit_4_split_goal_spatial : delete_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero p_left l0 PreH1).
  Intros_p Hl.
  normalize. asrt_simpl_pure. cancel.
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
  assert (Hdel : tree_delete x (make_tree l0 p_key p_value r0) = tree_pre_merge l0 r0).
  { simpl. destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try lia; reflexivity. }
  rewrite PreH14, Hdel, PreH5.
  sep_apply_l_atomic (store_tree_make_tree retval retval_key retval_value retval_left p_right tr_ret_left r0).
  - dump_pre_spatial. exact PreH4.
  - dump_pre_spatial. split; [exact PreH7 | exact PreH8].
  - sep_apply_l_atomic (store_combine p_left retval pt_2 (make_tree tr_ret_left retval_key retval_value r0)).
    cancel.
Qed.

Lemma proof_of_delete_return_wit_5 : delete_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_delete_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_delete_which_implies_wit_1 : delete_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero p tr PreH1).
  Intros l0 k v r0 pl pr.
  Exists l0 r0 k v pl pr.
  split_pure_spatial.
  - cbn [poly_store poly_undef_store]. sepcon_right_assoc. cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_delete_low_level_spec_entail_high_level_spec : delete_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros b_v.
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  Exists b_v.
  split_pure_spatial.
  - cancel (store_tree b_v tr).
    cancel (b # Ptr |-> b_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros b_callee_v_2.
    Exists b_callee_v_2.
    unfold Bst.store_map.
    Exists (tree_delete x tr).
    repeat (split_pure_spatial || split_pures).
    + cancel (b # Ptr |-> b_callee_v_2).
      cancel (store_tree b_callee_v_2 (tree_delete x tr)).
    + dump_pre_spatial.
      apply delete_SearchTree.
      exact H1.
    + dump_pre_spatial.
      apply delete_Abs; assumption.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
Qed.

