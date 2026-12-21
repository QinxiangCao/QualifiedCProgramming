From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_c_program.
#[local] Existing Instance bst_insert_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_insert_entail_wit_1_split_goal_1 : insert_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_insert_entail_wit_1 : insert_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_insert_entail_wit_2_1 : insert_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (store_ptb_LH b_2 b_v p_right p_key p_value r0
    ltac:(assumption) ltac:(split; int_auto)) as Hnode.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hnode.
  sep_apply store_ptb_app.
  cbn [app].
  Exists (LH p_key p_value r0 :: pt0) l0 p_left.
  split_pure_spatial.
  - cancel (store_tree p_left l0).
    cancel.
  - split_pures.
    + dump_pre_spatial. subst tr0.
      rewrite <- PreH6.
      cbn [combine_tree tree_insert].
      destruct (Key.dec x p_key) as [[? | ?] | ?];
        first [reflexivity | Key.order].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_insert_entail_wit_2_2 : insert_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (store_ptb_RH b_2 b_v p_left p_key p_value l0
    ltac:(assumption) ltac:(split; int_auto)) as Hnode.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hnode.
  sep_apply store_ptb_app.
  cbn [app].
  Exists (RH p_key p_value l0 :: pt0) r0 p_right.
  split_pure_spatial.
  - cancel (store_tree p_right r0).
    cancel.
  - split_pures.
    + dump_pre_spatial. subst tr0.
      rewrite <- PreH7.
      cbn [combine_tree tree_insert].
      destruct (Key.dec x p_key) as [[? | ?] | ?];
        first [reflexivity | Key.order].
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst tr0.
  assert (Hins : tree_insert x value0 (make_tree l0 p_key p_value r0) =
    make_tree l0 p_key value0 r0).
  {
    simpl.
    destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    subst. reflexivity.
  }
  pose proof (store_tree_make_tree b_v p_key value0 p_left p_right l0 r0) as Hlayout1.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout1.
  - dump_pre_spatial. exact PreH6.
  - dump_pre_spatial. int_auto.
  - rewrite Hins in PreH7.
    sep_apply_l_atomic (store_ptb_store_tree b b_2 b_v pt0 (make_tree l0 p_key value0 r0)).
    Intros p_root.
    Exists p_root.
    rewrite PreH7.
    cancel.
Qed.

Lemma proof_of_insert_return_wit_2 : insert_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst b_v.
  sep_apply (store_tree_zero 0 tr0).
  - Intros_p Hempty.
    rewrite Hempty in PreH3.
    simpl in PreH3.
    pose proof (store_tree_size_1 retval x value0) as Hlayout2.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
    sep_apply_l_atomic Hlayout2.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. int_auto.
    + sep_apply (store_ptb_store_tree b b_2 retval pt0
        (make_tree empty x value0 empty)).
      Intros p_root.
      Exists p_root.
      rewrite PreH3.
      cancel.
  - reflexivity.
Qed.

Lemma proof_of_insert_which_implies_wit_1 : insert_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero p tr0 PreH1).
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
  Intros b_v.
  unfold Bst.store_map.
  Intros tr.
  Exists tr b_v.
  split_pure_spatial.
  - cancel (store_tree b_v tr).
    cancel (b # Ptr |-> b_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros newroot.
    Exists newroot (tree_insert x value0 tr).
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial.
      * eapply insert_SearchTree; eauto.
      * eapply insert_Abs; eauto.
  - split_pures; dump_pre_spatial; int_auto.
Qed.

