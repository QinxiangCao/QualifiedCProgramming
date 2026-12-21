From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_insert_c_program.
#[local] Existing Instance bst_fp_insert_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_insert_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_insert_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_fp_lib.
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
  pose proof (store_ptb_LH b_2 b_v b_v_right fa b_v_key b_v_value r0
    ltac:(unfold NULL; assumption) ltac:(int_auto)) as Hnode.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hnode.
  sep_apply store_ptb_app.
  cbn [app].
  Exists (LH b_v_key b_v_value r0 :: pt0) l0 b_v_left.
  split_pure_spatial.
  - cancel (store_tree b_v_left b_v l0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption.
    subst tr0.
    cbn [combine_tree tree_insert] in *.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq];
      unfold Key.lt, Key.eq in *; try lia; exact PreH6.
Qed.

Lemma proof_of_insert_entail_wit_2_2 : insert_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (store_ptb_RH b_2 b_v b_v_left fa b_v_key b_v_value l0
    ltac:(unfold NULL; assumption) ltac:(int_auto)) as Hnode.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hnode.
  sep_apply store_ptb_app.
  cbn [app].
  Exists (RH b_v_key b_v_value l0 :: pt0) r0 b_v_right.
  split_pure_spatial.
  - cancel (store_tree b_v_right b_v r0).
    cancel.
  - split_pures; dump_pre_spatial; try assumption.
    subst tr0.
    cbn [combine_tree tree_insert] in *.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq];
      unfold Key.lt, Key.eq in *; try lia; exact PreH7.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hins : combine_tree pt0 (make_tree l0 b_v_key value r0) =
    tree_insert x value tr).
  {
    rewrite PreH5 in PreH7.
    simpl in PreH7.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    subst. exact PreH7.
  }
  pose proof (store_tree_make_tree b_v b_v_key value b_v_left b_v_right fa l0 r0
    PreH6 ltac:(int_auto)) as Hlayout1.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout1.
  sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0
    (make_tree l0 b_v_key value r0)).
  Intros root.
  Exists root.
  rewrite Hins.
  cancel.
Qed.

Lemma proof_of_insert_return_wit_2 : insert_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_tree_zero b_v fa tr0 PreH2).
  Intros_p Hempty.
  rewrite Hempty in PreH3.
  simpl in PreH3.
  pose proof (store_tree_size_1 retval fa x value PreH1 ltac:(int_auto)) as Hlayout2.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout2.
  sep_apply (store_ptb_store_tree b b_2 retval fa 0 pt0
    (make_tree empty x value empty)).
  Intros root.
  Exists root.
  rewrite PreH3.
  cancel.
Qed.

Lemma proof_of_insert_which_implies_wit_1 : insert_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (store_tree_not_zero b_v fa tr0 ltac:(assumption)) as Hlayout3.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout3.
  Intros l0 k v r0 pl pr.
  Exists l0 r0 k v pl pr.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros b_v.
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  Exists b_v.
  split_pure_spatial.
  - cancel (store_tree b_v 0 tr).
    cancel (b # Ptr |-> b_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros b_new.
    Exists b_new.
    Exists (tree_insert x value tr).
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial.
      * eapply insert_SearchTree; eauto.
      * eapply insert_Abs; eauto.
  - split_pures; dump_pre_spatial; lia.
Qed.
