From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_c_program.
#[local] Existing Instance bst_insert_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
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

Lemma proof_of_insert_entail_wit_2 : insert_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct tr0 as [| l k v r].
  - simpl store_tree. Intros_p Hnull. contradiction.
  - simpl store_tree. Intros pl pr.
    Exists pt0 (make_tree l k v r) l r b_v k v pl pr.
    split_pure_spatial.
    + cancel (store_ptb b_2 b pt0).
      cancel (b_2 # Ptr |-> b_v).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b_v + 0)%Z # Int |-> k).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b_v + 4)%Z # Int |-> v).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b_v + 8)%Z # Ptr |-> pl).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b_v + 12)%Z # Ptr |-> pr).
      cancel (store_tree pl l).
      cancel (store_tree pr r).
    + split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_insert_entail_wit_3_1 : insert_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (LH p_key p_value r0 :: pt0).
  Exists l0.
  Exists p_left.
  repeat (split_pure_spatial || split_pures).
  - subst b_v.
    simpl.
    Exists p b_2 p_right.
    repeat (split_pure_spatial || split_pures).
    + cancel (b_2 # Ptr |-> p).
      cancel (store_ptb b_2 b pt0).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((p + 0)%Z # Int |-> p_key).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((p + 4)%Z # Int |-> p_value).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((p + 8)%Z # Ptr |-> p_left).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((p + 12)%Z # Ptr |-> p_right).
      cancel.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    rewrite PreH9 in PreH6.
    cbn [tree_insert] in PreH6.
    cbn [combine_tree].
    destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    exact PreH6.
Qed.

Lemma proof_of_insert_entail_wit_3_2 : insert_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (RH p_key p_value l0 :: pt0).
  Exists r0.
  Exists p_right.
  repeat (split_pure_spatial || split_pures).
  - subst b_v.
    simpl.
    Exists p b_2 p_left.
    repeat (split_pure_spatial || split_pures).
    + cancel (b_2 # Ptr |-> p).
      cancel (store_ptb b_2 b pt0).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((p + 0)%Z # Int |-> p_key).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((p + 4)%Z # Int |-> p_value).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((p + 8)%Z # Ptr |-> p_left).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((p + 12)%Z # Ptr |-> p_right).
      cancel.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    rewrite PreH10 in PreH7.
    cbn [tree_insert] in PreH7.
    cbn [combine_tree].
    destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    exact PreH7.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (p_key = x) by lia.
  subst p_key tr0 p.
  assert (Heq : tree_insert x value (make_tree l0 x p_value r0) = make_tree l0 x value r0).
  { simpl. destruct (Key.dec x x) as [[Hlt | Hgt] | Heq]; try reflexivity; unfold Key.lt in *; lia. }
  rewrite Heq in *.
  pose proof (store_tree_make_tree b_v x value p_left p_right l0 r0) as Hlayout1.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout1.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - sep_apply (store_ptb_store_tree b b_2 b_v pt0 (make_tree l0 x value r0)).
    Intros q. Exists q.
    match goal with H : combine_tree _ _ = tree_insert _ _ _ |- _ => rewrite H end.
    cancel.
Qed.

Lemma proof_of_insert_return_wit_2 : insert_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_zero b_v tr0).
  - dump_pre_spatial. lia.
  - Intros_p Hempty. subst tr0.
    pose proof (store_tree_size_1 retval x value) as Hlayout2.
  repeat first [
    rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + sep_apply (store_ptb_store_tree b b_2 retval pt0 (make_tree empty x value empty)).
      Intros q. Exists q.
      cbn [tree_insert] in *.
      match goal with H : combine_tree _ _ = tree_insert _ _ _ |- _ => rewrite H end.
      cancel.
Qed.

Lemma proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Bst.store_map.
  Intros b_v tr.
  Exists tr b_v.
  split_pure_spatial.
  - cancel (b # Ptr |-> b_v).
    cancel (store_tree b_v tr).
    apply_sepcon_adjoint.
    Intros root.
    Exists root (tree_insert x value tr).
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial.
      * apply insert_SearchTree; assumption.
      * apply insert_Abs; assumption.
  - split_pures; dump_pre_spatial; assumption.
Qed.

