From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_c_program.
#[local] Existing Instance bst_insert_rec_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_insert_rec_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_insert_entail_wit_1 : insert_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct tr as [|l k v r]; simpl store_tree.
  - Intros_p Hnull. unfold NULL in *. contradiction.
  - Intros pl pr.
    Exists (make_tree l k v r) l r k v pl pr.
    split_pure_spatial.
    + cancel (store_tree pl l). cancel (store_tree pr r).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b + 0)%Z # Int |-> k).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b + 4)%Z # Int |-> v).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b + 8)%Z # Ptr |-> pl).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b + 12)%Z # Ptr |-> pr).
    + split_pures; dump_pre_spatial; try reflexivity; lia.
Qed.

Lemma proof_of_insert_return_wit_1_split_goal_spatial : insert_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = b_key) by lia.
  subst x tr tr0.
  simpl tree_insert.
  destruct (Key.dec b_key b_key) as [[Hlt|Hgt]|Heq]; try Key.order.
  simpl store_tree.
  Exists b_left b_right.
  split_pure_spatial.
  - cancel (store_tree b_left l0). cancel (store_tree b_right r0).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b + 0)%Z # Int |-> b_key).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b + 4)%Z # Int |-> value).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b + 8)%Z # Ptr |-> b_left).
    repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b + 12)%Z # Ptr |-> b_right).
  - split_pures; dump_pre_spatial; unfold NULL; lia.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_insert_return_wit_2_split_goal_spatial : insert_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr tr0.
  cbn [tree_insert].
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq];
    unfold Key.lt, Key.eq in *; try lia.
  sep_apply_r_atomic (store_tree_make_tree b b_key b_value b_left retval l0 (tree_insert x value r0) ltac:(lia) ltac:(lia)).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b + 0)%Z # Int |-> b_key).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
  cancel ((b + 4)%Z # Int |-> b_value).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
  cancel ((b + 8)%Z # Ptr |-> b_left).
  cancel ((b + 12)%Z # Ptr |-> retval).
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
  subst tr tr0.
  cbn [tree_insert].
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq];
    unfold Key.lt, Key.eq in *; try lia.
  sep_apply_r_atomic (store_tree_make_tree b b_key b_value retval b_right (tree_insert x value l0) r0 ltac:(lia) ltac:(lia)).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b + 0)%Z # Int |-> b_key).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
  cancel ((b + 4)%Z # Int |-> b_value).
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
  repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
  cancel ((b + 8)%Z # Ptr |-> retval).
  cancel ((b + 12)%Z # Ptr |-> b_right).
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
  subst b. destruct tr as [|l k v r].
  - simpl tree_insert. simpl store_tree.
    Intros_p Hnull. Exists 0 0.
    simpl store_tree.
    split_pure_spatial.
    + repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((retval + 0)%Z # Int |-> x).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((retval + 4)%Z # Int |-> value).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((retval + 8)%Z # Ptr |-> 0).
      repeat rewrite bst_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((retval + 12)%Z # Ptr |-> 0).
    + split_pures; dump_pre_spatial; unfold NULL; lia.
  - simpl store_tree at 1.
    Intros pl pr. unfold NULL in *. contradiction.
Qed.

Lemma proof_of_insert_return_wit_4 : insert_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  repeat split_pure_spatial.
  - cancel (store_tree b tr).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    unfold Bst.store_map.
    Exists (tree_insert x value tr).
    repeat (split_pure_spatial || split_pures).
    + cancel.
    + dump_pre_spatial.
      eapply insert_SearchTree; eauto.
    + dump_pre_spatial.
      eapply insert_Abs; eauto.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
Qed.

