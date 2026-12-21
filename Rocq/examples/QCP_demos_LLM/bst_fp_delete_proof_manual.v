From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_delete_c_program.
#[local] Existing Instance bst_fp_delete_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_delete_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_delete_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_fp_lib.
Local Open Scope sac.

Lemma proof_of_replace_min_entail_wit_1_split_goal_1 : replace_min_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_replace_min_entail_wit_1_split_goal_2 : replace_min_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_replace_min_entail_wit_1 : replace_min_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_replace_min_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_replace_min_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_replace_min_entail_wit_2 : replace_min_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (store_tree_not_zero b_v fa tr0 PreH5) as HnodeLayout1.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply HnodeLayout1.
  Intros tl kk vv rr pl pr.
  Exists pt0 tr0 tl rr b_v kk fa vv pl pr.
  split_pure_spatial.
  - repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
    repeat progress cancel.
  - split_pures; dump_pre_spatial; congruence || lia.
Qed.

Lemma proof_of_replace_min_entail_wit_3 : replace_min_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (store_tree_not_zero b_v_right b_v r0 PreH1) as HnodeLayout2.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply HnodeLayout2.
  Intros tl kk vv rr pl pr.
  Exists pt0 tr0 l0 r0 tl rr b_v b_v_left b_v_key b_v_father b_v_value b_v_right kk vv b_v pl pr.
  split_pure_spatial.
  - repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
    repeat progress cancel.
  - split_pures; dump_pre_spatial; congruence || lia.
Qed.

Lemma proof_of_replace_min_entail_wit_4 : replace_min_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l0 as [|ll lk lv lr].
  - cbn [store_tree]. Intros_p Hnull. contradiction.
  - Exists (LH b_v_key b_v_value r0 :: pt0) (make_tree ll lk lv lr) b_v_left.
    split_pure_spatial.
    + cbn [store_ptb]. Exists b_2 b_v_right fa.
      split_pure_spatial.
      * rewrite PreH10. repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
    repeat progress cancel.
      * split_pures; dump_pre_spatial; auto; lia.
    + split_pures; dump_pre_spatial; cbn [combine_tree];
        rewrite PreH11 in *; cbn [min_key min_value delete_min] in *; auto.
Qed.

Lemma proof_of_replace_min_return_wit_1 : replace_min_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst b_v_father.
  pose proof (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0 r0 PreH13 ltac:(lia)) as Hlayout1.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout1.
  rewrite <- PreH16.
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa ptr pt0 tr0).
  Intros p_root.
  Exists b_v_key b_v_value p_root.
  sep_apply_l_atomic (store_tree_zero b_v_left b_v l1 PreH7).
  Intros_p Hempty.
  rewrite PreH8, PreH12, Hempty.
  simpl.
  repeat (split_pure_spatial || split_pures).
  all: try solve [repeat cancel].
  all: dump_pre_spatial; rewrite PreH12, Hempty in *; simpl in *; lia.
Qed.

Lemma proof_of_replace_min_return_wit_2 : replace_min_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (store_tree_zero b_v_right b_v r0 PreH1).
  Intros_p Hr0empty.
  rewrite PreH1.
  sep_apply_l_atomic (store_tree_zero b_v_left b_v l0 PreH2).
  Intros_p Hl0empty.
  assert (Hb : (b_2 # Ptr |-> 0) |-- (b_2 # Ptr |-> 0 ** store_tree 0 fa empty)).
  {
    simpl.
    repeat (split_pure_spatial || split_pures).
    - cancel.
    - dump_pre_spatial. reflexivity.
  }
  sep_apply Hb.
  sep_apply (store_ptb_store_tree b b_2 0 fa ptr pt0 empty).
  Intros p_root.
  Exists b_v_key b_v_value p_root.
  rewrite PreH8, PreH12, Hl0empty, Hr0empty.
  simpl.
  repeat (split_pure_spatial || split_pures).
  all: try solve [repeat cancel].
  all: dump_pre_spatial; rewrite PreH12, Hl0empty, Hr0empty in *; simpl in *; lia.
Qed.

Lemma proof_of_Delete_entail_wit_1_split_goal_1 : Delete_entail_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || reflexivity). Qed.

Lemma proof_of_Delete_entail_wit_1 : Delete_entail_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_Delete_entail_wit_1_split_goal_1. Qed.

Lemma proof_of_Delete_entail_wit_2 : Delete_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  pose proof (store_tree_not_zero b_v fa tr0 ltac:(assumption)) as HnodeLayout3.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic HnodeLayout3.
  Intros ll kk vv rr pl pr.
  Exists pt0 tr0 ll rr b_v kk fa vv pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; congruence || lia].
Qed.

Lemma proof_of_Delete_entail_wit_3 : Delete_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  pose proof (store_tree_not_zero b_v_left b_v l0 ltac:(assumption)) as HnodeLayout4.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic HnodeLayout4.
  Intros ll kk vv rr pl pr.
  Exists pt0 tr0 l0 r0 ll rr b_v b_v_right b_v_key b_v_father b_v_value b_v_left kk b_v vv pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; congruence || lia].
Qed.

Lemma proof_of_Delete_entail_wit_4 : Delete_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  pose proof (store_tree_not_zero b_v_right b_v r0 ltac:(assumption)) as HnodeLayout5.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic HnodeLayout5.
  Intros ll kk vv rr pl pr.
  Exists pt0 tr0 l0 r0 ll rr b_v b_v_left b_v_key b_v_father b_v_value b_v_right kk b_v vv pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; congruence || lia].
Qed.

Lemma proof_of_Delete_entail_wit_5 : Delete_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  destruct l0 as [|ll lk lv lr].
  - cbn [store_tree]. Intros. unfold NULL in *. congruence.
  - destruct r0 as [|rl rk rv rr].
    + cbn [store_tree]. Intros pl pr. unfold NULL in *. congruence.
    + Exists pt0 tr0 (make_tree ll lk lv lr) (make_tree rl rk rv rr) ll lk lv lr rl rk rv rr b_v b_v_key b_v_father b_v_value b_v_left b_v_right.
      split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; congruence || lia].
Qed.

Lemma proof_of_Delete_entail_wit_6_1 : Delete_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (LH b_v_key b_v_value r0 :: pt0) l0 b_v_left.
  split_pure_spatial.
  - cbn [store_ptb].
    Exists b_2 b_v_right fa.
    subst b_v_father.
    split_pure_spatial.
    + cancel (b_2 # Ptr |-> b_v).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b_v + 0)%Z # Int |-> b_v_key).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *.
      cancel ((b_v + 8)%Z # Ptr |-> fa).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b_v + 4)%Z # Int |-> b_v_value).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b_v + 12)%Z # Ptr |-> b_v_left).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b_v + 16)%Z # Ptr |-> b_v_right).
      cancel (store_ptb b_2 b fa 0 pt0).
      cancel.
    + split_pures; dump_pre_spatial; unfold NULL in *; auto; lia.
  - dump_pre_spatial.
    cbn [combine_tree].
    subst tr0.
    cbn [tree_delete] in PreH3.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try lia.
    exact PreH3.
Qed.

Lemma proof_of_Delete_entail_wit_6_2 : Delete_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (RH b_v_key b_v_value l0 :: pt0) r0 b_v_right.
  split_pure_spatial.
  - cbn [store_ptb].
    Exists b_2 b_v_left fa.
    subst b_v_father.
    split_pure_spatial.
    + cancel (b_2 # Ptr |-> b_v).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *.
      cancel ((b_v + 0)%Z # Int |-> b_v_key).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *.
      cancel ((b_v + 8)%Z # Ptr |-> fa).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *.
      cancel ((b_v + 4)%Z # Int |-> b_v_value).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *.
      cancel ((b_v + 12)%Z # Ptr |-> b_v_left).
      repeat rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *.
      cancel ((b_v + 16)%Z # Ptr |-> b_v_right).
      cancel (store_ptb b_2 b fa 0 pt0).
      cancel.
    + split_pures; dump_pre_spatial; unfold NULL in *; auto; lia.
  - dump_pre_spatial.
    cbn [combine_tree].
    subst tr0.
    cbn [tree_delete] in PreH4.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try lia.
    exact PreH4.
Qed.

Lemma proof_of_Delete_return_wit_1 : Delete_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero b_v fa tr0 PreH1).
  Intros_p Hempty.
  subst tr0 b_v.
  rewrite <- PreH2. simpl tree_delete.
  sep_apply_r_atomic (store_ptb_store_tree b b_2 0 fa 0 pt0 empty).
  simpl store_tree.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_Delete_return_wit_2 : Delete_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst b_v_father.
  pose proof (store_tree_make_tree b_v ptr_key ptr_value b_v_left b_v_2 fa l1 (delete_min tr0)) as Hlayout2.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout2; [ | lia | lia].
  sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0 (make_tree l1 ptr_key ptr_value (delete_min tr0))).
  Intros p_root. Exists p_root.
  rewrite <- PreH8, PreH12, PreH13, PreH14.
  simpl tree_delete.
  destruct (Key.dec x b_v_key) as [[Hlt | Heq] | Hgt]; try Key.order.
  rewrite PreH1, PreH2, PreH14.
  cbn [min_key min_value delete_min].
  cancel.
Qed.

Lemma proof_of_Delete_return_wit_3 : Delete_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero b_v_left b_v l1 PreH3).
  Intros_p Hempty.
  pose proof (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0 r0) as Hlayout3.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout3; [ | lia | lia].
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa 0 pt0 (make_tree l0 b_v_right_key b_v_right_value r0)).
  Intros p_root. Exists p_root.
  rewrite <- PreH6, PreH10, Hempty, PreH15.
  simpl tree_delete.
  destruct (Key.dec x b_v_key) as [[Hlt | Heq] | Hgt]; try Key.order.
  cancel.
Qed.

Lemma proof_of_Delete_return_wit_4 : Delete_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero b_v_right b_v r1 PreH3).
  Intros_p Hempty.
  pose proof (store_tree_make_tree b_v_left b_v_left_key b_v_left_value b_v_left_left b_v_left_right fa l0 r0) as Hlayout4.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout4; [ | lia | lia].
  sep_apply (store_ptb_store_tree b b_2 b_v_left fa 0 pt0 (make_tree l0 b_v_left_key b_v_left_value r0)).
  Intros p_root. Exists p_root.
  rewrite <- PreH6, PreH10, Hempty, PreH15.
  simpl tree_delete.
  destruct (Key.dec x b_v_key) as [[Hlt | Heq] | Hgt]; try Key.order.
  cancel.
Qed.

Lemma proof_of_Delete_return_wit_5 : Delete_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero b_v_left b_v l0 PreH1).
  Intros_p Hl.
  sep_apply (store_tree_zero b_v_right b_v r0 PreH2).
  Intros_p Hr.
  rewrite <- PreH6, PreH10, Hl, Hr.
  simpl tree_delete.
  destruct (Key.dec x b_v_key) as [[Hlt | Heq] | Hgt]; try Key.order.
  subst b_v_left.
  sep_apply_r_atomic (store_ptb_store_tree b b_2 0 fa 0 pt0 empty).
  simpl store_tree.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_Delete_low_level_spec_entail_high_level_spec : Delete_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros b_v.
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  Exists b_v.
  repeat (split_pure_spatial || split_pures).
  - cancel (store_tree b_v 0 tr).
    cancel (b # Ptr |-> b_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros b_post.
    Exists b_post.
    Exists (tree_delete x tr).
    repeat (split_pure_spatial || split_pures).
    + cancel.
    + dump_pre_spatial. apply delete_SearchTree. assumption.
    + dump_pre_spatial. apply delete_Abs; assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
Qed.

