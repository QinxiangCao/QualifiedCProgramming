From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_delete_c_program.
#[local] Existing Instance bst_fp_delete_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_delete_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_fp_delete_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_fp_lib.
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
  destruct l0 as [|ll lk lv lr].
  - cbn [store_tree]. Intros. contradiction.
  - pose proof (store_ptb_LH b_2 b_v_2 b_v_right fa b_v_key b_v_value r0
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
    Exists (LH b_v_key b_v_value r0 :: pt0).
    Exists (make_tree ll lk lv lr) b_v_left.
    split_pure_spatial.
    + cancel (store_tree b_v_left b_v_2 (make_tree ll lk lv lr)).
      cancel.
    + split_pures; dump_pre_spatial;
        try assumption;
        try (rewrite PreH5, PreH4; reflexivity);
        try (rewrite PreH6, PreH4; reflexivity);
        try (rewrite PreH7, PreH4; reflexivity);
        try (rewrite PreH9, PreH4; reflexivity).
Qed.

Lemma proof_of_replace_min_return_wit_1 : replace_min_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (store_tree_make_tree b_v_right b_v_right_key b_v_right_value
    b_v_right_left b_v_right_right fa l0_2 r0_2 PreH4 ltac:(int_auto)) as Hlayout1.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout1.
  rewrite <- PreH3.
  sep_apply (store_tree_zero b_v_left b_v_2 l0 PreH5).
  Intros_p Hempty.
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa ptr pt0 r0).
  Intros p_root.
  Exists b_v_key b_v_value p_root.
  rewrite PreH13, PreH8, Hempty.
  simpl delete_min.
  split_pure_spatial.
  - cancel (&(ptr # struct "tree" ->ₛ "key") # Int |-> b_v_key).
    cancel (&(ptr # struct "tree" ->ₛ "value") # Int |-> b_v_value).
    cancel (b # Ptr |-> p_root).
    cancel.
  - split_pures; dump_pre_spatial;
      try (rewrite PreH10, PreH8, Hempty; reflexivity);
      try (rewrite PreH11, PreH8, Hempty; reflexivity); lia.
Qed.

Lemma proof_of_replace_min_return_wit_2 : replace_min_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_tree_zero b_v_left b_v_2 l0 PreH2).
  Intros_p Hl.
  sep_apply (store_tree_zero b_v_right b_v_2 r0 PreH1).
  Intros_p Hr.
  assert (Hb : (b_2 # Ptr |-> b_v_right) |--
    (b_2 # Ptr |-> b_v_right ** store_tree b_v_right fa empty)).
  { simpl. split_pure_spatial; [cancel | dump_pre_spatial; exact PreH1]. }
  sep_apply Hb.
  sep_apply (store_ptb_store_tree b b_2 b_v_right fa ptr pt0 empty).
  Intros p_root.
  Exists b_v_key b_v_value p_root.
  rewrite PreH10, PreH5, Hl, Hr.
  simpl delete_min.
  split_pure_spatial.
  - cancel (&(ptr # struct "tree" ->ₛ "key") # Int |-> b_v_key).
    cancel (&(ptr # struct "tree" ->ₛ "value") # Int |-> b_v_value).
    cancel (b # Ptr |-> p_root).
    cancel.
  - split_pures; dump_pre_spatial;
      try (rewrite PreH7, PreH5, Hl; reflexivity);
      try (rewrite PreH8, PreH5, Hl; reflexivity); lia.
Qed.

Lemma proof_of_replace_min_which_implies_wit_1 : replace_min_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v fa tr0 ltac:(assumption)).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl b_v l).
    cancel (store_tree pr b_v r).
    repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - split_pures; dump_pre_spatial; first [tauto | int_auto].
Qed.

Lemma proof_of_replace_min_which_implies_wit_2 : replace_min_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v_right b_v tr0 ltac:(assumption)).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl b_v_right l).
    cancel (store_tree pr b_v_right r).
    repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - split_pures; dump_pre_spatial; first [tauto | int_auto].
Qed.

Lemma proof_of_Delete_entail_wit_1_split_goal_1 : Delete_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_Delete_entail_wit_1 : Delete_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_Delete_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_Delete_entail_wit_2_1 : Delete_entail_wit_2_1.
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
  - split_pures; dump_pre_spatial; try lia.
    cbn [combine_tree].
    rewrite PreH4 in PreH6.
    cbn [tree_delete] in PreH6.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try lia; exact PreH6.
Qed.

Lemma proof_of_Delete_entail_wit_2_2 : Delete_entail_wit_2_2.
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
  - split_pures; dump_pre_spatial; try lia.
    cbn [combine_tree].
    rewrite PreH5 in PreH7.
    cbn [tree_delete] in PreH7.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try lia; exact PreH7.
Qed.

Lemma proof_of_Delete_return_wit_1 : Delete_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_tree_zero b_v fa tr0 PreH1).
  Intros_p Hempty.
  assert (Hb : (b_2 # Ptr |-> b_v) |-- (b_2 # Ptr |-> b_v ** store_tree b_v fa tr0)).
  { rewrite PreH1, Hempty. simpl. split_pure_spatial.
    - cancel.
    - dump_pre_spatial. reflexivity. }
  sep_apply Hb.
  sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0 tr0).
  Intros p_root. Exists p_root.
  rewrite <- PreH2, Hempty. simpl. cancel.
Qed.

Lemma proof_of_Delete_return_wit_2 : Delete_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct l0 as [|ll lk lv lr].
  - simpl store_tree. Intros_p Hz. contradiction.
  - pose proof (store_tree_make_tree b_v ptr_key ptr_value b_v_left b_v_2 fa
      (make_tree ll lk lv lr)
      (delete_min (make_tree l0_2 b_v_right_key b_v_right_value r0_2))
      PreH15 ltac:(int_auto)) as Hlayout2.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply Hlayout2.
    sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0
      (make_tree (make_tree ll lk lv lr) ptr_key ptr_value
        (delete_min (make_tree l0_2 b_v_right_key b_v_right_value r0_2)))).
    Intros p_root.
    Exists p_root.
    assert (Heq : x = b_v_key) by lia.
    assert (Htree : make_tree (make_tree ll lk lv lr) ptr_key ptr_value
      (delete_min (make_tree l0_2 b_v_right_key b_v_right_value r0_2)) =
      tree_delete x tr0).
    { rewrite PreH14, PreH7, Heq.
      simpl tree_delete.
      destruct (Key.dec b_v_key b_v_key) as [[Hlt|Hgt]|Hsame];
        try (exfalso; Key.order).
      rewrite PreH1, PreH2. reflexivity. }
    rewrite Htree, PreH16. cancel.
Qed.

Lemma proof_of_Delete_return_wit_3 : Delete_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (store_tree_make_tree b_v_right b_v_right_key b_v_right_value b_v_right_left b_v_right_right fa l0_2 r0_2) as Hlayout3.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout3.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - sep_apply (store_tree_zero b_v_left b_v l0 PreH5).
    Intros_p Hempty.
    sep_apply (store_ptb_store_tree b b_2 b_v_right fa 0 pt0 (make_tree l0_2 b_v_right_key b_v_right_value r0_2)).
    Intros p_root. Exists p_root.
    rewrite <- PreH13, PreH11, PreH3, Hempty.
    assert (Heq : x = b_v_key) by lia. subst x.
    unfold tree_delete.
    destruct (Key.dec b_v_key b_v_key) as [[Hlt | Hgt] | Heq].
    + exfalso. Key.order.
    + exfalso. Key.order.
    + simpl. cancel.
Qed.

Lemma proof_of_Delete_return_wit_4 : Delete_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (store_tree_make_tree b_v_left b_v_left_key b_v_left_value b_v_left_left b_v_left_right fa l0_2 r0_2) as Hlayout4.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  sep_apply_l_atomic Hlayout4.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - sep_apply (store_tree_zero b_v_right b_v r0 PreH5).
    Intros_p Hempty.
    sep_apply (store_ptb_store_tree b b_2 b_v_left fa 0 pt0 (make_tree l0_2 b_v_left_key b_v_left_value r0_2)).
    Intros p_root. Exists p_root.
    rewrite <- PreH12, PreH10, PreH3, Hempty.
    assert (Heq : x = b_v_key) by lia. subst x.
    unfold tree_delete.
    destruct (Key.dec b_v_key b_v_key) as [[Hlt | Hgt] | Heq].
    + exfalso. Key.order.
    + exfalso. Key.order.
    + simpl. cancel.
Qed.

Lemma proof_of_Delete_return_wit_5 : Delete_return_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_tree_zero b_v_left b_v l0 PreH1).
  Intros_p Hempty_l.
  sep_apply (store_tree_zero b_v_right b_v r0 PreH2).
  Intros_p Hempty_r.
  rewrite PreH1.
  assert (Hb : (b_2 # Ptr |-> 0) |-- (b_2 # Ptr |-> 0 ** store_tree 0 fa empty)).
  { simpl. split_pure_spatial.
    - cancel.
    - dump_pre_spatial. reflexivity. }
  sep_apply Hb.
  sep_apply (store_ptb_store_tree b b_2 0 fa 0 pt0 empty).
  Intros p_root. Exists p_root.
  rewrite <- PreH9, PreH7, Hempty_l, Hempty_r.
  assert (Heq : x = b_v_key) by lia. subst x.
  unfold tree_delete.
  destruct (Key.dec b_v_key b_v_key) as [[Hlt | Hgt] | Heq].
  - exfalso. Key.order.
  - exfalso. Key.order.
  - simpl. cancel.
Qed.

Lemma proof_of_Delete_which_implies_wit_1 : Delete_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v fa tr0 ltac:(assumption)).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl b_v l).
    cancel (store_tree pr b_v r).
    repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - split_pures; dump_pre_spatial; first [tauto | int_auto].
Qed.

Lemma proof_of_Delete_which_implies_wit_2 : Delete_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v_left b_v tr0 ltac:(assumption)).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl b_v_left l).
    cancel (store_tree pr b_v_left r).
    repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - split_pures; dump_pre_spatial; first [tauto | int_auto].
Qed.

Lemma proof_of_Delete_which_implies_wit_3 : Delete_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v_right b_v tr0 ltac:(assumption)).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl b_v_right l).
    cancel (store_tree pr b_v_right r).
    repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - split_pures; dump_pre_spatial; first [tauto | int_auto].
Qed.

Lemma proof_of_Delete_which_implies_wit_4 : Delete_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (store_tree_not_zero b_v_right b_v tr0 ltac:(assumption)).
  Intros l k v r pl pr.
  Exists l r k v pl pr.
  repeat first [
    rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_key in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_value in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_father in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_left in *
  | rewrite bst_fp_def_h_program.record_eval_addr_expr_struct_tree_right in *
  ].
  split_pure_spatial.
  - cancel (store_tree pl b_v_right l).
    cancel (store_tree pr b_v_right r).
    repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - split_pures; dump_pre_spatial; first [tauto | int_auto].
Qed.

Lemma proof_of_Delete_low_level_spec_entail_high_level_spec : Delete_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros b_v.
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  Exists b_v.
  repeat (split_pure_spatial || split_pures).
  - cancel (store_tree b_v 0 tr).
    cancel (b # Ptr |-> b_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros b_post_v.
    Exists b_post_v.
    Exists (tree_delete x tr).
    repeat (split_pure_spatial || split_pures).
    + cancel (b # Ptr |-> b_post_v).
      cancel (store_tree b_post_v 0 (tree_delete x tr)).
    + dump_pre_spatial. apply delete_SearchTree. assumption.
    + dump_pre_spatial. apply delete_Abs; assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
Qed.

