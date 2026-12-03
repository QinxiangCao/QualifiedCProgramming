From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_insert_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bst_fp_insert_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bst_fp_lib.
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
  destruct tr0 as [| tl k v trr].
  - simpl store_tree.
    Intros_p Hnull.
    contradiction.
  - simpl store_tree.
    Intros pl pr.
    Exists pt0 (make_tree tl k v trr) tl trr b_v k fa v pl pr.
    split_pure_spatial.
    + cancel (store_ptb b_2 b fa 0 pt0).
      cancel (b_2 # Ptr |-> b_v).
      cancel (&(b_v # "tree" ->ₛ "key") # Int |-> k).
      cancel (&(b_v # "tree" ->ₛ "value") # Int |-> v).
      cancel (&(b_v # "tree" ->ₛ "left") # Ptr |-> pl).
      cancel (&(b_v # "tree" ->ₛ "right") # Ptr |-> pr).
      cancel (&(b_v # "tree" ->ₛ "father") # Ptr |-> fa).
      cancel (store_tree pl b_v tl).
      cancel (store_tree pr b_v trr).
    + split_pures; dump_pre_spatial; try reflexivity; try assumption; lia.
Qed.

Lemma proof_of_insert_entail_wit_3_1 : insert_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst b_v_father.
  Exists (LH b_v_key b_v_value r0 :: pt0).
  Exists l0.
  Exists b_v_left.
  repeat (split_pure_spatial || split_pures).
  - sep_apply (store_ptb_LH b_2 b_v b_v_right fa b_v_key b_v_value r0).
    + sep_apply (store_ptb_app (&(b_v # "tree" ->ₛ "left")) b_2 b b_v fa 0
        (LH b_v_key b_v_value r0 :: nil) pt0).
      simpl.
      cancel.
    + exact (conj PreH6 PreH7).
    + exact PreH4.
  - dump_pre_spatial. exact PreH2.
  - dump_pre_spatial. exact PreH3.
  - dump_pre_spatial.
    rewrite PreH9 in PreH5.
    simpl in PreH5.
    simpl.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    exact PreH5.
Qed.

Lemma proof_of_insert_entail_wit_3_2 : insert_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst b_v_father.
  Exists (RH b_v_key b_v_value l0 :: pt0).
  Exists r0.
  Exists b_v_right.
  repeat (split_pure_spatial || split_pures).
  - sep_apply (store_ptb_RH b_2 b_v b_v_left fa b_v_key b_v_value l0).
    + sep_apply (store_ptb_app (&(b_v # "tree" ->ₛ "right")) b_2 b b_v fa 0
        (RH b_v_key b_v_value l0 :: nil) pt0).
      simpl.
      cancel.
    + exact (conj PreH7 PreH8).
    + exact PreH5.
  - dump_pre_spatial. exact PreH3.
  - dump_pre_spatial. exact PreH4.
  - dump_pre_spatial.
    rewrite PreH10 in PreH6.
    simpl in PreH6.
    simpl.
    destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    exact PreH6.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr0. subst b_v_father.
  assert (Hins : tree_insert x value (make_tree l0 b_v_key b_v_value r0) =
    make_tree l0 b_v_key value r0).
  { simpl. destruct (Key.dec x b_v_key) as [[Hlt | Hgt] | Heq];
      try Key.order. subst. reflexivity. }
  rewrite Hins in PreH6.
  sep_apply_l_atomic (store_tree_make_tree b_v b_v_key value b_v_left b_v_right fa l0 r0).
  - dump_pre_spatial. exact PreH5.
  - dump_pre_spatial. lia.
  - sep_apply (store_ptb_store_tree b b_2 b_v fa 0 pt0
      (make_tree l0 b_v_key value r0)).
    Intros p_root. Exists p_root.
    rewrite PreH6. cancel.
Qed.

Lemma proof_of_insert_return_wit_2 : insert_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (store_tree_zero b_v fa tr0 PreH2).
  Intros_p Hempty.
  rewrite Hempty in PreH5. simpl in PreH5.
  sep_apply_l_atomic (store_tree_size_1 retval fa x value).
  - dump_pre_spatial. exact PreH1.
  - dump_pre_spatial. lia.
  - sep_apply (store_ptb_store_tree b b_2 retval fa 0 pt0
      (make_tree empty x value empty)).
    Intros p_root. Exists p_root.
    rewrite PreH5. cancel.
Qed.

Lemma proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Bst.store_map.
  Intros b_v tr.
  Exists tr b_v.
  split_pure_spatial.
  - cancel (b # Ptr |-> b_v).
    cancel (store_tree b_v 0 tr).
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

