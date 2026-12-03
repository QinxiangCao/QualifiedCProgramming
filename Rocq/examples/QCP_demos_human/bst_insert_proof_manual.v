From SimpleC.Verification Require Import VCPrelude.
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
  Exists (LH p_key p_value r0 :: pt0) l0 p_left.
  split_pure_spatial.
  - cbn [store_ptb].
    Exists b_v b_2 p_right.
    split_pure_spatial.
    + cbn [poly_store poly_undef_store].
      cancel (b_2 # Ptr |-> b_v).
      cancel (&(b_v # "tree" ->ₛ "key") # Int |-> p_key).
      cancel (&(b_v # "tree" ->ₛ "value") # Int |-> p_value).
      cancel (&(b_v # "tree" ->ₛ "left") # Ptr |-> p_left).
      cancel (&(b_v # "tree" ->ₛ "right") # Ptr |-> p_right).
      cancel (store_ptb b_2 b pt0).
      cancel (store_tree p_right r0).
      cancel (store_tree p_left l0).
    + split_pures; dump_pre_spatial; unfold NULL; lia.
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
  Exists (RH p_key p_value l0 :: pt0) r0 p_right.
  split_pure_spatial.
  - cbn [store_ptb].
    Exists b_v b_2 p_left.
    split_pure_spatial.
    + cbn [poly_store poly_undef_store].
      cancel (b_2 # Ptr |-> b_v).
      cancel (&(b_v # "tree" ->ₛ "key") # Int |-> p_key).
      cancel (&(b_v # "tree" ->ₛ "value") # Int |-> p_value).
      cancel (&(b_v # "tree" ->ₛ "left") # Ptr |-> p_left).
      cancel (&(b_v # "tree" ->ₛ "right") # Ptr |-> p_right).
      cancel (store_ptb b_2 b pt0).
      cancel (store_tree p_right r0).
      cancel (store_tree p_left l0).
    + split_pures; dump_pre_spatial; unfold NULL; lia.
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
  assert (Hins : tree_insert x value (make_tree l0 p_key p_value r0) =
    make_tree l0 p_key value r0).
  {
    simpl.
    destruct (Key.dec x p_key) as [[Hlt | Hgt] | Heq]; try Key.order.
    subst. reflexivity.
  }
  sep_apply_l_atomic (store_tree_make_tree b_v p_key value p_left p_right l0 r0).
  - dump_pre_spatial. exact PreH6.
  - dump_pre_spatial. lia.
  - rewrite Hins in PreH7.
    sep_apply_l_atomic (store_ptb_store_tree b b_2 b_v pt0 (make_tree l0 p_key value r0)).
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
    sep_apply_l_atomic (store_tree_size_1 retval x value).
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. lia.
    + sep_apply (store_ptb_store_tree b b_2 retval pt0
        (make_tree empty x value empty)).
      Intros p_root.
      Exists p_root.
      rewrite PreH3.
      cancel.
  - reflexivity.
Qed.

Lemma proof_of_insert_which_implies_wit_1 : insert_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct tr0 as [|l k v r]; simpl store_tree.
  - Intros_p Hnull. unfold NULL in Hnull. contradiction.
  - Intros pl pr.
    Exists l r k v pl pr.
    split_pure_spatial.
    + repeat progress cancel.
    + split_pures; dump_pre_spatial; try reflexivity; lia.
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
    Exists newroot (tree_insert x value tr).
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial.
      * eapply insert_SearchTree; eauto.
      * eapply insert_Abs; eauto.
  - split_pures; dump_pre_spatial; lia.
Qed.

