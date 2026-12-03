From SimpleC.Verification Require Import VCPrelude.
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
      cancel (&(b # "tree" ->ₛ "key") # Int |-> k).
      cancel (&(b # "tree" ->ₛ "value") # Int |-> v).
      cancel (&(b # "tree" ->ₛ "left") # Ptr |-> pl).
      cancel (&(b # "tree" ->ₛ "right") # Ptr |-> pr).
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
    cancel (&(b # "tree" ->ₛ "key") # Int |-> b_key).
    cancel (&(b # "tree" ->ₛ "value") # Int |-> value).
    cancel (&(b # "tree" ->ₛ "left") # Ptr |-> b_left).
    cancel (&(b # "tree" ->ₛ "right") # Ptr |-> b_right).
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
  cancel (&(b # "tree" ->ₛ "key") # Int |-> b_key).
  cancel (&(b # "tree" ->ₛ "value") # Int |-> b_value).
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
  cancel (&(b # "tree" ->ₛ "key") # Int |-> b_key).
  cancel (&(b # "tree" ->ₛ "value") # Int |-> b_value).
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
    + cancel (&(retval # "tree" ->ₛ "key") # Int |-> x).
      cancel (&(retval # "tree" ->ₛ "value") # Int |-> value).
      cancel (&(retval # "tree" ->ₛ "left") # Ptr |-> 0).
      cancel (&(retval # "tree" ->ₛ "right") # Ptr |-> 0).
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

