From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_rec_goal.
From SimpleC.EE.QCP_demos_human Require Import bst_insert_rec_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Local Open Scope sac.

Lemma proof_of_insert_return_wit_1_split_goal_spatial : insert_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr. simpl tree_insert.
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  subst x. simpl store_tree.
  Exists b_left b_right.
  repeat (split_pure_spatial || split_pures).
  - repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_insert_return_wit_1 : insert_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_insert_return_wit_2_split_goal_spatial : insert_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr. simpl tree_insert.
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  simpl store_tree.
  Exists b_left retval.
  repeat (split_pure_spatial || split_pures).
  - repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_insert_return_wit_2 : insert_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_insert_return_wit_3_split_goal_spatial : insert_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr. simpl tree_insert.
  destruct (Key.dec x b_key) as [[Hlt | Hgt] | Heq]; try Key.order.
  simpl store_tree.
  Exists retval b_right.
  repeat (split_pure_spatial || split_pures).
  - repeat match goal with
    | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
    end; cancel.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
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
    Intros_p Hzero.
    Exists 0 0.
    repeat (split_pure_spatial || split_pures).
    + repeat match goal with
      | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
      end; cancel.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
  - simpl store_tree at 1.
    Intros pl pr. contradiction.
Qed.

Lemma proof_of_insert_return_wit_4 : insert_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insert_return_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_insert_which_implies_wit_1 : insert_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct tr0 as [|l k v r].
  - simpl store_tree. Intros_p Hzero. contradiction.
  - simpl store_tree. Intros pl pr.
    Exists l r k v pl pr.
    repeat (split_pure_spatial || split_pures).
    + repeat match goal with
      | |- context [ ?P ** ?Q ] => first [progress cancel P | progress cancel Q]
      end; cancel.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_insert_low_level_spec_entail_high_level_spec : insert_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Bst.store_map.
  Intros tr.
  Exists tr.
  split_pure_spatial.
  - cancel (store_tree b tr).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Exists (tree_insert x value tr).
    split_pure_spatial.
    + cancel (store_tree retval (tree_insert x value tr)).
    + split_pures; dump_pre_spatial.
      * apply insert_SearchTree; assumption.
      * apply insert_Abs; assumption.
  - split_pures; dump_pre_spatial; lia.
Qed.





