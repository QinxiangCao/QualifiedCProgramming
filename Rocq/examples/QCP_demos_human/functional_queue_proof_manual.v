From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_c_program.
#[local] Existing Instance functional_queue_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_goal.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.functional_queue_lib.
Local Open Scope sac.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists q_l1 p_v l1 (x :: l2).
  split_pure_spatial.
  - cancel (sll q_l1 l1).
    cancel (sll p_v (x :: l2)).
    cancel.
  - dump_pre_spatial. simpl. rewrite PreH1. rewrite app_assoc. reflexivity.
Qed.

Lemma proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Intros p1 p2 l1 l2.
  Exists l1 l2 p1 p2.
  split_pure_spatial.
  - cancel (sll p1 l1). cancel (sll p2 l2). cancel.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst q_l1.
  sep_apply_l_atomic (sll_zero 0 l1 eq_refl).
  Intros_p Hnil.
  subst l1.
  unfold store_queue.
  Exists p_v 0 l (@nil Z).
  simpl sll.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; simpl; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_dequeue_return_wit_2_split_goal_1 : dequeue_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l1. simpl in PreH3.
  injection PreH3 as Hhead Htail.
  dump_pre_spatial. symmetry. exact Hhead.
Qed.

Lemma proof_of_dequeue_return_wit_2_split_goal_spatial : dequeue_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l1. simpl in PreH3.
  injection PreH3 as Hhead Htail.
  unfold store_queue.
  Exists p_v q_l2 l1_tail l2.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - dump_pre_spatial. exact Htail.
Qed.

Lemma proof_of_dequeue_return_wit_2 : dequeue_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dequeue_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_dequeue_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_dequeue_partial_solve_wit_3_pure_split_goal_1 : dequeue_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst q_l1.
  sep_apply_l_atomic (sll_zero 0 l1 eq_refl).
  Intros_p Hnil.
  subst l1.
  dump_pre_spatial.
  simpl in *.
  symmetry; assumption.
Qed.

Lemma proof_of_dequeue_partial_solve_wit_3_pure : dequeue_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Intros p1 p2 l1 l2.
  Exists l1 l2 p1 p2.
  split_pure_spatial.
  - cancel (sll p1 l1). cancel (sll p2 l2). cancel.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_dequeue_which_implies_wit_3 : dequeue_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l1 as [|z tail].
  - simpl sll. Intros_p Hnull. contradiction.
  - Exists z tail.
    split_pure_spatial; [repeat progress cancel | dump_pre_spatial; reflexivity].
Qed.

