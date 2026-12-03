From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_queue_lib.
Local Open Scope sac.

Lemma proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Intros h t u v.
  Exists h t u v.
  split_pure_spatial.
  - cancel (&(q # "queue" ->ₛ "head") # Ptr |-> h).
    cancel (&(q # "queue" ->ₛ "tail") # Ptr |-> t).
    cancel (sllseg h t l).
    cancel (&(t # "list" ->ₛ "data") # Int |-> u).
    cancel (&(t # "list" ->ₛ "next") # Ptr |-> v).
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (queue_segment_snoc__enqueue qhead qtail retval l x retval_data retval_next PreH8 PreH5).
  unfold store_queue.
  Exists qhead retval retval_data retval_next.
  split_pure_spatial.
  - cancel (&(q # "queue" ->ₛ "head") # Ptr |-> qhead).
    cancel (&(q # "queue" ->ₛ "tail") # Ptr |-> retval).
    cancel (sllseg qhead retval (l ++ x :: nil)).
    cancel (&(retval # "list" ->ₛ "data") # Int |-> retval_data).
    cancel (&(retval # "list" ->ₛ "next") # Ptr |-> retval_next).
  - dump_pre_spatial. exact PreH5.
Qed.

Lemma proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_enqueue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Intros h t u v.
  simpl sllseg.
  Intros n.
  Exists h t u v n.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; unfold NULL in *; lia.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists qheadnext qtail u v.
  split_pure_spatial.
  - repeat progress cancel.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_init_empty_queue_return_wit_1_split_goal_spatial : init_empty_queue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists retval_2 retval_2 retval_data retval_next.
  simpl sllseg.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_init_empty_queue_return_wit_1_split_goal_spatial.
Qed.

