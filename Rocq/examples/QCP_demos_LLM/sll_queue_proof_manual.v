From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_queue_c_program.
#[local] Existing Instance sll_queue_c_program.ProgramCEnv | 0.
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
  - cancel (&(q # struct "queue" ->ₛ "head") # Ptr |-> h).
    cancel (&(q # struct "queue" ->ₛ "tail") # Ptr |-> t).
    cancel (sllseg h t l).
    simpl eval_addr_expr. repeat progress cancel.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (queue_segment_snoc__enqueue qhead qtail retval l x retval_data retval_next PreH8 PreH5) as Hsnoc.
  simpl eval_addr_expr in Hsnoc |- *.
  sep_apply Hsnoc.
  unfold store_queue.
  Exists qhead retval retval_data retval_next.
  split_pure_spatial.
  - cancel (sllseg qhead retval (l ++ x :: nil)).
    simpl eval_addr_expr. repeat progress cancel.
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
  - simpl eval_addr_expr. repeat progress cancel.
  - split_pures; dump_pre_spatial; unfold NULL in *; lia.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists qheadnext qtail u v.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel.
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
  - simpl eval_addr_expr. repeat progress cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_init_empty_queue_return_wit_1_split_goal_spatial.
Qed.

