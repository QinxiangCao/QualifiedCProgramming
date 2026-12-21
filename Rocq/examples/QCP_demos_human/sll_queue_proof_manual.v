From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_c_program.
#[local] Existing Instance sll_queue_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_queue_lib.
Local Open Scope sac.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists q_head retval retval_data retval_next.
  split_pure_spatial.
  - repeat first [ rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_head
                 | rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_data
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_next ].
    repeat progress cancel.
    pose proof (sllseg_len1 q_tail x retval PreH8) as Hnode.
    rewrite sll_def_h_program.record_eval_addr_expr_struct_list_data,
            sll_def_h_program.record_eval_addr_expr_struct_list_next in Hnode.
    sep_apply Hnode.
    sep_apply (sllseg_sllseg q_head q_tail retval l (x :: nil)).
    cancel; try reflexivity.
  - dump_pre_spatial. exact PreH5.
Qed.

Lemma proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_enqueue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Intros h t u v.
  Exists u v t h.
  split_pure_spatial.
  - repeat first [ rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_head
                 | rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_data
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_next ].
    repeat progress cancel; try reflexivity.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists q_head_next q_tail u v.
  split_pure_spatial.
  - repeat first [ rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_head
                 | rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_data
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_next ].
    repeat progress cancel; try reflexivity.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Intros h t u v.
  cbn [sllseg].
  Intros n.
  Exists u v t h n.
  split_pure_spatial.
  - repeat first [ rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_head
                 | rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_data
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_next ].
    repeat progress cancel; try reflexivity.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_init_empty_queue_return_wit_1_split_goal_spatial : init_empty_queue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists retval_2 retval_2 retval_data retval_next.
  cbn [sllseg].
  split_pure_spatial.
  - repeat first [ rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_head
                 | rewrite sll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_data
                 | rewrite sll_def_h_program.record_eval_addr_expr_struct_list_next ].
    repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_init_empty_queue_return_wit_1 : init_empty_queue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_init_empty_queue_return_wit_1_split_goal_spatial.
Qed.

