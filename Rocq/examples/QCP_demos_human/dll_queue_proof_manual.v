From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_c_program.
#[local] Existing Instance dll_queue_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_goal.
From SimpleC.EE.QCP_demos_human Require Import dll_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_queue_lib.
Local Open Scope sac.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dllseg_head_zero q_head 0 0 q_tail l ltac:(assumption)).
  Intros.
  subst.
  unfold store_queue, generic_store_queue, NULL.
  Exists retval retval.
  cbn [app].
  fold dllseg.
  sep_apply_l_atomic (dllseg_len1 retval 0 0 x ltac:(assumption)).
  cancel (dllseg retval 0 0 retval (x :: nil)).
  cancel; try reflexivity.
Qed.

Lemma proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_enqueue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_enqueue_return_wit_2_split_goal_spatial : enqueue_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dllseg_len1 q_tail q_tail_prev retval q_tail_data ltac:(assumption)).
  sep_apply_l_atomic (dllseg_len1 retval q_tail 0 x ltac:(assumption)).
  sep_apply_l_atomic (dllseg_dllseg q_head q_tail retval 0 q_tail_prev q_tail l0 (q_tail_data :: nil)).
  sep_apply_l_atomic (dllseg_dllseg q_head retval 0 0 q_tail retval (l0 ++ q_tail_data :: nil) (x :: nil)).
  unfold store_queue, generic_store_queue, NULL.
  Exists q_head retval.
  subst l.
  fold dllseg.
  unfold NULL.
  cancel (dllseg q_head 0 0 retval ((l0 ++ q_tail_data :: nil) ++ x :: nil)).
  cancel; try reflexivity.
Qed.

Lemma proof_of_enqueue_return_wit_2 : enqueue_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_enqueue_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_enqueue_which_implies_wit_1 : enqueue_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue, generic_store_queue, NULL.
  Intros h t.
  Exists t h.
  fold dllseg. unfold NULL.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_enqueue_which_implies_wit_2 : enqueue_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dllseg_head_neq_destruct_tail q_head 0 0 q_tail l ltac:(assumption)).
  Intros z l0 a.
  Exists l0 a 0 z.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (dllseg_head_zero q_head_next 0 q_head q_tail l PreH1).
  Intros. subst.
  unfold store_queue, generic_store_queue. Exists 0 0. simpl.
  split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_dequeue_return_wit_2_split_goal_spatial : dequeue_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  unfold store_queue, generic_store_queue. Exists q_head_next q_tail. cbn [generic_dllseg].
  Exists q_head_next_2.
  fold dllseg.
  unfold NULL.
  repeat first [ rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
               | rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_list_data
               | rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_list_next
               | rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_list_prev ].
  split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_dequeue_return_wit_2 : dequeue_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_dequeue_which_implies_wit_1 : dequeue_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue, generic_store_queue. Intros h t. cbn [generic_dllseg]. Intros n.
  Exists h 0 t n.
  fold dllseg.
  unfold NULL.
  repeat first [ rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_queue_tail
               | rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_list_data
               | rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_list_next
               | rewrite dll_queue_def_h_program.record_eval_addr_expr_struct_list_prev ].
  split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_dequeue_which_implies_wit_2 : dequeue_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (dllseg_head_neq q_head 0 p q_tail l PreH1).
  Intros z a l0.
  Exists l0 a z.
  split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed.

