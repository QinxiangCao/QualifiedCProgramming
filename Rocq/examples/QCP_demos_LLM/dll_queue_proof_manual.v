From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_c_program.
#[local] Existing Instance dll_queue_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_goal.
From SimpleC.EE.QCP_demos_LLM Require Import dll_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.dll_queue_lib.
Local Open Scope sac.

Lemma proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue, generic_store_queue, NULL.
  Intros h t.
  Exists h t.
  fold dllseg.
  simpl eval_addr_expr.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_enqueue_entail_wit_2 : enqueue_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dllseg_head_neq_destruct_tail qhead 0 0 qtail l PreH1).
  Intros z l0 a.
  Exists l0 a qtail qhead 0 z.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dllseg_head_zero qhead 0 0 qtail l ltac:(assumption)).
  Intros. subst.
  unfold store_queue, generic_store_queue, NULL.
  Exists retval retval.
  simpl app.
  sep_apply_l_atomic (dllseg_len1 retval 0 0 x ltac:(assumption)).
  simpl eval_addr_expr.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_enqueue_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_enqueue_return_wit_2_split_goal_spatial : enqueue_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (dllseg_len1 qtail qtailprev p qtailv ltac:(assumption)).
  sep_apply_l_atomic (dllseg_len1 p qtail 0 x ltac:(assumption)).
  sep_apply_l_atomic (dllseg_dllseg qhead qtail p 0 qtailprev qtail l0 (qtailv :: nil)).
  sep_apply_l_atomic (dllseg_dllseg qhead p 0 0 qtail p (l0 ++ qtailv :: nil) (x :: nil)).
  unfold store_queue, generic_store_queue, NULL.
  Exists qhead p.
  subst l.
  fold dllseg.
  unfold NULL.
  cancel (dllseg qhead 0 0 p ((l0 ++ qtailv :: nil) ++ x :: nil)).
  simpl eval_addr_expr. cancel.
Qed.

Lemma proof_of_enqueue_return_wit_2 : enqueue_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_enqueue_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue, generic_store_queue.
  Intros h t.
  cbn [generic_dllseg].
  Intros n.
  Exists h t n.
  fold dllseg.
  unfold NULL in *.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel; try reflexivity.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (dllseg_head_neq qheadnext 0 qhead qtail l PreH1).
  Intros n a l0.
  Exists qheadnext qtail a n l0.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (dllseg_head_zero qheadnext 0 qhead qtail l PreH1).
  Intros_p Hzero.
  Intros_p Htail.
  Intros_p Hnil.
  subst l qheadnext.
  unfold store_queue, generic_store_queue.
  Exists 0 0.
  simpl.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; reflexivity.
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
  unfold store_queue, generic_store_queue.
  Exists qhead qtail.
  cbn [generic_dllseg].
  Exists qheadnext.
  fold dllseg.
  unfold NULL.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel; try reflexivity.
  - dump_pre_spatial. exact PreH3.
Qed.

Lemma proof_of_dequeue_return_wit_2 : dequeue_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_2_split_goal_spatial.
Qed.

