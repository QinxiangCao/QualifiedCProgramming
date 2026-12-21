From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_c_program.
#[local] Existing Instance functional_queue_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_goal.
From SimpleC.EE.QCP_demos_LLM Require Import functional_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import SimpleC.EE.QCP_demos_LLM.functional_queue_lib.
Local Open Scope sac.

Lemma proof_of_enqueue_entail_wit_1 : enqueue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_enqueue_return_wit_1_split_goal_spatial : enqueue_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_enqueue_return_wit_1 : enqueue_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists ql1 p_v l1 (x :: l2).
  split_pure_spatial.
  - cancel (&(q # struct "queue" ->ₛ "l1") # Ptr |-> ql1).
    cancel (&(q # struct "queue" ->ₛ "l2") # Ptr |-> p_v).
    cancel (sll p_v (x :: l2)).
    cancel (sll ql1 l1).
  - split_pures. dump_pre_spatial.
    rewrite PreH1. simpl. rewrite app_assoc. reflexivity.
Qed.

Lemma proof_of_dequeue_entail_wit_1 : dequeue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_dequeue_entail_wit_2_split_goal_1 : dequeue_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ql1.
  sep_apply (sll_zero 0 l1 eq_refl).
  Intros_p Hnil.
  subst l1.
  dump_pre_spatial.
  simpl in PreH2. symmetry. exact PreH2.
Qed.

Lemma proof_of_dequeue_entail_wit_2_split_goal_spatial : dequeue_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ql1.
  sep_apply (sll_zero 0 l1 eq_refl).
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_dequeue_entail_wit_2 : dequeue_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dequeue_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_dequeue_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_dequeue_entail_wit_3 : dequeue_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l1 as [|a tail].
  - simpl sll.
    Intros_p Hnil. contradiction.
  - simpl app in PreH2.
    injection PreH2 as Hhead Htail.
    subst a.
    Exists ql1 ql2 tail l2.
    split_pure_spatial.
    + cancel (sll ql2 l2).
      cancel (sll ql1 (x :: tail)).
      cancel (&(q # struct "queue" ->ₛ "l1") # Ptr |-> ql1).
      cancel (&(q # struct "queue" ->ₛ "l2") # Ptr |-> ql2).
    + split_pures; dump_pre_spatial; simpl app; congruence.
Qed.

Lemma proof_of_dequeue_entail_wit_4_1 : dequeue_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH1.
  Exists ql1 0 l (@nil Z).
  simpl rev. rewrite app_nil_r.
  simpl (sll 0 (@nil Z)).
  split_pure_spatial.
  - cancel (sll ql1 (x :: l)).
    cancel (&(q # struct "queue" ->ₛ "l1") # Ptr |-> ql1).
    cancel (&(q # struct "queue" ->ₛ "l2") # Ptr |-> 0).
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_dequeue_return_wit_1_split_goal_spatial : dequeue_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_queue.
  Exists p_v ql2 l1_tail l2.
  split_pure_spatial.
  - cancel (&(q # struct "queue" ->ₛ "l1") # Ptr |-> p_v).
    cancel (&(q # struct "queue" ->ₛ "l2") # Ptr |-> ql2).
    cancel (sll p_v l1_tail).
    cancel (sll ql2 l2).
  - split_pures. dump_pre_spatial.
    simpl in PreH1. inversion PreH1. reflexivity.
Qed.

Lemma proof_of_dequeue_return_wit_1 : dequeue_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_dequeue_return_wit_1_split_goal_spatial.
Qed.

