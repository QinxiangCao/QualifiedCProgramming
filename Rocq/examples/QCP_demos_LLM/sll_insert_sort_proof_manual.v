From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_insert_sort_c_program.
#[local] Existing Instance sll_insert_sort_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import sll_insert_sort_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_insert_sort_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_insert_sort_lib.
Local Open Scope sac.

Lemma proof_of_insertion_entail_wit_1 : insertion_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) l.
  simpl sllbseg.
  split_pure_spatial.
  - cancel (&(node # struct "list" ->ₛ "data") # Int |-> a). cancel (sll p l). cancel.
  - split_pures; dump_pre_spatial; simpl; auto.
Qed.

Lemma proof_of_insertion_entail_wit_2 : insertion_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (l1 ++ x :: nil) l0 y.
  sep_apply_l_atomic (sllbseg_len1 p2 p2_v x ltac:(assumption)).
  sep_apply_l_atomic (sllbseg_sllbseg ( &( "res" ) ) p2 (&(p2_v # struct "list" ->ₛ "next")) l1 (x :: nil)).
  split_pure_spatial.
  - cancel (&(node # struct "list" ->ₛ "data") # Int |-> a). cancel (sll y l0). cancel (sllbseg (&( "res" )) (&(p2_v # struct "list" ->ₛ "next")) (l1 ++ x :: nil)). cancel (&(p2_v # struct "list" ->ₛ "next") # Ptr |-> y). cancel.
  - split_pures; dump_pre_spatial; auto.
    + subst. rewrite <- app_assoc. reflexivity.
    + apply strict_upperbound_app; assumption.
Qed.

Lemma proof_of_insertion_entail_wit_3_1 : insertion_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero p2_v l2 ltac:(unfold NULL; assumption)).
  Intros_p Hnil.
  subst p2_v l2.
  Left.
  Exists l1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_insertion_entail_wit_4_1 : insertion_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sllbseg_2_sllseg (&("res")) p2 node l1).
  Intros resv.
  Left.
  Exists resv l1.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_insertion_entail_wit_4_2 : insertion_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sllbseg_2_sllseg (&("res")) p2 node l1).
  Intros resv.
  Right.
  Exists resv l1 x l0 u unext.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_insertion_return_wit_1_split_goal_spatial : insertion_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite app_nil_r in *.
  subst l.
  rewrite upperbound_insert_nil by assumption.
  sep_apply_r_atomic (sllseg_sll resv node l1 (a :: nil)).
  cancel (sllseg resv node l1).
  simpl sll.
  Exists 0.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel.
  - split_pures; dump_pre_spatial; unfold NULL in *; lia.
Qed.

Lemma proof_of_insertion_return_wit_1 : insertion_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insertion_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_insertion_return_wit_2_split_goal_spatial : insertion_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  rewrite upperbound_insert_cons by (assumption || lia).
  sep_apply_r_atomic (sllseg_sll resv node l1 (a :: x :: l0)).
  cancel (sllseg resv node l1).
  simpl sll.
  Exists u unext.
  split_pure_spatial.
  - simpl eval_addr_expr. repeat progress cancel.
  - split_pures; dump_pre_spatial; unfold NULL in *; lia.
Qed.

Lemma proof_of_insertion_return_wit_2 : insertion_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insertion_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_insertion_sort_entail_wit_1 : insertion_sort_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (@nil Z) (@nil Z) l.
  split_pure_spatial.
  - simpl sll.
    split_pure_spatial.
    + cancel (sll x l).
    + dump_pre_spatial. reflexivity.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma proof_of_insertion_sort_entail_wit_2 : insertion_sort_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l0_3 (l1 ++ x :: nil)%list l0_2.
  split_pure_spatial.
  - sep_apply store_ptr_undef_store_ptr.
    cancel (sll retval l0_3).
    cancel (sll y l0_2).
    cancel (((&( "q" ))) # Ptr |->_).
  - split_pures.
    + dump_pre_spatial.
      rewrite PreH4, PreH2, <- app_assoc.
      reflexivity.
    + dump_pre_spatial.
      rewrite PreH1, <- perm_insert, PreH5.
      reflexivity.
    + dump_pre_spatial.
      rewrite PreH1.
      apply increasing_insert.
      exact PreH6.
Qed.

Lemma proof_of_insertion_sort_return_wit_1_split_goal_1 : insertion_sort_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p.
  sep_apply_l_atomic (sll_zero 0 l2 eq_refl).
  Intros_p Hnil.
  dump_pre_spatial.
  subst l2.
  rewrite app_nil_r in *.
  subst l.
  assumption.
Qed.

Lemma proof_of_insertion_sort_return_wit_1_split_goal_spatial : insertion_sort_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p.
  sep_apply_l_atomic (sll_zero 0 l2 eq_refl).
  Intros_p Hnil.
  cancel.
Qed.

Lemma proof_of_insertion_sort_return_wit_1 : insertion_sort_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_insertion_sort_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_insertion_sort_return_wit_1_split_goal_1.
Qed.

