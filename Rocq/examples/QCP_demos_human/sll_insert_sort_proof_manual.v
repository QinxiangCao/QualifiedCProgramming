From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_c_program.
#[local] Existing Instance sll_insert_sort_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_insert_sort_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Require Import SimpleC.EE.QCP_demos_human.sll_insert_sort_lib.
Local Open Scope sac.

Lemma proof_of_insertion_entail_wit_1 : insertion_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) l.
  simpl sllbseg.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; simpl; auto.
Qed.

Lemma proof_of_insertion_entail_wit_2 : insertion_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with Hcons : x :: l0 = p2_v_data :: l3 |- _ => injection Hcons as Heq Htail end. subst p2_v_data l0 l2 l.
  Exists (l1 ++ x :: nil) l3 p2_v_next.
  sep_apply (sllbseg_len1 p2 p2_v x ltac:(lia)).
  sep_apply (sllbseg_sllbseg (&("res")) p2 (&(p2_v # struct "list" ->ₛ "next")) l1 (x :: nil)).
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial.
    + rewrite <- app_assoc. reflexivity.
    + apply strict_upperbound_app; assumption.
    + assumption.
Qed.

Lemma proof_of_insertion_return_wit_1_split_goal_spatial : insertion_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p2_v.
  sep_apply (sll_zero 0 l2 eq_refl).
  Intros_p Hl2.
  subst l2. rewrite app_nil_r in PreH4. subst l.
  rewrite (upperbound_insert_nil a l1 PreH5).
  sep_apply_r_atomic (sllseg_sll res node l1 (a :: nil)%list).
  cancel (sllseg res node l1).
  simpl sll. Exists 0.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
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
  rewrite PreH8, PreH6.
  rewrite (upperbound_insert_cons a l1 l0 x PreH9 ltac:(lia)).
  sep_apply_r_atomic (sllseg_sll res node l1 (a :: x :: l0)%list).
  cancel (sllseg res node l1).
  cbn [sll]. Exists p2_v y.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; unfold NULL in *; lia.
Qed.

Lemma proof_of_insertion_return_wit_2 : insertion_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_insertion_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_insertion_which_implies_wit_2 : insertion_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p2_v.
  sep_apply (sllbseg_2_sllseg (&("res")) p2 node l1).
  Intros res. Exists res.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_insertion_sort_entail_wit_1 : insertion_sort_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) (@nil Z) l.
  simpl sll.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; simpl; auto.
Qed.

Lemma proof_of_insertion_sort_entail_wit_2 : insertion_sort_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (insert p_data l0) (l1 ++ p_data :: nil) l3.
  subst l0_2 l2 l.
  split_pure_spatial.
  - sep_apply_l_atomic (store_ptr_undef_store_ptr (&("q")) p_next).
    repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial.
    + rewrite <- app_assoc. reflexivity.
    + eapply Permutation_trans with (l' := l0 ++ p_data :: nil).
      * apply Permutation_app_tail. exact PreH5.
      * apply perm_insert.
    + apply increasing_insert. assumption.
Qed.

Lemma proof_of_insertion_sort_return_wit_1_split_goal_1 : insertion_sort_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p.
  sep_apply_l_atomic (sll_zero 0 l2 eq_refl).
  Intros.
  dump_pre_spatial.
  subst l2 l. rewrite app_nil_r. assumption.
Qed.

Lemma proof_of_insertion_sort_return_wit_1_split_goal_spatial : insertion_sort_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst p.
  sep_apply_l_atomic (sll_zero 0 l2 eq_refl).
  Intros.
  repeat progress cancel; try reflexivity.
Qed.

Lemma proof_of_insertion_sort_return_wit_1 : insertion_sort_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_insertion_sort_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_insertion_sort_return_wit_1_split_goal_1.
Qed.

