From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_goal.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Local Open Scope sac.

Lemma proof_of_memswap_entail_wit_1 : memswap_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !qsort_swap_progress_start by lia. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_memswap_entail_wit_2 : memswap_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !qsort_swap_progress_step by lia. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_memswap_return_wit_1 : memswap_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i. rewrite !qsort_swap_progress_done by lia. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_newgap_return_wit_1 : newgap_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_le_gt_dec gap 1); [Left | Right]; entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_newgap_return_wit_2 : newgap_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (qsort_gap_div_bounds gap ltac:(lia)) as [_ H]. specialize (H ltac:(auto)). entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_newgap_return_wit_3 : newgap_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (qsort_gap_div_bounds gap ltac:(lia)) as [_ H]. specialize (H ltac:(auto)). entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_newgap_return_wit_4 : newgap_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (qsort_gap_div_bounds gap ltac:(lia)) as [[_ Hstep] _]. Right. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_qsort_open_pair_return_wit_1 : qsort_open_pair_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (qsort_at_exists values i ltac:(lia)) as [a Ha].
  destruct (qsort_at_exists values j ltac:(lia)) as [b Hb].
  prop_apply_p (UCharArray2.full_Zlength base (Zlength values) size rows). Intros.
  Exists a b. entailer_with ltac:(assumption).
  change (sizeof(UCHAR)) with 1. rewrite !Z.mul_1_r.
  sep_apply
    (qsort_open_slots repr base size values rows i j a b PreH2 Ha Hb).
  cancel.
Qed.

Lemma proof_of_qsort_close_pair_return_wit_1 : qsort_close_pair_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (sizeof(UCHAR)) with 1. rewrite !Z.mul_1_r.
  repeat rewrite logic_equiv_sepcon_assoc.
  apply qsort_close_slots; lia.
Qed.

Lemma proof_of_qsort_swap_elements_return_wit_1 : qsort_swap_elements_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold qsort_element_at.
  Exists right left. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_qsort_swap_elements_which_implies_wit_1 : qsort_swap_elements_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold qsort_element_at.
  Intros left right.
  prop_apply_p (UCharArray.full_Zlength p size left).
  prop_apply_p (UCharArray.full_Zlength q size right).
  Intros. Exists left right.
  pose proof (Zlength_nonneg left). entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_qsort_entail_wit_1 : qsort_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst slot_base slot_count slot_size nmemb. Exists original rows.
  pose proof (Zlength_nonneg original).
  entailer_with ltac:(lia || int_auto).
  etransitivity.
  - apply derivable1_andp_elim2.
  - cancel.
Qed.

Lemma proof_of_qsort_entail_wit_2_1 : qsort_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists values current_rows. entailer_with ltac:(lia || int_auto).
  intros _. apply qsort_prefix_start.
Qed.

Lemma proof_of_qsort_entail_wit_2_2 : qsort_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists values current_rows. entailer_with ltac:(lia || int_auto).
  intros _. apply qsort_prefix_start.
Qed.

Lemma proof_of_qsort_entail_wit_3 : qsort_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !unsigned_last_nbits_eq by (change (Z.pow 2 64) with 18446744073709551616; nia).
  entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_qsort_entail_wit_4_1 : qsort_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst bytes.
  Exists (qsort_replace_pair values i (i + gap) b a) sorted_rows.
  assert (Zlength (qsort_replace_pair values i (i + gap) b a) = Zlength values)
    as Hlength by (unfold qsort_replace_pair; now rewrite !Zlength_replace_Znth).
  rewrite Hlength. unfold qsort_cmp_spec.
  entailer_with ltac:(lia || int_auto).
  eapply Permutation_trans.
  - exact PreH20.
  - apply qsort_swap_permutation; eauto; lia.
Qed.

Lemma proof_of_qsort_entail_wit_4_2 : qsort_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst bytes.
  rewrite (@qsort_replace_pair_same A values i (i + gap) a b) by assumption.
  Exists values sorted_rows. unfold qsort_cmp_spec.
  entailer_with ltac:(lia || int_auto).
  intros [Hg Hs]. subst gap. eapply qsort_prefix_step; eauto.
Qed.

Lemma proof_of_qsort_return_wit_1 : qsort_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst slot_base slot_size slot_count nmemb.
  assert (i = Zlength values - 1) as Hi by lia.
  assert (Sorted le values) as Hsorted by (apply qsort_prefix_finished; rewrite <- Hi; auto).
  Exists values current_rows. entailer_with ltac:(assumption).
Qed.

Lemma proof_of_qsort_return_wit_2 : qsort_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (original = nil) by (destruct original; [reflexivity | rewrite Zlength_correct in *; simpl length in *; lia]).
  subst original nmemb.
  Exists (@nil A) rows. rewrite ?Zlength_nil. entailer_with ltac:(constructor).
  all: try (unfold derivable1, andp; intros; tauto).
Qed.

Lemma proof_of_qsort_which_implies_wit_2 : qsort_which_implies_wit_2.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.

Local Ltac prove_slot_address :=
  lazymatch goal with
  | |- qsort_slot_address _ _ _ (_ + ?i * _) => exists i; lia
  end.

Lemma proof_of_qsort_partial_solve_wit_5_pure : qsort_partial_solve_wit_5_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (sizeof(UCHAR)) with 1. rewrite !Z.mul_1_r.
  apply _derivable1_andp_intros; apply derivable1s_coq_prop_r; prove_slot_address.
Qed.

Lemma proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists A (qsort_pure_repr repr) le original rows.
  apply sepcon_cancel_end.
  - rewrite qsort_reprs_pure. entailer_with ltac:(lia || int_auto).
  - apply_sepcon_adjoint. elim_emp.
    Intros result sorted_rows. Exists result sorted_rows.
    rewrite qsort_reprs_pure. entailer_with ltac:(lia || int_auto).
Qed.
