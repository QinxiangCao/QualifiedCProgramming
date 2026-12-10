From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import
  qsort_lib sort_jobs_def sort_jobs_lib sort_jobs_goal.
From SimpleC.EE.Applications_human.klibc_qsort Require qsort_proof_manual.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Lemma compare_job_correct a b :
  qsort_comparison job_le a b (compare_job a b).
Proof.
  unfold compare_job, qsort_comparison, job_le.
  destruct (Z.ltb_spec (Job_priority a) (Job_priority b)).
  - right; right; lia.
  - destruct (Z.ltb_spec (Job_priority b) (Job_priority a)).
    + left; lia.
    + right; left; lia.
Qed.

Lemma job_order_total_preorder : qsort_total_preorder job_le.
Proof. unfold qsort_total_preorder, job_le; split; intros; lia. Qed.

Lemma cmp_job_priority_refines_qsort_cmp_spec base count :
  job_layout -> job_array_aligned base count ->
  FnPtrSpec.cmp_job_priority.default |--
  qsort_cmp_spec (qsort_pure_repr job_repr) job_le base count 8 (&("cmp_job_priority")).
Proof.
  intros Hlayout Halign.
  unfold FnPtrSpec.cmp_job_priority.default,
    Specs.cmp_job_priority.default, qsort_cmp_spec.
  apply func_ptr_spec_mono. intro F.
  unfold derivable1, allp.
  intros st H a b.
  specialize (H a b).
  unshelve eapply (HoareFun_conseq _ _ _ _ _ _ _ F st H).
  - intros [p q]. rewrite !(job_storage _ _ Hlayout).
    entailer_with ltac:(eauto using job_slot_aligned).
  - intros [p q] r. rewrite !(job_storage _ _ Hlayout).
    entailer_with ltac:(lia || int_auto). subst r. apply compare_job_correct.
Qed.

Local Ltac finish_job_cmp_return :=
  unfold StructPredJob;
  entailer_with ltac:(lia || int_auto); unfold compare_job;
  repeat match goal with
  | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
  end; lia.

Lemma proof_of_cmp_job_priority_return_wit_1 : cmp_job_priority_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  finish_job_cmp_return.
Qed.

Lemma proof_of_cmp_job_priority_return_wit_2 : cmp_job_priority_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  finish_job_cmp_return.
Qed.

Lemma proof_of_cmp_job_priority_return_wit_3 : cmp_job_priority_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  finish_job_cmp_return.
Qed.

Lemma proof_of_qsort_pure_bytes_entail_job_priority_descending :
  qsort_pure_bytes_entail_job_priority_descending.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename nmemb into count.
  subst size compar.
  assert (Hlayout : job_layout) by assumption.
  assert (Hextent : count * 8 <= 18446744073709551615).
  { change (count <= 1844674407370955161) in H1. lia. }
  transitivity ((EX rows : list (list Z),
      “ job_array_aligned base count ” &&
      “ Forall2 job_repr rows original ” && UCharArray2.full base count 8 rows) &&
    FnPtrSpec.cmp_job_priority.default).
  { apply _derivable1_andp_intros.
    - etransitivity; [apply derivable1_andp_elim1|now apply job_array_to_bytes].
    - apply derivable1_andp_elim2. }
  Intros rows.
  assert (Halign : job_array_aligned base count) by assumption.
  Exists RecordJob job_repr job_le original rows.
  apply sepcon_cancel_end.
  - apply _derivable1_andp_intros.
    + entailer_with ltac:(apply job_order_total_preorder || lia).
    + transitivity FnPtrSpec.cmp_job_priority.default.
      * entailer_with ltac:(lia || int_auto).
      * now apply cmp_job_priority_refines_qsort_cmp_spec.
  - apply_sepcon_adjoint. elim_emp.
    Intros result sorted_rows. Exists result.
    assert (Hresult : count = Zlength result).
    { rewrite H0, !Zlength_correct. f_equal. now apply Permutation_length. }
    entailer_with ltac:(lia || int_auto).
    etransitivity; [|now apply (job_array_from_bytes base count result)].
    Exists sorted_rows. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [|apply qsort_proof_manual.proof_of_qsort_default_entail_pure_bytes].
  entailer_with ltac:(lia || int_auto).
Qed.
