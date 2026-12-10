From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import
  qsort_lib qsort_int_lib qsort_int_goal qsort_int_proof_auto.
From SimpleC.EE.Applications_human.klibc_qsort Require qsort_proof_manual.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Lemma proof_of_cmp_int_return_wit_1 : cmp_int_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cmp_int_return_wit_2 : cmp_int_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_cmp_int_return_wit_3 : cmp_int_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_sort_ints_partial_solve_wit_1_pure :
  sort_ints_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [apply derivable1_andp_elim2|].
  prop_apply_p (IntArray.full_Zlength base count values). Intros. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_median_of_three_partial_solve_wit_1_pure :
  median_of_three_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [apply derivable1_andp_elim2|].
  prop_apply_p (IntArray.full_Zlength base 3 values). Intros. entailer_with ltac:(lia || int_auto).
Qed.

Local Lemma int_sign_correct a b :
  qsort_comparison Z.le a b (Z.sgn (a - b)).
Proof.
  unfold qsort_comparison. pose proof (Z.sgn_spec (a - b)). lia.
Qed.

Local Lemma cmp_int_refines_qsort_cmp_spec base count :
  int_array_aligned base count ->
  FnPtrSpec.cmp_int.default |--
  qsort_cmp_spec (qsort_pure_repr int_repr) Z.le base count 4 (&("cmp_int")).
Proof.
  intros Halign.
  unfold FnPtrSpec.cmp_int.default, Specs.cmp_int.default, qsort_cmp_spec.
  apply func_ptr_spec_mono. intro F.
  unfold derivable1, allp.
  intros st H a b. specialize (H a b).
  unshelve eapply (HoareFun_conseq _ _ _ _ _ _ _ F st H).
  - intros [p q]. rewrite !int_element.
    entailer_with ltac:(eauto using int_slot_aligned).
  - intros [p q] r. rewrite !int_element.
    entailer_with ltac:(lia || int_auto). subst r. apply int_sign_correct.
Qed.

Lemma proof_of_qsort_pure_bytes_entail_int_ascending :
  qsort_pure_bytes_entail_int_ascending.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size compar. change (sizeof(INT)) with 4.
  assert (Hcount : nmemb = Zlength original) by assumption.
  assert (Hextent : nmemb * 4 <= 18446744073709551615).
  { change (nmemb <= 1844674407370955161) in H1. lia. }
  transitivity (“ int_array_aligned base nmemb ” &&
    (IntArray.full base nmemb original && FnPtrSpec.cmp_int.default)).
  { apply _derivable1_andp_intros; [|reflexivity].
    etransitivity; [apply derivable1_andp_elim1|apply int_array_base_aligned]. }
  Intros.
  assert (Halign : int_array_aligned base nmemb) by assumption.
  transitivity ((EX rows : list (list Z),
    “ Forall2 int_repr rows original ” && UCharArray2.full base nmemb 4 rows) &&
    FnPtrSpec.cmp_int.default).
  { apply _derivable1_andp_intros.
    - etransitivity; [apply derivable1_andp_elim1|].
      apply (proj1 (int_array_bytes base nmemb original Hcount Halign)).
    - apply derivable1_andp_elim2. }
  Intros rows.
  Exists Z int_repr Z.le original rows.
  apply sepcon_cancel_end.
  - apply _derivable1_andp_intros.
    + entailer_with ltac:(lia || int_auto). unfold qsort_total_preorder. split; intros; lia.
    + etransitivity; [apply derivable1_andp_elim2|].
      now apply cmp_int_refines_qsort_cmp_spec.
  - apply_sepcon_adjoint. elim_emp.
    Intros result sorted_rows. Exists result.
    assert (Hresult : nmemb = Zlength result).
    { rewrite Hcount, !Zlength_correct.
      f_equal. now apply Permutation_length. }
    entailer_with ltac:(lia || int_auto).
    etransitivity; [|apply (proj2 (int_array_bytes base nmemb result Hresult Halign))].
    Exists sorted_rows. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [|apply qsort_proof_manual.proof_of_qsort_default_entail_pure_bytes].
  entailer_with ltac:(lia || int_auto).
Qed.
