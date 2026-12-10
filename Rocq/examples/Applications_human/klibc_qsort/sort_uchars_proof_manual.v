From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import
  qsort_lib sort_uchars_lib sort_uchars_goal.
Import naive_C_Rules.
Local Open Scope sac.

Lemma cmp_uchar_refines_qsort_cmp_spec base count :
  FnPtrSpec.cmp_uchar.default |--
  qsort_cmp_spec qsort_byte_repr Z.le base count 1 (&("cmp_uchar")).
Proof.
  unfold FnPtrSpec.cmp_uchar.default, Specs.cmp_uchar.default, qsort_cmp_spec.
  simpl.
  apply func_ptr_spec_mono. intro F.
  Intros_r a b.
  Exists_l a b.
  apply HoareFun_conseq; simpl.
  - intros [p q]. rewrite !byte_element_at. entailer_with ltac:(lia || int_auto).
  - intros [p q] r. rewrite !byte_element_at. entailer_with ltac:(lia || int_auto).
    unfold qsort_comparison. lia.
Qed.

Lemma byte_order_total_preorder : qsort_total_preorder Z.le.
Proof. unfold qsort_total_preorder; split; intros; lia. Qed.

Lemma proof_of_sort_uchars_partial_solve_wit_2_pure :
  sort_uchars_partial_solve_wit_2_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply _derivable1_andp_intros.
  - entailer_with ltac:(exact byte_order_total_preorder).
  - transitivity FnPtrSpec.cmp_uchar.default.
    + entailer_with ltac:(lia || int_auto).
    + apply cmp_uchar_refines_qsort_cmp_spec.
Qed.

Lemma proof_of_sort_uchars_which_implies_wit_1 : sort_uchars_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (UCharArray.full_Zlength base count values). Intros. subst count.
  rewrite uchar_array_rows. Intros rows.
  Exists rows. entailer_with ltac:(lia || int_auto).
Qed.

Lemma proof_of_sort_uchars_which_implies_wit_2 : sort_uchars_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (qsort_reprs_count qsort_byte_repr base count 1 result sorted_rows).
  Intros. subst count.
  rewrite uchar_array_rows. Exists sorted_rows. entailer_with ltac:(lia || int_auto).
Qed.

From SimpleC.EE.Applications_human.klibc_qsort Require qsort_proof_manual.

Lemma proof_of_qsort_default_entail_pure_bytes : qsort_default_entail_pure_bytes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  etransitivity; [|apply qsort_proof_manual.proof_of_qsort_default_entail_pure_bytes].
  entailer_with ltac:(lia || int_auto).
Qed.
