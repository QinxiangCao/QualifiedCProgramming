From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import di_goal di_lib.
Import naive_C_Rules.
Local Open Scope sac.
#[local] Existing Instance di_c_program.ProgramCEnv.

(* The three paths of mpz_cmp distinguish less, equal, and greater. *)
Lemma proof_of_check_mpz_div_identity_return_wit_1 : check_mpz_div_identity_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (proj2 (Z.eqb_neq A (B * Q + R_2)) ltac:(lia)).
  split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_check_mpz_div_identity_return_wit_2 : check_mpz_div_identity_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2, Z.eqb_refl.
  split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
Qed.

Lemma proof_of_check_mpz_div_identity_return_wit_3 : check_mpz_div_identity_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (proj2 (Z.eqb_neq A (B * Q + R_2)) ltac:(lia)).
  split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
Qed.

Local Lemma null_optional_emp : forall z, optional_store_Z 0 z |-- emp.
Proof.
  intros. unfold optional_store_Z. Split.
  - Intros_p Hnull. cancel.
  - Intros_p Hnonnull. exfalso. apply Hnonnull. reflexivity.
Qed.

(* Both independent division results have the unique truncating quotient.
   The two paths below come from the zero-or-same-sign remainder contract. *)
Lemma proof_of_test_mpz_div_identity_return_wit_1 : test_mpz_div_identity_return_wit_1.
Proof.
  right; intros.
  destruct (di_mpz_trunc_values A B qv rv PreH6) as [Hq _].
  destruct (di_trunc_values A B qv_2 rv_2 PreH3 PreH4 ltac:(auto)) as [Hq2 _].
  assert (Heq : qv_2 * B + 0 = B * qv + 0) by nia.
  rewrite Heq, Z.eqb_refl in PreH1.
  sep_apply (null_optional_emp rv).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [apply Z.quot_rem; assumption | exact PreH1].
Qed.

Lemma proof_of_test_mpz_div_identity_return_wit_2 : test_mpz_div_identity_return_wit_2.
Proof.
  right; intros.
  destruct (di_mpz_trunc_values A B qv rv PreH6) as [Hq _].
  destruct (di_trunc_values A B qv_2 rv_2 PreH3 PreH4 ltac:(auto)) as [Hq2 _].
  assert (Heq : qv_2 * B + rv_2 = B * qv + rv_2) by nia.
  rewrite Heq, Z.eqb_refl in PreH1.
  sep_apply (null_optional_emp rv).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [apply Z.quot_rem; assumption | exact PreH1].
Qed.

Lemma proof_of_test_mpz_div_identity_which_implies_wit_1 : test_mpz_div_identity_which_implies_wit_1.
Proof.
  left. unfold optional_store_Z. Left.
  split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
Qed.
