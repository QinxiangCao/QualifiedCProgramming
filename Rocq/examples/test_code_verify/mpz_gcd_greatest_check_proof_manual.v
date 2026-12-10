From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_greatest_check_goal.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_greatest_check_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.mpz_gcd_greatest_check_lib.
Local Open Scope sac.

Lemma proof_of_mpz_gcd_greatest_check_entail_wit_1_1_split_goal_1 : mpz_gcd_greatest_check_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.divide_pos_le.
  - pose proof (Z.gcd_nonneg A B).
    assert (Z.gcd A B <> 0).
    { intro Hz. apply PreH2. now apply (Z.gcd_eq_0_r A B). }
    lia.
  - now apply Z.gcd_greatest.
Qed.

Lemma proof_of_mpz_gcd_greatest_check_entail_wit_1_1 : mpz_gcd_greatest_check_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_greatest_check_entail_wit_1_1_split_goal_1.
Qed.

Lemma proof_of_mpz_gcd_greatest_check_entail_wit_1_2_split_goal_1 : mpz_gcd_greatest_check_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.divide_pos_le.
  - pose proof (Z.gcd_nonneg A B).
    assert (Z.gcd A B <> 0).
    { intro Hz. apply PreH2. now apply (Z.gcd_eq_0_l A B). }
    lia.
  - now apply Z.gcd_greatest.
Qed.

Lemma proof_of_mpz_gcd_greatest_check_entail_wit_1_2 : mpz_gcd_greatest_check_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_greatest_check_entail_wit_1_2_split_goal_1.
Qed.

