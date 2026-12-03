From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpz_abs_add_partial_solve_wit_3_non_alias_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_3_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_3_non_alias_pure : mpz_abs_add_partial_solve_wit_3_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_partial_solve_wit_3_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_6_non_alias_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_6_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_6_non_alias_pure : mpz_abs_add_partial_solve_wit_6_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_partial_solve_wit_6_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_12_non_alias_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_12_non_alias_pure_split_goal_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: (dump_pre_spatial; pose proof (Z.abs_nonneg asize); lia).

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_12_non_alias_pure_split_goal_2 : mpz_abs_add_partial_solve_wit_12_non_alias_pure_split_goal_2.
Proof.

  LLM_pre_process ltac:(int_auto).

  prop_apply_p (mpd_store_Z_compact_range UINT_MOD aptr (Zabs n_new) an).

  Intros_p Hrange.

  change Int.max_unsigned with 4294967295 in Hrange.

  change (4294967295 / 4 + 1) with 1073741824 in Hrange.

  dump_pre_spatial. lia.

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_12_non_alias_pure : mpz_abs_add_partial_solve_wit_12_non_alias_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_12_non_alias_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_12_non_alias_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_11_r_eq_a_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_11_r_eq_a_pure_split_goal_1.
Proof.

  LLM_pre_process ltac:(int_auto).

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_11_r_eq_a_pure_split_goal_2 : mpz_abs_add_partial_solve_wit_11_r_eq_a_pure_split_goal_2.
Proof.

  LLM_pre_process ltac:(int_auto).

  prop_apply (mpd_store_Z_compact_range UINT_MOD bptr (Zabs zb) (Zabs bsize)).

  Intros.

  pose proof H as Hb_range.
  change Int.max_unsigned with 4294967295 in Hb_range.
  assert (4294967295 / 4 + 1 = 1073741824) as Hcalc by reflexivity.
  rewrite Hcalc in Hb_range.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_11_r_eq_a_pure : mpz_abs_add_partial_solve_wit_11_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_11_r_eq_a_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_11_r_eq_a_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_13_r_eq_a_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_13_r_eq_a_pure_split_goal_1.
Proof.

  LLM_pre_process ltac:(int_auto).

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_13_r_eq_a_pure_split_goal_2 : mpz_abs_add_partial_solve_wit_13_r_eq_a_pure_split_goal_2.
Proof.

  LLM_pre_process ltac:(int_auto).

  prop_apply (mpd_store_Z_compact_range UINT_MOD rptr (Zabs za) (Zabs rsize)).

  Intros.

  pose proof H as Hr_range.

  change Int.max_unsigned with 4294967295 in Hr_range.

  assert (4294967295 / 4 + 1 = 1073741824) as Hcalc by reflexivity.

  rewrite Hcalc in Hr_range.

  dump_pre_spatial; lia.

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_13_r_eq_a_pure : mpz_abs_add_partial_solve_wit_13_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_13_r_eq_a_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_13_r_eq_a_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_17_non_alias_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_17_non_alias_pure_split_goal_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: try dump_pre_spatial; pose proof (Z.abs_nonneg asize); lia.

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_17_non_alias_pure_split_goal_2 : mpz_abs_add_partial_solve_wit_17_non_alias_pure_split_goal_2.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: try dump_pre_spatial; pose proof (Z.abs_nonneg bsize); lia.

Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_17_non_alias_pure : mpz_abs_add_partial_solve_wit_17_non_alias_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_17_non_alias_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_17_non_alias_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure_split_goal_1.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure_split_goal_2 : mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure_split_goal_2.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure : mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_14_rp_eq_bp_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure_split_goal_1 : mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure_split_goal_1.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure_split_goal_2 : mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure_split_goal_2.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure : mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_partial_solve_wit_16_rp_eq_ap_pure_split_goal_2.
Qed.
