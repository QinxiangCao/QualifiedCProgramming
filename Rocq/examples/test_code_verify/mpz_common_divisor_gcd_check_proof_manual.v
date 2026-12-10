From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import mpz_common_divisor_gcd_check_goal.
From SimpleC.EE.test_code_verify Require Import mpz_common_divisor_gcd_check_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.mpz_common_divisor_gcd_check_lib.
Local Open Scope sac.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_1 : mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_2 : mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. exists qv; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_3 : mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rv.
  rewrite Z.abs_0.
  destruct (Z.eq_dec size_2 0) as [Hs|Hs].
  - dump_pre_spatial. exact Hs.
  - prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr 0 (Z.abs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hs); lia)).
    Intros_p Hpos. exfalso; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_spatial : mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rv.
  rewrite Z.abs_0.
  destruct (Z.eq_dec size_2 0) as [Hs|Hs].
  - subst size_2. rewrite Z.abs_0. cancel.
  - prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr 0 (Z.abs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hs); lia)).
    Intros_p Hpos. exfalso; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1 : mpz_common_divisor_gcd_check_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_spatial.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_1.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_2.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_3.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_1 : mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_2 : mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. rewrite <- PreH4. apply Z.gcd_greatest; assumption.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_3 : mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hr : rv = 0).
  { eapply divisible_small_remainder__remainders; [exact PreH3| |exact PreH4|exact PreH5].
    apply Z.gcd_greatest; assumption. }
  subst rv.
  rewrite Z.abs_0.
  destruct (Z.eq_dec size_2 0) as [Hs|Hs].
  - dump_pre_spatial. exact Hs.
  - prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr 0 (Z.abs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hs); lia)).
    Intros_p Hpos. exfalso; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_spatial : mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hr : rv = 0).
  { eapply divisible_small_remainder__remainders; [exact PreH3| |exact PreH4|exact PreH5].
    apply Z.gcd_greatest; assumption. }
  subst rv.
  rewrite Z.abs_0.
  destruct (Z.eq_dec size_2 0) as [Hs|Hs].
  - subst size_2. rewrite Z.abs_0. cancel.
  - prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr 0 (Z.abs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hs); lia)).
    Intros_p Hpos. exfalso; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2 : mpz_common_divisor_gcd_check_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_spatial.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_1.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_2.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_3.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_1 : mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_2 : mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. now apply Z.gcd_greatest.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_3 : mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs D)).
  Intros_p HDabs.
  assert (HD : D = 0) by lia.
  subst D.
  destruct PreH7 as [ka HA]. destruct PreH8 as [kb HB].
  assert (HA0 : A = 0) by lia. assert (HB0 : B = 0) by lia.
  rewrite HA0, HB0 in *.
  change (Zgcd 0 0) with 0 in *.
  destruct (Z.eq_dec size_2 0) as [Hs | Hs].
  - dump_pre_spatial. exact Hs.
  - prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_2
      (Zabs 0) (Zabs size_2) ltac:(lia)).
    Intros_p Hpos. dump_pre_spatial. simpl in Hpos. lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_spatial : mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs D)).
  Intros_p HDabs.
  assert (HD : D = 0) by lia.
  subst D.
  destruct PreH7 as [ka HA]. destruct PreH8 as [kb HB].
  assert (HA0 : A = 0) by lia. assert (HB0 : B = 0) by lia.
  rewrite HA0, HB0 in *.
  change (Zgcd 0 0) with 0 in *.
  destruct (Z.eq_dec size_2 0) as [Hs | Hs].
  - subst size_2. replace (Zabs 0) with 0 by reflexivity. cancel.
  - prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_2
      (Zabs 0) (Zabs size_2) ltac:(lia)).
    Intros_p Hpos. simpl in Hpos. exfalso. lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3 : mpz_common_divisor_gcd_check_entail_wit_1_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_spatial.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_1.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_2.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_3.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_2_split_goal_1 : mpz_common_divisor_gcd_check_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; cbn; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_2_split_goal_2 : mpz_common_divisor_gcd_check_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_2_split_goal_spatial : mpz_common_divisor_gcd_check_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst g__mp_size.
  cbn.
  cancel.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_entail_wit_2 : mpz_common_divisor_gcd_check_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_2_split_goal_spatial.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_2_split_goal_1.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5_pure_split_goal_1 : mpz_common_divisor_gcd_check_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr
    (Zabs D) (Zabs size) ltac:(lia)).
  Intros_p Hpos. dump_pre_spatial. lia.
Qed.

Lemma proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5_pure : mpz_common_divisor_gcd_check_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5_pure_split_goal_1.
Qed.

