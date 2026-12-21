From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_divides_check_goal.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_divides_check_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.mpz_gcd_divides_check_lib.
Local Open Scope sac.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_1 : mpz_gcd_divides_check_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_2 : mpz_gcd_divides_check_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_3 : mpz_gcd_divides_check_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  change (Zabs 0) with 0.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs (Zgcd A B))).
  Intros_p Hgabs.
  assert (Hg : Zgcd A B = 0) by lia.
  destruct (gcd_zero_inputs__zero_and_guards A B Hg) as [HA HB].
  destruct (Z.eq_dec size_2 0) as [Hs | Hs].
  - dump_pre_spatial. exact Hs.
  - assert (Hpos : Zabs size_2 > 0) by lia.
    prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_2 (Zabs A) (Zabs size_2) Hpos).
    Intros_p HApos.
    dump_pre_spatial. subst A. change (Zabs 0) with 0 in HApos. lia.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_4 : mpz_gcd_divides_check_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  change (Zabs 0) with 0.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs (Zgcd A B))).
  Intros_p Hgabs.
  assert (Hg : Zgcd A B = 0) by lia.
  destruct (gcd_zero_inputs__zero_and_guards A B Hg) as [HA HB].
  destruct (Z.eq_dec size_3 0) as [Hs | Hs].
  - dump_pre_spatial. exact Hs.
  - assert (Hpos : Zabs size_3 > 0) by lia.
    prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_3 (Zabs B) (Zabs size_3) Hpos).
    Intros_p HBpos.
    dump_pre_spatial. subst B. change (Zabs 0) with 0 in HBpos. lia.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_spatial : mpz_gcd_divides_check_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  change (Zabs 0) with 0.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs (Zgcd A B))).
  Intros_p Hgabs.
  assert (Hg : Zgcd A B = 0) by lia.
  destruct (gcd_zero_inputs__zero_and_guards A B Hg) as [HA HB].
  destruct (Z.eq_dec size_2 0) as [Hs2 | Hs2].
  2: {
    assert (Hpos : Zabs size_2 > 0) by lia.
    prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_2 (Zabs A) (Zabs size_2) Hpos).
    Intros_p HApos. subst A. change (Zabs 0) with 0 in HApos. exfalso; lia.
  }
  destruct (Z.eq_dec size_3 0) as [Hs3 | Hs3].
  2: {
    assert (Hpos : Zabs size_3 > 0) by lia.
    prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_3 (Zabs B) (Zabs size_3) Hpos).
    Intros_p HBpos. subst B. change (Zabs 0) with 0 in HBpos. exfalso; lia.
  }
  subst A B size_2 size_3.
  change (Zabs 0) with 0.
  cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_1 : mpz_gcd_divides_check_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_1 : mpz_gcd_divides_check_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_2 : mpz_gcd_divides_check_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_3 : mpz_gcd_divides_check_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + 0) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_4 : mpz_gcd_divides_check_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + 0) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_spatial : mpz_gcd_divides_check_entail_wit_2_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + 0) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  rewrite Hrv, Hrv2, Hsize_2, Hsize_3. cbn. cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_1 : mpz_gcd_divides_check_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_spatial.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_1 : mpz_gcd_divides_check_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_2 : mpz_gcd_divides_check_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_3 : mpz_gcd_divides_check_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + 0) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_4 : mpz_gcd_divides_check_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + 0) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_spatial : mpz_gcd_divides_check_entail_wit_2_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + 0) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  rewrite Hrv, Hrv2, Hsize_2, Hsize_3. cbn. cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_2 : mpz_gcd_divides_check_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_spatial.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_2_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_1 : mpz_gcd_divides_check_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_2 : mpz_gcd_divides_check_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_3 : mpz_gcd_divides_check_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + rv) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_4 : mpz_gcd_divides_check_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + rv) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_spatial : mpz_gcd_divides_check_entail_wit_2_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + rv) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  rewrite Hrv, Hrv2, Hsize_2, Hsize_3. cbn. cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_3 : mpz_gcd_divides_check_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_spatial.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_3_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_1 : mpz_gcd_divides_check_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_2 : mpz_gcd_divides_check_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_3 : mpz_gcd_divides_check_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + rv) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_4 : mpz_gcd_divides_check_entail_wit_2_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + rv) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  dump_pre_spatial. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_spatial : mpz_gcd_divides_check_entail_wit_2_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrv : rv = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_l | exact PreH10 | exact PreH11]. }
  assert (Hg : Zgcd (qv * Zgcd A B + rv) B = Zgcd A B).
  { f_equal. lia. }
  rewrite Hg in PreH5, PreH6, PreH7 |- *.
  assert (Hrv2 : rv_2 = 0).
  { eapply divisible_small_remainder__remainders;
      [apply Z.gcd_divide_r | exact PreH6 | exact PreH7]. }
  destruct (Z.eq_dec size_2 0) as [Hsize_2 | Hsize_2].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr (Zabs rv_2) (Zabs size_2) ltac:(pose proof (proj2 (Z.abs_pos size_2) Hsize_2); lia)).
       Intros_p Hpositive. exfalso. subst rv_2. cbn in Hpositive. lia. }
  destruct (Z.eq_dec size_3 0) as [Hsize_3 | Hsize_3].
  2: { prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos
          ptr_2 (Zabs rv) (Zabs size_3) ltac:(pose proof (proj2 (Z.abs_pos size_3) Hsize_3); lia)).
       Intros_p Hpositive. exfalso. subst rv. cbn in Hpositive. lia. }
  rewrite Hrv, Hrv2, Hsize_2, Hsize_3. cbn. cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_2_4 : mpz_gcd_divides_check_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_spatial.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_3.
  - Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_2_4_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_1 : mpz_gcd_divides_check_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(simpl; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_2 : mpz_gcd_divides_check_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold same_sign; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_3 : mpz_gcd_divides_check_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(simpl; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_4 : mpz_gcd_divides_check_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(unfold same_sign; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_spatial : mpz_gcd_divides_check_entail_wit_3_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. cbn [Z.abs]. cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_1 : mpz_gcd_divides_check_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_spatial.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_1.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_2.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_3.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_1_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_1 : mpz_gcd_divides_check_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(simpl; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_2 : mpz_gcd_divides_check_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold same_sign; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_3 : mpz_gcd_divides_check_entail_wit_3_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(simpl; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_4 : mpz_gcd_divides_check_entail_wit_3_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(unfold same_sign; lia).
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_spatial : mpz_gcd_divides_check_entail_wit_3_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst. cbn [Z.abs]. cancel.
Qed.

Lemma proof_of_mpz_gcd_divides_check_entail_wit_3_2 : mpz_gcd_divides_check_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_spatial.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_1.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_2.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_3.
  Goal_apply proof_of_mpz_gcd_divides_check_entail_wit_3_2_split_goal_4.
Qed.

Lemma proof_of_mpz_gcd_divides_check_return_wit_1_split_goal_1 : mpz_gcd_divides_check_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.gcd_divide_r.
Qed.

Lemma proof_of_mpz_gcd_divides_check_return_wit_1_split_goal_2 : mpz_gcd_divides_check_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.gcd_divide_l.
Qed.

Lemma proof_of_mpz_gcd_divides_check_return_wit_1 : mpz_gcd_divides_check_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_divides_check_return_wit_1_split_goal_1.
  Goal_apply proof_of_mpz_gcd_divides_check_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_mpz_gcd_divides_check_partial_solve_wit_11_pure_split_goal_1 : mpz_gcd_divides_check_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : Zabs size > 0) by lia.
  prop_apply_p (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr (Zabs (Zgcd A B)) (Zabs size) Hpos).
  Intros_p Hgpos.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_mpz_gcd_divides_check_partial_solve_wit_11_pure : mpz_gcd_divides_check_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_divides_check_partial_solve_wit_11_pure_split_goal_1.
Qed.

(* The current goal no longer emits a separate pure obligation.
Lemma proof_of_mpz_gcd_divides_check_partial_solve_wit_12_pure_split_goal_1 : mpz_gcd_divides_check_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Heq : qv * Zgcd A B + 0 = A) by lia.
  rewrite Heq. assumption.
Qed.

Lemma proof_of_mpz_gcd_divides_check_partial_solve_wit_12_pure : mpz_gcd_divides_check_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_divides_check_partial_solve_wit_12_pure_split_goal_1.
Qed.
*)

Lemma verified_mpz_gcd_divides_check_partial_solve_wit_12 : mpz_gcd_divides_check_partial_solve_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : qv * Zgcd A B + 0 = A) by lia.
  rewrite Heq.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; lia.
Qed.
