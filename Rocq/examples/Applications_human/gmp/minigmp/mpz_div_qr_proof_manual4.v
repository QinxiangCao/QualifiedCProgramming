From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.


Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_div_qr_proof_manual1.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_div_qr_proof_manual2.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_div_qr_proof_manual3.

From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_c_program.

(* Proof stage 4. *)
Set Default Goal Selector "!".

Lemma proof_of_mpz_div_qr_return_wit_6_nonalias_done_split_goal_1 : mpz_div_qr_return_wit_6_nonalias_done_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpz_div_qr_ret_ok in *.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_6_nonalias_done : mpz_div_qr_return_wit_6_nonalias_done.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_mpz_div_qr_return_wit_6_nonalias_done_split_goal_1
    mode0 zn zd qout rout rn PreH1 PreH2 PreH3).
Qed.

Lemma proof_of_mpz_div_qr_return_wit_4_r_eq_n_done_split_goal_1 : mpz_div_qr_return_wit_4_r_eq_n_done_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpz_div_qr_ret_ok in *.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_4_r_eq_n_done : mpz_div_qr_return_wit_4_r_eq_n_done.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_mpz_div_qr_return_wit_4_r_eq_n_done_split_goal_1
    r0 n0 mode0 zn zd qout rout rn PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_mpz_div_qr_return_wit_2_r_eq_n_read0_done_split_goal_1 : mpz_div_qr_return_wit_2_r_eq_n_read0_done_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpz_div_qr_ret_ok in *.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_2_r_eq_n_read0_done : mpz_div_qr_return_wit_2_r_eq_n_read0_done.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_mpz_div_qr_return_wit_2_r_eq_n_read0_done_split_goal_1
    r0 n0 mode0 zn zd qout rout rn PreH1 PreH2 PreH3 PreH4 PreH5).
Qed.

Lemma proof_of_mpz_div_qr_return_wit_7_nonalias : mpz_div_qr_return_wit_7_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  assert (Hzn_nz : zn <> 0).
  { assert (0 < Zabs zn).
    { eapply is_compact_Z_size_pos_value_pos; eauto; lia. }
    lia. }
  assert (Habs_lt : Zabs zn < Zabs zd).
  { eapply is_compact_Z_size_lt_value_lt; eauto; lia. }
  assert (Hmath : mpz_div_qr_math mode0 zn zd 0 zn).
  { eapply (mpz_div_qr_math_small_remainder
      mode0 zn zd size size_2).
    - unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
    - unfold mpz_div_qr_small_q0_case, GMP_DIV_TRUNC; lia.
    - exact Hzn_nz.
    - assumption.
    - assumption.
    - assumption.
    - exact Habs_lt. }
  sep_apply (store_Z_from_fields d0 ptr size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_2 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  sep_apply (store_Z_to_optional_store_Z_nonzero r0 zn
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold mpz_div_qr_ret_ok; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_8_r_eq_n : mpz_div_qr_return_wit_8_r_eq_n.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  assert (Hzn_nz : zn <> 0).
  { assert (0 < Zabs zn).
    { eapply is_compact_Z_size_pos_value_pos; eauto; lia. }
    lia. }
  assert (Habs_lt : Zabs zn < Zabs zd).
  { eapply is_compact_Z_size_lt_value_lt; eauto; lia. }
  assert (Hmath : mpz_div_qr_math mode0 zn zd 0 zn).
  { eapply (mpz_div_qr_math_small_remainder
      mode0 zn zd size size_2).
    - unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
    - unfold mpz_div_qr_small_q0_case, GMP_DIV_TRUNC; lia.
    - exact Hzn_nz.
    - assumption.
    - assumption.
    - assumption.
    - exact Habs_lt. }
  sep_apply (store_Z_from_fields d0 ptr size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_2 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold mpz_div_qr_ret_ok; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_9_r_eq_n_read0 : mpz_div_qr_return_wit_9_r_eq_n_read0.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  assert (Hzn_nz : zn <> 0).
  { assert (0 < Zabs zn).
    { eapply is_compact_Z_size_pos_value_pos; eauto; lia. }
    lia. }
  assert (Habs_lt : Zabs zn < Zabs zd).
  { eapply is_compact_Z_size_lt_value_lt; eauto; lia. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn
      zd 0 zn).
  { eapply (mpz_div_qr_math_small_remainder
      mode0 zn zd size size_2).
    - unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
    - unfold mpz_div_qr_small_q0_case, GMP_DIV_TRUNC; lia.
    - exact Hzn_nz.
    - assumption.
    - assumption.
    - assumption.
    - exact Habs_lt. }
  sep_apply (store_Z_to_store_Z_read0_nonzero
    n0 zn Hzn_nz).
  sep_apply (store_Z_from_fields d0 ptr size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_2 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold mpz_div_qr_ret_ok; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_10_nonalias : mpz_div_qr_return_wit_10_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr
    (Zabs zn) (Zabs size) ltac:(lia)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zd) (Zabs size_2)).
  Intros.
  sep_apply (store_Z_from_fields n0 ptr size cap zn
    ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_3 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - sep_apply_right (emp_to_optional_store_Z_null r0
      zn ltac:(unfold NULL in *; lia)).
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_div_qr_math; left.
      unfold mpz_div_qr_math_trunc, GMP_DIV_TRUNC.
      repeat split; try lia; try ring.
      * eapply is_compact_Z_size_lt_value_lt; eauto; lia.
      * right; apply same_sign_refl.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_11_nonalias : mpz_div_qr_return_wit_11_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  assert (Hzn_nz : zn <> 0).
  { assert (0 < Zabs zn).
    { eapply is_compact_Z_size_pos_value_pos; eauto; lia. }
    lia. }
  assert (Habs_lt : Zabs zn < Zabs zd).
  { eapply is_compact_Z_size_lt_value_lt; eauto; lia. }
  assert (Hmath : mpz_div_qr_math mode0 zn zd 0 zn).
  { eapply (mpz_div_qr_math_small_remainder
      mode0 zn zd size size_2).
    - unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
    - unfold mpz_div_qr_small_q0_case, GMP_DIV_TRUNC; lia.
    - exact Hzn_nz.
    - assumption.
    - assumption.
    - assumption.
    - exact Habs_lt. }
  sep_apply (store_Z_from_fields d0 ptr size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (optional_store_Z_null_change q0 old_q 0
    ltac:(unfold NULL in *; lia)).
  sep_apply (store_Z_to_optional_store_Z_nonzero r0 zn
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold mpz_div_qr_ret_ok; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_12_r_eq_n : mpz_div_qr_return_wit_12_r_eq_n.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  assert (Hzn_nz : zn <> 0).
  { assert (0 < Zabs zn).
    { eapply is_compact_Z_size_pos_value_pos; eauto; lia. }
    lia. }
  assert (Habs_lt : Zabs zn < Zabs zd).
  { eapply is_compact_Z_size_lt_value_lt; eauto; lia. }
  assert (Hmath : mpz_div_qr_math mode0 zn zd 0 zn).
  { eapply (mpz_div_qr_math_small_remainder
      mode0 zn zd size size_2).
    - unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
    - unfold mpz_div_qr_small_q0_case, GMP_DIV_TRUNC; lia.
    - exact Hzn_nz.
    - assumption.
    - assumption.
    - assumption.
    - exact Habs_lt. }
  sep_apply (store_Z_from_fields d0 ptr size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (optional_store_Z_null_change q0 old_q 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold mpz_div_qr_ret_ok; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_13_r_eq_n_read0 : mpz_div_qr_return_wit_13_r_eq_n_read0.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  assert (Hzn_nz : zn <> 0).
  { assert (0 < Zabs zn).
    { eapply is_compact_Z_size_pos_value_pos; eauto; lia. }
    lia. }
  assert (Habs_lt : Zabs zn < Zabs zd).
  { eapply is_compact_Z_size_lt_value_lt; eauto; lia. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn
      zd 0 zn).
  { eapply (mpz_div_qr_math_small_remainder
      mode0 zn zd size size_2).
    - unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
    - unfold mpz_div_qr_small_q0_case, GMP_DIV_TRUNC; lia.
    - exact Hzn_nz.
    - assumption.
    - assumption.
    - assumption.
    - exact Habs_lt. }
  sep_apply (store_Z_to_store_Z_read0_nonzero
    n0 zn Hzn_nz).
  sep_apply (store_Z_from_fields d0 ptr size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (optional_store_Z_null_change q0
    old_q 0 ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold mpz_div_qr_ret_ok; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_14_nonalias : mpz_div_qr_return_wit_14_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 zn.
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr
    (Zabs zn) (Zabs size) ltac:(lia)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zd) (Zabs size_2)).
  Intros.
  sep_apply (store_Z_from_fields n0 ptr size cap zn
    ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (optional_store_Z_null_change q0 old_q 0
    ltac:(unfold NULL in *; lia)).
  sep_apply (optional_store_Z_null_change r0 old_r
    zn ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_div_qr_math; left.
      unfold mpz_div_qr_math_trunc, GMP_DIV_TRUNC.
      repeat split; try lia; try ring.
      * eapply is_compact_Z_size_lt_value_lt; eauto; lia.
      * right; apply same_sign_refl.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_15_nonalias : mpz_div_qr_return_wit_15_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 0.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  assert (Hzn0 : zn = 0).
  {
    pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos
      (Zabs zn) (Zabs size) H) as [_ Hcases].
    destruct Hcases as [[Hsize Hz] | [Hsize _]].
    - lia.
    - lia.
  }
  subst zn.
  sep_apply (store_Z_from_fields n0 ptr size cap 0
    ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_3 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields r0 ptr_4 size_4 cap_4
    old_r ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  sep_apply (store_Z_to_optional_store_Z_nonzero r0 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + eapply mpz_div_qr_math_zero_all_modes.
      * unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
      * assumption.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_16_r_eq_n : mpz_div_qr_return_wit_16_r_eq_n.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 0.
  subst r0.
  subst size.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs zn)).
  Intros.
  assert (Hzn0 : zn = 0) by lia.
  subst zn.
  change (Zabs 0) with 0.
  sep_apply (store_Z_from_zero_fields n0 ptr cap ltac:(lia)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_3 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + eapply mpz_div_qr_math_zero_all_modes.
      * unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
      * assumption.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_17_r_eq_n_read0 : mpz_div_qr_return_wit_17_r_eq_n_read0.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos
    (Zabs zn) (Zabs size) PreH4) as [_ Hcases].
  destruct Hcases as [[Hsize Hzn] | [Hsize _]].
  - exfalso; lia.
  - exfalso; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_18_nonalias : mpz_div_qr_return_wit_18_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 0.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  assert (Hzn0 : zn = 0).
  {
    pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos
      (Zabs zn) (Zabs size) H) as [_ Hcases].
    destruct Hcases as [[Hsize Hz] | [Hsize _]].
    - lia.
    - lia.
  }
  subst zn.
  sep_apply (store_Z_from_fields n0 ptr size cap 0
    ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields r0 ptr_3 size_3 cap_3
    old_r ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero r0 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - sep_apply_right (emp_to_optional_store_Z_null q0 0
      ltac:(unfold NULL in *; lia)).
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + eapply mpz_div_qr_math_zero_all_modes.
      * unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
      * assumption.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_19_r_eq_n : mpz_div_qr_return_wit_19_r_eq_n.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 0.
  subst r0.
  subst size.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs zn)).
  Intros.
  assert (Hzn0 : zn = 0) by lia.
  subst zn.
  change (Zabs 0) with 0.
  sep_apply (store_Z_from_zero_fields n0 ptr cap ltac:(lia)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  split_pure_spatial.
  - sep_apply_right (emp_to_optional_store_Z_null q0 0
      ltac:(unfold NULL in *; lia)).
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + eapply mpz_div_qr_math_zero_all_modes.
      * unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
      * assumption.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_20_r_eq_n_read0 : mpz_div_qr_return_wit_20_r_eq_n_read0.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos
    (Zabs zn) (Zabs size) PreH2) as [_ Hcases].
  destruct Hcases as [[Hsize Hzn] | [Hsize _]].
  - exfalso; lia.
  - exfalso; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_21_nonalias : mpz_div_qr_return_wit_21_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 0.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  assert (Hzn0 : zn = 0).
  {
    pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos
      (Zabs zn) (Zabs size) H) as [_ Hcases].
    destruct Hcases as [[Hsize Hz] | [Hsize _]].
    - lia.
    - lia.
  }
  subst zn.
  sep_apply (store_Z_from_fields n0 ptr size cap 0
    ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_zero_from_fields q0 ptr_3 size_3 cap_3
    old_q ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_to_optional_store_Z_nonzero q0 0
    ltac:(unfold NULL in *; lia)).
  sep_apply (optional_store_Z_null_change r0 old_r 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + eapply mpz_div_qr_math_zero_all_modes.
      * unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
      * assumption.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_return_wit_22_nonalias : mpz_div_qr_return_wit_22_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists 0 0.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  assert (Hzn0 : zn = 0).
  {
    pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos
      (Zabs zn) (Zabs size) H) as [_ Hcases].
    destruct Hcases as [[Hsize Hz] | [Hsize _]].
    - lia.
    - lia.
  }
  subst zn.
  sep_apply (store_Z_from_fields n0 ptr size cap 0
    ltac:(assumption) ltac:(assumption)).
  sep_apply (store_Z_from_fields d0 ptr_2 size_2 cap_2
    zd ltac:(assumption) ltac:(assumption)).
  sep_apply (optional_store_Z_null_change q0 old_q 0
    ltac:(unfold NULL in *; lia)).
  sep_apply (optional_store_Z_null_change r0 old_r 0
    ltac:(unfold NULL in *; lia)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + eapply mpz_div_qr_math_zero_all_modes.
      * unfold valid_mpz_div_round_mode, GMP_DIV_TRUNC; lia.
      * assumption.
    + unfold mpz_div_qr_ret_ok; split; lia.
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_16_nonalias_pure_split_goal_1 : mpz_div_qr_partial_solve_wit_16_nonalias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_16_nonalias_pure : mpz_div_qr_partial_solve_wit_16_nonalias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_mpz_div_qr_partial_solve_wit_16_nonalias_pure_split_goal_1
      q0 r0 n0 d0 mode0 old_q old_r zn zd ptr size cap ptr_2 size_2 cap_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_17_r_eq_n_pure_split_goal_1 : mpz_div_qr_partial_solve_wit_17_r_eq_n_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_17_r_eq_n_pure : mpz_div_qr_partial_solve_wit_17_r_eq_n_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_mpz_div_qr_partial_solve_wit_17_r_eq_n_pure_split_goal_1
      q0 r0 n0 d0 mode0 old_q zn zd ptr size cap ptr_2 size_2 cap_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
      PreH20 PreH21).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_18_r_eq_n_read0_pure_split_goal_1 : mpz_div_qr_partial_solve_wit_18_r_eq_n_read0_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_18_r_eq_n_read0_pure : mpz_div_qr_partial_solve_wit_18_r_eq_n_read0_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_mpz_div_qr_partial_solve_wit_18_r_eq_n_read0_pure_split_goal_1
      q0 r0 n0 d0 mode0 old_q zn zd ptr size cap ptr_2 size_2 cap_2
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
      PreH20 PreH21 PreH22).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_19_nonalias_pure_split_goal_1 : mpz_div_qr_partial_solve_wit_19_nonalias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_19_nonalias_pure : mpz_div_qr_partial_solve_wit_19_nonalias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_mpz_div_qr_partial_solve_wit_19_nonalias_pure_split_goal_1
      q0 r0 n0 d0 mode0 old_q old_r zn zd ptr size cap ptr_2 size_2 cap_2
      retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
      PreH21 PreH22).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_20_r_eq_n_pure_split_goal_1 : mpz_div_qr_partial_solve_wit_20_r_eq_n_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_20_r_eq_n_pure : mpz_div_qr_partial_solve_wit_20_r_eq_n_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_mpz_div_qr_partial_solve_wit_20_r_eq_n_pure_split_goal_1
      q0 r0 n0 d0 mode0 old_q zn zd ptr size cap ptr_2 size_2 cap_2 retval
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
      PreH21 PreH22 PreH23 PreH24).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_21_r_eq_n_read0_pure_split_goal_1 : mpz_div_qr_partial_solve_wit_21_r_eq_n_read0_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_partial_solve_wit_21_r_eq_n_read0_pure : mpz_div_qr_partial_solve_wit_21_r_eq_n_read0_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_mpz_div_qr_partial_solve_wit_21_r_eq_n_read0_pure_split_goal_1
      q0 r0 n0 d0 mode0 old_q zn zd ptr size cap ptr_2 size_2 cap_2 retval
      PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
      PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
      PreH21 PreH22 PreH23 PreH24 PreH25).
Qed.
