From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_c_program.


(* Proof stage 1. *)
Lemma proof_of_mpz_div_qr_safety_wit_51_nonalias_split_goal_1 : mpz_div_qr_safety_wit_51_nonalias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&("nn")) retval).
  Intros.
  assert (Hdn_pos : retval_2 >= 1).
  { subst retval_2.
    pose proof (is_compact_Z_positive_size (Zabs zd) (Zabs size_2)
      PreH9 ltac:(lia)); lia. }
  dump_pre_spatial.
  change Int.max_signed with 2147483647 in H.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_51_nonalias_split_goal_2 : mpz_div_qr_safety_wit_51_nonalias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_51_nonalias : mpz_div_qr_safety_wit_51_nonalias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_51_nonalias_split_goal_1.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_51_nonalias_split_goal_2.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_52_nonalias_split_goal_1 : mpz_div_qr_safety_wit_52_nonalias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&("nn")) retval).
  Intros.
  dump_pre_spatial.
  change Int.max_signed with 2147483647 in H.
  subst retval retval_2.
  pose proof (Z.abs_nonneg size_2).
  lia.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_52_nonalias_split_goal_2 : mpz_div_qr_safety_wit_52_nonalias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_52_nonalias : mpz_div_qr_safety_wit_52_nonalias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_52_nonalias_split_goal_1.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_52_nonalias_split_goal_2.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_54_r_eq_n_split_goal_1 : mpz_div_qr_safety_wit_54_r_eq_n_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&("nn")) retval).
  Intros.
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr (Zabs zd) (Zabs size_2)).
  Intros.
  assert (Hdn_pos : retval_2 >= 1).
  { subst retval_2.
    pose proof (is_compact_Z_positive_size (Zabs zd) (Zabs size_2)
      H0 ltac:(lia)); lia. }
  dump_pre_spatial.
  change Int.max_signed with 2147483647 in H.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_54_r_eq_n_split_goal_2 : mpz_div_qr_safety_wit_54_r_eq_n_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_54_r_eq_n : mpz_div_qr_safety_wit_54_r_eq_n.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_54_r_eq_n_split_goal_1.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_54_r_eq_n_split_goal_2.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_55_r_eq_n_split_goal_1 : mpz_div_qr_safety_wit_55_r_eq_n_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&("nn")) retval).
  Intros.
  dump_pre_spatial.
  change Int.max_signed with 2147483647 in H.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_55_r_eq_n_split_goal_2 : mpz_div_qr_safety_wit_55_r_eq_n_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_55_r_eq_n : mpz_div_qr_safety_wit_55_r_eq_n.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_55_r_eq_n_split_goal_1.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_55_r_eq_n_split_goal_2.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_57_r_eq_n_read0_split_goal_1 : mpz_div_qr_safety_wit_57_r_eq_n_read0_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&("nn")) retval).
  Intros.
  assert (Hdn_pos : retval_2 >= 1).
  { subst retval_2.
    pose proof (is_compact_Z_positive_size (Zabs zd) (Zabs size_2)
      PreH9 ltac:(lia)); lia. }
  dump_pre_spatial.
  change Int.max_signed with 2147483647 in H.
  lia.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_57_r_eq_n_read0_split_goal_2 : mpz_div_qr_safety_wit_57_r_eq_n_read0_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_57_r_eq_n_read0 : mpz_div_qr_safety_wit_57_r_eq_n_read0.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_57_r_eq_n_read0_split_goal_1.
  - Goal_apply proof_of_mpz_div_qr_safety_wit_57_r_eq_n_read0_split_goal_2.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_58_r_eq_n_read0_split_goal_1 : mpz_div_qr_safety_wit_58_r_eq_n_read0_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&("nn")) retval).
  Intros.
  repeat split_pures; dump_pre_spatial.
  all: change Int.min_signed with (-2147483648) in H.
  all: change Int.max_signed with 2147483647 in H.
  all: lia.
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_58_r_eq_n_read0_split_goal_2 : mpz_div_qr_safety_wit_58_r_eq_n_read0_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_div_qr_safety_wit_58_r_eq_n_read0 : mpz_div_qr_safety_wit_58_r_eq_n_read0.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpz_div_qr_safety_wit_58_r_eq_n_read0_split_goal_1.
  + Goal_apply proof_of_mpz_div_qr_safety_wit_58_r_eq_n_read0_split_goal_2.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_4_nonalias_split_goal_1 : mpz_div_qr_entail_wit_4_nonalias_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_div_qr_entail_wit_4_nonalias_split_goal_2 : mpz_div_qr_entail_wit_4_nonalias_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_div_qr_entail_wit_4_nonalias : mpz_div_qr_entail_wit_4_nonalias.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zd) (Zabs size_2)).
  Intros.
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_5_r_eq_n_split_goal_1 : mpz_div_qr_entail_wit_5_r_eq_n_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_div_qr_entail_wit_5_r_eq_n_split_goal_2 : mpz_div_qr_entail_wit_5_r_eq_n_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_div_qr_entail_wit_5_r_eq_n : mpz_div_qr_entail_wit_5_r_eq_n.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zd) (Zabs size_2)).
  Intros.
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr (Zabs zn) (Zabs size)).
  Intros.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_6_r_eq_n_read0_split_goal_1 : mpz_div_qr_entail_wit_6_r_eq_n_read0_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_div_qr_entail_wit_6_r_eq_n_read0_split_goal_2 : mpz_div_qr_entail_wit_6_r_eq_n_read0_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_div_qr_entail_wit_6_r_eq_n_read0 : mpz_div_qr_entail_wit_6_r_eq_n_read0.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2
      (Zabs zd) (Zabs size_2)).
  Intros.
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr
      (Zabs zn) (Zabs size)).
  Intros.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_11_nonalias_q : mpz_div_qr_entail_wit_11_nonalias_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zn) (Zabs size_3)).
  Intros.
  pose proof H as Htr_compact.
  assert (Hzn_abs_pos : 0 < Zabs zn).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact PreH11.
    - apply Z.abs_pos; exact PreH10. }
  assert (Hzn_nz : zn <> 0).
  { intro Hzero; subst zn; cbn in Hzn_abs_pos; lia. }
  pose proof (is_compact_Z_abs_same_value_size_eq
    zn size size_3 Hzn_nz PreH11 Htr_compact) as Habs_size.
  pose proof (same_sign_same_abs_eq
    zn size size_3 Hzn_nz PreH15 PreH4 Habs_size) as Hsize.
  subst size.
  assert (Hdn_pos : retval_2 > 0).
  { rewrite PreH8.
    eapply is_compact_Z_positive_size.
    - exact PreH12.
    - pose proof (proj2 (Z.abs_pos zd) PreH17); lia. }
  prop_apply (store_int_range
    (&(retval_3 # struct "__mpz_struct" ->ₛ "_mp_alloc")) cap_3).
  Intros.
  pose proof H0 as Hcap_range.
  change Int.max_signed with 2147483647 in Hcap_range.
  change Int.min_signed with (-2147483648) in Hcap_range.
  assert (Hretval_max : retval <= INT_MAX).
  { change INT_MAX with 2147483647; lia. }
  assert (Hq_undef :
    UIntArray.undef_full ptr_3 ((retval - retval_2) + 1) |--
    optional_q_undef ptr_3 ((retval - retval_2) + 1)).
  { unfold optional_q_undef.
    Right.
    split_pure_spatial.
    - cancel.
    - dump_pre_spatial; auto. }
  sep_apply Hq_undef.
  sep_apply
    (mpd_store_Z_compact_view ptr_2 (Zabs zn) (Zabs size_3)).
  Intros l_np.
  destruct H1 as [Hnp_val [Hnp_last Hnp_bound]].
  subst retval retval_2 x__mp_size.
  Exists l_np cap_3 cap_2 ptr zd.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero q0 old_q).
    2: { assumption. }
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_12_nonalias_noq : mpz_div_qr_entail_wit_12_nonalias_noq.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zn) (Zabs size_3)).
  Intros.
  pose proof H as Htr_compact.
  assert (Hzn_abs_pos : 0 < Zabs zn).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact PreH8.
    - apply Z.abs_pos; exact PreH7. }
  assert (Hzn_nz : zn <> 0).
  { intro Hzero; subst zn; cbn in Hzn_abs_pos; lia. }
  pose proof (is_compact_Z_abs_same_value_size_eq
    zn size size_3 Hzn_nz PreH8 Htr_compact) as Habs_size.
  pose proof (same_sign_same_abs_eq
    zn size size_3 Hzn_nz PreH12 PreH1 Habs_size) as Hsize.
  subst size.
  assert (Hdn_pos : retval_2 > 0).
  { rewrite PreH5.
    eapply is_compact_Z_positive_size.
    - exact PreH9.
    - pose proof (proj2 (Z.abs_pos zd) PreH14); lia. }
  prop_apply (store_int_range
    (&(retval_3 # struct "__mpz_struct" ->ₛ "_mp_alloc")) cap_3).
  Intros.
  pose proof H0 as Hcap_range.
  change Int.max_signed with 2147483647 in Hcap_range.
  change Int.min_signed with (-2147483648) in Hcap_range.
  assert (Hretval_max : retval <= INT_MAX).
  { change INT_MAX with 2147483647; lia. }
  sep_apply
    (mpd_store_Z_compact_view ptr_2 (Zabs zn) (Zabs size_3)).
  Intros l_np.
  destruct H1 as [Hnp_val [Hnp_last Hnp_bound]].
  subst retval retval_2.
  Exists l_np cap_3 cap_2 ptr zd.
  unfold optional_q_undef.
  split_pure_spatial.
  - Left.
    split_pure_spatial.
    + normalize.
      repeat cancel.
    + dump_pre_spatial; reflexivity.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_13_r_eq_n_q : mpz_div_qr_entail_wit_13_r_eq_n_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zn) (Zabs size_3)).
  Intros.
  pose proof H as Htr_compact.
  assert (Hzn_abs_pos : 0 < Zabs zn).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact PreH11.
    - apply Z.abs_pos; exact PreH10. }
  assert (Hzn_nz : zn <> 0).
  { intro Hzero; subst zn; cbn in Hzn_abs_pos; lia. }
  pose proof (is_compact_Z_abs_same_value_size_eq
    zn size size_3 Hzn_nz PreH11 Htr_compact) as Habs_size.
  pose proof (same_sign_same_abs_eq
    zn size size_3 Hzn_nz PreH15 PreH4 Habs_size) as Hsize.
  subst size.
  assert (Hdn_pos : retval_2 > 0).
  { rewrite PreH8.
    eapply is_compact_Z_positive_size.
    - exact PreH12.
    - pose proof (proj2 (Z.abs_pos zd) PreH19); lia. }
  prop_apply (store_int_range
    (&(retval_3 # struct "__mpz_struct" ->ₛ "_mp_alloc")) cap_3).
  Intros.
  pose proof H0 as Hcap_range.
  change Int.max_signed with 2147483647 in Hcap_range.
  change Int.min_signed with (-2147483648) in Hcap_range.
  assert (Hretval_max : retval <= INT_MAX).
  { change INT_MAX with 2147483647; lia. }
  assert (Hq_undef :
    UIntArray.undef_full ptr_3 ((retval - retval_2) + 1) |--
    optional_q_undef ptr_3 ((retval - retval_2) + 1)).
  { unfold optional_q_undef.
    Right.
    split_pure_spatial.
    - cancel.
    - dump_pre_spatial; auto. }
  sep_apply Hq_undef.
  sep_apply
    (mpd_store_Z_compact_view ptr_2 (Zabs zn) (Zabs size_3)).
  Intros l_np.
  destruct H1 as [Hnp_val [Hnp_last Hnp_bound]].
  subst retval retval_2 x__mp_size.
  Exists l_np cap_3 cap_2 ptr zd.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero q0 old_q).
    2: { assumption. }
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_14_r_eq_n_read0_q : mpz_div_qr_entail_wit_14_r_eq_n_read0_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zn) (Zabs size_3)).
  Intros.
  pose proof H as Htr_compact.
  assert (Hzn_abs_pos : 0 < Zabs zn).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact PreH11.
    - apply Z.abs_pos; exact PreH10. }
  assert (Hzn_nz : zn <> 0).
  { intro Hzero; subst zn; cbn in Hzn_abs_pos; lia. }
  pose proof (is_compact_Z_abs_same_value_size_eq
    zn size size_3 Hzn_nz PreH11 Htr_compact) as Habs_size.
  pose proof (same_sign_same_abs_eq
    zn size size_3 Hzn_nz PreH15 PreH4 Habs_size) as Hsize.
  subst size.
  assert (Hdn_pos : retval_2 > 0).
  { rewrite PreH8.
    eapply is_compact_Z_positive_size.
    - exact PreH12.
    - pose proof (proj2 (Z.abs_pos zd) PreH20); lia. }
  prop_apply (store_int_range
    (&(retval_3 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_3).
  Intros.
  pose proof H0 as Hcap_range.
  change Int.max_signed with 2147483647 in Hcap_range.
  change Int.min_signed with (-2147483648) in Hcap_range.
  assert (Hretval_max : retval <= INT_MAX).
  { change INT_MAX with 2147483647; lia. }
  assert (Hq_undef :
    UIntArray.undef_full ptr_3 ((retval - retval_2) + 1) |--
    optional_q_undef ptr_3 ((retval - retval_2) + 1)).
  { unfold optional_q_undef.
    Right.
    split_pure_spatial.
    - cancel.
    - dump_pre_spatial; exact PreH1. }
  sep_apply Hq_undef.
  sep_apply
    (mpd_store_Z_compact_view ptr_2 (Zabs zn) (Zabs size_3)).
  Intros l_np.
  destruct H1 as [Hnp_val [Hnp_last Hnp_bound]].
  subst retval retval_2 x__mp_size.
  Exists l_np cap_3 cap_2 ptr zd.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero
        q0 old_q).
    2: { assumption. }
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_15_r_eq_n_noq : mpz_div_qr_entail_wit_15_r_eq_n_noq.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zn) (Zabs size_3)).
  Intros.
  pose proof H as Htr_compact.
  assert (Hzn_abs_pos : 0 < Zabs zn).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact PreH8.
    - apply Z.abs_pos; exact PreH7. }
  assert (Hzn_nz : zn <> 0).
  { intro Hzero; subst zn; cbn in Hzn_abs_pos; lia. }
  pose proof (is_compact_Z_abs_same_value_size_eq
    zn size size_3 Hzn_nz PreH8 Htr_compact) as Habs_size.
  pose proof (same_sign_same_abs_eq
    zn size size_3 Hzn_nz PreH12 PreH1 Habs_size) as Hsize.
  subst size.
  assert (Hdn_pos : retval_2 > 0).
  { rewrite PreH5.
    eapply is_compact_Z_positive_size.
    - exact PreH9.
    - pose proof (proj2 (Z.abs_pos zd) PreH16); lia. }
  prop_apply (store_int_range
    (&(retval_3 # struct "__mpz_struct" ->ₛ "_mp_alloc")) cap_3).
  Intros.
  pose proof H0 as Hcap_range.
  change Int.max_signed with 2147483647 in Hcap_range.
  change Int.min_signed with (-2147483648) in Hcap_range.
  assert (Hretval_max : retval <= INT_MAX).
  { change INT_MAX with 2147483647; lia. }
  sep_apply
    (mpd_store_Z_compact_view ptr_2 (Zabs zn) (Zabs size_3)).
  Intros l_np.
  destruct H1 as [Hnp_val [Hnp_last Hnp_bound]].
  subst retval retval_2.
  Exists l_np cap_3 cap_2 ptr zd.
  unfold optional_q_undef.
  split_pure_spatial.
  - Left.
    split_pure_spatial.
    + normalize.
      repeat cancel.
    + dump_pre_spatial; reflexivity.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_16_r_eq_n_read0_noq : mpz_div_qr_entail_wit_16_r_eq_n_read0_noq.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply
    (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs zn) (Zabs size_3)).
  Intros.
  pose proof H as Htr_compact.
  assert (Hzn_abs_pos : 0 < Zabs zn).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact PreH8.
    - apply Z.abs_pos; exact PreH7. }
  assert (Hzn_nz : zn <> 0).
  { intro Hzero; subst zn; cbn in Hzn_abs_pos; lia. }
  pose proof (is_compact_Z_abs_same_value_size_eq
    zn size size_3 Hzn_nz PreH8 Htr_compact) as Habs_size.
  pose proof (same_sign_same_abs_eq
    zn size size_3 Hzn_nz PreH12 PreH1 Habs_size) as Hsize.
  subst size.
  assert (Hdn_pos : retval_2 > 0).
  { rewrite PreH5.
    eapply is_compact_Z_positive_size.
    - exact PreH9.
    - pose proof (proj2 (Z.abs_pos zd) PreH17); lia. }
  prop_apply (store_int_range
    (&(retval_3 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_3).
  Intros.
  pose proof H0 as Hcap_range.
  change Int.max_signed with 2147483647 in Hcap_range.
  change Int.min_signed with (-2147483648) in Hcap_range.
  assert (Hretval_max : retval <= INT_MAX).
  { change INT_MAX with 2147483647; lia. }
  sep_apply
    (mpd_store_Z_compact_view ptr_2 (Zabs zn) (Zabs size_3)).
  Intros l_np.
  destruct H1 as [Hnp_val [Hnp_last Hnp_bound]].
  subst retval retval_2.
  Exists l_np cap_3 cap_2 ptr zd.
  unfold optional_q_undef.
  split_pure_spatial.
  - Left.
    split_pure_spatial.
    + normalize.
      repeat cancel.
    + dump_pre_spatial; reflexivity.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_19_1_nonalias_q : mpz_div_qr_entail_wit_19_1_nonalias_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (- qv).
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv qn).
  { rewrite <- PreH9.
    eapply is_compact_Z_full_high_nonzero; eauto; lia. }
  assert (Hqv_pos : 0 < qv).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact Hqcompact.
    - lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 qn l_q) = qv).
  { rewrite sublist_self by lia; exact PreH9. }
  assert (Hsame_size : same_sign (- qv) (-(qn - 0))).
  { unfold same_sign; right; lia. }
  assert (Hsame_qs : same_sign_or_zero (- qv) qs).
  { unfold same_sign_or_zero, same_sign; right; right; lia. }
  replace (Zabs (- qv)) with qv by
    (rewrite Z.abs_opp, Z.abs_eq; lia).
  replace (Zabs (-(qn - 0))) with qn by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (-(qn - 0)) qn (-qv)
      ltac:(rewrite Z.abs_opp, Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs (-qv)) with qv in Hstore by
      (rewrite Z.abs_opp, Z.abs_eq; lia).
    replace (Zabs (-(qn - 0))) with qn in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_19_2_nonalias_q : mpz_div_qr_entail_wit_19_2_nonalias_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists qv.
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv qn).
  { rewrite <- PreH9.
    eapply is_compact_Z_full_high_nonzero; eauto; lia. }
  assert (Hqv_pos : 0 < qv).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact Hqcompact.
    - lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 qn l_q) = qv).
  { rewrite sublist_self by lia; exact PreH9. }
  assert (Hsame_size : same_sign qv (qn - 0)).
  { unfold same_sign; left; lia. }
  assert (Hsame_qs : same_sign_or_zero qv qs).
  { unfold same_sign_or_zero, same_sign; right; left; lia. }
  replace (Zabs qv) with qv by (symmetry; apply Z.abs_eq; lia).
  replace (Zabs (qn - 0)) with qn by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (qn - 0) qn qv
      ltac:(rewrite Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs qv) with qv in Hstore by
      (symmetry; apply Z.abs_eq; lia).
    replace (Zabs (qn - 0)) with qn in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_19_3_nonalias_q : mpz_div_qr_entail_wit_19_3_nonalias_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (- qv).
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hq_nonneg : 0 <= qv).
  { rewrite <- PreH9.
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH6) as Hb.
    lia. }
  assert (Hd_pos : 0 < Zabs zd_g).
  { apply Z.abs_pos; exact PreH35. }
  assert (Hdiv : Zabs zn = qv * Zabs zd_g + rv) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv (qn - 1)).
  { eapply (div_quotient_high_zero_compact l_q qv rv
      (Zabs zn) (Zabs zd_g) nn_g dn_g qn);
      eauto; lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 (qn - 1) l_q) = qv).
  { transitivity (list_to_Z UINT_MOD l_q).
    - eapply list_to_Z_high_zero_prefix; eauto; lia.
    - exact PreH9. }
  assert (Hqsign : same_sign qv (qn - 1)).
  { unfold same_sign; left; lia. }
  assert (Hsame_size : same_sign (- qv) (-(qn - 1))).
  { eapply same_sign_opp_compact_abs.
    - exact Hqsign.
    - replace (Zabs qv) with qv by (symmetry; apply Z.abs_eq; lia).
      replace (Zabs (qn - 1)) with (qn - 1) by
        (symmetry; apply Z.abs_eq; lia).
      exact Hqcompact. }
  assert (Hsame_qs : same_sign_or_zero (- qv) qs).
  { unfold same_sign_or_zero, same_sign.
    destruct (Z.eq_dec qv 0) as [Hq0 | Hq0].
    - left; lia.
    - right; right; lia. }
  replace (Zabs (- qv)) with qv by
    (rewrite Z.abs_opp, Z.abs_eq; lia).
  replace (Zabs (-(qn - 1))) with (qn - 1) by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact
    qp qn l_q qv); try assumption; try lia.
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (-(qn - 1)) qn (-qv)
      ltac:(rewrite Z.abs_opp, Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs (-qv)) with qv in Hstore by
      (rewrite Z.abs_opp, Z.abs_eq; lia).
    replace (Zabs (-(qn - 1))) with (qn - 1) in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_19_4_nonalias_q : mpz_div_qr_entail_wit_19_4_nonalias_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists qv.
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hq_nonneg : 0 <= qv).
  { rewrite <- PreH9.
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH6) as Hb.
    lia. }
  assert (Hd_pos : 0 < Zabs zd_g).
  { apply Z.abs_pos; exact PreH35. }
  assert (Hdiv : Zabs zn = qv * Zabs zd_g + rv) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv (qn - 1)).
  { eapply (div_quotient_high_zero_compact l_q qv rv
      (Zabs zn) (Zabs zd_g) nn_g dn_g qn);
      eauto; lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 (qn - 1) l_q) = qv).
  { transitivity (list_to_Z UINT_MOD l_q).
    - eapply list_to_Z_high_zero_prefix; eauto; lia.
    - exact PreH9. }
  assert (Hsame_size : same_sign qv (qn - 1)).
  { unfold same_sign; left; lia. }
  assert (Hsame_qs : same_sign_or_zero qv qs).
  { unfold same_sign_or_zero, same_sign.
    destruct (Z.eq_dec qv 0) as [Hq0 | Hq0].
    - left; lia.
    - right; left; lia. }
  replace (Zabs qv) with qv by (symmetry; apply Z.abs_eq; lia).
  replace (Zabs (qn - 1)) with (qn - 1) by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (qn - 1) qn qv
      ltac:(rewrite Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs qv) with qv in Hstore by
      (symmetry; apply Z.abs_eq; lia).
    replace (Zabs (qn - 1)) with (qn - 1) in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_20_1_r_eq_n_q : mpz_div_qr_entail_wit_20_1_r_eq_n_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (- qv).
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv qn).
  { rewrite <- PreH9.
    eapply is_compact_Z_full_high_nonzero; eauto; lia. }
  assert (Hqv_pos : 0 < qv).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact Hqcompact.
    - lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 qn l_q) = qv).
  { rewrite sublist_self by lia; exact PreH9. }
  assert (Hsame_size : same_sign (- qv) (-(qn - 0))).
  { unfold same_sign; right; lia. }
  assert (Hsame_qs : same_sign_or_zero (- qv) qs).
  { unfold same_sign_or_zero, same_sign; right; right; lia. }
  replace (Zabs (- qv)) with qv by
    (rewrite Z.abs_opp, Z.abs_eq; lia).
  replace (Zabs (-(qn - 0))) with qn by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (-(qn - 0)) qn (-qv)
      ltac:(rewrite Z.abs_opp, Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs (-qv)) with qv in Hstore by
      (rewrite Z.abs_opp, Z.abs_eq; lia).
    replace (Zabs (-(qn - 0))) with qn in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_20_2_r_eq_n_q : mpz_div_qr_entail_wit_20_2_r_eq_n_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists qv.
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv qn).
  { rewrite <- PreH9.
    eapply is_compact_Z_full_high_nonzero; eauto; lia. }
  assert (Hqv_pos : 0 < qv).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact Hqcompact.
    - lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 qn l_q) = qv).
  { rewrite sublist_self by lia; exact PreH9. }
  assert (Hsame_size : same_sign qv (qn - 0)).
  { unfold same_sign; left; lia. }
  assert (Hsame_qs : same_sign_or_zero qv qs).
  { unfold same_sign_or_zero, same_sign; right; left; lia. }
  replace (Zabs qv) with qv by (symmetry; apply Z.abs_eq; lia).
  replace (Zabs (qn - 0)) with qn by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (qn - 0) qn qv
      ltac:(rewrite Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs qv) with qv in Hstore by
      (symmetry; apply Z.abs_eq; lia).
    replace (Zabs (qn - 0)) with qn in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_20_3_r_eq_n_q : mpz_div_qr_entail_wit_20_3_r_eq_n_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (- qv).
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hq_nonneg : 0 <= qv).
  { rewrite <- PreH9.
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH6) as Hb.
    lia. }
  assert (Hd_pos : 0 < Zabs zd_g).
  { apply Z.abs_pos; exact PreH37. }
  assert (Hdiv : Zabs zn = qv * Zabs zd_g + rv) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv (qn - 1)).
  { eapply (div_quotient_high_zero_compact l_q qv rv
      (Zabs zn) (Zabs zd_g) nn_g dn_g qn);
      eauto; lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 (qn - 1) l_q) = qv).
  { transitivity (list_to_Z UINT_MOD l_q).
    - eapply list_to_Z_high_zero_prefix; eauto; lia.
    - exact PreH9. }
  assert (Hqsign : same_sign qv (qn - 1)).
  { unfold same_sign; left; lia. }
  assert (Hsame_size : same_sign (- qv) (-(qn - 1))).
  { eapply same_sign_opp_compact_abs.
    - exact Hqsign.
    - replace (Zabs qv) with qv by (symmetry; apply Z.abs_eq; lia).
      replace (Zabs (qn - 1)) with (qn - 1) by
        (symmetry; apply Z.abs_eq; lia).
      exact Hqcompact. }
  assert (Hsame_qs : same_sign_or_zero (- qv) qs).
  { unfold same_sign_or_zero, same_sign.
    destruct (Z.eq_dec qv 0) as [Hq0 | Hq0].
    - left; lia.
    - right; right; lia. }
  replace (Zabs (- qv)) with qv by
    (rewrite Z.abs_opp, Z.abs_eq; lia).
  replace (Zabs (-(qn - 1))) with (qn - 1) by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (-(qn - 1)) qn (-qv)
      ltac:(rewrite Z.abs_opp, Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs (-qv)) with qv in Hstore by
      (rewrite Z.abs_opp, Z.abs_eq; lia).
    replace (Zabs (-(qn - 1))) with (qn - 1) in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_20_4_r_eq_n_q : mpz_div_qr_entail_wit_20_4_r_eq_n_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists qv.
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hq_nonneg : 0 <= qv).
  { rewrite <- PreH9.
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH6) as Hb.
    lia. }
  assert (Hd_pos : 0 < Zabs zd_g).
  { apply Z.abs_pos; exact PreH37. }
  assert (Hdiv : Zabs zn = qv * Zabs zd_g + rv) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv (qn - 1)).
  { eapply (div_quotient_high_zero_compact l_q qv rv
      (Zabs zn) (Zabs zd_g) nn_g dn_g qn);
      eauto; lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 (qn - 1) l_q) = qv).
  { transitivity (list_to_Z UINT_MOD l_q).
    - eapply list_to_Z_high_zero_prefix; eauto; lia.
    - exact PreH9. }
  assert (Hsame_size : same_sign qv (qn - 1)).
  { unfold same_sign; left; lia. }
  assert (Hsame_qs : same_sign_or_zero qv qs).
  { unfold same_sign_or_zero, same_sign.
    destruct (Z.eq_dec qv 0) as [Hq0 | Hq0].
    - left; lia.
    - right; left; lia. }
  replace (Zabs qv) with qv by (symmetry; apply Z.abs_eq; lia).
  replace (Zabs (qn - 1)) with (qn - 1) by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact
    qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (qn - 1) qn qv
      ltac:(rewrite Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs qv) with qv in Hstore by
      (symmetry; apply Z.abs_eq; lia).
    replace (Zabs (qn - 1)) with (qn - 1) in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_21_1_r_eq_n_read0_q : mpz_div_qr_entail_wit_21_1_r_eq_n_read0_q.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (- qv).
  assert (Hqn_pos : qn > 0) by lia.
  assert (Hqcompact : is_compact_Z UINT_MOD qv qn).
  { rewrite <- PreH9.
    eapply is_compact_Z_full_high_nonzero; eauto; lia. }
  assert (Hqv_pos : 0 < qv).
  { eapply is_compact_Z_size_pos_value_pos.
    - exact Hqcompact.
    - lia. }
  assert (Hqprefix :
    list_to_Z UINT_MOD (sublist 0 qn l_q) = qv).
  { rewrite sublist_self by lia; exact PreH9. }
  assert (Hsame_size : same_sign (- qv) (-(qn - 0))).
  { unfold same_sign; right; lia. }
  assert (Hsame_qs : same_sign_or_zero (- qv) qs).
  { unfold same_sign_or_zero, same_sign; right; right; lia. }
  replace (Zabs (- qv)) with qv by
    (rewrite Z.abs_opp, Z.abs_eq; lia).
  replace (Zabs (-(qn - 0))) with qn by lia.
  replace ((nn_g - dn_g) + 1) with qn in * by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact qp qn l_q qv).
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  2: { first [assumption | lia]. }
  split_pure_spatial.
  - pose proof (store_Z_from_fields tq qp (-(qn - 0)) qn (-qv)
      ltac:(rewrite Z.abs_opp, Z.abs_eq by lia; lia) Hsame_size) as Hstore.
    replace (Zabs (-qv)) with qv in Hstore by
      (rewrite Z.abs_opp, Z.abs_eq; lia).
    replace (Zabs (-(qn - 0))) with qn in Hstore by lia.
    sep_apply Hstore.
    sep_apply store_int_undef_store_int.
    normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.
