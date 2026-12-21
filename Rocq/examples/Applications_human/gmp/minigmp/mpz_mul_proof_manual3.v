From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
#[local] Existing Instance mpz_mul_c_program.ProgramCEnv.
Local Open Scope sac.
Lemma proof_of_mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_1_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_1_r_eq_op1 : mpz_mul_entail_wit_11_1_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    eapply (is_compact_Z_mul_high_zero l1_r_eq_op1 l2_r_eq_op1 l_out un vn); try assumption; try lia.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  {
    match goal with
    | Hbound: list_within_bound UINT_MOD l1_r_eq_op1,
      Hlast: last l1_r_eq_op1 1 >= 1,
      Hlen: Zlength l1_r_eq_op1 = un,
      Hval: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1 |- _ =>
        pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 Hbound Hlast) as [Hlo _];
        rewrite Hlen in Hlo;
        rewrite Hval in Hlo;
        pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia));
        lia
    end.
  }
  assert (Hz2abs_pos: 0 < Zabs z2).
  {
    match goal with
    | Hbound: list_within_bound UINT_MOD l2_r_eq_op1,
      Hlast: last l2_r_eq_op1 1 >= 1,
      Hlen: Zlength l2_r_eq_op1 = vn,
      Hval: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 Hbound Hlast) as [Hlo _];
        rewrite Hlen in Hlo;
        rewrite Hval in Hlo;
        pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia));
        lia
    end.
  }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn - 1))).
  {
    unfold mpz_mul_sign in PreH13.
    destruct PreH13 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (-(un + vn - 1))) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (-(un + vn - 1)) (un + vn).
  replace (Zabs (-(un + vn - 1))) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (store_int_undef_store_int &("rn") (-(un + vn - 1))).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 1).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_2_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_2_r_eq_op1 : mpz_mul_entail_wit_11_2_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    replace (un + vn - 1) with (vn + un - 1) by lia.
    eapply (is_compact_Z_mul_high_zero l2_r_eq_op1 l1_r_eq_op1 l_out vn un); try assumption; try lia.
    replace (vn + un - 1) with (un + vn - 1) by lia.
    exact PreH1.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn - 1))).
  {
    unfold mpz_mul_sign in PreH13.
    destruct PreH13 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (-(un + vn - 1))) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (-(un + vn - 1)) (un + vn).
  replace (Zabs (-(un + vn - 1))) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (store_int_undef_store_int &("rn") (-(un + vn - 1))).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 1).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_3_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_3_r_eq_op1 : mpz_mul_entail_wit_11_3_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn))).
  {
    unfold mpz_mul_sign in PreH13.
    destruct PreH13 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (-(un + vn))) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (-(un + vn)) (un + vn).
  replace (Zabs (-(un + vn))) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  split_pure_spatial.
  - repeat rewrite sepcon_right_assoc.
    cancel.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (-(un + vn))).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 1).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_4_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_4_r_eq_op1 : mpz_mul_entail_wit_11_4_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn))).
  {
    unfold mpz_mul_sign in PreH13.
    destruct PreH13 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (-(un + vn))) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (-(un + vn)) (un + vn).
  replace (Zabs (-(un + vn))) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  split_pure_spatial.
  - repeat rewrite sepcon_right_assoc.
    cancel.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (-(un + vn))).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 1).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_5_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_5_r_eq_op1 : mpz_mul_entail_wit_11_5_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    eapply (is_compact_Z_mul_high_zero l1_r_eq_op1 l2_r_eq_op1 l_out un vn); try assumption; try lia.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_r_eq_op1 op2size_r_eq_op1).
  { unfold mpz_mul_sign in PreH13. destruct PreH13 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn - 1)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (un + vn - 1)) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (un + vn - 1) (un + vn).
  replace (Zabs (un + vn - 1)) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (store_int_undef_store_int &("rn") (un + vn - 1)).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 0).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_6_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_6_r_eq_op1 : mpz_mul_entail_wit_11_6_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    replace (un + vn - 1) with (vn + un - 1) by lia.
    eapply (is_compact_Z_mul_high_zero l2_r_eq_op1 l1_r_eq_op1 l_out vn un); try assumption; try lia.
    replace (vn + un - 1) with (un + vn - 1) by lia.
    exact PreH1.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_r_eq_op1 op2size_r_eq_op1).
  { unfold mpz_mul_sign in PreH13. destruct PreH13 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn - 1)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (un + vn - 1)) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (un + vn - 1) (un + vn).
  replace (Zabs (un + vn - 1)) with (un + vn - 1) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  sep_apply (store_int_undef_store_int &("rn") (un + vn - 1)).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 0).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_7_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_7_r_eq_op1 : mpz_mul_entail_wit_11_7_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_r_eq_op1 op2size_r_eq_op1).
  { unfold mpz_mul_sign in PreH13. destruct PreH13 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (un + vn)) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (un + vn) (un + vn).
  replace (Zabs (un + vn)) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  split_pure_spatial.
  - repeat rewrite sepcon_right_assoc.
    cancel.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (un + vn)).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 0).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_2 : mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_3 : mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_4 : mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_11_8_r_eq_op1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_11_8_r_eq_op1 : mpz_mul_entail_wit_11_8_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_r_eq_op1 * list_to_Z UINT_MOD l2_r_eq_op1,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = ?lhs * ?rhs,
      Hl1: list_to_Z UINT_MOD l1_r_eq_op1 = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_r_eq_op1 = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_r_eq_op1); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_r_eq_op1); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_r_eq_op1 PreH29 PreH33) as [Hlo _]; rewrite PreH27 in Hlo; rewrite PreH31 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_r_eq_op1 PreH30 PreH34) as [Hlo _]; rewrite PreH28 in Hlo; rewrite PreH32 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_r_eq_op1 op2size_r_eq_op1).
  { unfold mpz_mul_sign in PreH13. destruct PreH13 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply (UIntArray.undef_seg_valid op1ptr_r_eq_op1 un op1cap_r_eq_op1).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_r_eq_op1 vn op2cap_r_eq_op1).
  Intros.
  replace (Zabs (un + vn)) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  unfold store_Z.
  Exists op1ptr_r_eq_op1 op1size_r_eq_op1 op1cap_r_eq_op1 op2ptr_r_eq_op1 op2size_r_eq_op1 op2cap_r_eq_op1 rp (un + vn) (un + vn).
  replace (Zabs (un + vn)) with (un + vn) by lia.
  replace (Zabs op1size_r_eq_op1) with un by lia.
  replace (Zabs op2size_r_eq_op1) with vn by lia.
  split_pure_spatial.
  - repeat rewrite sepcon_right_assoc.
    cancel.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_r_eq_op1 un l1_r_eq_op1 (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_r_eq_op1 vn l2_r_eq_op1 (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (un + vn)).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 0).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_r_eq_op1).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_r_eq_op1).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.
