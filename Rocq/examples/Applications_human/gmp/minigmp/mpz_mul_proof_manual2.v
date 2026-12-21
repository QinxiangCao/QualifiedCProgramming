From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
#[local] Existing Instance mpz_mul_c_program.ProgramCEnv.
Local Open Scope sac.
Lemma proof_of_mpz_mul_entail_wit_10_1_neq_split_goal_1 : mpz_mul_entail_wit_10_1_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_1_neq_split_goal_2 : mpz_mul_entail_wit_10_1_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_1_neq_split_goal_3 : mpz_mul_entail_wit_10_1_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_1_neq_split_goal_4 : mpz_mul_entail_wit_10_1_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_1_neq_split_goal_spatial : mpz_mul_entail_wit_10_1_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_1_neq : mpz_mul_entail_wit_10_1_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    eapply (is_compact_Z_mul_high_zero l1_neq l2_neq l_out un vn); try assumption; try lia.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  {
    match goal with
    | Hbound: list_within_bound UINT_MOD l1_neq,
      Hlast: last l1_neq 1 >= 1,
      Hlen: Zlength l1_neq = un,
      Hval: list_to_Z UINT_MOD l1_neq = Zabs z1 |- _ =>
        pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq Hbound Hlast) as [Hlo _];
        rewrite Hlen in Hlo;
        rewrite Hval in Hlo;
        pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia));
        lia
    end.
  }
  assert (Hz2abs_pos: 0 < Zabs z2).
  {
    match goal with
    | Hbound: list_within_bound UINT_MOD l2_neq,
      Hlast: last l2_neq 1 >= 1,
      Hlen: Zlength l2_neq = vn,
      Hval: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq Hbound Hlast) as [Hlo _];
        rewrite Hlen in Hlo;
        rewrite Hval in Hlo;
        pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia));
        lia
    end.
  }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn - 1))).
  {
    unfold mpz_mul_sign in PreH12.
    destruct PreH12 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (-(un + vn - 1)) (un + vn).
  replace (Zabs (-(un + vn - 1))) with (un + vn - 1) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (-(un + vn - 1))).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 1).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.
Lemma proof_of_mpz_mul_entail_wit_10_2_neq_split_goal_1 : mpz_mul_entail_wit_10_2_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_2_neq_split_goal_2 : mpz_mul_entail_wit_10_2_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_2_neq_split_goal_3 : mpz_mul_entail_wit_10_2_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_2_neq_split_goal_4 : mpz_mul_entail_wit_10_2_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_2_neq_split_goal_spatial : mpz_mul_entail_wit_10_2_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_2_neq : mpz_mul_entail_wit_10_2_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    replace (un + vn - 1) with (vn + un - 1) by lia.
    eapply (is_compact_Z_mul_high_zero l2_neq l1_neq l_out vn un); try assumption; try lia.
    replace (vn + un - 1) with (un + vn - 1) by lia.
    exact PreH1.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn - 1))).
  {
    unfold mpz_mul_sign in PreH12.
    destruct PreH12 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (-(un + vn - 1)) (un + vn).
  replace (Zabs (-(un + vn - 1))) with (un + vn - 1) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (-(un + vn - 1))).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 1).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_10_3_neq_split_goal_1 : mpz_mul_entail_wit_10_3_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_3_neq_split_goal_2 : mpz_mul_entail_wit_10_3_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_3_neq_split_goal_3 : mpz_mul_entail_wit_10_3_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_3_neq_split_goal_4 : mpz_mul_entail_wit_10_3_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_3_neq_split_goal_spatial : mpz_mul_entail_wit_10_3_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_3_neq : mpz_mul_entail_wit_10_3_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn))).
  {
    unfold mpz_mul_sign in PreH12.
    destruct PreH12 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply_p (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply_p (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (-(un + vn)) (un + vn).
  replace (Zabs (-(un + vn))) with (un + vn) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  split_pure_spatial.
  - sepcon_right_assoc.
    cancel.
  rewrite (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  rewrite (store_int_undef_store_int &("rn") (-(un + vn))).
  rewrite (store_int_undef_store_int &("un") un).
  rewrite (store_int_undef_store_int &("vn") vn).
  rewrite (store_int_undef_store_int &("sign") 1).
  rewrite (store_ptr_undef_store_ptr &("rp") rp).
  rewrite (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  rewrite (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  rewrite (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    sepcon_right_assoc.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_10_4_neq_split_goal_1 : mpz_mul_entail_wit_10_4_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_4_neq_split_goal_2 : mpz_mul_entail_wit_10_4_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_4_neq_split_goal_3 : mpz_mul_entail_wit_10_4_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_4_neq_split_goal_4 : mpz_mul_entail_wit_10_4_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_4_neq_split_goal_spatial : mpz_mul_entail_wit_10_4_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_4_neq : mpz_mul_entail_wit_10_4_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  assert (Hsign1: sign = 1) by lia.
  subst sign.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_prod: same_sign (z1 * z2) (-(un + vn))).
  {
    unfold mpz_mul_sign in PreH12.
    destruct PreH12 as [[Hzero _] | [_ Hcases]]; [lia |].
    destruct Hcases as [[Hop1neg Hop2pos] | [Hop1pos Hop2neg]].
    - eapply same_sign_mul_neg_pos_abs; eauto; lia.
    - eapply same_sign_mul_pos_neg_abs; eauto; lia.
  }
  prop_apply_p (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply_p (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (-(un + vn)) (un + vn).
  replace (Zabs (-(un + vn))) with (un + vn) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  split_pure_spatial.
  - sepcon_right_assoc.
    cancel.
  rewrite (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  rewrite (store_int_undef_store_int &("rn") (-(un + vn))).
  rewrite (store_int_undef_store_int &("un") un).
  rewrite (store_int_undef_store_int &("vn") vn).
  rewrite (store_int_undef_store_int &("sign") 1).
  rewrite (store_ptr_undef_store_ptr &("rp") rp).
  rewrite (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  rewrite (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  rewrite (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    sepcon_right_assoc.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_10_5_neq_split_goal_1 : mpz_mul_entail_wit_10_5_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_5_neq_split_goal_2 : mpz_mul_entail_wit_10_5_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_5_neq_split_goal_3 : mpz_mul_entail_wit_10_5_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_5_neq_split_goal_4 : mpz_mul_entail_wit_10_5_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_5_neq_split_goal_spatial : mpz_mul_entail_wit_10_5_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_5_neq : mpz_mul_entail_wit_10_5_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    eapply (is_compact_Z_mul_high_zero l1_neq l2_neq l_out un vn); try assumption; try lia.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_neq op2size_neq).
  { unfold mpz_mul_sign in PreH12. destruct PreH12 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn - 1)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (un + vn - 1) (un + vn).
  replace (Zabs (un + vn - 1)) with (un + vn - 1) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (un + vn - 1)).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 0).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_10_6_neq_split_goal_1 : mpz_mul_entail_wit_10_6_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_6_neq_split_goal_2 : mpz_mul_entail_wit_10_6_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_6_neq_split_goal_3 : mpz_mul_entail_wit_10_6_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_6_neq_split_goal_4 : mpz_mul_entail_wit_10_6_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_6_neq_split_goal_spatial : mpz_mul_entail_wit_10_6_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_6_neq : mpz_mul_entail_wit_10_6_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  replace (vn + un) with (un + vn) in * by lia.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn - 1)).
  {
    rewrite <- Hout_abs.
    replace (un + vn - 1) with (vn + un - 1) by lia.
    eapply (is_compact_Z_mul_high_zero l2_neq l1_neq l_out vn un); try assumption; try lia.
    replace (vn + un - 1) with (un + vn - 1) by lia.
    exact PreH1.
  }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_neq op2size_neq).
  { unfold mpz_mul_sign in PreH12. destruct PreH12 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn - 1)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (un + vn - 1) (un + vn).
  replace (Zabs (un + vn - 1)) with (un + vn - 1) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  sep_apply (store_int_undef_store_int &("rn") (un + vn - 1)).
  sep_apply (store_int_undef_store_int &("un") un).
  sep_apply (store_int_undef_store_int &("vn") vn).
  sep_apply (store_int_undef_store_int &("sign") 0).
  sep_apply (store_ptr_undef_store_ptr &("rp") rp).
  sep_apply (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  sep_apply (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  sep_apply (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_10_7_neq_split_goal_1 : mpz_mul_entail_wit_10_7_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_7_neq_split_goal_2 : mpz_mul_entail_wit_10_7_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_7_neq_split_goal_3 : mpz_mul_entail_wit_10_7_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_7_neq_split_goal_4 : mpz_mul_entail_wit_10_7_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_7_neq_split_goal_spatial : mpz_mul_entail_wit_10_7_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_7_neq : mpz_mul_entail_wit_10_7_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  subst sign.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_neq op2size_neq).
  { unfold mpz_mul_sign in PreH12. destruct PreH12 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply_p (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply_p (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (un + vn) (un + vn).
  replace (Zabs (un + vn)) with (un + vn) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  split_pure_spatial.
  - sepcon_right_assoc.
    cancel.
  rewrite (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  rewrite (store_int_undef_store_int &("rn") (un + vn)).
  rewrite (store_int_undef_store_int &("un") un).
  rewrite (store_int_undef_store_int &("vn") vn).
  rewrite (store_int_undef_store_int &("sign") 0).
  rewrite (store_ptr_undef_store_ptr &("rp") rp).
  rewrite (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  rewrite (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  rewrite (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    sepcon_right_assoc.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_entail_wit_10_8_neq_split_goal_1 : mpz_mul_entail_wit_10_8_neq_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_8_neq_split_goal_2 : mpz_mul_entail_wit_10_8_neq_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_8_neq_split_goal_3 : mpz_mul_entail_wit_10_8_neq_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_8_neq_split_goal_4 : mpz_mul_entail_wit_10_8_neq_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_8_neq_split_goal_spatial : mpz_mul_entail_wit_10_8_neq_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mpz_mul_entail_wit_10_8_neq : mpz_mul_entail_wit_10_8_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  LLM_pre_process ltac:(int_auto).
  subst t__mp_size t__mp_alloc t__mp_d.
  subst sign.
  replace (vn + un) with (un + vn) in * by lia.
  assert (Hout_abs: list_to_Z UINT_MOD l_out = Zabs (z1 * z2)).
  {
    match goal with
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l1_neq * list_to_Z UINT_MOD l2_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl1, Hl2
    | Hout: list_to_Z UINT_MOD l_out = val_out,
      Hmul: val_out = list_to_Z UINT_MOD l2_neq * list_to_Z UINT_MOD l1_neq,
      Hl1: list_to_Z UINT_MOD l1_neq = Zabs z1,
      Hl2: list_to_Z UINT_MOD l2_neq = Zabs z2 |- _ =>
        rewrite Hout, Hmul, Hl2, Hl1
    end.
    rewrite Z.abs_mul.
    ring.
  }
  assert (Hrop_compact: is_compact_Z UINT_MOD (Zabs (z1 * z2)) (un + vn)).
  { rewrite <- Hout_abs. eapply is_compact_Z_full_high_nonzero; try eassumption; lia. }
  assert (Hop1_compact: is_compact_Z UINT_MOD (Zabs z1) un).
  { eapply (is_compact_Z_from_full_last l1_neq); eauto; lia. }
  assert (Hop2_compact: is_compact_Z UINT_MOD (Zabs z2) vn).
  { eapply (is_compact_Z_from_full_last l2_neq); eauto; lia. }
  assert (Hz1abs_pos: 0 < Zabs z1).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l1_neq PreH26 PreH30) as [Hlo _]; rewrite PreH24 in Hlo; rewrite PreH28 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (un - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hz2abs_pos: 0 < Zabs z2).
  { pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l2_neq PreH27 PreH31) as [Hlo _]; rewrite PreH25 in Hlo; rewrite PreH29 in Hlo; pose proof (Z.pow_pos_nonneg UINT_MOD (vn - 1) UINT_MOD_pos ltac:(lia)); lia. }
  assert (Hsame_sizes: same_sign op1size_neq op2size_neq).
  { unfold mpz_mul_sign in PreH12. destruct PreH12 as [[_ Hsame] | [Hbad _]]; [exact Hsame | lia]. }
  assert (Hsame_prod: same_sign (z1 * z2) (un + vn)).
  { eapply same_sign_mul_same_abs; eauto; lia. }
  prop_apply_p (UIntArray.undef_seg_valid op1ptr_neq un op1cap_neq).
  Intros.
  prop_apply_p (UIntArray.undef_seg_valid op2ptr_neq vn op2cap_neq).
  Intros.
  unfold store_Z.
  Exists rptr_neq rsize_neq rcap_neq op1ptr_neq op1size_neq op1cap_neq op2ptr_neq op2size_neq op2cap_neq rp (un + vn) (un + vn).
  replace (Zabs (un + vn)) with (un + vn) by lia.
  replace (Zabs op1size_neq) with un by lia.
  replace (Zabs op2size_neq) with vn by lia.
  split_pure_spatial.
  - sepcon_right_assoc.
    cancel.
  rewrite (UIntArray_full_to_mpd_store_Z_compact_exact rp (un + vn) l_out (Zabs (z1 * z2))); try assumption; try lia.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op1ptr_neq un l1_neq (Zabs z1)); try assumption.
  rewrite (UIntArray_full_to_mpd_store_Z_compact op2ptr_neq vn l2_neq (Zabs z2)); try assumption.
  rewrite (store_int_undef_store_int &("rn") (un + vn)).
  rewrite (store_int_undef_store_int &("un") un).
  rewrite (store_int_undef_store_int &("vn") vn).
  rewrite (store_int_undef_store_int &("sign") 0).
  rewrite (store_ptr_undef_store_ptr &("rp") rp).
  rewrite (store_ptr_undef_store_ptr &("up") op1ptr_neq).
  rewrite (store_ptr_undef_store_ptr &("vp") op2ptr_neq).
  rewrite (store_uint_undef_store_uint &("high") (Znth (un + vn - 1) l_out 0)).
    sepcon_right_assoc.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.
