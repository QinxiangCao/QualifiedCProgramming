Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_proof_manual1.

Lemma proof_of_mpz_mul_2exp_return_wit_1 : mpz_mul_2exp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst retval.
  assert (Hsize0: size = 0) by lia.
  subst size.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs z)).
  Intros.
  assert (Hz0: z = 0) by lia.
  subst z.
  rewrite Z.mul_0_l.
  subst r.
  change (Zabs 0) with 0.
  split_pure_spatial.
  - sep_apply (store_Z_from_zero_fields u ptr cap).
    + LLM_pre_process ltac:(int_auto).
    + lia.
  - repeat split_pures; dump_pre_spatial; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_2exp_return_wit_2 : mpz_mul_2exp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  subst u__mp_alloc.
  subst u__mp_d.
  assert (Hz_neg : z < 0) by (unfold same_sign in PreH9; lia).
  assert (Hbits_eq : bits = 32 * limbs + shift).
  { rewrite (Z.quot_rem' bits 32) at 1. lia. }
  assert (Hpow_eq : 2 ^ bits = UINT_MOD ^ limbs * 2 ^ shift).
  {
    unfold UINT_MOD.
    rewrite Hbits_eq.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_mul_r by lia.
    reflexivity.
  }
  pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_in PreH23) as Hin_bound.
  rewrite PreH22 in Hin_bound.
  pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH27) as Hout_bound.
  rewrite PreH26 in Hout_bound.
  assert (Hshift_bound : 0 <= 2 ^ shift < UINT_MOD).
  {
    split.
    - apply Z.pow_nonneg; lia.
    - unfold UINT_MOD.
      change 4294967296 with (2 ^ 32).
      apply Z.pow_lt_mono_r; lia.
  }
  assert (HA_bound :
    0 <= Zabs z * 2 ^ shift < UINT_MOD ^ (un + 1)).
  {
    replace (UINT_MOD ^ (un + 1)) with (UINT_MOD ^ un * UINT_MOD).
    - nia.
    - rewrite Z.pow_add_r by (unfold UINT_MOD; lia).
      ring.
  }
  assert (Hpow_un_pos : 0 < UINT_MOD ^ un).
  { apply Z.pow_pos_nonneg; unfold UINT_MOD; lia. }
  assert (Hcy_bound : 0 <= cy_val < UINT_MOD).
  { nia. }
  assert (Hlen_join : Zlength (l ++ l_out ++ cy_val :: nil) = rn).
  {
    repeat rewrite Zlength_app.
    rewrite PreH2, PreH26.
    rewrite Zlength_cons, Zlength_nil.
    lia.
  }
  assert (Hbound_join : list_within_bound UINT_MOD (l ++ l_out ++ cy_val :: nil)).
  {
    rewrite app_assoc.
    apply list_within_bound_app_single.
    - apply list_within_bound_concat; assumption.
    - exact Hcy_bound.
  }
  assert (Hval_join :
    list_to_Z UINT_MOD (l ++ l_out ++ cy_val :: nil) =
    Zabs (z * 2 ^ bits)).
  {
    rewrite !list_to_Z_app by exact UINT_MOD_pos.
    rewrite list_to_Z_cons, list_to_Z_nil.
    rewrite PreH2, PreH4, PreH26.
    replace (cy_val + UINT_MOD * 0) with cy_val by ring.
    replace (0 + (list_to_Z UINT_MOD l_out + cy_val * UINT_MOD ^ un) *
             UINT_MOD ^ limbs)
      with ((list_to_Z UINT_MOD l_out + cy_val * UINT_MOD ^ un) *
             UINT_MOD ^ limbs) by ring.
    rewrite PreH28.
    rewrite Hpow_eq.
    rewrite Z.abs_mul.
    replace (Zabs (2 ^ bits)) with (2 ^ bits)
      by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
    rewrite Z.abs_neq by lia.
    nia.
  }
  assert (Hlast_join : last (l ++ l_out ++ cy_val :: nil) 1 >= 1).
  {
    rewrite app_assoc.
    rewrite last_last.
    nia.
  }
  assert (Hcompact_join :
    is_compact_Z UINT_MOD (Zabs (z * 2 ^ bits)) rn).
  {
    eapply is_compact_Z_from_full_last with
      (data := l ++ l_out ++ cy_val :: nil);
      try exact Hlen_join; try exact Hbound_join; try exact Hval_join;
      try exact Hlast_join; lia.
  }
  unfold store_Z.
  Exists rp (- rn) (Z.max rn cap).
  replace (Zabs (- rn)) with rn by lia.
  sep_apply UIntArray.full_to_seg.
  rewrite <- (UIntArray.seg_shift rp limbs 0 un l_out).
  replace (limbs + 0) with limbs by lia.
  replace (limbs + un) with (rn - 1) by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 limbs (rn - 1) l l_out); try lia.
  sep_apply_l_atomic (UIntArray.seg_single rp (rn - 1) cy_val).
  replace (rn - 1 + 1) with rn by lia.
  sep_apply_l_atomic (UIntArray.seg_to_full rp (rn - 1) rn (cy_val :: nil)).
  replace (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) 1 (cy_val :: nil))
    with (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) (rn - (rn - 1)) (cy_val :: nil))
    by (f_equal; lia).
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 (rn - 1) (l ++ l_out)).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (rn - 1 - 0) with (rn - 1) by lia.
  sep_apply (UIntArray.full_merge_to_full rp (rn - 1) rn
    (l ++ l_out) (cy_val :: nil)); try lia.
  replace ((l ++ l_out) ++ cy_val :: nil)
    with (l ++ l_out ++ cy_val :: nil) by (rewrite app_assoc; reflexivity).
  sep_apply (UIntArray_full_to_mpd_store_Z_compact rp rn
    (l ++ l_out ++ cy_val :: nil)
    (Zabs (z * 2 ^ bits))); try assumption.
  replace (-(rn - 0)) with (- rn) by lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    assert (Hpow_bits_pos : 0 < 2 ^ bits).
    { apply Z.pow_pos_nonneg; lia. }
    assert (Hprod_neg : z * 2 ^ bits < 0).
    { apply Z.mul_neg_pos; lia. }
    unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_mul_2exp_return_wit_3 : mpz_mul_2exp_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  subst u__mp_alloc.
  subst u__mp_d.
  assert (Hz_nonneg : 0 <= z) by (unfold same_sign in PreH9; lia).
  assert (Hbits_eq : bits = 32 * limbs + shift).
  { rewrite (Z.quot_rem' bits 32) at 1. lia. }
  assert (Hpow_eq : 2 ^ bits = UINT_MOD ^ limbs * 2 ^ shift).
  {
    unfold UINT_MOD.
    rewrite Hbits_eq.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_mul_r by lia.
    reflexivity.
  }
  pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_in PreH23) as Hin_bound.
  rewrite PreH22 in Hin_bound.
  pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH27) as Hout_bound.
  rewrite PreH26 in Hout_bound.
  assert (Hshift_bound : 0 <= 2 ^ shift < UINT_MOD).
  {
    split.
    - apply Z.pow_nonneg; lia.
    - unfold UINT_MOD.
      change 4294967296 with (2 ^ 32).
      apply Z.pow_lt_mono_r; lia.
  }
  assert (HA_bound :
    0 <= Zabs z * 2 ^ shift < UINT_MOD ^ (un + 1)).
  {
    replace (UINT_MOD ^ (un + 1)) with (UINT_MOD ^ un * UINT_MOD).
    - nia.
    - rewrite Z.pow_add_r by (unfold UINT_MOD; lia).
      ring.
  }
  assert (Hpow_un_pos : 0 < UINT_MOD ^ un).
  { apply Z.pow_pos_nonneg; unfold UINT_MOD; lia. }
  assert (Hcy_bound : 0 <= cy_val < UINT_MOD).
  { nia. }
  assert (Hlen_join : Zlength (l ++ l_out ++ cy_val :: nil) = rn).
  {
    repeat rewrite Zlength_app.
    rewrite PreH2, PreH26.
    rewrite Zlength_cons, Zlength_nil.
    lia.
  }
  assert (Hbound_join : list_within_bound UINT_MOD (l ++ l_out ++ cy_val :: nil)).
  {
    rewrite app_assoc.
    apply list_within_bound_app_single.
    - apply list_within_bound_concat; assumption.
    - exact Hcy_bound.
  }
  assert (Hval_join :
    list_to_Z UINT_MOD (l ++ l_out ++ cy_val :: nil) =
    Zabs (z * 2 ^ bits)).
  {
    rewrite !list_to_Z_app by exact UINT_MOD_pos.
    rewrite list_to_Z_cons, list_to_Z_nil.
    rewrite PreH2, PreH4, PreH26.
    replace (cy_val + UINT_MOD * 0) with cy_val by ring.
    replace (0 + (list_to_Z UINT_MOD l_out + cy_val * UINT_MOD ^ un) *
             UINT_MOD ^ limbs)
      with ((list_to_Z UINT_MOD l_out + cy_val * UINT_MOD ^ un) *
             UINT_MOD ^ limbs) by ring.
    rewrite PreH28.
    rewrite Hpow_eq.
    rewrite Z.abs_mul.
    replace (Zabs (2 ^ bits)) with (2 ^ bits)
      by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
    nia.
  }
  assert (Hlast_join : last (l ++ l_out ++ cy_val :: nil) 1 >= 1).
  {
    rewrite app_assoc.
    rewrite last_last.
    nia.
  }
  assert (Hcompact_join :
    is_compact_Z UINT_MOD (Zabs (z * 2 ^ bits)) rn).
  {
    eapply is_compact_Z_from_full_last with
      (data := l ++ l_out ++ cy_val :: nil);
      try exact Hlen_join; try exact Hbound_join; try exact Hval_join;
      try exact Hlast_join; lia.
  }
  unfold store_Z.
  Exists rp rn (Z.max rn cap).
  replace (Zabs rn) with rn by lia.
  sep_apply UIntArray.full_to_seg.
  rewrite <- (UIntArray.seg_shift rp limbs 0 un l_out).
  replace (limbs + 0) with limbs by lia.
  replace (limbs + un) with (rn - 1) by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 limbs (rn - 1) l l_out); try lia.
  sep_apply_l_atomic (UIntArray.seg_single rp (rn - 1) cy_val).
  replace (rn - 1 + 1) with rn by lia.
  sep_apply_l_atomic (UIntArray.seg_to_full rp (rn - 1) rn (cy_val :: nil)).
  replace (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) 1 (cy_val :: nil))
    with (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) (rn - (rn - 1)) (cy_val :: nil))
    by (f_equal; lia).
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 (rn - 1) (l ++ l_out)).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (rn - 1 - 0) with (rn - 1) by lia.
  sep_apply (UIntArray.full_merge_to_full rp (rn - 1) rn
    (l ++ l_out) (cy_val :: nil)); try lia.
  replace ((l ++ l_out) ++ cy_val :: nil)
    with (l ++ l_out ++ cy_val :: nil) by (rewrite app_assoc; reflexivity).
  sep_apply (UIntArray_full_to_mpd_store_Z_compact rp rn
    (l ++ l_out ++ cy_val :: nil)
    (Zabs (z * 2 ^ bits))); try assumption.
  replace (rn - 0) with rn by lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    assert (Hprod_nonneg : 0 <= z * 2 ^ bits).
    { apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]. }
    unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_mul_2exp_return_wit_4 : mpz_mul_2exp_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  subst u__mp_alloc.
  subst u__mp_d.
  assert (Hz_neg : z < 0) by (unfold same_sign in PreH9; lia).
  assert (Hbits_eq : bits = 32 * limbs + shift).
  { rewrite (Z.quot_rem' bits 32) at 1. lia. }
  assert (Hpow_eq : 2 ^ bits = UINT_MOD ^ limbs * 2 ^ shift).
  {
    unfold UINT_MOD.
    rewrite Hbits_eq.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_mul_r by lia.
    reflexivity.
  }
  pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l_in PreH23 PreH25)
    as [Hin_lo Hin_hi].
  rewrite PreH22 in Hin_lo, Hin_hi.
  pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH27) as Hout_bound.
  rewrite PreH26 in Hout_bound.
  assert (Hshift_bound : 1 <= 2 ^ shift < UINT_MOD).
  {
    split.
    - change 1 with (2 ^ 0).
      apply Z.pow_le_mono_r; lia.
    - unfold UINT_MOD.
      change 4294967296 with (2 ^ 32).
      apply Z.pow_lt_mono_r; lia.
  }
  assert (Hval_shift :
    Zabs z * 2 ^ shift = list_to_Z UINT_MOD l_out).
  { rewrite <- PreH28. rewrite PreH5. ring. }
  assert (Hlen_join : Zlength (l ++ l_out ++ cy_val :: nil) = rn).
  {
    repeat rewrite Zlength_app.
    rewrite PreH2, PreH26.
    rewrite Zlength_cons, Zlength_nil.
    lia.
  }
  assert (Hbound_join : list_within_bound UINT_MOD (l ++ l_out ++ cy_val :: nil)).
  {
    rewrite app_assoc.
    apply list_within_bound_app_single.
    - apply list_within_bound_concat; assumption.
    - rewrite PreH5.
      unfold UINT_MOD; lia.
  }
  assert (Hval_join :
    list_to_Z UINT_MOD (l ++ l_out ++ cy_val :: nil) =
    Zabs (z * 2 ^ bits)).
  {
    rewrite !list_to_Z_app by exact UINT_MOD_pos.
    rewrite list_to_Z_cons, list_to_Z_nil.
    rewrite PreH2, PreH4, PreH26.
    rewrite PreH5.
    replace (0 + UINT_MOD * 0) with 0 by ring.
    replace (0 + (list_to_Z UINT_MOD l_out + 0 * UINT_MOD ^ un) *
             UINT_MOD ^ limbs)
      with ((list_to_Z UINT_MOD l_out) * UINT_MOD ^ limbs) by ring.
    rewrite <- Hval_shift.
    rewrite Hpow_eq.
    rewrite Z.abs_mul.
    replace (Zabs (2 ^ bits)) with (2 ^ bits)
      by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
    rewrite Z.abs_neq by lia.
    nia.
  }
  assert (Hhigh_zero :
    Znth (rn - 1) (l ++ l_out ++ cy_val :: nil) 0 = 0).
  {
    rewrite app_assoc.
    rewrite app_Znth2.
    - replace (rn - 1 - Zlength (l ++ l_out)) with 0 by
        (rewrite Zlength_app, PreH2, PreH26; lia).
      simpl.
      exact PreH5.
    - rewrite Zlength_app, PreH2, PreH26.
      lia.
  }
  assert (Hcompact_join :
    is_compact_Z UINT_MOD (Zabs (z * 2 ^ bits)) (rn - 1)).
  {
    apply is_compact_Z_from_bounds; [unfold UINT_MOD; lia | lia |].
    right.
    split; [lia |].
    split.
    - rewrite Hpow_eq.
      rewrite Z.abs_mul.
      replace (Zabs (2 ^ bits)) with (2 ^ bits)
        by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
      rewrite Z.abs_neq by lia.
      replace (UINT_MOD ^ (rn - 1 - 1))
        with (UINT_MOD ^ (un - 1) * UINT_MOD ^ limbs).
      + nia.
      + replace (rn - 1 - 1) with ((un - 1) + limbs) by lia.
        rewrite Z.pow_add_r by (unfold UINT_MOD; lia).
        f_equal; lia.
    - rewrite Hpow_eq.
      rewrite Z.abs_mul.
      replace (Zabs (2 ^ bits)) with (2 ^ bits)
        by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
      rewrite Z.abs_neq by lia.
      replace (UINT_MOD ^ (rn - 1))
        with (UINT_MOD ^ un * UINT_MOD ^ limbs).
      + rewrite <- Hval_shift in Hout_bound.
        nia.
      + replace (rn - 1) with (un + limbs) by lia.
        rewrite Z.pow_add_r by (unfold UINT_MOD; lia).
        f_equal; lia.
  }
  unfold store_Z.
  Exists rp (-(rn - 1)) (Z.max rn cap).
  replace (Zabs (-(rn - 1))) with (rn - 1) by lia.
  sep_apply UIntArray.full_to_seg.
  rewrite <- (UIntArray.seg_shift rp limbs 0 un l_out).
  replace (limbs + 0) with limbs by lia.
  replace (limbs + un) with (rn - 1) by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 limbs (rn - 1) l l_out); try lia.
  sep_apply_l_atomic (UIntArray.seg_single rp (rn - 1) cy_val).
  replace (rn - 1 + 1) with rn by lia.
  sep_apply_l_atomic (UIntArray.seg_to_full rp (rn - 1) rn (cy_val :: nil)).
  replace (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) 1 (cy_val :: nil))
    with (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) (rn - (rn - 1)) (cy_val :: nil))
    by (f_equal; lia).
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 (rn - 1) (l ++ l_out)).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (rn - 1 - 0) with (rn - 1) by lia.
  sep_apply (UIntArray.full_merge_to_full rp (rn - 1) rn
    (l ++ l_out) (cy_val :: nil)); try lia.
  replace ((l ++ l_out) ++ cy_val :: nil)
    with (l ++ l_out ++ cy_val :: nil) by (rewrite app_assoc; reflexivity).
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact rp rn
    (l ++ l_out ++ cy_val :: nil)
    (Zabs (z * 2 ^ bits)) (Z.max rn cap)); try assumption; try lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    assert (Hpow_bits_pos : 0 < 2 ^ bits).
    { apply Z.pow_pos_nonneg; lia. }
    assert (Hprod_neg : z * 2 ^ bits < 0).
    { apply Z.mul_neg_pos; lia. }
    unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_mul_2exp_return_wit_5 : mpz_mul_2exp_return_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  subst u__mp_alloc.
  subst u__mp_d.
  assert (Hz_nonneg : 0 <= z) by (unfold same_sign in PreH9; lia).
  assert (Hbits_eq : bits = 32 * limbs + shift).
  { rewrite (Z.quot_rem' bits 32) at 1. lia. }
  assert (Hpow_eq : 2 ^ bits = UINT_MOD ^ limbs * 2 ^ shift).
  {
    unfold UINT_MOD.
    rewrite Hbits_eq.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_mul_r by lia.
    reflexivity.
  }
  pose proof (list_to_Z_compact_bound UINT_MOD UINT_MOD_pos l_in PreH23 PreH25)
    as [Hin_lo Hin_hi].
  rewrite PreH22 in Hin_lo, Hin_hi.
  pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH27) as Hout_bound.
  rewrite PreH26 in Hout_bound.
  assert (Hshift_bound : 1 <= 2 ^ shift < UINT_MOD).
  {
    split.
    - change 1 with (2 ^ 0).
      apply Z.pow_le_mono_r; lia.
    - unfold UINT_MOD.
      change 4294967296 with (2 ^ 32).
      apply Z.pow_lt_mono_r; lia.
  }
  assert (Hval_shift :
    Zabs z * 2 ^ shift = list_to_Z UINT_MOD l_out).
  { rewrite <- PreH28. rewrite PreH5. ring. }
  assert (Hlen_join : Zlength (l ++ l_out ++ cy_val :: nil) = rn).
  {
    repeat rewrite Zlength_app.
    rewrite PreH2, PreH26.
    rewrite Zlength_cons, Zlength_nil.
    lia.
  }
  assert (Hbound_join : list_within_bound UINT_MOD (l ++ l_out ++ cy_val :: nil)).
  {
    rewrite app_assoc.
    apply list_within_bound_app_single.
    - apply list_within_bound_concat; assumption.
    - rewrite PreH5.
      unfold UINT_MOD; lia.
  }
  assert (Hval_join :
    list_to_Z UINT_MOD (l ++ l_out ++ cy_val :: nil) =
    Zabs (z * 2 ^ bits)).
  {
    rewrite !list_to_Z_app by exact UINT_MOD_pos.
    rewrite list_to_Z_cons, list_to_Z_nil.
    rewrite PreH2, PreH4, PreH26.
    rewrite PreH5.
    replace (0 + UINT_MOD * 0) with 0 by ring.
    replace (0 + (list_to_Z UINT_MOD l_out + 0 * UINT_MOD ^ un) *
             UINT_MOD ^ limbs)
      with ((list_to_Z UINT_MOD l_out) * UINT_MOD ^ limbs) by ring.
    rewrite <- Hval_shift.
    rewrite Hpow_eq.
    rewrite Z.abs_mul.
    replace (Zabs (2 ^ bits)) with (2 ^ bits)
      by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
    nia.
  }
  assert (Hhigh_zero :
    Znth (rn - 1) (l ++ l_out ++ cy_val :: nil) 0 = 0).
  {
    rewrite app_assoc.
    rewrite app_Znth2.
    - replace (rn - 1 - Zlength (l ++ l_out)) with 0 by
        (rewrite Zlength_app, PreH2, PreH26; lia).
      simpl.
      exact PreH5.
    - rewrite Zlength_app, PreH2, PreH26.
      lia.
  }
  assert (Hcompact_join :
    is_compact_Z UINT_MOD (Zabs (z * 2 ^ bits)) (rn - 1)).
  {
    apply is_compact_Z_from_bounds; [unfold UINT_MOD; lia | lia |].
    right.
    split; [lia |].
    split.
    - rewrite Hpow_eq.
      rewrite Z.abs_mul.
      replace (Zabs (2 ^ bits)) with (2 ^ bits)
        by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
      replace (UINT_MOD ^ (rn - 1 - 1))
        with (UINT_MOD ^ (un - 1) * UINT_MOD ^ limbs).
      + nia.
      + replace (rn - 1 - 1) with ((un - 1) + limbs) by lia.
        rewrite Z.pow_add_r by (unfold UINT_MOD; lia).
        f_equal; lia.
    - rewrite Hpow_eq.
      rewrite Z.abs_mul.
      replace (Zabs (2 ^ bits)) with (2 ^ bits)
        by (rewrite Z.abs_eq; [reflexivity | apply Z.pow_nonneg; lia]).
      replace (UINT_MOD ^ (rn - 1))
        with (UINT_MOD ^ un * UINT_MOD ^ limbs).
      + rewrite <- Hval_shift in Hout_bound.
        nia.
      + replace (rn - 1) with (un + limbs) by lia.
        rewrite Z.pow_add_r by (unfold UINT_MOD; lia).
        f_equal; lia.
  }
  unfold store_Z.
  Exists rp (rn - 1) (Z.max rn cap).
  replace (Zabs (rn - 1)) with (rn - 1) by lia.
  sep_apply UIntArray.full_to_seg.
  rewrite <- (UIntArray.seg_shift rp limbs 0 un l_out).
  replace (limbs + 0) with limbs by lia.
  replace (limbs + un) with (rn - 1) by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 limbs (rn - 1) l l_out); try lia.
  sep_apply_l_atomic (UIntArray.seg_single rp (rn - 1) cy_val).
  replace (rn - 1 + 1) with rn by lia.
  sep_apply_l_atomic (UIntArray.seg_to_full rp (rn - 1) rn (cy_val :: nil)).
  replace (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) 1 (cy_val :: nil))
    with (UIntArray.full (rp + (rn - 1) * sizeof(UINT)) (rn - (rn - 1)) (cy_val :: nil))
    by (f_equal; lia).
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 (rn - 1) (l ++ l_out)).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (rn - 1 - 0) with (rn - 1) by lia.
  sep_apply (UIntArray.full_merge_to_full rp (rn - 1) rn
    (l ++ l_out) (cy_val :: nil)); try lia.
  replace ((l ++ l_out) ++ cy_val :: nil)
    with (l ++ l_out ++ cy_val :: nil) by (rewrite app_assoc; reflexivity).
  sep_apply (UIntArray_full_high_zero_to_mpd_store_Z_compact rp rn
    (l ++ l_out ++ cy_val :: nil)
    (Zabs (z * 2 ^ bits)) (Z.max rn cap)); try assumption; try lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    assert (Hprod_nonneg : 0 <= z * 2 ^ bits).
    { apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]. }
    unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_mul_2exp_return_wit_6 : mpz_mul_2exp_return_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  subst u__mp_alloc.
  subst u__mp_d.
  assert (Hz_neg : z < 0) by (unfold same_sign in PreH8; lia).
  assert (Hbits_eq : bits = 32 * limbs).
  { rewrite (Z.quot_rem' bits 32) at 1. lia. }
  assert (Hpow_eq : 2 ^ bits = UINT_MOD ^ limbs).
  {
    unfold UINT_MOD.
    rewrite Hbits_eq.
    rewrite Z.pow_mul_r by lia.
    reflexivity.
  }
  assert (Hpow_pos : 0 < 2 ^ bits).
  { apply Z.pow_pos_nonneg; lia. }
  assert (Hres_neg : z * 2 ^ bits < 0).
  { apply Z.mul_neg_pos; lia. }
  assert (Hsub_l : sublist 0 un l = l).
  { rewrite sublist_self by lia. reflexivity. }
  assert (Hbound_sub : list_within_bound UINT_MOD (sublist 0 un l)).
  { rewrite Hsub_l. exact PreH20. }
  assert (Hlen_join : Zlength (l_2 ++ sublist 0 un l) = rn).
  { rewrite Zlength_app, PreH2. rewrite Zlength_sublist by lia. lia. }
  assert (Hbound_join : list_within_bound UINT_MOD (l_2 ++ sublist 0 un l)).
  {
    clear -PreH3 Hbound_sub.
    induction l_2; simpl in *; auto.
    destruct PreH3 as [? ?].
    split; auto.
  }
  assert (Hval_join :
    list_to_Z UINT_MOD (l_2 ++ sublist 0 un l) =
    Zabs (z * 2 ^ bits)).
  {
    rewrite list_to_Z_app by exact UINT_MOD_pos.
    rewrite PreH4, Hsub_l, PreH21, PreH2.
    rewrite <- Hpow_eq.
    rewrite Z.abs_mul.
    replace (Zabs (2 ^ bits)) with (2 ^ bits)
      by (rewrite Z.abs_eq; [reflexivity | lia]).
    ring.
  }
  assert (Hlast_join : last (l_2 ++ sublist 0 un l) 1 >= 1).
  {
    rewrite (list_last_eq_Znth_last (l_2 ++ sublist 0 un l) rn)
      by (try exact Hlen_join; lia).
    rewrite app_Znth2 by (rewrite PreH2; lia).
    rewrite PreH2.
    replace (rn - 1 - limbs) with (un - 1) by lia.
    rewrite Hsub_l.
    rewrite <- (list_last_eq_Znth_last l un); try lia.
  }
  assert (Hcompact_join :
    is_compact_Z UINT_MOD (Zabs (z * 2 ^ bits)) rn).
  {
    eapply is_compact_Z_from_full_last with
      (data := l_2 ++ sublist 0 un l);
      try exact Hlen_join; try exact Hbound_join; try exact Hval_join;
      try exact Hlast_join; lia.
  }
  unfold store_Z.
  Exists rp (-rn) (Z.max rn cap).
  replace (Zabs (- rn)) with rn by lia.
  sep_apply UIntArray.full_to_seg.
  rewrite <- (UIntArray.seg_shift rp limbs 0 un (sublist 0 un l)).
  replace (limbs + 0) with limbs by lia.
  replace (limbs + un) with rn by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 limbs rn
    l_2 (sublist 0 un l)); try lia.
  sep_apply (UIntArray.seg_to_full rp 0 rn
    (l_2 ++ sublist 0 un l)).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (rn - 0) with rn by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact rp rn
    (l_2 ++ sublist 0 un l)
    (Zabs (z * 2 ^ bits))); try assumption.
  replace (un + limbs) with rn by lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_mul_2exp_return_wit_7 : mpz_mul_2exp_return_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  subst u__mp_alloc.
  subst u__mp_d.
  assert (Hsize_pos : size > 0) by lia.
  assert (Hz_nonneg : 0 <= z) by (unfold same_sign in PreH8; lia).
  assert (Hzabs : Zabs z = z) by lia.
  assert (Hbits_eq : bits = 32 * limbs).
  { rewrite (Z.quot_rem' bits 32) at 1. lia. }
  assert (Hpow_eq : 2 ^ bits = UINT_MOD ^ limbs).
  {
    unfold UINT_MOD.
    rewrite Hbits_eq.
    rewrite Z.pow_mul_r by lia.
    reflexivity.
  }
  assert (Hsub_l : sublist 0 un l = l).
  { rewrite sublist_self by lia. reflexivity. }
  assert (Hbound_sub : list_within_bound UINT_MOD (sublist 0 un l)).
  { rewrite Hsub_l. exact PreH20. }
  assert (Hlen_join : Zlength (l_2 ++ sublist 0 un l) = rn).
  { rewrite Zlength_app, PreH2. rewrite Zlength_sublist by lia. lia. }
  assert (Hbound_join : list_within_bound UINT_MOD (l_2 ++ sublist 0 un l)).
  {
    clear -PreH3 Hbound_sub.
    induction l_2; simpl in *; auto.
    destruct PreH3 as [? ?].
    split; auto.
  }
  assert (Hval_join :
    list_to_Z UINT_MOD (l_2 ++ sublist 0 un l) =
    Zabs (z * 2 ^ bits)).
  {
    rewrite list_to_Z_app by exact UINT_MOD_pos.
    rewrite PreH4, Hsub_l, PreH21, PreH2, Hzabs.
    rewrite <- Hpow_eq.
    rewrite Z.abs_eq by
      (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
    ring.
  }
  assert (Hlast_join : last (l_2 ++ sublist 0 un l) 1 >= 1).
  {
    rewrite (list_last_eq_Znth_last (l_2 ++ sublist 0 un l) rn)
      by (try exact Hlen_join; lia).
    rewrite app_Znth2 by (rewrite PreH2; lia).
    rewrite PreH2.
    replace (rn - 1 - limbs) with (un - 1) by lia.
    rewrite Hsub_l.
    rewrite <- (list_last_eq_Znth_last l un); try lia.
  }
  assert (Hcompact_join :
    is_compact_Z UINT_MOD (Zabs (z * 2 ^ bits)) rn).
  {
    eapply is_compact_Z_from_full_last with
      (data := l_2 ++ sublist 0 un l);
      try exact Hlen_join; try exact Hbound_join; try exact Hval_join;
      try exact Hlast_join; lia.
  }
  unfold store_Z.
  Exists rp rn (Z.max rn cap).
  replace (Zabs rn) with rn by lia.
  sep_apply UIntArray.full_to_seg.
  rewrite <- (UIntArray.seg_shift rp limbs 0 un (sublist 0 un l)).
  replace (limbs + 0) with limbs by lia.
  replace (limbs + un) with rn by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 limbs rn
    l_2 (sublist 0 un l)); try lia.
  sep_apply (UIntArray.seg_to_full rp 0 rn
    (l_2 ++ sublist 0 un l)).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (rn - 0) with rn by lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact rp rn
    (l_2 ++ sublist 0 un l)
    (Zabs (z * 2 ^ bits))); try assumption.
  replace (un + limbs) with rn by lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_1_pure_split_goal_1 : mpz_mul_2exp_partial_solve_wit_1_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_1_pure : mpz_mul_2exp_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_compact_range UINT_MOD ptr (Zabs z) (Zabs size)).
  Intros_p Habs_range.
  change Int.max_unsigned with 4294967295 in Habs_range.
  assert (4294967295 / 4 + 1 = 1073741824) as Hcalc by reflexivity.
  rewrite Hcalc in Habs_range.
  assert (Habs_bound : Zabs size <= 2147483647) by nia.
  pose proof (proj1 (Z.abs_le size 2147483647) Habs_bound) as Hrange.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_1 : mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_2 : mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    assert (Hsize_pos : 0 < Zabs size) by lia.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact Hsize_pos).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH19.
  pose proof (PreH19 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hrem_range : 0 <= bits % 32 < 32).
  { apply Z.rem_bound_pos; lia. }
  assert (Hunsigned : unsigned_last_nbits (bits % 32) 32 = bits % 32).
  { apply unsigned_last_nbits_eq. change (2 ^ 32) with 4294967296. lia. }
  assert (Hshift_zero : unsigned_last_nbits (bits % 32) 32 = 0) by lia.
  assert (Hrem0 : bits % 32 = 0) by (rewrite Hunsigned in Hshift_zero; lia).
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [lia | congruence].
  }
  assert (Hsigned : signed_last_nbits (bits ÷ 32) 32 = bits ÷ 32).
  { apply signed_last_nbits_eq; [lia | exact Hbits_div_range]. }
  rewrite Hsigned in *.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_3_pure : mpz_mul_2exp_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_1.
  + Goal_apply proof_of_mpz_mul_2exp_partial_solve_wit_3_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_1 : mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_2 : mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    assert (Hsize_pos : 0 < Zabs size) by lia.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact Hsize_pos).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH19.
  pose proof (PreH19 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hrem_range : 0 <= bits % 32 < 32).
  { apply Z.rem_bound_pos; lia. }
  assert (Hunsigned : unsigned_last_nbits (bits % 32) 32 = bits % 32).
  { apply unsigned_last_nbits_eq. change (2 ^ 32) with 4294967296. lia. }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz].
  {
    rewrite Hrem0 in PreH14.
    change (unsigned_last_nbits 0 32) with 0 in PreH14.
    lia.
  }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [congruence | lia].
  }
  assert (Hsigned : signed_last_nbits (bits ÷ 32) 32 = bits ÷ 32).
  { apply signed_last_nbits_eq; [lia | exact Hbits_div_range]. }
  rewrite Hsigned in *.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_2exp_partial_solve_wit_4_pure : mpz_mul_2exp_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_1.
  + Goal_apply proof_of_mpz_mul_2exp_partial_solve_wit_4_pure_split_goal_2.
Qed.
