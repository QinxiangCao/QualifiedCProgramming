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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpz_gcd_entail_wit_1 : mpz_gcd_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr (Zabs zu) (Zabs size) ltac:(lia)).
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr_2 (Zabs zv) (Zabs size_2) ltac:(lia)).
  Intros.
  sep_apply (store_Z_from_fields u ptr size cap zu PreH6 PreH5).
  sep_apply (store_Z_from_fields v ptr_2 size_2 cap_2 zv PreH3 PreH2).
  prop_apply (one_store_Z_implies_headroom u zu).
  Intros.
  assert (Hzu_nonzero : zu <> 0) by lia.
  match goal with
  | Hhead : mpz_one_limb_headroom zu |- _ =>
      pose proof
        (mpz_one_limb_headroom_gcd_l zu zv Hzu_nonzero Hhead)
        as Hgcd_headroom
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_2_1 : mpz_gcd_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) (Zabs size_3) cap_3).
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr (Zabs rv) (Zabs size_3) ltac:(lia)).
  Intros.
  unfold mpz_div_qr_math in PreH4.
  destruct PreH4 as [PreH4 | [PreH4 | PreH4]].
  2,3: unfold mpz_div_qr_math_floor, mpz_div_qr_math_ceil,
      GMP_DIV_TRUNC, GMP_DIV_FLOOR, GMP_DIV_CEIL in PreH4; lia.
  destruct PreH4 as [Hzd [_ [Hdiv [Hrem Hsign]]]].
  assert (Hrvnz : rv <> 0).
  { intro Hzero. subst rv. change (Zabs 0) with 0 in H. lia. }
  assert (Hrvpos : rv > 0).
  { destruct Hsign as [Hzero | Hsame].
    - contradiction.
    - unfold same_sign in Hsame. lia.
  }
  assert (Hrvlt : rv < odd).
  { rewrite Z.abs_eq in Hrem by lia.
    rewrite Z.abs_eq in Hrem by lia.
    lia.
  }
  assert (Hgcd_next :
    Zgcd zu zv = 2 ^ retval_3 * Zgcd rv odd).
  { rewrite Z.gcd_comm.
    apply (gmp_gcd_make_odd_tdiv_left_ge
      zv zu odd_2 odd qv rv retval_4 retval_3);
      try lia; try assumption. }
  assert (Hfit_next :
    mpz_mul_2exp_fits (Zgcd rv odd) retval_3).
  { eapply (mpz_one_limb_headroom_mul_2exp_fits
      (Zgcd rv odd) retval_3 (Zgcd zu zv)).
    - pose proof (Z.gcd_nonneg rv odd).
      destruct (Z.eq_dec (Zgcd rv odd) 0) as [Hg0 | Hg0]; [|lia].
      apply Z.gcd_eq_0_l in Hg0.
      lia.
    - lia.
    - exact Hgcd_next.
    - exact PreH23. }
  Exists rv odd.
  split_pure_spatial.
  - sep_apply (store_Z_from_fields retval ptr size_3 cap_3 rv PreH3 PreH2).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_2_2 : mpz_gcd_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) (Zabs size_3) cap_3).
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr (Zabs rv) (Zabs size_3) ltac:(lia)).
  Intros.
  unfold mpz_div_qr_math in PreH4.
  destruct PreH4 as [PreH4 | [PreH4 | PreH4]].
  2,3: unfold mpz_div_qr_math_floor, mpz_div_qr_math_ceil,
      GMP_DIV_TRUNC, GMP_DIV_FLOOR, GMP_DIV_CEIL in PreH4; lia.
  destruct PreH4 as [Hzd [_ [Hdiv [Hrem Hsign]]]].
  assert (Hrvnz : rv <> 0).
  { intro Hzero. subst rv. change (Zabs 0) with 0 in H. lia. }
  assert (Hrvpos : rv > 0).
  { destruct Hsign as [Hzero | Hsame].
    - contradiction.
    - unfold same_sign in Hsame. lia.
  }
  assert (Hrvlt : rv < odd).
  { rewrite Z.abs_eq in Hrem by lia.
    rewrite Z.abs_eq in Hrem by lia.
    lia.
  }
  assert (Hgcd_next :
    Zgcd zu zv = 2 ^ retval_4 * Zgcd rv odd).
  { rewrite Z.gcd_comm.
    apply (gmp_gcd_make_odd_tdiv_right_ge
      zv zu odd_2 odd qv rv retval_4 retval_3);
      try lia; try assumption. }
  assert (Hfit_next :
    mpz_mul_2exp_fits (Zgcd rv odd) retval_4).
  { eapply (mpz_one_limb_headroom_mul_2exp_fits
      (Zgcd rv odd) retval_4 (Zgcd zu zv)).
    - pose proof (Z.gcd_nonneg rv odd).
      destruct (Z.eq_dec (Zgcd rv odd) 0) as [Hg0 | Hg0]; [|lia].
      apply Z.gcd_eq_0_l in Hg0.
      lia.
    - lia.
    - exact Hgcd_next.
    - exact PreH23. }
  Exists rv odd.
  split_pure_spatial.
  - sep_apply (store_Z_from_fields retval ptr size_3 cap_3 rv PreH3 PreH2).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_2_3 : mpz_gcd_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) (Zabs size_3) cap_3).
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr (Zabs rv) (Zabs size_3) ltac:(lia)).
  Intros.
  unfold mpz_div_qr_math in PreH4.
  destruct PreH4 as [PreH4 | [PreH4 | PreH4]].
  2,3: unfold mpz_div_qr_math_floor, mpz_div_qr_math_ceil,
      GMP_DIV_TRUNC, GMP_DIV_FLOOR, GMP_DIV_CEIL in PreH4; lia.
  destruct PreH4 as [Hzd [_ [Hdiv [Hrem Hsign]]]].
  assert (Hrvnz : rv <> 0).
  { intro Hzero. subst rv. change (Zabs 0) with 0 in H. lia. }
  assert (Hrvpos : rv > 0).
  { destruct Hsign as [Hzero | Hsame].
    - contradiction.
    - unfold same_sign in Hsame. lia.
  }
  assert (Hrvlt : rv < odd_2).
  { rewrite Z.abs_eq in Hrem by lia.
    rewrite Z.abs_eq in Hrem by lia.
    lia.
  }
  assert (Hgcd_next :
    Zgcd zu zv = 2 ^ retval_3 * Zgcd rv odd_2).
  { apply (gmp_gcd_make_odd_tdiv_right_ge
      zu zv odd odd_2 qv rv retval_3 retval_4);
      try lia; try assumption. }
  assert (Hfit_next :
    mpz_mul_2exp_fits (Zgcd rv odd_2) retval_3).
  { eapply (mpz_one_limb_headroom_mul_2exp_fits
      (Zgcd rv odd_2) retval_3 (Zgcd zu zv)).
    - pose proof (Z.gcd_nonneg rv odd_2).
      destruct (Z.eq_dec (Zgcd rv odd_2) 0) as [Hg0 | Hg0]; [|lia].
      apply Z.gcd_eq_0_l in Hg0.
      lia.
    - lia.
    - exact Hgcd_next.
    - exact PreH23. }
  Exists rv odd_2.
  split_pure_spatial.
  - sep_apply (store_Z_from_fields retval ptr size_3 cap_3 rv PreH3 PreH2).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_2_4 : mpz_gcd_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) (Zabs size_3) cap_3).
  prop_apply (mpd_store_Z_compact_pos UINT_MOD UINT_MOD_pos ptr (Zabs rv) (Zabs size_3) ltac:(lia)).
  Intros.
  unfold mpz_div_qr_math in PreH4.
  destruct PreH4 as [PreH4 | [PreH4 | PreH4]].
  2,3: unfold mpz_div_qr_math_floor, mpz_div_qr_math_ceil,
      GMP_DIV_TRUNC, GMP_DIV_FLOOR, GMP_DIV_CEIL in PreH4; lia.
  destruct PreH4 as [Hzd [_ [Hdiv [Hrem Hsign]]]].
  assert (Hrvnz : rv <> 0).
  { intro Hzero. subst rv. change (Zabs 0) with 0 in H. lia. }
  assert (Hrvpos : rv > 0).
  { destruct Hsign as [Hzero | Hsame].
    - contradiction.
    - unfold same_sign in Hsame. lia.
  }
  assert (Hrvlt : rv < odd_2).
  { rewrite Z.abs_eq in Hrem by lia.
    rewrite Z.abs_eq in Hrem by lia.
    lia.
  }
  assert (Hgcd_next :
    Zgcd zu zv = 2 ^ retval_4 * Zgcd rv odd_2).
  { apply (gmp_gcd_make_odd_tdiv_left_ge
      zu zv odd odd_2 qv rv retval_3 retval_4);
      try lia; try assumption. }
  assert (Hfit_next :
    mpz_mul_2exp_fits (Zgcd rv odd_2) retval_4).
  { eapply (mpz_one_limb_headroom_mul_2exp_fits
      (Zgcd rv odd_2) retval_4 (Zgcd zu zv)).
    - pose proof (Z.gcd_nonneg rv odd_2).
      destruct (Z.eq_dec (Zgcd rv odd_2) 0) as [Hg0 | Hg0]; [|lia].
      apply Z.gcd_eq_0_l in Hg0.
      lia.
    - lia.
    - exact Hgcd_next.
    - exact PreH23. }
  Exists rv odd_2.
  split_pure_spatial.
  - sep_apply (store_Z_from_fields retval ptr size_3 cap_3 rv PreH3 PreH2).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_4_1 : mpz_gcd_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_compact_bound ptr (Zabs odd) (Zabs size)).
  Intros.
  assert (Hgcd_next :
    Zgcd zu zv = 2 ^ gz_v * Zgcd tv_v odd).
  { rewrite PreH19.
    f_equal.
    rewrite PreH11.
    rewrite gmp_gcd_mul_pow2_odd_l; try lia.
    apply Z.gcd_comm. }
  assert (Hfit_next :
    mpz_mul_2exp_fits (Zgcd tv_v odd) gz_v).
  { replace (Zgcd tv_v odd) with (Zgcd tu_v tv_v).
    - exact PreH18.
    - rewrite PreH11.
      rewrite (Z.gcd_comm tv_v odd).
      symmetry.
      rewrite gmp_gcd_mul_pow2_odd_l; lia. }
  assert (Hodd_bound : odd <= UINT_MAX).
  { match goal with
    | Hbound : 0 <= Zabs odd < UINT_MOD ^ Zabs size |- _ =>
        change UINT_MOD with 4294967296 in Hbound;
        rewrite PreH1 in Hbound;
        change (Zabs 1) with 1 in Hbound;
        change (4294967296 ^ 1) with 4294967296 in Hbound
    end.
    change UINT_MAX with 4294967295.
    lia. }
  Exists tv_v odd.
  split_pure_spatial.
  - sep_apply (store_Z_from_fields tv ptr size cap odd PreH3 PreH2).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_4_2 : mpz_gcd_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_compact_bound ptr (Zabs tv_v) (Zabs size)).
  Intros.
  assert (Hgcd_next :
    Zgcd zu zv = 2 ^ gz_v * Zgcd odd tv_v).
  { rewrite PreH19.
    f_equal.
    rewrite PreH11.
    rewrite gmp_gcd_mul_pow2_odd_l; lia. }
  assert (Hfit_next :
    mpz_mul_2exp_fits (Zgcd odd tv_v) gz_v).
  { replace (Zgcd odd tv_v) with (Zgcd tu_v tv_v).
    - exact PreH18.
    - rewrite PreH11.
      symmetry.
      rewrite gmp_gcd_mul_pow2_odd_l; lia. }
  assert (Htv_bound : tv_v <= UINT_MAX).
  { match goal with
    | Hbound : 0 <= Zabs tv_v < UINT_MOD ^ Zabs size |- _ =>
        change UINT_MOD with 4294967296 in Hbound;
        rewrite PreH1 in Hbound;
        change (Zabs 1) with 1 in Hbound;
        change (4294967296 ^ 1) with 4294967296 in Hbound
    end.
    change UINT_MAX with 4294967295.
    lia. }
  Exists odd tv_v.
  split_pure_spatial.
  - sep_apply (store_Z_from_fields tv ptr size cap tv_v PreH3 PreH2).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_5 : mpz_gcd_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z at 2.
  Intros gptr gsize gcap.
  prop_apply (store_int_range (&(g # "__mpz_struct" ->ₛ"_mp_alloc")) gcap).
  Intros.
  Exists tu_v tv_v qv rv.
  Exists gptr gsize gcap.
  split_pure_spatial.
  - normalize.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial.
    all: try assumption; try reflexivity.
    all: change Int.min_signed with (-2147483648) in *.
    all: change Int.max_signed with 2147483647 in *.
    all: pose proof (Z.abs_nonneg gsize).
    all: lia.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_6 : mpz_gcd_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z_read0 at 1.
  Intros tptr tsize tcap.
  unfold mpd_store_Z_compact_read0 at 1.
  Intros tdata.
  destruct H1 as [Htval [Htlast [Htbound Htsize]]].
  unfold store_Z at 1.
  Intros vptr vsize vcap.
  unfold mpd_store_Z_compact at 1.
  Intros vdata.
  destruct H3 as [Hvval [Hvlast Hvbound]].
  rename H4 into Hvsize_abs.
  unfold mpz_div_qr_math in PreH5.
  destruct PreH5 as [Hdivmath | [Hdivmath | Hdivmath]].
  2,3: unfold mpz_div_qr_math_floor, mpz_div_qr_math_ceil,
      GMP_DIV_TRUNC, GMP_DIV_FLOOR, GMP_DIV_CEIL in Hdivmath; lia.
  destruct Hdivmath as [Hzd [_ [Hdiv [Hrem Hsign]]]].
  assert (Hrv_nonneg : 0 <= rv).
  {
    destruct Hsign as [Hrvzero | Hrvsign].
    - subst rv. lia.
    - destruct Hrvsign as [[Hrvge _] | [Hrvlt Htu_lt]]; lia.
  }
  assert (Hrv_lt_tv : rv < tv_v).
  {
    rewrite Z.abs_eq in Hrem by lia.
    rewrite Z.abs_eq in Hrem by lia.
    exact Hrem.
  }
  assert (Hrv_bound : Zabs rv <= 4294967295).
  {
    rewrite Z.abs_eq by lia.
    eapply Z.le_trans.
    - apply Z.lt_le_incl. exact Hrv_lt_tv.
    - exact PreH9.
  }
  pose proof (mpd_read0_data_uint_props tdata (Zabs rv) (Zabs tsize)
    Htval Htlast Htbound Htsize ltac:(split; [apply Z.abs_nonneg | exact Hrv_bound]))
    as [Htlen [Htbound0 [Htval0 Htznth]]].
  assert (Hvcompact : is_compact_Z UINT_MOD (Zabs tv_v) (Zlength vdata)).
  {
    unfold is_compact_Z.
    exists vdata.
    split; [exact Hvval |].
    split; [reflexivity |].
    split; [exact Hvbound | exact Hvlast].
  }
  assert (Hvcompact1 : is_compact_Z UINT_MOD (Zabs tv_v) 1).
  {
    apply (is_compact_Z_from_bounds UINT_MOD UINT_MOD_pos); [lia |].
    right.
    split; [lia |].
    change (1 - 1) with 0.
    change (UINT_MOD ^ 0) with 1.
    rewrite Z.abs_eq by lia.
    unfold UINT_MOD in *; lia.
  }
  assert (Hzabstv_pos : Zabs tv_v > 0) by (rewrite Z.abs_eq by lia; lia).
  pose proof (is_compact_Z_same_value_size_eq (Zabs tv_v) (Zlength vdata) 1
    Hzabstv_pos Hvcompact Hvcompact1) as Hvlen1.
  assert (Hsize1 : vsize = 1).
  {
    assert (Hsize_nonneg : 0 <= vsize).
    { unfold same_sign in H2. lia. }
    rewrite Z.abs_eq in Hvsize_abs by exact Hsize_nonneg.
    rewrite Hvlen1 in Hvsize_abs.
    lia.
  }
  destruct vdata as [|vd0 vdtail].
  - rewrite Zlength_nil in Hvlen1. discriminate.
  - assert (Htail0 : Zlength vdtail = 0).
    {
      rewrite Zlength_cons in Hvlen1.
      unfold Z.succ in Hvlen1.
      lia.
    }
    apply Zlength_nil_inv in Htail0.
    subst vdtail.
    rewrite list_to_Z_single in Hvval.
    subst vd0.
    assert (Hgcd_rem : Zgcd tu_v tv_v = Zgcd (Zabs rv) (Zabs tv_v)).
    {
      assert (Hmod : tu_v mod tv_v = rv).
      {
        rewrite Hdiv.
        replace (qv * tv_v + rv) with (rv + qv * tv_v) by ring.
        rewrite Z.mod_add by lia.
        apply Z.mod_small. lia.
      }
      rewrite Z.gcd_comm.
      rewrite <- (Z.gcd_mod tu_v tv_v) by lia.
      rewrite Hmod.
      rewrite Z.gcd_comm.
      rewrite Z.abs_eq by lia.
      rewrite Z.abs_eq by lia.
      apply Z.gcd_comm.
    }
    rewrite Hsize1.
    change (Zabs 1) with 1.
    change (Zlength (Zabs tv_v :: nil)) with 1.
    unfold mpd_store_list.
    rewrite Hvlen1.
    Exists (Zabs rv) (Zabs tv_v) tptr tsize tcap tdata vptr 1 vcap (Zabs tv_v :: nil) gsize gcap retval z__mp_alloc.
    split_pure_spatial.
    + rewrite Htsize.
      normalize.
      repeat cancel.
    + repeat split_pures; dump_pre_spatial;
        try assumption; try reflexivity; try lia.
      all: try solve [rewrite PreH2; reflexivity].
      all: try solve [
        change (Znth 0 (Zabs tv_v :: nil) 0) with (Zabs tv_v);
        rewrite Z.abs_eq by lia; lia
      ].
      all: try solve [rewrite Htznth; apply Z.abs_nonneg].
      all: try solve [rewrite Htznth; exact Hrv_bound].
      all: try solve [exact Htlast].
      all: try solve [exact Htbound].
      all: try solve [exact Hvbound].
      all: try solve [rewrite Htval, Htznth; reflexivity].
      all: try solve [rewrite list_to_Z_single; reflexivity].
      all: try solve [
        rewrite PreH12;
        rewrite Htznth;
        change (Znth 0 (Zabs tv_v :: nil) 0) with (Zabs tv_v);
        rewrite Hgcd_rem;
        rewrite Z.abs_eq by lia;
        rewrite Z.abs_eq by lia;
        reflexivity
      ].
      all: try solve [
        rewrite Htznth;
        change (Znth 0 (Zabs tv_v :: nil) 0) with (Zabs tv_v);
        rewrite <- Hgcd_rem;
        exact PreH11
      ].
      rewrite <- Hgcd_rem.
      exact PreH11.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_7 : mpz_gcd_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (UIntArray.full_to_seg tptr (Zmax (Zabs tsize) 1) (mpd_read0_data tdata)).
  sep_apply_l_atomic (UIntArray.seg_split_to_seg tptr 0 1 (Zmax (Zabs tsize) 1)
    (mpd_read0_data tdata)).
  - dump_pre_spatial.
    split; [lia | apply Z.le_max_r].
  - replace (1 - 0) with 1 by lia.
    replace (Zmax (Zabs tsize) 1 - 0) with (Zmax (Zabs tsize) 1) by lia.
    sep_apply_l_atomic (UIntArray.full_to_seg vptr 1 vdata).
    sep_apply_l_atomic (mpd_store_Z_compact_undef_tail_to_undef_split
      gp (Zabs old) (Zabs gsize) 1 (Z.max 1 gcap)).
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      transitivity gcap; [exact PreH9 | apply Z.le_max_r].
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      transitivity 1; [lia | apply Z.le_max_l].
    + rewrite (UIntArray.undef_full_unfold gp 0 (@nil Z)) by lia.
      replace (0 + 1) with 1 by lia.
      replace (gp + 0 * sizeof(UINT)) with gp by lia.
      rewrite (UIntArray.undef_seg_empty gp 1).
      replace (sublist 0 1 vdata) with vdata.
      2:{
        rewrite <- PreH18.
        rewrite sublist_self; reflexivity.
      }
      Exists rem tv_val tptr tsize tcap tdata vptr vsize vcap vdata gsize gcap g__mp_d g__mp_alloc.
      split_pure_spatial.
      * Intros.
        replace (sublist 0 1 vdata) with vdata.
        2:{
          rewrite <- PreH18.
          rewrite sublist_self; reflexivity.
        }
        normalize.
        repeat cancel.
      * repeat split_pures; dump_pre_spatial;
          try lia; try assumption; try reflexivity.
        all: try solve [rewrite PreH15; lia].
        all: try solve [rewrite PreH16; lia].
        all: try solve [rewrite PreH22, PreH15; reflexivity].
        all: try solve [rewrite PreH23, PreH16; reflexivity].
Qed.
