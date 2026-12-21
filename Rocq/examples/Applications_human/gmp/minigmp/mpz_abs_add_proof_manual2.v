From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_c_program.

Lemma proof_of_mpz_abs_add_return_wit_5_non_alias_split_goal_spatial : mpz_abs_add_return_wit_5_non_alias_split_goal_spatial.

Proof.

  LLM_pre_process ltac:(int_auto).

  pose proof (mpn_add_ret_0_or_1 aptr bptr rp (Zabs n_new) (Zabs m_new) val_r_out an bn retval

    ltac:(lia) ltac:(lia)) as Hadd_ret.

  prop_apply Hadd_ret.

  Intros.

  prop_apply (store_int_range (&( r # struct "__mpz_struct" ->ₛ "_mp_alloc"))).

  Intros.

  match goal with

  | Halloc : Int.min_signed <= r__mp_alloc <= Int.max_signed,

    Hz : r__mp_alloc = Z.max (Z.max (an + 1) 1) rcap |- _ =>

      assert (Han_int : an <= Int.max_signed) by (rewrite Hz in Halloc; lia)

  end.

  match goal with

  | Hret : retval = 0 \/ retval = 1 |- _ => destruct Hret as [Hret | Hret]; subst retval

  end.

  - assert (Hsize_ret : signed_last_nbits (unsigned_last_nbits an 32 + 0) 32 = an).

    {

      match goal with

      | Hc : is_compact_Z UINT_MOD (Zabs n_new) an |- _ =>

          pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos (Zabs n_new) an Hc)

            as [Han_nonneg _]

      end.

      assert (Han_u32 : 0 <= an < 2 ^ 32)

        by (change (2 ^ 32) with 4294967296; change Int.max_signed with 2147483647 in Han_int; lia).

      assert (Han_s32 : - 2 ^ (32 - 1) <= an < 2 ^ (32 - 1))

        by (change (2 ^ (32 - 1)) with 2147483648; change Int.max_signed with 2147483647 in Han_int; lia).

      rewrite (unsigned_last_nbits_eq an 32) by exact Han_u32.

      replace (an + 0) with an by lia.

      rewrite signed_last_nbits_eq.

      2:{ lia. }

      2:{ exact Han_s32. }

      lia.

    }

    prop_apply (mpd_store_Z_bound rp val_r_out an).

    Intros.

    assert (Hcompact_r : is_compact_Z UINT_MOD val_r_out an).

    {

      replace val_r_out with (Zabs n_new + Zabs m_new) by lia.

      replace an with (Z.max an bn) by lia.

      eapply is_compact_Z_add_0.

      - eassumption.

      - eassumption.

      - rewrite Z.max_l by lia; lia.

    }

    pose proof (Permutation_length_2 PreH23) as HP.

    destruct HP as [[Hpair1 Hpair2] | [Hpair1 Hpair2]].

    + unfold Prod2 in Hpair1, Hpair2.

      inversion Hpair1; inversion Hpair2; subst a n b m; clear Hpair1 Hpair2.

      unfold store_Z at 1.

      Exists aptr; Exists asize; Exists acap.

      unfold store_Z at 1.

      Exists bptr; Exists bsize; Exists bcap.

      unfold store_Z_remain_size.

      Exists rp; Exists rsize; Exists (Z.max (Z.max (an + 1) 1) rcap).

      rewrite Hsize_ret.

      replace (Zabs an) with an by lia.

      replace (Zabs (Zabs n_new + Zabs m_new)) with (Zabs n_new + Zabs m_new) by lia.

      replace (Zabs n_new + Zabs m_new) with val_r_out by lia.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact aptr (Zabs n_new) an);

        try assumption.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs m_new) bn);

        try assumption.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact rp val_r_out an);

        try assumption.

      sep_apply (store_uint_undef_store_uint (rp + an * sizeof ( UINT )) 0);

        try lia.

      sep_apply (UIntArray.undef_seg_single rp an); try lia.

      sep_apply UIntArray.undef_seg_merge_to_undef_seg; try lia.

      rewrite PreH34, PreH35.

      replace (Zabs asize) with an by lia.

      replace (Zabs bsize) with bn by lia.

      split_pure_spatial.

      * repeat cancel.

      * split_pures; dump_pre_spatial.

        all: try assumption; try (unfold same_sign; left; lia); lia.

    + unfold Prod2 in Hpair1, Hpair2.

      inversion Hpair1; inversion Hpair2; subst a n b m; clear Hpair1 Hpair2.

      unfold store_Z at 1.

      Exists bptr; Exists bsize; Exists bcap.

      unfold store_Z at 1.

      Exists aptr; Exists asize; Exists acap.

      unfold store_Z_remain_size.

      Exists rp; Exists rsize; Exists (Z.max (Z.max (an + 1) 1) rcap).

      rewrite Hsize_ret.

      replace (Zabs an) with an by lia.

      replace (Zabs (Zabs m_new + Zabs n_new)) with (Zabs m_new + Zabs n_new) by lia.

      replace (Zabs m_new + Zabs n_new) with val_r_out by lia.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs m_new) bn);

        try assumption.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact aptr (Zabs n_new) an);

        try assumption.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact rp val_r_out an);

        try assumption.

      sep_apply (store_uint_undef_store_uint (rp + an * sizeof ( UINT )) 0);

        try lia.

      sep_apply (UIntArray.undef_seg_single rp an); try lia.

      sep_apply UIntArray.undef_seg_merge_to_undef_seg; try lia.

      rewrite PreH34, PreH35.

      replace (Zabs asize) with an by lia.

      replace (Zabs bsize) with bn by lia.

      split_pure_spatial.

      * repeat cancel.

      * split_pures; dump_pre_spatial.

        all: try assumption; try (unfold same_sign; left; lia); lia.

  - assert (Han1 : an + 1 <= Int.max_signed).

    {

      match goal with

      | Halloc : Int.min_signed <= r__mp_alloc <= Int.max_signed,

        Hz : r__mp_alloc = Z.max (Z.max (an + 1) 1) rcap |- _ =>

          rewrite Hz in Halloc; lia

      end.

    }

    assert (Hsize_ret : signed_last_nbits (unsigned_last_nbits an 32 + 1) 32 = an + 1).

    {

      match goal with

      | Hc : is_compact_Z UINT_MOD (Zabs n_new) an |- _ =>

          pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos (Zabs n_new) an Hc)

            as [Han_nonneg _]

      end.

      assert (Han_u32 : 0 <= an < 2 ^ 32)

        by (change (2 ^ 32) with 4294967296; change Int.max_signed with 2147483647 in Han_int; lia).

      assert (Han1_s32 : - 2 ^ (32 - 1) <= an + 1 < 2 ^ (32 - 1))

        by (change (2 ^ (32 - 1)) with 2147483648; change Int.max_signed with 2147483647 in Han1; lia).

      rewrite (unsigned_last_nbits_eq an 32) by exact Han_u32.

      rewrite signed_last_nbits_eq.

      2:{ lia. }

      2:{ exact Han1_s32. }

      lia.

    }

    pose proof (Permutation_length_2 PreH23) as HP.

    destruct HP as [[Hpair1 Hpair2] | [Hpair1 Hpair2]].

    + unfold Prod2 in Hpair1, Hpair2.

      inversion Hpair1; inversion Hpair2; subst a n b m; clear Hpair1 Hpair2.

      unfold store_Z at 1.

      Exists aptr; Exists asize; Exists acap.

      unfold store_Z at 1.

      Exists bptr; Exists bsize; Exists bcap.

      unfold store_Z_remain_size.

      Exists rp; Exists rsize; Exists (Z.max (Z.max (an + 1) 1) rcap).

      rewrite Hsize_ret.

      replace (Zabs (an + 1)) with (an + 1) by lia.

      replace (Zabs (Zabs n_new + Zabs m_new)) with (Zabs n_new + Zabs m_new) by lia.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact aptr (Zabs n_new) an);

        try assumption.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs m_new) bn);

        try assumption.

      sep_apply (mpd_store_Z_append_one_compact rp val_r_out an).

      replace (val_r_out + UINT_MOD ^ an) with (Zabs n_new + Zabs m_new) by lia.

      rewrite PreH34, PreH35.

      replace (Zabs asize) with an by lia.

      replace (Zabs bsize) with bn by lia.

      split_pure_spatial.

      * cancel.

      * split_pures; dump_pre_spatial.

        all: try assumption; try lia.

        unfold same_sign; left.

        pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos (Zabs n_new) an PreH22)

          as [Han_nonneg _].

        pose proof (Z.pow_pos_nonneg UINT_MOD an UINT_MOD_pos (Z.ge_le _ _ Han_nonneg)).

        lia.

    + unfold Prod2 in Hpair1, Hpair2.

      inversion Hpair1; inversion Hpair2; subst a n b m; clear Hpair1 Hpair2.

      unfold store_Z at 1.

      Exists bptr; Exists bsize; Exists bcap.

      unfold store_Z at 1.

      Exists aptr; Exists asize; Exists acap.

      unfold store_Z_remain_size.

      Exists rp; Exists rsize; Exists (Z.max (Z.max (an + 1) 1) rcap).

      rewrite Hsize_ret.

      replace (Zabs (an + 1)) with (an + 1) by lia.

      replace (Zabs (Zabs m_new + Zabs n_new)) with (Zabs m_new + Zabs n_new) by lia.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs m_new) bn);

        try assumption.

      sep_apply (mpd_store_Z_to_mpd_store_Z_compact aptr (Zabs n_new) an);

        try assumption.

      sep_apply (mpd_store_Z_append_one_compact rp val_r_out an).

      replace (val_r_out + UINT_MOD ^ an) with (Zabs m_new + Zabs n_new) by lia.

      rewrite PreH34, PreH35.

      replace (Zabs asize) with an by lia.

      replace (Zabs bsize) with bn by lia.

      split_pure_spatial.

      * cancel.

      * split_pures; dump_pre_spatial.

        all: try assumption; try lia.

        unfold same_sign; left.

        pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos (Zabs n_new) an PreH22)

          as [Han_nonneg _].

        pose proof (Z.pow_pos_nonneg UINT_MOD an UINT_MOD_pos (Z.ge_le _ _ Han_nonneg)).

        lia.

Qed.

Lemma proof_of_mpz_abs_add_return_wit_5_non_alias : mpz_abs_add_return_wit_5_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_return_wit_5_non_alias_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_1_rp_eq_bp_split_goal_spatial : mpz_abs_add_return_wit_1_rp_eq_bp_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsize_ret:
    signed_last_nbits (unsigned_last_nbits an 32 + cy) 32 = an) by
    (subst cy;
     pose proof (is_compact_Z_bounds UINT_MOD UINT_MOD_pos val_r_out an PreH23)
       as [Han_nonneg _];
     assert (Han_u32 : 0 <= an < 2 ^ 32) by
       (change (2 ^ 32) with 4294967296; lia);
     assert (Han_s32 : - 2 ^ (32 - 1) <= an < 2 ^ (32 - 1)) by
       (change (2 ^ (32 - 1)) with 2147483648; lia);
     rewrite (unsigned_last_nbits_eq an 32) by exact Han_u32;
     replace (an + 0) with an by lia;
     rewrite signed_last_nbits_eq;
       [lia | lia | exact Han_s32]).
  subst cy.
  subst b.
  subst r.
  unfold store_Z_with_old_size, store_Z.
  Exists rptr_new rsize rcap_new.
  rewrite Hsize_ret.
  replace (Zabs an) with an by lia.
  replace (Zabs bsize) with an by lia.
  replace (Zabs (Zabs za + Zabs zb)) with
    (Zabs za + Zabs zb) by lia.
  replace (Zabs za + Zabs zb) with val_r_out by lia.
  sep_apply (mpd_store_Z_to_mpd_store_Z_compact rptr_new val_r_out an).
  - sep_apply (store_uint_undef_store_uint (rptr_new + an * sizeof(UINT)) 0);
      try lia.
    sep_apply (UIntArray.undef_seg_single rptr_new an); try lia.
    sep_apply UIntArray.undef_seg_merge_to_undef_seg; try lia.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        try assumption; try (unfold same_sign; left; lia); lia.
  - exact PreH23.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_1_rp_eq_bp : mpz_abs_add_return_wit_1_rp_eq_bp.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_return_wit_1_rp_eq_bp_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_2_rp_eq_bp_split_goal_spatial : mpz_abs_add_return_wit_2_rp_eq_bp_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsize_ret:
    signed_last_nbits (unsigned_last_nbits an 32 + cy) 32 = an + 1).
  {
    subst cy.
    assert (Han_u32 : 0 <= an < 2 ^ 32)
      by (change (2 ^ 32) with 4294967296; lia).
    assert (Han1_s32 : - 2 ^ (32 - 1) <= an + 1 < 2 ^ (32 - 1))
      by (change (2 ^ (32 - 1)) with 2147483648; lia).
    rewrite (unsigned_last_nbits_eq an 32) by exact Han_u32.
    rewrite signed_last_nbits_eq.
    2:{ lia. }
    2:{ exact Han1_s32. }
    lia.
  }
  subst cy.
  subst b.
  subst r.
  unfold store_Z_with_old_size, store_Z.
  Exists rptr_new rsize rcap_new.
  rewrite Hsize_ret.
  replace (Zabs (an + 1)) with (an + 1) by lia.
  replace (Zabs bsize) with an by lia.
  replace (Zabs (Zabs za + Zabs zb)) with
    (Zabs za + Zabs zb) by lia.
  sep_apply (mpd_store_Z_append_one_compact rptr_new val_r_out an).
  replace (val_r_out + UINT_MOD ^ an) with
    (Zabs za + Zabs zb) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try (unfold same_sign; left; lia); lia.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_2_rp_eq_bp : mpz_abs_add_return_wit_2_rp_eq_bp.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_return_wit_2_rp_eq_bp_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_3_rp_eq_ap_split_goal_spatial : mpz_abs_add_return_wit_3_rp_eq_ap_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsize_ret:
    signed_last_nbits (unsigned_last_nbits an 32 + cy) 32 = an) by
    (subst cy;
     assert (Han_u32 : 0 <= an < 2 ^ 32) by
       (change (2 ^ 32) with 4294967296; lia);
     assert (Han_s32 : - 2 ^ (32 - 1) <= an < 2 ^ (32 - 1)) by
       (change (2 ^ (32 - 1)) with 2147483648; lia);
     rewrite (unsigned_last_nbits_eq an 32) by exact Han_u32;
     replace (an + 0) with an by lia;
     rewrite signed_last_nbits_eq;
       [lia | lia | exact Han_s32]).
  subst cy.
  subst a_2.
  subst r.
  unfold store_Z_with_old_size, store_Z.
  Exists rptr_new rsize rcap_new.
  rewrite Hsize_ret.
  replace (Zabs an) with an by lia.
  replace (Zabs bsize) with bn by lia.
  replace (Zabs (Zabs za + Zabs zb)) with
    (Zabs za + Zabs zb) by lia.
  replace (Zabs za + Zabs zb) with val_r_out by lia.
  sep_apply (mpd_store_Z_to_mpd_store_Z_compact rptr_new val_r_out an).
  - sep_apply (store_uint_undef_store_uint (rptr_new + an * sizeof(UINT)) 0);
      try lia.
    sep_apply (UIntArray.undef_seg_single rptr_new an); try lia.
    sep_apply UIntArray.undef_seg_merge_to_undef_seg; try lia.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        try assumption; try (unfold same_sign; left; lia); lia.
  - exact PreH22.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_3_rp_eq_ap : mpz_abs_add_return_wit_3_rp_eq_ap.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_return_wit_3_rp_eq_ap_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_4_rp_eq_ap_split_goal_spatial : mpz_abs_add_return_wit_4_rp_eq_ap_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsize_ret:
    signed_last_nbits (unsigned_last_nbits an 32 + cy) 32 = an + 1).
  {
    subst cy.
    assert (Han_u32 : 0 <= an < 2 ^ 32)
      by (change (2 ^ 32) with 4294967296; lia).
    assert (Han1_s32 : - 2 ^ (32 - 1) <= an + 1 < 2 ^ (32 - 1))
      by (change (2 ^ (32 - 1)) with 2147483648; lia).
    rewrite (unsigned_last_nbits_eq an 32) by exact Han_u32.
    rewrite signed_last_nbits_eq.
    2:{ lia. }
    2:{ exact Han1_s32. }
    lia.
  }
  subst cy.
  subst a_2.
  subst r.
  unfold store_Z_with_old_size, store_Z.
  Exists rptr_new rsize rcap_new.
  rewrite Hsize_ret.
  replace (Zabs (an + 1)) with (an + 1) by lia.
  replace (Zabs bsize) with bn by lia.
  replace (Zabs (Zabs za + Zabs zb)) with
    (Zabs za + Zabs zb) by lia.
  sep_apply (mpd_store_Z_append_one_compact rptr_new val_r_out an).
  replace (val_r_out + UINT_MOD ^ an) with
    (Zabs za + Zabs zb) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try (unfold same_sign; left; lia); lia.
Qed.

Lemma proof_of_mpz_abs_add_return_wit_4_rp_eq_ap : mpz_abs_add_return_wit_4_rp_eq_ap.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_add_return_wit_4_rp_eq_ap_split_goal_spatial.
Qed.
