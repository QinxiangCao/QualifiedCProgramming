From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_rshift_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_rshift_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
#[local] Existing Instance mpn_rshift_c_program.ProgramCEnv.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_1 : mpn_rshift_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (off + 0 + 1) with (off + 1) by lia.
  replace (0 - 0) with 0 by lia.
  rewrite Znth_sublist by lia.
  replace (0 + off) with off by lia.
  rewrite (mpn_lshift_list_to_Z_single_sublist UINT_MOD l_up off).
  2: { rewrite PreH8; lia. }
  rewrite list_to_Z_nil.
  rewrite Z.pow_0_r.
  dump_pre_spatial.
  ring_simplify.
  apply mpn_rshift_limb_decompose.
  + apply (list_within_bound_Znth_bound UINT_MOD l_up off);
      try exact PreH9; lia.
  + lia.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_2 : mpn_rshift_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Znth_sublist by lia.
  replace (0 - 0 + off) with off by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  dump_pre_spatial.
  reflexivity.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_3 : mpn_rshift_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Znth_sublist by lia.
  replace (0 - 0 + off) with off by lia.
  replace (off + 0) with off by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  dump_pre_spatial.
  symmetry.
  apply Z.quot_div_nonneg.
  + apply (list_within_bound_Znth_bound UINT_MOD l_up off);
      try exact PreH9; lia.
  + apply Z.pow_pos_nonneg; lia.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_4 : mpn_rshift_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Znth_sublist by lia.
  replace (0 - 0 + off) with off by lia.
  replace (off + 0) with off by lia.
  dump_pre_spatial.
  reflexivity.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_5 : mpn_rshift_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_6 : mpn_rshift_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1_split_goal_spatial : mpn_rshift_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst up.
  rewrite <- (UIntArray.seg_shift rp off 0 1
    (sublist off (off + 1) l_up)).
  replace (off + 0) with off by lia.
  replace (off + (0 + 1)) with (off + 1) by lia.
  sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp off (off + 1)
    (n + off)
    (sublist off (off + 1) l_up)
    (sublist (off + 1) (n + off) l_up)).
  - dump_pre_spatial; lia.
  - rewrite <- (sublist_split off (n + off)
      (off + 1) l_up) by lia.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 off
      (n + off)
      (sublist 0 off l_up)
      (sublist off (n + off) l_up)).
    + dump_pre_spatial; lia.
    + rewrite <- (sublist_split 0 (n + off) off l_up) by lia.
      cancel.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_1 : mpn_rshift_entail_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_rshift_entail_wit_1_split_goal_spatial.
  + Goal_apply proof_of_mpn_rshift_entail_wit_1_split_goal_1.
  + Goal_apply proof_of_mpn_rshift_entail_wit_1_split_goal_2.
  + Goal_apply proof_of_mpn_rshift_entail_wit_1_split_goal_3.
  + Goal_apply proof_of_mpn_rshift_entail_wit_1_split_goal_4.
  + Goal_apply proof_of_mpn_rshift_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_2 : mpn_rshift_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists i l_done.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_3 : mpn_rshift_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists i l_done.
  subst rp_2 up_2 up.
  sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1)
    (n + off)
    (sublist i (n + off) l_up)).
  - dump_pre_spatial; lia.
  - repeat rewrite Zsublist_Zsublist by lia.
    replace (0 + i) with i by lia.
    replace (i + 1 - i + i) with (i + 1) by lia.
    replace (n + off - i + i) with (n + off) by lia.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp (i + 1)
      (off + i + 1) (n + off)
      (sublist (i + 1) (n + off) l_up)).
    + dump_pre_spatial; lia.
    + repeat rewrite Zsublist_Zsublist by lia.
      replace (0 + (i + 1)) with (i + 1) by lia.
      replace (off + i + 1 - (i + 1) + (i + 1))
        with (off + i + 1) by lia.
      replace (n + off - (i + 1) + (i + 1))
        with (n + off) by lia.
      sep_apply_l_atomic (UIntArray.seg_split_to_seg rp
        (off + i + 1) (off + i + 2)
        (n + off)
        (sublist (off + i + 1)
          (n + off) l_up)).
      * dump_pre_spatial; lia.
      * repeat rewrite Zsublist_Zsublist by lia.
        replace (0 + (off + i + 1))
          with (off + i + 1) by lia.
        replace (off + i + 2 - (off + i + 1)
          + (off + i + 1)) with (off + i + 2) by lia.
        replace (n + off - (off + i + 1)
          + (off + i + 1)) with (n + off) by lia.
        rewrite <- (UIntArray.seg_shift rp i 0 1
          (sublist i (i + 1) l_up)).
        replace (rp + off * sizeof(UINT) +
          (i + 1) * sizeof(UINT))
          with (rp + (off + i + 1) * sizeof(UINT)) by lia.
        rewrite <- (UIntArray.seg_shift rp (off + i + 1) 0 1
          (sublist (off + i + 1)
            (off + i + 2) l_up)).
        repeat (replace (i + 0) with i by lia).
        repeat (replace (off + i + 1 + 0)
          with (off + i + 1) by lia).
        replace (off + i + 1 + 1)
          with (off + i + 2) by lia.
        split_pure_spatial.
        -- cancel.
        -- repeat split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_4 : mpn_rshift_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (high_next := Znth (0 - 0)
    (sublist (off + i + 1) (off + i + 2) l_up) 0).
  set (joined := Z.lor low_limb
    (unsigned_last_nbits (Z.shiftl high_next tnc) 32)).
  set (cur := replace_Znth 0 joined (sublist i (i + 1) l_up)).
  Exists (i + 1) (l_done ++ cur).
  subst rp_2 up_2 up.
  sep_apply_l_atomic (UIntArray.full_to_seg (rp + i * sizeof(UINT)) 1 cur).
  rewrite <- (UIntArray.seg_shift rp i 0 1 cur).
    replace (i + 0) with i by lia.
    replace (rp + off * sizeof(UINT) + (i + 1) * sizeof(UINT))
      with (rp + (off + i + 1) * sizeof(UINT)) by lia.
    rewrite <- (UIntArray.seg_shift rp (off + i + 1) 0 1
      (sublist (off + i + 1) (off + i + 2) l_up)).
    replace (off + i + 1 + 0) with (off + i + 1) by lia.
    replace (off + i + 1 + 1) with (off + i + 2) by lia.
  sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1)
    l_done cur).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp
        (off + i + 1) (off + i + 2)
        (n + off)
        (sublist (off + i + 1) (off + i + 2) l_up)
        (sublist (off + i + 2) (n + off) l_up)).
    + dump_pre_spatial; lia.
    + rewrite <- (sublist_split (off + i + 1)
          (n + off) (off + i + 2) l_up) by lia.
      sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp
          (i + 1) (off + i + 1) (n + off)
          (sublist (i + 1) (off + i + 1) l_up)
          (sublist (off + i + 1) (n + off) l_up)).
      * dump_pre_spatial; lia.
      * rewrite <- (sublist_split (i + 1) (n + off)
             (off + i + 1) l_up) by lia.
        split_pure_spatial.
        -- cancel.
        -- repeat split_pures; dump_pre_spatial; try assumption; try lia.
           ++ subst cur.
           rewrite Zlength_app.
           rewrite Zlength_replace_Znth.
           rewrite Zlength_sublist by lia.
           rewrite PreH15.
           lia.
           ++ subst cur high_next joined.
           assert (Hcur_single:
             replace_Znth 0
               (Z.lor low_limb
                 (unsigned_last_nbits
                   (Z.shiftl
                     (Znth (0 - 0)
                       (sublist (off + i + 1)
                         (off + i + 2) l_up) 0) tnc) 32))
               (sublist i (i + 1) l_up) =
             (Z.lor low_limb
                 (unsigned_last_nbits
                   (Z.shiftl
                     (Znth (off + i + 1) l_up 0) tnc) 32)) :: nil).
           {
             replace (0 - 0) with 0 by lia.
             rewrite Znth_sublist by lia.
             replace (0 + (off + i + 1)) with (off + i + 1) by lia.
             assert (Hcond: 0 <= i /\ i < i + 1 /\ i + 1 <= Zlength l_up).
             { rewrite PreH14; lia. }
             rewrite (replace_Znth_sublist_head l_up i (i + 1)
               (Z.lor low_limb
                 (unsigned_last_nbits
                   (Z.shiftl (Znth (off + i + 1) l_up 0) tnc) 32))
               Hcond).
             rewrite Zsublist_nil by lia.
             reflexivity.
           }
           rewrite Hcur_single.
           apply list_within_bound_app_single.
           ** exact PreH17.
           ** rewrite PreH19.
              replace (Znth (off + i) l_up 0 ÷ 2 ^ cnt)
                with (Z.shiftr (Znth (off + i) l_up 0) cnt) by
                (rewrite Z.shiftr_div_pow2 by lia;
                 symmetry;
                 apply Z.quot_div_nonneg;
                 [ assert (Hbd:
                     0 <= Znth (off + i) l_up 0 < UINT_MOD)
                   by (apply (list_within_bound_Znth_bound UINT_MOD l_up
                         (off + i)); try exact PreH16; lia);
                   lia
                 | apply Z.pow_pos_nonneg; lia ]).
              rewrite PreH11.
              apply mpn_rshift_join_limb_bound.
              --- apply (list_within_bound_Znth_bound UINT_MOD l_up
                   (off + i)); try exact PreH16; lia.
              --- lia.
           ++ subst cur high_next joined.
           replace (0 - 0) with 0 by lia.
           rewrite Znth_sublist by lia.
           replace (0 + (off + i + 1)) with (off + (i + 1)) by lia.
           reflexivity.
           ++ subst high_next.
           replace (0 - 0) with 0 by lia.
           rewrite Znth_sublist by lia.
           replace (0 + (off + i + 1)) with (off + (i + 1)) by lia.
           rewrite Z.shiftr_div_pow2 by lia.
           symmetry.
           apply Z.quot_div_nonneg.
           ** assert (Hbd:
                0 <= Znth (off + (i + 1)) l_up 0 < UINT_MOD).
              { apply (list_within_bound_Znth_bound UINT_MOD l_up
                  (off + (i + 1))); try exact PreH16; lia. }
              lia.
           ** apply Z.pow_pos_nonneg; lia.
           ++ subst cur high_next joined.
              set (lsrc := sublist off (off + n) l_up).
              assert (Hls_len: Zlength lsrc = n).
              { subst lsrc. rewrite Zlength_sublist by lia. lia. }
              assert (Hls_bound: list_within_bound UINT_MOD lsrc).
              { subst lsrc. apply list_within_bound_sublist.
                - lia.
                - rewrite PreH14; lia.
                - exact PreH16. }
              assert (Hlow_src: low_limb = Znth i lsrc 0 ÷ 2 ^ cnt).
              { subst lsrc.
                rewrite Znth_sublist by lia.
                replace (i + off) with (off + i) by lia.
                exact PreH19. }
              assert (Hhigh_src:
                Znth (0 - 0)
                  (sublist (off + i + 1)
                    (off + i + 2) l_up) 0 =
                Znth (i + 1) lsrc 0).
              { subst lsrc.
                replace (0 - 0) with 0 by lia.
                rewrite Znth_sublist by lia.
                rewrite Znth_sublist by lia.
                replace (0 + (off + i + 1)) with (i + 1 + off) by lia.
                reflexivity. }
              assert (Hstep_src:
                list_to_Z UINT_MOD (sublist 0 (i + 1) lsrc) =
                (list_to_Z UINT_MOD l_done + low_limb * UINT_MOD ^ i) *
                  2 ^ cnt + retval ÷ 2 ^ tnc).
              { subst lsrc.
                rewrite Zsublist_Zsublist by lia.
                replace (0 + off) with off by lia.
                replace (i + 1 + off) with (off + i + 1) by lia.
                exact PreH21. }
              pose proof (mpn_rshift_step_equation lsrc l_done n (i + 1)
                cnt retval (Znth (i + 1) lsrc 0) low_limb tnc
                ltac:(lia) ltac:(lia) ltac:(rewrite Hls_len; lia)
                ltac:(rewrite PreH15; lia) ltac:(lia) Hls_bound
                ltac:(replace (i + 1 - 1) with i by lia; exact Hlow_src)
                eq_refl PreH11
                ltac:(replace (i + 1 - 1) with i by lia; exact Hstep_src)) as Hstep.
              subst lsrc.
              rewrite Zsublist_Zsublist in Hstep by lia.
              replace (0 + off) with off in Hstep by lia.
              replace (i + 1 + 1 + off) with (off + (i + 1) + 1) in Hstep by lia.
              rewrite <- Hhigh_src in Hstep.
              match goal with
              | |- context[replace_Znth ?idx ?v (sublist i (i + 1) l_up)] =>
                  set (cur_replace := replace_Znth idx v (sublist i (i + 1) l_up))
              end.
              match type of Hstep with
              | context[replace_Znth ?idx ?v ?lst] =>
                  set (src_replace := replace_Znth idx v lst) in Hstep
              end.
              assert (Hreplace_eq: cur_replace = src_replace).
              {
                subst cur_replace src_replace.
                replace (i + 1 - 1) with i by lia.
                replace (i - i) with 0 by lia.
                replace (i + 1 - (i + 1)) with 0 by lia.
                set (joined := Z.lor low_limb
                  (unsigned_last_nbits
                    (Z.shiftl
                      (Znth (0 - 0)
                        (sublist (off + i + 1)
                          (off + i + 2) l_up) 0) tnc) 32)).
                assert (Hcur_cond: 0 <= i /\ i < i + 1 /\ i + 1 <= Zlength l_up).
                { rewrite PreH14; lia. }
                pose proof (replace_Znth_sublist_head l_up i (i + 1)
                  joined Hcur_cond) as Hcur.
                assert (Hsrc_cond:
                  0 <= i /\ i < i + 1 /\
                  i + 1 <= Zlength (sublist off (off + n) l_up)).
                { rewrite Zlength_sublist by lia; lia. }
                pose proof (replace_Znth_sublist_head
                  (sublist off (off + n) l_up)
                  i (i + 1) joined Hsrc_cond) as Hsrc.
                rewrite Hcur, Hsrc.
                repeat rewrite Zsublist_nil by lia.
                reflexivity.
              }
              rewrite Hreplace_eq.
              exact Hstep.
Qed.


Lemma proof_of_mpn_rshift_entail_wit_5 : mpn_rshift_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists i l_done.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_6 : mpn_rshift_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists i l_done.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1)
      (n + off)
      (sublist i (n + off) l_up)).
    + dump_pre_spatial; lia.
    + repeat rewrite Zsublist_Zsublist by lia.
      replace (0 + i) with i by lia.
      replace (i + 1 - i + i) with (i + 1) by lia.
      replace (n + off - i + i)
        with (n + off) by lia.
      replace (UIntArray.seg rp i (i + 1)
        (sublist i (i + 1) l_up))
        with (UIntArray.seg rp (i + 0) (i + 1)
          (sublist i (i + 1) l_up)) by (f_equal; lia).
      rewrite (UIntArray.seg_shift rp i 0 1
        (sublist i (i + 1) l_up)).
      rewrite PreH2.
      cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_mpn_rshift_entail_wit_7 : mpn_rshift_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi_last: i = n - 1) by lia.
  set (lsrc := sublist off (off + n) l_up).
  set (cur := replace_Znth 0 low_limb (sublist i (i + 1) l_up)).
  Exists (l_done ++ cur).
  assert (Hls_len: Zlength lsrc = n).
  { subst lsrc. rewrite Zlength_sublist by lia. lia. }
  assert (Hls_bound: list_within_bound UINT_MOD lsrc).
  { subst lsrc. apply list_within_bound_sublist.
    - lia.
    - rewrite PreH14; lia.
    - exact PreH16. }
  assert (Hlow_src: low_limb = Znth i lsrc 0 ÷ 2 ^ cnt).
  { subst lsrc.
    rewrite Znth_sublist by lia.
    replace (i + off) with (off + i) by lia.
    exact PreH19. }
  assert (Hcur_single: cur = low_limb :: nil).
  {
    subst cur.
    assert (Hcond: 0 <= i /\ i < i + 1 /\ i + 1 <= Zlength l_up).
    { rewrite PreH14; lia. }
    rewrite (replace_Znth_sublist_head l_up i (i + 1) low_limb Hcond).
    rewrite Zsublist_nil by lia.
    reflexivity.
  }
  assert (Hlast_single:
    replace_Znth (i - i) low_limb (sublist i (i + 1) lsrc) =
    low_limb :: nil).
  {
    replace (i - i) with 0 by lia.
    assert (Hcond: 0 <= i /\ i < i + 1 /\ i + 1 <= Zlength lsrc).
    { rewrite Hls_len; lia. }
    rewrite (replace_Znth_sublist_head lsrc i (i + 1) low_limb Hcond).
    rewrite Zsublist_nil by lia.
    reflexivity.
  }
  sep_apply_l_atomic (UIntArray.full_to_seg rp_2 1 cur).
  subst rp_2.
  rewrite <- (UIntArray.seg_shift rp i 0 1 cur).
  replace (i + 0) with i by lia.
  sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1)
    l_done cur).
  - dump_pre_spatial; lia.
  - replace (i + 1) with n by lia.
    split_pure_spatial.
    + sep_apply (store_uint_undef_store_uint &( "high_limb") high_limb).
      sep_apply (store_uint_undef_store_uint &( "low_limb") low_limb).
      cancel.
    + repeat split_pures; dump_pre_spatial; try assumption; try lia.
      * rewrite Hcur_single.
        rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil, ?PreH15.
        lia.
      * rewrite Hcur_single.
        apply list_within_bound_app_single.
        -- exact PreH17.
        -- rewrite Hlow_src.
           apply mpn_rshift_quot_limb_bound.
           ++ apply (list_within_bound_Znth_bound UINT_MOD lsrc i);
                try exact Hls_bound; rewrite Hls_len; lia.
           ++ lia.
      * assert (Hinv_src:
          list_to_Z UINT_MOD (sublist 0 n lsrc) =
          (list_to_Z UINT_MOD l_done + low_limb * UINT_MOD ^ i) *
            2 ^ cnt + retval ÷ 2 ^ tnc).
        {
          subst lsrc.
          rewrite Zsublist_Zsublist by lia.
          replace (0 + off) with off by lia.
          replace (n + off) with (off + (i + 1)) by lia.
          replace (off + (i + 1)) with (off + i + 1) by lia.
          exact PreH21.
        }
        pose proof (mpn_rshift_return_equation lsrc l_done n i cnt
          retval low_limb tnc Hi_last Hls_len ltac:(rewrite PreH15; lia)
          PreH10 Hls_bound ltac:(lia) Hlow_src Hinv_src) as Hret.
        rewrite Hcur_single.
        rewrite PreH10.
        rewrite Hlast_single in Hret.
        exact Hret.
Qed.

Lemma proof_of_mpn_rshift_which_implies_wit_1_split_goal_spatial : mpn_rshift_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst up.
  sep_apply_l_atomic (UIntArray.full_split_to_seg rp off
    (n + off) l_up).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (UIntArray.seg_split_to_seg rp off
      (off + 1) (n + off)
      (sublist off (n + off) l_up)).
    + dump_pre_spatial; lia.
    + rewrite Zsublist_Zsublist by lia.
      rewrite Zsublist_Zsublist by lia.
      replace (0 + off) with off by lia.
      replace (1 + off) with (off + 1) by lia.
      replace (off + 1 - off + off)
        with (off + 1) by lia.
      replace (n + off - off + off)
        with (n + off) by lia.
      rewrite <- (UIntArray.seg_shift rp off 0 1
        (sublist off (off + 1) l_up)).
      replace (off + 0) with off by lia.
      cancel.
Qed.

Lemma proof_of_mpn_rshift_which_implies_wit_1 : mpn_rshift_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_rshift_which_implies_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_mpn_rshift_shifted_entail_inplace : mpn_rshift_shifted_entail_inplace.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros.
  Exists l_up 0.
  replace (n + 0) with n by lia.
  replace (0 + n) with n by lia.
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  rewrite sublist_self by lia.
  rewrite Zsublist_nil by lia.
  subst rp.
  split_pure_spatial.
  - cancel.
    Intros_r retval.
    apply_sepcon_adjoint.
    Intros l_out.
    rewrite UIntArray.seg_empty.
    Intros.
    Exists l_out.
    sep_apply_l_atomic (UIntArray.seg_to_full up 0 n l_out).
    replace (up + 0 * sizeof(UINT)) with up by lia.
    replace (n - 0) with n by lia.
    split_pure_spatial; [cancel | repeat split_pures; dump_pre_spatial; auto].
  - repeat split_pures; dump_pre_spatial; auto; lia.
Qed.
