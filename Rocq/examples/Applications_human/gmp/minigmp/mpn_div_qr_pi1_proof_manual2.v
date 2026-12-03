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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_pi1_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_pi1_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_9_1 : mpn_div_qr_pi1_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists (l_low ++ l_out ++ l_high) (4294967295 :: l_done) (4294967295 + qv_done * UINT_MOD) (Znth (dn0 - 1) l_out 0 * UINT_MOD ^ (dn0 + (i - 1)) +
          list_to_Z UINT_MOD (sublist 0 (dn0 + (i - 1)) (l_low ++ l_out ++ l_high))).
  split_pure_spatial.
  - replace (i - 1 + 1) with i by lia.
      sep_apply_l_atomic (UIntArray.seg_single qp0 i 4294967295).
      sep_apply_l_atomic (UIntArray.seg_merge_to_seg qp0 i (i + 1) (nn0 - dn0 + 1) (4294967295 :: nil) l_done).
      * dump_pre_spatial; lia.
      * simpl.
        sep_apply_l_atomic (UIntArray.seg_to_full np0 0 i l_low).
        replace (np0 + 0 * sizeof(UINT)) with np0 by lia.
        replace (i - 0) with i by ring.
        rewrite PreH59.
        sep_apply_l_atomic (UIntArray.full_to_seg (np0 + i * sizeof(UINT)) dn0 l_out).
        sep_apply_l_atomic (UIntArray.seg_to_full (np0 + i * sizeof(UINT)) 0 dn0 l_out).
        replace (np0 + i * sizeof(UINT) + 0 * sizeof(UINT)) with (np0 + i * sizeof(UINT)) by lia.
        replace (dn0 - 0) with dn0 by ring.
        rewrite logic_equiv_sepcon_swap.
        replace (UIntArray.full (np0 + i * sizeof(UINT)) dn0 l_out) with
          (UIntArray.full (np0 + i * sizeof(UINT)) (i + dn0 - i) l_out) by (f_equal; ring).
        sep_apply_l_atomic (UIntArray.full_merge_to_full np0 i (i + dn0) l_low l_out).
        { dump_pre_spatial; lia. }
        sep_apply_l_atomic (UIntArray.seg_to_full np0 (i + dn0) nn0 l_high).
        replace (nn0 - (i + dn0)) with (nn0 - (i + dn0)) by ring.
        rewrite logic_equiv_sepcon_swap.
        sep_apply_l_atomic (UIntArray.full_merge_to_full np0 (i + dn0) nn0 (l_low ++ l_out) l_high).
        { dump_pre_spatial; lia. }
        rewrite app_assoc.
        cancel.
        sep_apply_l_atomic (store_uint_undef_store_uint (&("q")) 4294967295).
        cancel.
  - split_pures.
    + dump_pre_spatial; exact PreH20.
    + dump_pre_spatial; exact PreH21.
    + dump_pre_spatial; exact PreH22.
    + dump_pre_spatial; exact PreH23.
    + dump_pre_spatial; exact PreH24.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite !Zlength_app, PreH33, PreH1, PreH35; lia.
    + dump_pre_spatial; exact PreH28.
    + dump_pre_spatial.
      rewrite Zlength_cons, PreH29; lia.
    + dump_pre_spatial.
      apply list_within_bound_concat.
      * exact PreH39.
      * apply list_within_bound_concat; [exact PreH2 | exact PreH41].
    + dump_pre_spatial; exact PreH37.
    + dump_pre_spatial.
      simpl.
      split.
      * unfold UINT_MOD; lia.
      * exact PreH38.
    + dump_pre_spatial; exact PreH42.
    + dump_pre_spatial.
      rewrite list_to_Z_cons, PreH43.
      unfold UINT_MOD; ring.
    + dump_pre_spatial; exact PreH44.
    + dump_pre_spatial.
      pose proof (list_within_bound_Znth_bound UINT_MOD l_out (dn0 - 1)) as Hbound.
      specialize (Hbound ltac:(rewrite PreH1; clear -PreH22; lia) PreH2).
      destruct Hbound as [Hlow _].
      exact Hlow.
    + dump_pre_spatial.
      pose proof (list_within_bound_Znth_bound UINT_MOD l_out (dn0 - 1)) as Hbound.
      specialize (Hbound ltac:(rewrite PreH1; clear -PreH22; lia) PreH2).
      destruct Hbound as [_ Hhigh].
      change UINT_MAX with 4294967295.
      unfold UINT_MOD in Hhigh; lia.
    + dump_pre_spatial; exact PreH47.
    + dump_pre_spatial; exact PreH48.
    + dump_pre_spatial; exact PreH49.
    + dump_pre_spatial; exact PreH50.
    + dump_pre_spatial; exact PreH51.
    + dump_pre_spatial; exact PreH52.
    + dump_pre_spatial; exact PreH53.
    + dump_pre_spatial; exact PreH54.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      apply Z.add_nonneg_nonneg.
      * apply Z.mul_nonneg_nonneg.
        -- pose proof (list_within_bound_Znth_bound UINT_MOD l_out (dn0 - 1)) as Hbound.
           specialize (Hbound ltac:(rewrite PreH1; clear -PreH22; lia) PreH2).
           destruct Hbound as [Hlow _].
           exact Hlow.
        -- apply Z.pow_nonneg; unfold UINT_MOD; lia.
      * pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos
                      (sublist 0 (dn0 + (i - 1)) (l_low ++ l_out ++ l_high))) as Hbound.
        assert (Hsub_bound:
          list_within_bound UINT_MOD
            (sublist 0 (dn0 + (i - 1)) (l_low ++ l_out ++ l_high))).
        {
          apply list_within_bound_sublist.
          - clear -PreH22 PreH25; lia.
          - rewrite !Zlength_app, PreH33, PreH1, PreH35.
            clear -PreH22 PreH23 PreH25 PreH26; lia.
          - apply list_within_bound_concat.
            + exact PreH39.
            + apply list_within_bound_concat; [exact PreH2 | exact PreH41].
        }
        specialize (Hbound Hsub_bound).
        destruct Hbound as [Hnonneg _].
        exact Hnonneg.
    + dump_pre_spatial.
      pose proof (mpn_div_qr_pi1_qmax_transition
        l_cur l_low l_mid l_high l_out l_dp dn0 nn0 i n1 dval
        val_out retval remv
        PreH22 PreH25 PreH26 PreH27 PreH33 PreH34 PreH35 PreH1 PreH28
        PreH30 PreH31 PreH32 PreH36 PreH39 PreH40 PreH41 PreH2 PreH37
        PreH3 PreH4 PreH42 PreH44 (eq_trans PreH19 PreH20)
        (eq_trans PreH18 PreH21)
        ltac:(rewrite PreH19; exact PreH47)
        ltac:(rewrite PreH19; exact PreH48)
        PreH55 PreH56 PreH57) as [_ [_ Hrem_lt]].
      replace (i - 1 + 1) with i by lia.
      exact Hrem_lt.
    + dump_pre_spatial.
      pose proof (mpn_div_qr_pi1_qmax_transition
        l_cur l_low l_mid l_high l_out l_dp dn0 nn0 i n1 dval
        val_out retval remv
        PreH22 PreH25 PreH26 PreH27 PreH33 PreH34 PreH35 PreH1 PreH28
        PreH30 PreH31 PreH32 PreH36 PreH39 PreH40 PreH41 PreH2 PreH37
        PreH3 PreH4 PreH42 PreH44 (eq_trans PreH19 PreH20)
        (eq_trans PreH18 PreH21)
        ltac:(rewrite PreH19; exact PreH47)
        ltac:(rewrite PreH19; exact PreH48)
        PreH55 PreH56 PreH57) as [Hrem_eq _].
      rewrite PreH58.
      rewrite Hrem_eq.
      replace (i - 1 + 1) with i by lia.
      assert (Hpow : UINT_MOD ^ (i + 1) = UINT_MOD * UINT_MOD ^ i).
      {
        replace (i + 1) with (1 + i) by lia.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r.
        ring.
      }
      rewrite Hpow.
      unfold UINT_MOD.
      ring.
    + dump_pre_spatial; exact PreH60.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_9_2 : mpn_div_qr_pi1_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  unfold mpd_store_Z, mpd_store_list.
  Intros data_np data_dp.
  destruct H as [Hdata_np_val Hdata_np_bound].
  destruct H1 as [Hdata_dp_val Hdata_dp_bound].
  assert (Hmid_bound : list_within_bound UINT_MOD l_mid).
  { rewrite PreH15. eapply list_within_bound_sublist; [lia | rewrite PreH11; lia | exact PreH37]. }
  assert (Hmidlow_bound : list_within_bound UINT_MOD l_mid_low).
  { rewrite PreH17. eapply list_within_bound_sublist; [lia | rewrite PreH26; lia | exact Hmid_bound]. }
  assert (Hdata_np_len : Zlength data_np = dn0 - 1) by (symmetry; exact H0).
  assert (Hdata_dp_len : Zlength data_dp = dn0 - 1) by (symmetry; exact H2).
  assert (Hdata_dp_eq : data_dp = l_dp_add).
  {
    apply (list_to_Z_reverse_same_length_injection UINT_MOD
      ltac:(unfold UINT_MOD; lia) data_dp l_dp_add).
    - rewrite Hdata_dp_val, PreH54. reflexivity.
    - exact Hdata_dp_bound.
    - exact PreH48.
    - rewrite Hdata_dp_len, PreH35. reflexivity.
  }
  assert (Hretval_nonneg : 0 <= retval_2).
  {
    pose proof (list_to_Z_bound UINT_MOD ltac:(unfold UINT_MOD; lia) l_np_add PreH46)
      as [Hnpadd_nonneg Hnpadd_lt].
    pose proof (list_to_Z_bound UINT_MOD ltac:(unfold UINT_MOD; lia) data_np Hdata_np_bound)
      as [Hr_nonneg Hr_lt].
    pose proof (list_to_Z_bound UINT_MOD ltac:(unfold UINT_MOD; lia) data_dp Hdata_dp_bound)
      as [Hdp_nonneg Hdp_lt].
    rewrite PreH33 in Hnpadd_lt.
    rewrite Hdata_np_len in Hr_lt.
    rewrite Hdata_dp_len in Hdp_lt.
    rewrite PreH53 in Hnpadd_nonneg, Hnpadd_lt.
    rewrite Hdata_np_val in Hr_nonneg, Hr_lt.
    rewrite Hdata_dp_val in Hdp_nonneg, Hdp_lt.
    set (P := UINT_MOD ^ (dn0 - 1)) in *.
    assert (HposP : 0 < P) by (subst P; apply Z.pow_pos_nonneg; unfold UINT_MOD; lia).
    destruct (Z_lt_ge_dec retval_2 0) as [Hretneg | Hretge]; [| lia].
    assert (Hretle : retval_2 <= -1) by lia.
    assert (Hmul : retval_2 * P <= -1 * P).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    replace (-1 * P) with (- P) in Hmul by ring.
    assert (Hleft_neg : val_r_out + retval_2 * P < 0) by (clear -Hr_lt Hmul; lia).
    assert (Hright_nonneg : 0 <= val_np_add + val_dp_add).
    { apply Z.add_nonneg_nonneg; [exact Hnpadd_nonneg | rewrite <- PreH54; exact Hdp_nonneg]. }
    rewrite PreH53, PreH54 in PreH1.
    clear -PreH1 Hleft_neg Hright_nonneg; lia.
  }
  assert (Hretval_le1 : retval_2 <= 1).
  {
    pose proof (list_to_Z_bound UINT_MOD ltac:(unfold UINT_MOD; lia) l_np_add PreH46)
      as [Hnpadd_nonneg Hnpadd_lt].
    pose proof (list_to_Z_bound UINT_MOD ltac:(unfold UINT_MOD; lia) data_np Hdata_np_bound)
      as [Hr_nonneg Hr_lt].
    pose proof (list_to_Z_bound UINT_MOD ltac:(unfold UINT_MOD; lia) data_dp Hdata_dp_bound)
      as [Hdp_nonneg Hdp_lt].
    rewrite PreH33 in Hnpadd_lt.
    rewrite Hdata_np_len in Hr_lt.
    rewrite Hdata_dp_len in Hdp_lt.
    rewrite PreH53 in Hnpadd_nonneg, Hnpadd_lt.
    rewrite Hdata_np_val in Hr_nonneg, Hr_lt.
    rewrite Hdata_dp_val in Hdp_nonneg, Hdp_lt.
    set (P := UINT_MOD ^ (dn0 - 1)) in *.
    assert (HposP : 0 < P) by (subst P; apply Z.pow_pos_nonneg; unfold UINT_MOD; lia).
    destruct (Z_le_gt_dec retval_2 1) as [Hretle | Hretgt]; [lia |].
    assert (Hretge : 2 <= retval_2) by lia.
    assert (Hmul : 2 * P <= retval_2 * P).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    assert (Hleft_big : 2 * P <= val_r_out + retval_2 * P) by (clear -Hr_nonneg Hmul; lia).
    assert (Hdp_lt_val : val_dp_add < P) by (rewrite <- PreH54; exact Hdp_lt).
    assert (Hright_lt : val_np_add + val_dp_add < 2 * P) by (clear -Hnpadd_lt Hdp_lt_val; lia).
    rewrite PreH53, PreH54 in PreH1.
    clear -PreH1 Hleft_big Hright_lt; lia.
  }
  assert (Hadd_val :
    val_r_out + retval_2 * UINT_MOD ^ (dn0 - 1) =
    val_np_add + val_dp_add).
  { rewrite <- PreH53, <- PreH54. exact PreH1. }
  pose proof (mpn_div_qr_pi1_addback_transition
    l_cur l_low l_mid l_high l_mid_low l_mid_high l_out data_np
    l_np_add l_np_tail l_dp l_dp_low l_dp_high l_dp_add l_dp_tail
    dn0 nn0 i q n1 n0 n1_in n1_before n0_before d1 d0 dval
    val_out retval val_np_add val_dp_add val_r_out retval_2 remv
    PreH4 PreH9 PreH10 PreH11 PreH25 PreH26 PreH27 PreH28 PreH29 PreH32
    Hdata_np_len PreH34 PreH12 PreH30 PreH31 PreH35 PreH36
    PreH14 PreH15 PreH16 PreH17 PreH18 PreH21 PreH22 PreH19 PreH20 PreH23 PreH24
    PreH40 Hmid_bound PreH41 Hmidlow_bound PreH42 PreH45 Hdata_np_bound PreH47 PreH38
    PreH43 PreH44 PreH48 PreH49 PreH52 Hdata_np_val PreH53 PreH54 Hadd_val PreH55
    PreH50 PreH2 PreH3 Hretval_nonneg Hretval_le1 PreH59 PreH60 PreH61 PreH62
    PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH71 PreH72 PreH73 PreH74
    PreH80 PreH81 PreH82)
    as [Hq_dec [Hrem_eq [Hrem_nonneg Hrem_lt]]].
  Exists (l_low ++ data_np ++ l_np_tail ++ l_high) (unsigned_last_nbits (q - 1) 32 :: l_done) (unsigned_last_nbits (q - 1) 32 + qv_done * UINT_MOD) (unsigned_last_nbits (unsigned_last_nbits (n1 + d1) 32 + retval_2) 32 *
          UINT_MOD ^ (dn0 + (i - 1)) +
          list_to_Z UINT_MOD
            (sublist 0 (dn0 + (i - 1)) (l_low ++ data_np ++ l_np_tail ++ l_high))).
  split_pure_spatial.
  - replace (i - 1 + 1) with i by lia.
    sep_apply_l_atomic (UIntArray.seg_single qp0 i (unsigned_last_nbits (q - 1) 32)).
    sep_apply_l_atomic
      (UIntArray.seg_merge_to_seg qp0 i (i + 1) (nn0 - dn0 + 1)
        (unsigned_last_nbits (q - 1) 32 :: nil) l_done).
    { dump_pre_spatial. clear -PreH9 PreH10. lia. }
    simpl.
    replace (UIntArray.full np_i (Zlength data_np) data_np) with
      (UIntArray.full np_i (dn0 - 1) data_np) by (f_equal; lia).
    sep_apply_l_atomic (UIntArray.seg_to_full np_i (dn0 - 1) dn0 l_np_tail).
    rewrite logic_equiv_sepcon_swap.
    sep_lift_L ((UIntArray.full np_i (dn0 - 1) data_np) ::
      (UIntArray.full (np_i + (dn0 - 1) * sizeof(UINT))
        (dn0 - (dn0 - 1)) l_np_tail) :: nil).
    sep_apply_l_atomic (UIntArray.full_merge_to_full np_i (dn0 - 1) dn0 data_np l_np_tail).
    { dump_pre_spatial. clear -PreH4. lia. }
    rewrite PreH86.
    sep_apply_l_atomic (UIntArray.seg_to_full np0 0 i l_low).
    replace (np0 + 0 * sizeof(UINT)) with np0 by lia.
    replace (i - 0) with i by ring.
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (np0 + i * sizeof(UINT)) dn0 (data_np ++ l_np_tail)) with
      (UIntArray.full (np0 + i * sizeof(UINT)) (i + dn0 - i) (data_np ++ l_np_tail))
      by (f_equal; ring).
    sep_apply_l_atomic
      (UIntArray.full_merge_to_full np0 i (i + dn0) l_low (data_np ++ l_np_tail)).
    { dump_pre_spatial. clear -PreH4 PreH9. lia. }
    sep_apply_l_atomic (UIntArray.seg_to_full np0 (i + dn0) nn0 l_high).
    replace (nn0 - (i + dn0)) with (nn0 - (i + dn0)) by ring.
    sep_apply_l_atomic
      (UIntArray.full_merge_to_full np0 (i + dn0) nn0 (l_low ++ data_np ++ l_np_tail) l_high).
    { dump_pre_spatial. clear -PreH4 PreH9 PreH10. lia. }
    rewrite app_assoc.
    subst data_dp.
    replace (UIntArray.full dp0 (Zlength l_dp_add) l_dp_add) with
      (UIntArray.full dp0 (dn0 - 1) l_dp_add) by (f_equal; lia).
    sep_apply_l_atomic (UIntArray.seg_to_full dp0 (dn0 - 1) dn0 l_dp_tail).
    rewrite logic_equiv_sepcon_swap.
    sep_lift_L ((UIntArray.full dp0 (dn0 - 1) l_dp_add) ::
      (UIntArray.full (dp0 + (dn0 - 1) * sizeof(UINT))
        (dn0 - (dn0 - 1)) l_dp_tail) :: nil).
    sep_apply_l_atomic (UIntArray.full_merge_to_full dp0 (dn0 - 1) dn0 l_dp_add l_dp_tail).
    { dump_pre_spatial. clear -PreH4. lia. }
    assert (Hdp_high_join : sublist 0 1 l_dp_high ++ sublist 1 2 l_dp_high = l_dp_high).
    {
      pose proof (sublist_split 0 2 1 l_dp_high
        ltac:(lia)
        ltac:(rewrite PreH31; lia)) as Hsplit.
      rewrite <- Hsplit.
      rewrite sublist_self by (rewrite PreH31; lia).
      reflexivity.
    }
    assert (Hdp_join : l_dp_add ++ l_dp_tail = l_dp).
    {
      rewrite PreH23, PreH24.
      rewrite <- app_assoc.
      rewrite Hdp_high_join.
      rewrite PreH19, PreH20.
      pose proof (sublist_split 0 dn0 (dn0 - 2) l_dp
        ltac:(clear -PreH4; lia)
        ltac:(rewrite PreH12; clear -PreH4; lia)) as Hsplit.
      rewrite <- Hsplit.
      rewrite sublist_self by (rewrite PreH12; clear -PreH4; lia).
      reflexivity.
    }
    rewrite Hdp_join.
    repeat rewrite app_assoc.
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("q")) (unsigned_last_nbits (q - 1) 32)).
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("cy")) cy).
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("cy1")) cy1).
    cancel.
  - split_pures.
    + dump_pre_spatial; exact PreH2.
    + dump_pre_spatial; exact PreH3.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; exact PreH7.
    + dump_pre_spatial; exact PreH8.
    + dump_pre_spatial. clear -PreH9. lia.
    + dump_pre_spatial. clear -PreH10. lia.
    + dump_pre_spatial.
      rewrite !Zlength_app, PreH25, Hdata_np_len, PreH34, PreH27. clear. lia.
    + dump_pre_spatial; exact PreH12.
    + dump_pre_spatial.
      rewrite Zlength_cons, PreH13. clear. lia.
    + dump_pre_spatial.
      apply list_within_bound_concat.
      * exact PreH40.
      * apply list_within_bound_concat.
        -- exact Hdata_np_bound.
        -- apply list_within_bound_concat; [exact PreH47 | exact PreH41].
    + dump_pre_spatial; exact PreH38.
    + dump_pre_spatial.
      simpl; split.
      * pose proof (unsigned_Lastnbits_range (q - 1) 32 ltac:(lia)) as Hrange.
        change (2 ^ 32) with UINT_MOD in Hrange.
        unfold UINT_MOD in *; lia.
      * exact PreH39.
    + dump_pre_spatial; exact PreH50.
    + dump_pre_spatial.
      rewrite list_to_Z_cons, PreH51.
      ring.
    + dump_pre_spatial; exact PreH56.
    + dump_pre_spatial.
      pose proof (unsigned_Lastnbits_range (unsigned_last_nbits (n1 + d1) 32 + retval_2) 32 ltac:(lia)) as Hrange.
      change (2 ^ 32) with UINT_MOD in Hrange.
      unfold UINT_MOD in *; lia.
    + dump_pre_spatial.
      pose proof (unsigned_Lastnbits_range (unsigned_last_nbits (n1 + d1) 32 + retval_2) 32 ltac:(lia)) as Hrange.
      change (2 ^ 32) with UINT_MOD in Hrange.
      unfold UINT_MOD in *; lia.
    + dump_pre_spatial; exact PreH71.
    + dump_pre_spatial; exact PreH72.
    + dump_pre_spatial; exact PreH73.
    + dump_pre_spatial; exact PreH74.
    + dump_pre_spatial; exact PreH75.
    + dump_pre_spatial; exact PreH76.
    + dump_pre_spatial; exact PreH77.
    + dump_pre_spatial; exact PreH78.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; exact Hrem_nonneg.
    + dump_pre_spatial.
      replace (i - 1 + 1) with i by lia.
      exact Hrem_lt.
    + dump_pre_spatial.
      rewrite PreH85.
      rewrite Hrem_eq.
      replace (i - 1 + 1) with i by lia.
      assert (Hpow : UINT_MOD ^ (i + 1) = UINT_MOD * UINT_MOD ^ i).
      { replace (i + 1) with (1 + i) by lia.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r.
        ring. }
      rewrite Hpow.
      ring.
    + dump_pre_spatial; exact PreH87.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_9_3 : mpn_div_qr_pi1_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_repl := replace_Znth 0 (n0 - retval) l_mid_high).
  assert (Hlrepl_len : Zlength l_repl = 2).
  { subst l_repl. rewrite Zlength_replace_Znth. exact PreH41. }
  assert (Hlrepl_bound : list_within_bound UINT_MOD l_repl).
  { subst l_repl.
    rewrite PreH34.
    rewrite replace_Znth_sublist_head.
    { simpl.
      split.
      - unfold UINT_MOD in *; lia.
      - eapply list_within_bound_sublist; [lia | rewrite PreH38; lia | exact PreH48]. }
    { rewrite PreH38. lia. } }
  pose proof (mpn_div_qr_pi1_submul_no_borrow_transition
    l_cur l_low l_mid l_high l_mid_low l_mid_high l_out
    l_dp l_dp_low l_dp_high dn0 nn0 i q n1 n0 n1_in d1 d0 dval val_out retval remv
    PreH22 PreH25 PreH26 PreH27 PreH37 PreH38 PreH39 PreH40 PreH41 PreH16 PreH28 PreH42 PreH43
    PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
    PreH47 PreH48 PreH49 PreH50 PreH51 PreH17 PreH45 PreH52 PreH53
    PreH18 PreH19 PreH54 PreH20 PreH21 PreH61 PreH3 PreH2 PreH74 PreH75 PreH76) as [Hrem_eq [Hrem_nonneg Hrem_lt]].
  fold l_repl in Hrem_eq, Hrem_nonneg, Hrem_lt.
  Exists (l_low ++ l_out ++ l_repl ++ l_high) (q :: l_done) (q + qv_done * UINT_MOD) (n1 * UINT_MOD ^ (dn0 + (i - 1)) +
          list_to_Z UINT_MOD (sublist 0 (dn0 + (i - 1)) (l_low ++ l_out ++ l_repl ++ l_high))).
  split_pure_spatial.
  - replace (dn0 - 2 - (dn0 - 2)) with 0 by ring.
    fold l_repl.
    replace (i - 1 + 1) with i by lia.
    sep_apply_l_atomic (UIntArray.seg_single qp0 i q).
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg qp0 i (i + 1) (nn0 - dn0 + 1) (q :: nil) l_done).
    { dump_pre_spatial. clear -PreH26. lia. }
    simpl.
    sep_apply_l_atomic (UIntArray.seg_to_full np0 0 i l_low).
    replace (np0 + 0 * sizeof(UINT)) with np0 by lia.
    replace (i - 0) with i by ring.
    rewrite PreH80.
    sep_apply_l_atomic (UIntArray.full_to_seg (np0 + i * sizeof(UINT)) (dn0 - 2) l_out).
    sep_apply_l_atomic (UIntArray.seg_to_full (np0 + i * sizeof(UINT)) 0 (dn0 - 2) l_out).
    replace (np0 + i * sizeof(UINT) + 0 * sizeof(UINT)) with (np0 + i * sizeof(UINT)) by lia.
    replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
    sep_apply_l_atomic (UIntArray.seg_to_full (np0 + i * sizeof(UINT)) (dn0 - 2) dn0 l_repl).
    replace (dn0 - (dn0 - 2)) with 2 by ring.
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (np0 + i * sizeof(UINT) + (dn0 - 2) * sizeof(UINT)) 2 l_repl) with
      (UIntArray.full (np0 + i * sizeof(UINT) + (dn0 - 2) * sizeof(UINT)) (dn0 - (dn0 - 2)) l_repl) by (f_equal; ring).
    sep_apply_l_atomic (UIntArray.full_merge_to_full (np0 + i * sizeof(UINT)) (dn0 - 2) dn0 l_out l_repl).
    { dump_pre_spatial. clear -PreH22. lia. }
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (np0 + i * sizeof(UINT)) dn0 (l_out ++ l_repl)) with
      (UIntArray.full (np0 + i * sizeof(UINT)) (i + dn0 - i) (l_out ++ l_repl)) by (f_equal; ring).
    sep_apply_l_atomic (UIntArray.full_merge_to_full np0 i (i + dn0) l_low (l_out ++ l_repl)).
    { dump_pre_spatial. clear -PreH22 PreH25. lia. }
    sep_apply_l_atomic (UIntArray.seg_to_full np0 (i + dn0) nn0 l_high).
    replace (nn0 - (i + dn0)) with (nn0 - (i + dn0)) by ring.
    sep_apply_l_atomic (UIntArray.full_merge_to_full np0 (i + dn0) nn0 (l_low ++ l_out ++ l_repl) l_high).
    { dump_pre_spatial. clear -PreH22 PreH25 PreH26. lia. }
    rewrite app_assoc.
    sep_apply_l_atomic (UIntArray.seg_to_full dp0 (dn0 - 2) dn0 l_dp_high).
    replace (dn0 - (dn0 - 2)) with 2 by ring.
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (dp0 + (dn0 - 2) * sizeof(UINT)) 2 l_dp_high) with
      (UIntArray.full (dp0 + (dn0 - 2) * sizeof(UINT)) (dn0 - (dn0 - 2)) l_dp_high) by (f_equal; ring).
    sep_apply_l_atomic (UIntArray.full_merge_to_full dp0 (dn0 - 2) dn0 l_dp_low l_dp_high).
    { dump_pre_spatial. clear -PreH22. lia. }
    assert (Hdp_join : l_dp_low ++ l_dp_high = l_dp).
    { rewrite PreH35, PreH36.
      pose proof (sublist_split 0 dn0 (dn0 - 2) l_dp
        ltac:(clear -PreH22; lia)
        ltac:(rewrite PreH28; clear -PreH22; lia)) as Hsplit.
      rewrite <- Hsplit.
      rewrite sublist_self by (rewrite PreH28; clear -PreH22; lia).
      reflexivity. }
    rewrite Hdp_join.
    repeat rewrite app_assoc.
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("q")) q).
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("cy")) 0).
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("cy1")) 0).
    cancel.
  - split_pures.
    + dump_pre_spatial; exact PreH20.
    + dump_pre_spatial; exact PreH21.
    + dump_pre_spatial; exact PreH22.
    + dump_pre_spatial; exact PreH23.
    + dump_pre_spatial; exact PreH24.
    + dump_pre_spatial. clear -PreH25. lia.
    + dump_pre_spatial. clear -PreH26. lia.
    + dump_pre_spatial.
      rewrite !Zlength_app, PreH37, PreH16, Hlrepl_len, PreH39. clear. lia.
    + dump_pre_spatial; exact PreH28.
    + dump_pre_spatial.
      rewrite Zlength_cons, PreH29. clear. lia.
    + dump_pre_spatial.
      apply list_within_bound_concat.
      * exact PreH47.
      * apply list_within_bound_concat.
        -- exact PreH17.
        -- apply list_within_bound_concat; [exact Hlrepl_bound | exact PreH49].
    + dump_pre_spatial; exact PreH45.
    + dump_pre_spatial.
      simpl; split; [unfold UINT_MOD in *; lia | exact PreH46].
    + dump_pre_spatial; exact PreH54.
    + dump_pre_spatial.
      rewrite list_to_Z_cons, PreH55.
      unfold UINT_MOD; ring.
    + dump_pre_spatial; exact PreH56.
    + dump_pre_spatial. clear -PreH61. lia.
    + dump_pre_spatial. clear -PreH62. lia.
    + dump_pre_spatial; exact PreH65.
    + dump_pre_spatial; exact PreH66.
    + dump_pre_spatial; exact PreH67.
    + dump_pre_spatial; exact PreH68.
    + dump_pre_spatial; exact PreH69.
    + dump_pre_spatial; exact PreH70.
    + dump_pre_spatial; exact PreH71.
    + dump_pre_spatial; exact PreH72.
    + dump_pre_spatial.
      ring_simplify (n1 - 0); reflexivity.
    + dump_pre_spatial; exact Hrem_nonneg.
    + dump_pre_spatial.
      replace (i - 1 + 1) with i by lia.
      exact Hrem_lt.
    + dump_pre_spatial.
      rewrite PreH79.
      rewrite Hrem_eq.
      replace (i - 1 + 1) with i by lia.
      assert (Hpow : UINT_MOD ^ (i + 1) = UINT_MOD * UINT_MOD ^ i).
      { replace (i + 1) with (1 + i) by lia.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r.
        ring. }
      rewrite Hpow.
      ring.
    + dump_pre_spatial; exact PreH81.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_9_4 : mpn_div_qr_pi1_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hborrow_eq : unsigned_last_nbits (n0 - retval) 32 = n0 + UINT_MOD - retval).
  { rewrite (u32_sub_borrow_eq n0 retval); try (unfold UINT_MOD in *; lia). }
  set (l_repl := replace_Znth 0 (unsigned_last_nbits (n0 - retval) 32) l_mid_high).
  assert (Hrepl_eq : l_repl = replace_Znth 0 (n0 + UINT_MOD - retval) l_mid_high).
  { subst l_repl. rewrite Hborrow_eq. reflexivity. }
  assert (Hlrepl_len : Zlength l_repl = 2).
  { subst l_repl. rewrite Zlength_replace_Znth. exact PreH41. }
  assert (Hlrepl_bound : list_within_bound UINT_MOD l_repl).
  { subst l_repl.
    rewrite Hborrow_eq.
    rewrite PreH34.
    rewrite replace_Znth_sublist_head.
    { simpl.
      split.
      - unfold UINT_MOD in *; lia.
      - eapply list_within_bound_sublist; [lia | rewrite PreH38; lia | exact PreH48]. }
    { rewrite PreH38. lia. } }
  assert (Hwindow :
    n1_in * UINT_MOD ^ 2 + Znth (dn0 - 1) l_mid 0 * UINT_MOD +
      Znth (dn0 - 2) l_mid 0 =
    q * (d1 * UINT_MOD + d0) + (n1 - 1) * UINT_MOD + (n0 + UINT_MOD)).
  { rewrite PreH74. ring. }
  assert (Hpair_lt :
    (n1 - 1) * UINT_MOD + (n0 + UINT_MOD) < d1 * UINT_MOD + d0).
  { replace ((n1 - 1) * UINT_MOD + (n0 + UINT_MOD))
      with (n1 * UINT_MOD + n0) by ring.
    exact PreH75. }
  pose proof (mpn_div_qr_pi1_submul_no_borrow_transition
    l_cur l_low l_mid l_high l_mid_low l_mid_high l_out
    l_dp l_dp_low l_dp_high dn0 nn0 i q (n1 - 1) (n0 + UINT_MOD) n1_in d1 d0 dval val_out retval remv
    PreH22 PreH25 PreH26 PreH27 PreH37 PreH38 PreH39 PreH40 PreH41 PreH16 PreH28 PreH42 PreH43
    PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
    PreH47 PreH48 PreH49 PreH50 PreH51 PreH17 PreH45 PreH52 PreH53
    PreH18 PreH19 PreH54 PreH20 PreH21
    ltac:(clear -PreH1; lia) PreH3 ltac:(unfold UINT_MOD in *; lia)
    Hwindow Hpair_lt PreH76) as [Hrem_eq [Hrem_nonneg Hrem_lt]].
  rewrite <- Hrepl_eq in Hrem_eq, Hrem_nonneg, Hrem_lt.
  Exists (l_low ++ l_out ++ l_repl ++ l_high) (q :: l_done) (q + qv_done * UINT_MOD) ((n1 - 1) * UINT_MOD ^ (dn0 + (i - 1)) +
          list_to_Z UINT_MOD (sublist 0 (dn0 + (i - 1)) (l_low ++ l_out ++ l_repl ++ l_high))).
  split_pure_spatial.
  - replace (dn0 - 2 - (dn0 - 2)) with 0 by ring.
    fold l_repl.
    replace (i - 1 + 1) with i by lia.
    sep_apply_l_atomic (UIntArray.seg_single qp0 i q).
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg qp0 i (i + 1) (nn0 - dn0 + 1) (q :: nil) l_done).
    { dump_pre_spatial. clear -PreH26. lia. }
    simpl.
    sep_apply_l_atomic (UIntArray.seg_to_full np0 0 i l_low).
    replace (np0 + 0 * sizeof(UINT)) with np0 by lia.
    replace (i - 0) with i by ring.
    rewrite PreH80.
    sep_apply_l_atomic (UIntArray.full_to_seg (np0 + i * sizeof(UINT)) (dn0 - 2) l_out).
    sep_apply_l_atomic (UIntArray.seg_to_full (np0 + i * sizeof(UINT)) 0 (dn0 - 2) l_out).
    replace (np0 + i * sizeof(UINT) + 0 * sizeof(UINT)) with (np0 + i * sizeof(UINT)) by lia.
    replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
    sep_apply_l_atomic (UIntArray.seg_to_full (np0 + i * sizeof(UINT)) (dn0 - 2) dn0 l_repl).
    replace (dn0 - (dn0 - 2)) with 2 by ring.
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (np0 + i * sizeof(UINT) + (dn0 - 2) * sizeof(UINT)) 2 l_repl) with
      (UIntArray.full (np0 + i * sizeof(UINT) + (dn0 - 2) * sizeof(UINT)) (dn0 - (dn0 - 2)) l_repl) by (f_equal; ring).
    sep_apply_l_atomic (UIntArray.full_merge_to_full (np0 + i * sizeof(UINT)) (dn0 - 2) dn0 l_out l_repl).
    { dump_pre_spatial. clear -PreH22. lia. }
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (np0 + i * sizeof(UINT)) dn0 (l_out ++ l_repl)) with
      (UIntArray.full (np0 + i * sizeof(UINT)) (i + dn0 - i) (l_out ++ l_repl)) by (f_equal; ring).
    sep_apply_l_atomic (UIntArray.full_merge_to_full np0 i (i + dn0) l_low (l_out ++ l_repl)).
    { dump_pre_spatial. clear -PreH22 PreH25. lia. }
    sep_apply_l_atomic (UIntArray.seg_to_full np0 (i + dn0) nn0 l_high).
    replace (nn0 - (i + dn0)) with (nn0 - (i + dn0)) by ring.
    sep_apply_l_atomic (UIntArray.full_merge_to_full np0 (i + dn0) nn0 (l_low ++ l_out ++ l_repl) l_high).
    { dump_pre_spatial. clear -PreH22 PreH25 PreH26. lia. }
    rewrite app_assoc.
    sep_apply_l_atomic (UIntArray.seg_to_full dp0 (dn0 - 2) dn0 l_dp_high).
    replace (dn0 - (dn0 - 2)) with 2 by ring.
    rewrite logic_equiv_sepcon_swap.
    replace (UIntArray.full (dp0 + (dn0 - 2) * sizeof(UINT)) 2 l_dp_high) with
      (UIntArray.full (dp0 + (dn0 - 2) * sizeof(UINT)) (dn0 - (dn0 - 2)) l_dp_high) by (f_equal; ring).
    sep_apply_l_atomic (UIntArray.full_merge_to_full dp0 (dn0 - 2) dn0 l_dp_low l_dp_high).
    { dump_pre_spatial. clear -PreH22. lia. }
    assert (Hdp_join : l_dp_low ++ l_dp_high = l_dp).
    { rewrite PreH35, PreH36.
      pose proof (sublist_split 0 dn0 (dn0 - 2) l_dp
        ltac:(clear -PreH22; lia)
        ltac:(rewrite PreH28; clear -PreH22; lia)) as Hsplit.
      rewrite <- Hsplit.
      rewrite sublist_self by (rewrite PreH28; clear -PreH22; lia).
      reflexivity. }
    rewrite Hdp_join.
    repeat rewrite app_assoc.
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("q")) q).
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("cy")) 0).
    cancel.
    sep_apply_l_atomic (store_uint_undef_store_uint (&("cy1")) 1).
    cancel.
  - split_pures.
    + dump_pre_spatial; exact PreH20.
    + dump_pre_spatial; exact PreH21.
    + dump_pre_spatial; exact PreH22.
    + dump_pre_spatial; exact PreH23.
    + dump_pre_spatial; exact PreH24.
    + dump_pre_spatial. clear -PreH25. lia.
    + dump_pre_spatial. clear -PreH26. lia.
    + dump_pre_spatial.
      rewrite !Zlength_app, PreH37, PreH16, Hlrepl_len, PreH39. clear. lia.
    + dump_pre_spatial; exact PreH28.
    + dump_pre_spatial.
      rewrite Zlength_cons, PreH29. clear. lia.
    + dump_pre_spatial.
      apply list_within_bound_concat.
      * exact PreH47.
      * apply list_within_bound_concat.
        -- exact PreH17.
        -- apply list_within_bound_concat; [exact Hlrepl_bound | exact PreH49].
    + dump_pre_spatial; exact PreH45.
    + dump_pre_spatial.
      simpl; split; [unfold UINT_MOD in *; lia | exact PreH46].
    + dump_pre_spatial; exact PreH54.
    + dump_pre_spatial.
      rewrite list_to_Z_cons, PreH55.
      unfold UINT_MOD; ring.
    + dump_pre_spatial; exact PreH56.
    + dump_pre_spatial. clear -PreH1. lia.
    + dump_pre_spatial. clear -PreH1 PreH62. lia.
    + dump_pre_spatial; exact PreH65.
    + dump_pre_spatial; exact PreH66.
    + dump_pre_spatial; exact PreH67.
    + dump_pre_spatial; exact PreH68.
    + dump_pre_spatial; exact PreH69.
    + dump_pre_spatial; exact PreH70.
    + dump_pre_spatial; exact PreH71.
    + dump_pre_spatial; exact PreH72.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial; exact Hrem_nonneg.
    + dump_pre_spatial.
      replace (i - 1 + 1) with i by lia.
      exact Hrem_lt.
    + dump_pre_spatial.
      rewrite PreH79.
      rewrite Hrem_eq.
      replace (i - 1 + 1) with i by lia.
      assert (Hpow : UINT_MOD ^ (i + 1) = UINT_MOD * UINT_MOD ^ i).
      { replace (i + 1) with (1 + i) by lia.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r.
        ring. }
      rewrite Hpow.
      ring.
    + dump_pre_spatial; exact PreH81.
Qed.
