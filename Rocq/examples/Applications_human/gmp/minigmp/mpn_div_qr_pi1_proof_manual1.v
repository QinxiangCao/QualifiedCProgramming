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

Lemma proof_of_mpn_div_qr_pi1_entail_wit_1_1 : mpn_div_qr_pi1_entail_wit_1_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_np (@nil Z) 0 (n1 * UINT_MOD ^ nn + list_to_Z UINT_MOD l_np).
  split_pure_spatial.
  -
    rewrite <- PreH1, <- PreH2, <- PreH3, <- PreH4, <- PreH5.
    sep_apply_l_atomic (UIntArray.undef_full_to_undef_seg qp0 (nn0 - dn0 + 1)).
    rewrite (UIntArray.seg_empty qp0 (nn0 - dn0 + 1) (nn0 - dn0 + 1)).
    cancel.
    split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
  -
    split_pures.
    all: try (dump_pre_spatial; subst; rewrite ?Zlength_nil, ?list_to_Z_nil;
              try rewrite (sublist_self l_np nn) by lia; try ring; try lia).
    + exact PreH12.
    + exact PreH13.
    + replace (Zlength l_dp + (Zlength l_np - Zlength l_dp)) with (Zlength l_np) by ring.
      rewrite (sublist_self l_np (Zlength l_np)) by reflexivity.
      ring.
    + pose proof (list_to_Z_pos UINT_MOD UINT_MOD_pos l_np PreH12) as Hpos.
      pose proof (Z.pow_nonneg UINT_MOD (Zlength l_np) ltac:(unfold UINT_MOD; lia)) as Hpow.
      nia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_1_2 : mpn_div_qr_pi1_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_np (@nil Z) 0 (n1 * UINT_MOD ^ nn + list_to_Z UINT_MOD l_np).
  split_pure_spatial.
  -
    rewrite <- PreH1, <- PreH2, <- PreH3, <- PreH4, <- PreH5.
    cancel (UIntArray.full dp0 dn0 l_dp).
    cancel ((( &( "dn") )) # Int |-> dn0).
    cancel ((( &( "dp") )) # Ptr |-> dp0).
    cancel ((( &( "nn") )) # Int |-> nn0).
    cancel ((( &( "np") )) # Ptr |-> np0).
    cancel ((( &( "qp") )) # Ptr |-> qp0).
    cancel (UIntArray.full np0 nn0 l_np).
  -
    split_pures.
    all: try (dump_pre_spatial; subst; rewrite ?Zlength_nil, ?list_to_Z_nil;
              try rewrite (sublist_self l_np nn) by lia; try ring; try lia).
    + exact PreH12.
    + exact PreH13.
    + replace (Zlength l_dp + (Zlength l_np - Zlength l_dp)) with (Zlength l_np) by ring.
      rewrite (sublist_self l_np (Zlength l_np)) by reflexivity.
      ring.
    + pose proof (list_to_Z_pos UINT_MOD UINT_MOD_pos l_np PreH12) as Hpos.
      pose proof (Z.pow_nonneg UINT_MOD (Zlength l_np) ltac:(unfold UINT_MOD; lia)) as Hpow.
      nia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_2_1 : mpn_div_qr_pi1_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_cur l_done (sublist 0 i l_cur) (sublist i (i + dn0) l_cur) (sublist (i + dn0) nn0 l_cur) qv_done remv.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.full_to_seg np0 nn0 l_cur).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np0 0 i nn0 l_cur).
    + dump_pre_spatial; lia.
    + replace (i - 0) with i by ring.
      replace (nn0 - 0) with nn0 by ring.
      sep_apply_l_atomic (UIntArray.seg_split_to_seg np0 i (i + dn0) nn0 (sublist i nn0 l_cur)).
      * dump_pre_spatial; lia.
      * replace (i + dn0 - i) with dn0 by ring.
        rewrite (Zsublist_Zsublist dn0 nn0 0 i l_cur) by lia.
        replace (nn0 - i) with (nn0 - i) by ring.
        rewrite (Zsublist_Zsublist (nn0 - i) nn0 dn0 i l_cur) by lia.
        replace (0 + i) with i by ring.
        replace (dn0 + i) with (i + dn0) by ring.
        replace (nn0 - i + i) with nn0 by ring.
        sep_apply_l_atomic (UIntArray.seg_to_full np0 i (i + dn0) (sublist i (i + dn0) l_cur)).
        replace (i + dn0 - i) with dn0 by ring.
        cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; subst;
              rewrite ?Zlength_sublist, ?PreH9; try lia; try ring;
              try assumption; try reflexivity).
    all: try (dump_pre_spatial; eapply list_within_bound_sublist;
              [lia | rewrite PreH9; lia | exact PreH12]).
    + eapply list_within_bound_sublist; [lia | lia | exact PreH12].
    + eapply list_within_bound_sublist; [lia | lia | exact PreH12].
    + eapply list_within_bound_sublist; [lia | lia | exact PreH12].
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_2_2 : mpn_div_qr_pi1_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_cur l_done (sublist 0 i l_cur) (sublist i (i + dn0) l_cur) (sublist (i + dn0) nn0 l_cur) qv_done remv.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.full_to_seg np0 nn0 l_cur).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np0 0 i nn0 l_cur).
    + dump_pre_spatial; lia.
    + replace (i - 0) with i by ring.
      replace (nn0 - 0) with nn0 by ring.
      sep_apply_l_atomic (UIntArray.seg_split_to_seg np0 i (i + dn0) nn0 (sublist i nn0 l_cur)).
      * dump_pre_spatial; lia.
      * replace (i + dn0 - i) with dn0 by ring.
        rewrite (Zsublist_Zsublist dn0 nn0 0 i l_cur) by lia.
        replace (nn0 - i) with (nn0 - i) by ring.
        rewrite (Zsublist_Zsublist (nn0 - i) nn0 dn0 i l_cur) by lia.
        replace (0 + i) with i by ring.
        replace (dn0 + i) with (i + dn0) by ring.
        replace (nn0 - i + i) with nn0 by ring.
        sep_apply_l_atomic (UIntArray.seg_to_full np0 i (i + dn0) (sublist i (i + dn0) l_cur)).
        replace (i + dn0 - i) with dn0 by ring.
        cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; subst;
              rewrite ?Zlength_sublist, ?PreH9; try lia; try ring;
              try assumption; try reflexivity).
    all: try (dump_pre_spatial; eapply list_within_bound_sublist;
              [lia | rewrite PreH9; lia | exact PreH12]).
    + eapply list_within_bound_sublist; [lia | lia | exact PreH12].
    + eapply list_within_bound_sublist; [lia | lia | exact PreH12].
    + eapply list_within_bound_sublist; [lia | lia | exact PreH12].
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_4_4 : mpn_div_qr_pi1_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_cur l_done l_low l_mid l_high (sublist 0 (dn0 - 2) l_mid) (sublist (dn0 - 2) dn0 l_mid) (sublist 0 (dn0 - 2) l_dp) (sublist (dn0 - 2) dn0 l_dp) qv_done remv n1.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.full_to_seg np_i dn0 l_mid).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np_i 0 (dn0 - 2) dn0 l_mid).
    + dump_pre_spatial; lia.
    + replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      replace (dn0 - 0) with dn0 by ring.
      sep_apply_l_atomic (UIntArray.seg_to_full np_i 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_mid)).
      replace (np_i + 0 * sizeof(UINT)) with np_i by lia.
      replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      sep_apply_l_atomic (UIntArray.full_to_seg dp0 dn0 l_dp).
      sep_apply_l_atomic (UIntArray.seg_split_to_seg dp0 0 (dn0 - 2) dn0 l_dp).
      * dump_pre_spatial; lia.
      * replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        replace (dn0 - 0) with dn0 by ring.
        sep_apply_l_atomic (UIntArray.seg_to_full dp0 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_dp)).
        replace (dp0 + 0 * sizeof(UINT)) with dp0 by lia.
        replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
    clear -PreH13 PreH25.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH13 PreH25.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH13 PreH19.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH13 PreH19.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH25; lia | exact PreH31].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH25; lia | exact PreH31].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH28].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH28].
    + dump_pre_spatial.
    set (a := Znth (dn0 - 1) l_mid 0) in *.
    set (c := Znth (dn0 - 2) l_mid 0) in *.
    assert (HA : 0 <= a < UINT_MOD).
    { subst a. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 1)); [rewrite PreH25; lia | exact PreH31]. }
    assert (HC : 0 <= c < UINT_MOD).
    { subst c. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)); [rewrite PreH25; lia | exact PreH31]. }
    change (UINT_MOD ^ 2) with (UINT_MOD * UINT_MOD) in PreH8.
    assert (Hbase : UINT_MOD = 4294967296) by reflexivity.
    clear PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 l_dp l_np l_cur l_done l_low l_high np_i n1_orig nn0 dp0 np0 qp0 remv qv_done dinv.
    assert (HDpos : 0 < d1 * UINT_MOD + d0) by (rewrite Hbase in *; nia).
    assert (Hq_lt_base : qv < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (Hd0_lt_base : d0 < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (HA_lt_d0 : a < d0).
    {
      destruct (Z_lt_ge_dec a d0) as [Hlt | Hge].
      - exact Hlt.
      - assert (Hgt : a >= d0 + 1) by lia.
        assert (Hupper : qv * (d1 * UINT_MOD + d0) + rv1 * UINT_MOD + rv0 <
                         UINT_MOD * (d1 * UINT_MOD + d0)) by nia.
        assert (Hlower : n1 * (UINT_MOD * UINT_MOD) + a * UINT_MOD + c >=
                         UINT_MOD * (d1 * UINT_MOD + d0)) by (subst n1; nia).
        lia.
    }
    subst n1.
    nia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_4_3 : mpn_div_qr_pi1_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_cur l_done l_low l_mid l_high (sublist 0 (dn0 - 2) l_mid) (sublist (dn0 - 2) dn0 l_mid) (sublist 0 (dn0 - 2) l_dp) (sublist (dn0 - 2) dn0 l_dp) qv_done remv n1.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.full_to_seg np_i dn0 l_mid).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np_i 0 (dn0 - 2) dn0 l_mid).
    + dump_pre_spatial; lia.
    + replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      replace (dn0 - 0) with dn0 by ring.
      sep_apply_l_atomic (UIntArray.seg_to_full np_i 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_mid)).
      replace (np_i + 0 * sizeof(UINT)) with np_i by lia.
      replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      sep_apply_l_atomic (UIntArray.full_to_seg dp0 dn0 l_dp).
      sep_apply_l_atomic (UIntArray.seg_split_to_seg dp0 0 (dn0 - 2) dn0 l_dp).
      * dump_pre_spatial; lia.
      * replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        replace (dn0 - 0) with dn0 by ring.
        sep_apply_l_atomic (UIntArray.seg_to_full dp0 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_dp)).
        replace (dp0 + 0 * sizeof(UINT)) with dp0 by lia.
        replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
    clear -PreH13 PreH25.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH13 PreH25.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH13 PreH19.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH13 PreH19.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH25; lia | exact PreH31].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH25; lia | exact PreH31].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH28].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH28].
    + dump_pre_spatial.
    set (a := Znth (dn0 - 1) l_mid 0) in *.
    set (c := Znth (dn0 - 2) l_mid 0) in *.
    assert (HA : 0 <= a < UINT_MOD).
    { subst a. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 1)); [rewrite PreH25; lia | exact PreH31]. }
    assert (HC : 0 <= c < UINT_MOD).
    { subst c. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)); [rewrite PreH25; lia | exact PreH31]. }
    change (UINT_MOD ^ 2) with (UINT_MOD * UINT_MOD) in PreH8.
    assert (Hbase : UINT_MOD = 4294967296) by reflexivity.
    clear PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 l_dp l_np l_cur l_done l_low l_high np_i n1_orig nn0 dp0 np0 qp0 remv qv_done dinv.
    assert (HDpos : 0 < d1 * UINT_MOD + d0) by (rewrite Hbase in *; nia).
    assert (Hq_lt_base : qv < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (Hd0_lt_base : d0 < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (HA_lt_d0 : a < d0).
    {
      destruct (Z_lt_ge_dec a d0) as [Hlt | Hge].
      - exact Hlt.
      - assert (Hgt : a >= d0 + 1) by lia.
        assert (Hupper : qv * (d1 * UINT_MOD + d0) + rv1 * UINT_MOD + rv0 <
                         UINT_MOD * (d1 * UINT_MOD + d0)) by nia.
        assert (Hlower : n1 * (UINT_MOD * UINT_MOD) + a * UINT_MOD + c >=
                         UINT_MOD * (d1 * UINT_MOD + d0)) by (subst n1; nia).
        lia.
    }
    subst n1.
    nia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_4_2 : mpn_div_qr_pi1_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_cur l_done l_low l_mid l_high (sublist 0 (dn0 - 2) l_mid) (sublist (dn0 - 2) dn0 l_mid) (sublist 0 (dn0 - 2) l_dp) (sublist (dn0 - 2) dn0 l_dp) qv_done remv n1.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.full_to_seg np_i dn0 l_mid).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np_i 0 (dn0 - 2) dn0 l_mid).
    + dump_pre_spatial; lia.
    + replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      replace (dn0 - 0) with dn0 by ring.
      sep_apply_l_atomic (UIntArray.seg_to_full np_i 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_mid)).
      replace (np_i + 0 * sizeof(UINT)) with np_i by lia.
      replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      sep_apply_l_atomic (UIntArray.full_to_seg dp0 dn0 l_dp).
      sep_apply_l_atomic (UIntArray.seg_split_to_seg dp0 0 (dn0 - 2) dn0 l_dp).
      * dump_pre_spatial; lia.
      * replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        replace (dn0 - 0) with dn0 by ring.
        sep_apply_l_atomic (UIntArray.seg_to_full dp0 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_dp)).
        replace (dp0 + 0 * sizeof(UINT)) with dp0 by lia.
        replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
    clear -PreH12 PreH24.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH12 PreH24.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH12 PreH18.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH12 PreH18.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH24; lia | exact PreH30].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH24; lia | exact PreH30].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH18; lia | exact PreH27].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH18; lia | exact PreH27].
    + dump_pre_spatial.
    set (a := Znth (dn0 - 1) l_mid 0) in *.
    set (c := Znth (dn0 - 2) l_mid 0) in *.
    assert (HA : 0 <= a < UINT_MOD).
    { subst a. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 1)); [rewrite PreH24; lia | exact PreH30]. }
    assert (HC : 0 <= c < UINT_MOD).
    { subst c. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)); [rewrite PreH24; lia | exact PreH30]. }
    change (UINT_MOD ^ 2) with (UINT_MOD * UINT_MOD) in PreH8.
    assert (Hbase : UINT_MOD = 4294967296) by reflexivity.
    clear PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 l_dp l_np l_cur l_done l_low l_high np_i n1_orig nn0 dp0 np0 qp0 remv qv_done dinv.
    assert (HDpos : 0 < d1 * UINT_MOD + d0) by (rewrite Hbase in *; nia).
    assert (Hq_lt_base : qv < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (Hd0_lt_base : d0 < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (Hn1_lt_d1 : n1 < d1).
    {
      destruct (Z_lt_ge_dec n1 d1) as [Hlt | Hge].
      - exact Hlt.
      - assert (Hgt : n1 >= d1 + 1) by lia.
        assert (Hupper : qv * (d1 * UINT_MOD + d0) + rv1 * UINT_MOD + rv0 <
                         UINT_MOD * (d1 * UINT_MOD + d0)) by nia.
        assert (Hlower : n1 * (UINT_MOD * UINT_MOD) + a * UINT_MOD + c >=
                         (d1 + 1) * (UINT_MOD * UINT_MOD)) by nia.
        assert (Hbase_upper : UINT_MOD * (d1 * UINT_MOD + d0) <
                              (d1 + 1) * (UINT_MOD * UINT_MOD)) by nia.
        lia.
    }
    nia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_4_1 : mpn_div_qr_pi1_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_cur l_done l_low l_mid l_high (sublist 0 (dn0 - 2) l_mid) (sublist (dn0 - 2) dn0 l_mid) (sublist 0 (dn0 - 2) l_dp) (sublist (dn0 - 2) dn0 l_dp) qv_done remv n1.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.full_to_seg np_i dn0 l_mid).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np_i 0 (dn0 - 2) dn0 l_mid).
    + dump_pre_spatial; lia.
    + replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      replace (dn0 - 0) with dn0 by ring.
      sep_apply_l_atomic (UIntArray.seg_to_full np_i 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_mid)).
      replace (np_i + 0 * sizeof(UINT)) with np_i by lia.
      replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
      sep_apply_l_atomic (UIntArray.full_to_seg dp0 dn0 l_dp).
      sep_apply_l_atomic (UIntArray.seg_split_to_seg dp0 0 (dn0 - 2) dn0 l_dp).
      * dump_pre_spatial; lia.
      * replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        replace (dn0 - 0) with dn0 by ring.
        sep_apply_l_atomic (UIntArray.seg_to_full dp0 0 (dn0 - 2) (sublist 0 (dn0 - 2) l_dp)).
        replace (dp0 + 0 * sizeof(UINT)) with dp0 by lia.
        replace (dn0 - 2 - 0) with (dn0 - 2) by ring.
        cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
    clear -PreH12 PreH24.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH12 PreH24.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH12 PreH18.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    clear -PreH12 PreH18.
    rewrite Zlength_sublist by lia.
    lia.
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH24; lia | exact PreH30].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH24; lia | exact PreH30].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH18; lia | exact PreH27].
    + dump_pre_spatial.
    eapply list_within_bound_sublist; [lia | rewrite PreH18; lia | exact PreH27].
    + dump_pre_spatial.
    set (a := Znth (dn0 - 1) l_mid 0) in *.
    set (c := Znth (dn0 - 2) l_mid 0) in *.
    assert (HA : 0 <= a < UINT_MOD).
    { subst a. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 1)); [rewrite PreH24; lia | exact PreH30]. }
    assert (HC : 0 <= c < UINT_MOD).
    { subst c. apply (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)); [rewrite PreH24; lia | exact PreH30]. }
    change (UINT_MOD ^ 2) with (UINT_MOD * UINT_MOD) in PreH8.
    assert (Hbase : UINT_MOD = 4294967296) by reflexivity.
    clear PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 l_dp l_np l_cur l_done l_low l_high np_i n1_orig nn0 dp0 np0 qp0 remv qv_done dinv.
    assert (HDpos : 0 < d1 * UINT_MOD + d0) by (rewrite Hbase in *; nia).
    assert (Hq_lt_base : qv < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (Hd0_lt_base : d0 < UINT_MOD) by (rewrite Hbase in *; lia).
    assert (Hn1_lt_d1 : n1 < d1).
    {
      destruct (Z_lt_ge_dec n1 d1) as [Hlt | Hge].
      - exact Hlt.
      - assert (Hgt : n1 >= d1 + 1) by lia.
        assert (Hupper : qv * (d1 * UINT_MOD + d0) + rv1 * UINT_MOD + rv0 <
                         UINT_MOD * (d1 * UINT_MOD + d0)) by nia.
        assert (Hlower : n1 * (UINT_MOD * UINT_MOD) + a * UINT_MOD + c >=
                         (d1 + 1) * (UINT_MOD * UINT_MOD)) by nia.
        assert (Hbase_upper : UINT_MOD * (d1 * UINT_MOD + d0) <
                              (d1 + 1) * (UINT_MOD * UINT_MOD)) by nia.
        lia.
    }
    nia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_6_1 : mpn_div_qr_pi1_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_repl := replace_Znth 0 (unsigned_last_nbits (n0 - retval) 32) l_mid_high).
  assert (Hlrepl_len : Zlength l_repl = 2).
  { subst l_repl. rewrite Zlength_replace_Znth. exact PreH41. }
  assert (Hlrepl_bound : list_within_bound UINT_MOD l_repl).
  { subst l_repl.
    rewrite PreH34.
    rewrite replace_Znth_sublist_head.
    2: { rewrite PreH38. lia. }
    simpl.
    split.
    - pose proof (unsigned_Lastnbits_range (n0 - retval) 32 ltac:(lia)) as Hrange.
      change (2 ^ 32) with UINT_MOD in Hrange.
      lia.
    - eapply list_within_bound_sublist; [lia | rewrite PreH38; lia | exact PreH48]. }
  Exists l_cur l_done l_low l_mid l_high l_mid_low l_mid_high l_dp_low l_dp_high (l_out ++ sublist 0 1 l_repl) (sublist 1 2 l_repl) (l_dp_low ++ sublist 0 1 l_dp_high) (sublist 1 2 l_dp_high) qv_done remv n1_in n1 n0 val_out l_out retval (list_to_Z UINT_MOD (l_out ++ sublist 0 1 l_repl)) (list_to_Z UINT_MOD (l_dp_low ++ sublist 0 1 l_dp_high)).
  split_pure_spatial.
  - replace (dn0 - 2 - (dn0 - 2)) with 0 by ring.
    fold l_repl.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np_i (dn0 - 2) (dn0 - 1) dn0 l_repl).
    + dump_pre_spatial; lia.
    + replace (dn0 - 1 - (dn0 - 2)) with 1 by ring.
      replace (dn0 - (dn0 - 2)) with 2 by ring.
      sep_apply_l_atomic (UIntArray.full_to_seg np_i (dn0 - 2) l_out).
      sep_apply_l_atomic (UIntArray.seg_merge_to_full np_i 0 (dn0 - 2) (dn0 - 1) l_out (sublist 0 1 l_repl)).
      * dump_pre_spatial; lia.
      * replace (np_i + 0 * sizeof(UINT)) with np_i by lia.
        replace (dn0 - 1 - 0) with (dn0 - 1) by ring.
        sep_apply_l_atomic (UIntArray_full_to_mpd_store_Z_exact np_i (dn0 - 1) (l_out ++ sublist 0 1 l_repl) (list_to_Z UINT_MOD (l_out ++ sublist 0 1 l_repl))).
        { dump_pre_spatial.
          rewrite Zlength_app.
          rewrite PreH16.
          pose proof (Zlength_sublist 0 1 l_repl) as Hsub_len.
          assert (Hsub_pre : 0 <= 0 <= 1 /\ 1 <= Zlength l_repl).
          { rewrite Hlrepl_len. lia. }
          specialize (Hsub_len Hsub_pre).
          rewrite Hsub_len.
          lia. }
        { dump_pre_spatial; reflexivity. }
        { dump_pre_spatial.
          apply list_within_bound_concat.
          { exact PreH17. }
          { eapply list_within_bound_sublist; [lia | rewrite Hlrepl_len; lia | exact Hlrepl_bound]. } }
        sep_apply_l_atomic (UIntArray.full_to_seg dp0 (dn0 - 2) l_dp_low).
        sep_apply_l_atomic (UIntArray.seg_split_to_seg dp0 (dn0 - 2) (dn0 - 1) dn0 l_dp_high).
        { dump_pre_spatial; lia. }
        replace (dn0 - 1 - (dn0 - 2)) with 1 by ring.
        replace (dn0 - (dn0 - 2)) with 2 by ring.
        sep_apply_l_atomic (UIntArray.seg_merge_to_full dp0 0 (dn0 - 2) (dn0 - 1) l_dp_low (sublist 0 1 l_dp_high)).
        { dump_pre_spatial; lia. }
        replace (dp0 + 0 * sizeof(UINT)) with dp0 by lia.
        replace (dn0 - 1 - 0) with (dn0 - 1) by ring.
        sep_apply_l_atomic (UIntArray_full_to_mpd_store_Z_exact dp0 (dn0 - 1) (l_dp_low ++ sublist 0 1 l_dp_high) (list_to_Z UINT_MOD (l_dp_low ++ sublist 0 1 l_dp_high))).
        { dump_pre_spatial.
          rewrite Zlength_app.
          rewrite PreH42.
          pose proof (Zlength_sublist 0 1 l_dp_high) as Hsub_len_dp.
          assert (Hsub_pre_dp : 0 <= 0 <= 1 /\ 1 <= Zlength l_dp_high).
          { rewrite PreH43. lia. }
          specialize (Hsub_len_dp Hsub_pre_dp).
          rewrite Hsub_len_dp.
          lia. }
        { dump_pre_spatial; reflexivity. }
        { dump_pre_spatial.
          apply list_within_bound_concat.
          { exact PreH52. }
          { eapply list_within_bound_sublist; [lia | rewrite PreH43; lia | exact PreH53]. } }
        cancel.
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial; clear -PreH22; lia.
    + dump_pre_spatial.
      clear -PreH22 PreH23 PreH24.
      apply Z.le_trans with (m := dn0).
      * replace dn0 with ((dn0 - 1) + 1) at 2 by ring. nia.
      * apply Z.le_trans with (m := nn0); assumption.
    + dump_pre_spatial.
      rewrite Zlength_app.
    rewrite PreH16.
    pose proof (Zlength_sublist 0 1 l_repl) as Hsub_len_np0.
    assert (Hsub_pre_np0 : 0 <= 0 <= 1 /\ 1 <= Zlength l_repl).
    { rewrite Hlrepl_len. lia. }
    specialize (Hsub_len_np0 Hsub_pre_np0).
    rewrite Hsub_len_np0.
    lia.
    + dump_pre_spatial.
      pose proof (Zlength_sublist 1 2 l_repl) as Hsub_len_np1.
    assert (Hsub_pre_np1 : 0 <= 1 <= 2 /\ 2 <= Zlength l_repl).
    { rewrite Hlrepl_len. lia. }
    specialize (Hsub_len_np1 Hsub_pre_np1).
    rewrite Hsub_len_np1.
    lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
    rewrite PreH42.
    pose proof (Zlength_sublist 0 1 l_dp_high) as Hsub_len_dp0.
    assert (Hsub_pre_dp0 : 0 <= 0 <= 1 /\ 1 <= Zlength l_dp_high).
    { rewrite PreH43. lia. }
    specialize (Hsub_len_dp0 Hsub_pre_dp0).
    rewrite Hsub_len_dp0.
    lia.
    + dump_pre_spatial.
      pose proof (Zlength_sublist 1 2 l_dp_high) as Hsub_len_dp1.
    assert (Hsub_pre_dp1 : 0 <= 1 <= 2 /\ 2 <= Zlength l_dp_high).
    { rewrite PreH43. lia. }
    specialize (Hsub_len_dp1 Hsub_pre_dp1).
    rewrite Hsub_len_dp1.
    lia.
    + dump_pre_spatial.
      apply list_within_bound_concat.
    { exact PreH17. }
    { eapply list_within_bound_sublist; [lia | rewrite Hlrepl_len; lia | exact Hlrepl_bound]. }
    + dump_pre_spatial.
      eapply list_within_bound_sublist; [lia | rewrite Hlrepl_len; lia | exact Hlrepl_bound].
    + dump_pre_spatial.
      apply list_within_bound_concat.
    { exact PreH52. }
    { eapply list_within_bound_sublist; [lia | rewrite PreH43; lia | exact PreH53]. }
    + dump_pre_spatial.
      eapply list_within_bound_sublist; [lia | rewrite PreH43; lia | exact PreH53].
Qed.

Lemma proof_of_mpn_div_qr_pi1_entail_wit_6_2 : mpn_div_qr_pi1_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_repl := replace_Znth 0 (unsigned_last_nbits (n0 - retval) 32) l_mid_high).
  assert (Hlrepl_len : Zlength l_repl = 2).
  { subst l_repl. rewrite Zlength_replace_Znth. exact PreH41. }
  assert (Hlrepl_bound : list_within_bound UINT_MOD l_repl).
  { subst l_repl.
    rewrite PreH34.
    rewrite replace_Znth_sublist_head.
    2: { rewrite PreH38. lia. }
    simpl.
    split.
    - pose proof (unsigned_Lastnbits_range (n0 - retval) 32 ltac:(lia)) as Hrange.
      change (2 ^ 32) with UINT_MOD in Hrange.
      lia.
    - eapply list_within_bound_sublist; [lia | rewrite PreH38; lia | exact PreH48]. }
  Exists l_cur l_done l_low l_mid l_high l_mid_low l_mid_high l_dp_low l_dp_high (l_out ++ sublist 0 1 l_repl) (sublist 1 2 l_repl) (l_dp_low ++ sublist 0 1 l_dp_high) (sublist 1 2 l_dp_high) qv_done remv n1_in n1 n0 val_out l_out retval (list_to_Z UINT_MOD (l_out ++ sublist 0 1 l_repl)) (list_to_Z UINT_MOD (l_dp_low ++ sublist 0 1 l_dp_high)).
  split_pure_spatial.
  - replace (dn0 - 2 - (dn0 - 2)) with 0 by ring.
    fold l_repl.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np_i (dn0 - 2) (dn0 - 1) dn0 l_repl).
    + dump_pre_spatial; lia.
    + replace (dn0 - 1 - (dn0 - 2)) with 1 by ring.
      replace (dn0 - (dn0 - 2)) with 2 by ring.
      sep_apply_l_atomic (UIntArray.full_to_seg np_i (dn0 - 2) l_out).
      sep_apply_l_atomic (UIntArray.seg_merge_to_full np_i 0 (dn0 - 2) (dn0 - 1) l_out (sublist 0 1 l_repl)).
      * dump_pre_spatial; lia.
      * replace (np_i + 0 * sizeof(UINT)) with np_i by lia.
        replace (dn0 - 1 - 0) with (dn0 - 1) by ring.
        sep_apply_l_atomic (UIntArray_full_to_mpd_store_Z_exact np_i (dn0 - 1) (l_out ++ sublist 0 1 l_repl) (list_to_Z UINT_MOD (l_out ++ sublist 0 1 l_repl))).
        { dump_pre_spatial.
          rewrite Zlength_app.
          rewrite PreH16.
          pose proof (Zlength_sublist 0 1 l_repl) as Hsub_len.
          assert (Hsub_pre : 0 <= 0 <= 1 /\ 1 <= Zlength l_repl).
          { rewrite Hlrepl_len. lia. }
          specialize (Hsub_len Hsub_pre).
          rewrite Hsub_len.
          lia. }
        { dump_pre_spatial; reflexivity. }
        { dump_pre_spatial.
          apply list_within_bound_concat.
          { exact PreH17. }
          { eapply list_within_bound_sublist; [lia | rewrite Hlrepl_len; lia | exact Hlrepl_bound]. } }
        sep_apply_l_atomic (UIntArray.full_to_seg dp0 (dn0 - 2) l_dp_low).
        sep_apply_l_atomic (UIntArray.seg_split_to_seg dp0 (dn0 - 2) (dn0 - 1) dn0 l_dp_high).
        { dump_pre_spatial; lia. }
        replace (dn0 - 1 - (dn0 - 2)) with 1 by ring.
        replace (dn0 - (dn0 - 2)) with 2 by ring.
        sep_apply_l_atomic (UIntArray.seg_merge_to_full dp0 0 (dn0 - 2) (dn0 - 1) l_dp_low (sublist 0 1 l_dp_high)).
        { dump_pre_spatial; lia. }
        replace (dp0 + 0 * sizeof(UINT)) with dp0 by lia.
        replace (dn0 - 1 - 0) with (dn0 - 1) by ring.
        sep_apply_l_atomic (UIntArray_full_to_mpd_store_Z_exact dp0 (dn0 - 1) (l_dp_low ++ sublist 0 1 l_dp_high) (list_to_Z UINT_MOD (l_dp_low ++ sublist 0 1 l_dp_high))).
        { dump_pre_spatial.
          rewrite Zlength_app.
          rewrite PreH42.
          pose proof (Zlength_sublist 0 1 l_dp_high) as Hsub_len_dp.
          assert (Hsub_pre_dp : 0 <= 0 <= 1 /\ 1 <= Zlength l_dp_high).
          { rewrite PreH43. lia. }
          specialize (Hsub_len_dp Hsub_pre_dp).
          rewrite Hsub_len_dp.
          lia. }
        { dump_pre_spatial; reflexivity. }
        { dump_pre_spatial.
          apply list_within_bound_concat.
          { exact PreH52. }
          { eapply list_within_bound_sublist; [lia | rewrite PreH43; lia | exact PreH53]. } }
        cancel.
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial; clear -PreH22; lia.
    + dump_pre_spatial.
      clear -PreH22 PreH23 PreH24.
      apply Z.le_trans with (m := dn0).
      * replace dn0 with ((dn0 - 1) + 1) at 2 by ring. nia.
      * apply Z.le_trans with (m := nn0); assumption.
    + dump_pre_spatial.
      rewrite Zlength_app.
    rewrite PreH16.
    pose proof (Zlength_sublist 0 1 l_repl) as Hsub_len_np0.
    assert (Hsub_pre_np0 : 0 <= 0 <= 1 /\ 1 <= Zlength l_repl).
    { rewrite Hlrepl_len. lia. }
    specialize (Hsub_len_np0 Hsub_pre_np0).
    rewrite Hsub_len_np0.
    lia.
    + dump_pre_spatial.
      pose proof (Zlength_sublist 1 2 l_repl) as Hsub_len_np1.
    assert (Hsub_pre_np1 : 0 <= 1 <= 2 /\ 2 <= Zlength l_repl).
    { rewrite Hlrepl_len. lia. }
    specialize (Hsub_len_np1 Hsub_pre_np1).
    rewrite Hsub_len_np1.
    lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
    rewrite PreH42.
    pose proof (Zlength_sublist 0 1 l_dp_high) as Hsub_len_dp0.
    assert (Hsub_pre_dp0 : 0 <= 0 <= 1 /\ 1 <= Zlength l_dp_high).
    { rewrite PreH43. lia. }
    specialize (Hsub_len_dp0 Hsub_pre_dp0).
    rewrite Hsub_len_dp0.
    lia.
    + dump_pre_spatial.
      pose proof (Zlength_sublist 1 2 l_dp_high) as Hsub_len_dp1.
    assert (Hsub_pre_dp1 : 0 <= 1 <= 2 /\ 2 <= Zlength l_dp_high).
    { rewrite PreH43. lia. }
    specialize (Hsub_len_dp1 Hsub_pre_dp1).
    rewrite Hsub_len_dp1.
    lia.
    + dump_pre_spatial.
      apply list_within_bound_concat.
    { exact PreH17. }
    { eapply list_within_bound_sublist; [lia | rewrite Hlrepl_len; lia | exact Hlrepl_bound]. }
    + dump_pre_spatial.
      eapply list_within_bound_sublist; [lia | rewrite Hlrepl_len; lia | exact Hlrepl_bound].
    + dump_pre_spatial.
      apply list_within_bound_concat.
    { exact PreH52. }
    { eapply list_within_bound_sublist; [lia | rewrite PreH43; lia | exact PreH53]. }
    + dump_pre_spatial.
      eapply list_within_bound_sublist; [lia | rewrite PreH43; lia | exact PreH53].
Qed.
