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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_2_preinv_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_2_preinv_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_div_qr_2_preinv_proof_manual1.

Lemma proof_of_mpn_div_qr_2_preinv_return_wit_1 : mpn_div_qr_2_preinv_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hvalid : gmp_div_inverse_valid 2 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    repeat split; try lia.
    - change UINT_MOD with 4294967296 in PreH5.
      change (4294967296 ÷ 2) with 2147483648 in PreH5.
      lia.
    - rewrite <- PreH4.
      change UINT_MOD with 4294967296.
      change UINT_MAX with 4294967295 in *.
      change (4294967296 ^ 2) with 18446744073709551616.
      nia.
    - right; split; [lia|].
      change (2 - 2) with 0.
      rewrite Z.pow_0_r, Z.div_1_r.
      exact PreH4.
    - exact PreH5.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH11.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH12.
  }
  set (lo := Z.lor (Z.shiftr r0 shift_orig)
             (unsigned_last_nbits (Z.shiftl r1 (32 - shift_orig)) 32)).
  set (hi := Z.shiftr r1 shift_orig).
  set (rv := (r1 * UINT_MOD + r0) / 2 ^ shift_orig).
  Exists l_done (lo :: hi :: nil) (sublist 2 nn0 l_cur) qv_done rv.
  split_pure_spatial.
  -
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    destruct (Z.eq_dec 2 1) as [Heq|Hneq]; [lia|].
    assert (Hi : i = -1) by lia.
    rewrite Hi in *.
    assert (Hhead := sublist_replace_two_head l_cur lo hi ltac:(rewrite PreH19; lia)).
    assert (Htail := sublist_replace_two_tail l_cur lo hi nn0 ltac:(rewrite PreH19; lia)).
    sep_apply UIntArray.full_to_seg.
    sep_apply (UIntArray.seg_split_to_seg np0 0 2 nn0
      (replace_Znth 0 lo (replace_Znth 1 hi l_cur))).
    2: { lia. }
    replace (2 - 0) with 2 by lia.
    replace (nn0 - 0) with nn0 by lia.
    rewrite Hhead, Htail.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial; exact Hvalid.
  -
    split_pures; dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    all: try lia.
    1: (
        rewrite Zlength_sublist by (rewrite PreH19; lia); lia).
    1: (simpl; split;
        [ subst lo; apply mpn_rshift_join_limb_bound;
          [ change UINT_MOD with 4294967296; lia | lia ]
        | split;
          [ subst hi; rewrite Z.shiftr_div_pow2 by lia; split;
            [ apply Z.div_pos; lia
            | apply Z.div_lt_upper_bound;
              [ apply Z.pow_pos_nonneg; lia
              | change UINT_MOD with 4294967296; nia ] ]
          | exact I ] ]).
    1: (
        apply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH21]).
    1: (
        subst lo hi rv; apply mpn_rshift_two_limb_value;
        [change UINT_MOD with 4294967296; lia |
         change UINT_MOD with 4294967296; lia | lia]).
    1: (
        assert (Hi : i = -1) by lia;
        assert (Hloop : carry * UINT_MOD ^ nn0 + list_to_Z UINT_MOD l_cur =
                        qv_done * (d1_orig * UINT_MOD + d0_orig) + remv);
        [ rewrite Hi in PreH33;
          replace (-1 + 1) with 0 in PreH33 by lia;
          replace (nn0 - 0) with nn0 in PreH33 by lia;
          rewrite (sublist_self l_cur nn0) in PreH33 by (symmetry; exact PreH19);
          exact PreH33
        | ];
        assert (Hscaled : list_to_Z UINT_MOD l_np * 2 ^ shift_orig =
                          qv_done * d_orig * 2 ^ shift_orig + remv);
        [ replace (list_to_Z UINT_MOD l_np * 2 ^ shift_orig)
            with (list_to_Z UINT_MOD l_cur + carry * UINT_MOD ^ nn0)
            by (rewrite PreH35; ring);
          replace (list_to_Z UINT_MOD l_cur + carry * UINT_MOD ^ nn0)
            with (carry * UINT_MOD ^ nn0 + list_to_Z UINT_MOD l_cur) by ring;
          rewrite Hloop;
          rewrite PreH4;
          ring
        | ];
        assert (Hquot : list_to_Z UINT_MOD l_np - qv_done * d_orig =
                         remv / 2 ^ shift_orig);
        [ apply Z.div_unique_exact;
          [ apply Z.pow_nonzero; lia
          | replace (2 ^ shift_orig *
                       (list_to_Z UINT_MOD l_np - qv_done * d_orig))
              with (list_to_Z UINT_MOD l_np * 2 ^ shift_orig -
                    qv_done * d_orig * 2 ^ shift_orig) by ring;
            rewrite Hscaled;
            ring ]
        | subst rv; rewrite PreH24; rewrite <- Hquot; ring ]).
    1: (
        subst rv; rewrite PreH24; apply Z.div_pos;
        [exact PreH31 | apply Z.pow_pos_nonneg; lia]).
    1: (
        subst rv; rewrite PreH24; apply Z.div_lt_upper_bound;
        [ apply Z.pow_pos_nonneg; lia
        | replace (2 ^ shift_orig * d_orig) with (d_orig * 2 ^ shift_orig) by ring;
          rewrite <- PreH4; exact PreH32 ]).
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_return_wit_2 : mpn_div_qr_2_preinv_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hvalid : gmp_div_inverse_valid 2 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    repeat split; try lia.
    - change UINT_MOD with 4294967296 in PreH5.
      change (4294967296 ÷ 2) with 2147483648 in PreH5.
      lia.
    - rewrite <- PreH4.
      change UINT_MOD with 4294967296.
      change UINT_MAX with 4294967295 in *.
      change (4294967296 ^ 2) with 18446744073709551616.
      nia.
    - right; split; [lia|].
      change (2 - 2) with 0.
      rewrite Z.pow_0_r, Z.div_1_r.
      exact PreH4.
    - exact PreH5.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH11.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH12.
  }
  set (lo := Z.lor (Z.shiftr r0 shift_orig)
             (unsigned_last_nbits (Z.shiftl r1 (32 - shift_orig)) 32)).
  set (hi := Z.shiftr r1 shift_orig).
  set (rv := (r1 * UINT_MOD + r0) / 2 ^ shift_orig).
  Exists l_done (lo :: hi :: nil) (sublist 2 nn0 l_cur) qv_done rv.
  split_pure_spatial.
  -
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    destruct (Z.eq_dec 2 1) as [Heq|Hneq]; [lia|].
    assert (Hi : i = -1) by lia.
    rewrite Hi in *.
    assert (Hhead := sublist_replace_two_head l_cur lo hi ltac:(rewrite PreH19; lia)).
    assert (Htail := sublist_replace_two_tail l_cur lo hi nn0 ltac:(rewrite PreH19; lia)).
    sep_apply UIntArray.full_to_seg.
    sep_apply (UIntArray.seg_split_to_seg np0 0 2 nn0
      (replace_Znth 0 lo (replace_Znth 1 hi l_cur))).
    2: { lia. }
    replace (2 - 0) with 2 by lia.
    replace (nn0 - 0) with nn0 by lia.
    rewrite Hhead, Htail.
    replace (-1 + 1) with 0 by lia.
    sep_apply_l_atomic (UIntArray.seg_to_full qp0 0 (nn0 - 1) l_done).
    replace (qp0 + 0 * sizeof(UINT)) with qp0 by lia.
    replace (nn0 - 1 - 0) with (nn0 - 1) by lia.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial; exact Hvalid.
  -
    split_pures; dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    1: (
        rewrite PreH20; assert (Hi : i = -1) by lia; lia).
    1: (
        rewrite Zlength_sublist by (rewrite PreH19; lia); lia).
    1: (simpl; split;
        [ subst lo; apply mpn_rshift_join_limb_bound;
          [ change UINT_MOD with 4294967296; lia | lia ]
        | split;
          [ subst hi; rewrite Z.shiftr_div_pow2 by lia; split;
            [ apply Z.div_pos; lia
            | apply Z.div_lt_upper_bound;
              [ apply Z.pow_pos_nonneg; lia
              | change UINT_MOD with 4294967296; nia ] ]
          | exact I ] ]).
    1: (
        apply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH21]).
    1: (
        subst lo hi rv; apply mpn_rshift_two_limb_value;
        [change UINT_MOD with 4294967296; lia |
         change UINT_MOD with 4294967296; lia | lia]).
    1: (
        assert (Hi : i = -1) by lia;
        assert (Hloop : carry * UINT_MOD ^ nn0 + list_to_Z UINT_MOD l_cur =
                        qv_done * (d1_orig * UINT_MOD + d0_orig) + remv);
        [ rewrite Hi in PreH33;
          replace (-1 + 1) with 0 in PreH33 by lia;
          replace (nn0 - 0) with nn0 in PreH33 by lia;
          rewrite (sublist_self l_cur nn0) in PreH33 by (symmetry; exact PreH19);
          exact PreH33
        | ];
        assert (Hscaled : list_to_Z UINT_MOD l_np * 2 ^ shift_orig =
                          qv_done * d_orig * 2 ^ shift_orig + remv);
        [ replace (list_to_Z UINT_MOD l_np * 2 ^ shift_orig)
            with (list_to_Z UINT_MOD l_cur + carry * UINT_MOD ^ nn0)
            by (rewrite PreH35; ring);
          replace (list_to_Z UINT_MOD l_cur + carry * UINT_MOD ^ nn0)
            with (carry * UINT_MOD ^ nn0 + list_to_Z UINT_MOD l_cur) by ring;
          rewrite Hloop;
          rewrite PreH4;
          ring
        | ];
        assert (Hquot : list_to_Z UINT_MOD l_np - qv_done * d_orig =
                         remv / 2 ^ shift_orig);
        [ apply Z.div_unique_exact;
          [ apply Z.pow_nonzero; lia
          | replace (2 ^ shift_orig *
                       (list_to_Z UINT_MOD l_np - qv_done * d_orig))
              with (list_to_Z UINT_MOD l_np * 2 ^ shift_orig -
                    qv_done * d_orig * 2 ^ shift_orig) by ring;
            rewrite Hscaled;
            ring ]
        | subst rv; rewrite PreH24; rewrite <- Hquot; ring ]).
    1: (
        subst rv; rewrite PreH24; apply Z.div_pos;
        [exact PreH31 | apply Z.pow_pos_nonneg; lia]).
    1: (
        subst rv; rewrite PreH24; apply Z.div_lt_upper_bound;
        [ apply Z.pow_pos_nonneg; lia
        | replace (2 ^ shift_orig * d_orig) with (d_orig * 2 ^ shift_orig) by ring;
          rewrite <- PreH4; exact PreH32 ]).
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_return_wit_3 : mpn_div_qr_2_preinv_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hvalid : gmp_div_inverse_valid 2 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    repeat split; try lia.
    - change UINT_MOD with 4294967296 in PreH5.
      change (4294967296 ÷ 2) with 2147483648 in PreH5.
      lia.
    - rewrite <- PreH4.
      change UINT_MOD with 4294967296.
      change UINT_MAX with 4294967295 in *.
      change (4294967296 ^ 2) with 18446744073709551616.
      nia.
    - right; split; [lia|].
      change (2 - 2) with 0.
      rewrite Z.pow_0_r, Z.div_1_r.
      exact PreH4.
    - exact PreH5.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH11.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH12.
  }
  Exists l_done (r0 :: r1 :: nil) (sublist 2 nn0 l_cur) qv_done (r1 * UINT_MOD + r0).
  split_pure_spatial.
  -
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    destruct (Z.eq_dec 2 1) as [Heq|Hneq]; [lia|].
    assert (Hi : i = -1) by lia.
    rewrite Hi in *.
    assert (Hhead := sublist_replace_two_head l_cur r0 r1 ltac:(rewrite PreH19; lia)).
    assert (Htail := sublist_replace_two_tail l_cur r0 r1 nn0 ltac:(rewrite PreH19; lia)).
    sep_apply UIntArray.full_to_seg.
    sep_apply (UIntArray.seg_split_to_seg np0 0 2 nn0
      (replace_Znth 0 r0 (replace_Znth 1 r1 l_cur))).
    2: { lia. }
    replace (2 - 0) with 2 by lia.
    replace (nn0 - 0) with nn0 by lia.
    rewrite Hhead, Htail.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial; exact Hvalid.
  -
    split_pures; dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    1: (rewrite PreH20; lia).
    1: (
        rewrite Zlength_sublist by (rewrite PreH19; lia); lia).
    1: (simpl; repeat split; try exact I;
        try (change UINT_MOD with 4294967296;
             change UINT_MAX with 4294967295 in *; lia)).
    1: (
        apply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH21]).
    1: (
        rewrite list_to_Z_cons; rewrite list_to_Z_cons; rewrite list_to_Z_nil; ring).
    1: (
        assert (Hi : i = -1) by lia;
        assert (Hden : d1_orig * UINT_MOD + d0_orig = d_orig);
        [ rewrite PreH34 in PreH4;
          rewrite Z.pow_0_r in PreH4;
          replace (d_orig * 1) with d_orig in PreH4 by ring;
          exact PreH4
        | ];
        rewrite Hi in PreH33;
        replace (-1 + 1) with 0 in PreH33 by lia;
        rewrite PreH35 in PreH33;
        rewrite Z.mul_0_l, Z.add_0_l in PreH33;
        rewrite (sublist_self l_cur nn0) in PreH33 by (symmetry; exact PreH19);
        rewrite PreH36 in PreH33;
        rewrite Hden in PreH33;
        rewrite <- PreH24 in PreH33;
        ring_simplify in PreH33;
        replace (qv_done * d_orig + (r1 * UINT_MOD + r0))
          with (qv_done * d_orig + r1 * UINT_MOD + r0) by ring;
        exact PreH33).
    1: (rewrite PreH24; exact PreH31).
    1: (
        assert (Hden : d1_orig * UINT_MOD + d0_orig = d_orig);
        [ rewrite PreH34 in PreH4;
          rewrite Z.pow_0_r in PreH4;
          replace (d_orig * 1) with d_orig in PreH4 by ring;
          exact PreH4
        | rewrite PreH24; rewrite <- Hden; exact PreH32 ]).
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_return_wit_4 : mpn_div_qr_2_preinv_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hvalid : gmp_div_inverse_valid 2 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    repeat split; try lia.
    - change UINT_MOD with 4294967296 in PreH5.
      change (4294967296 ÷ 2) with 2147483648 in PreH5.
      lia.
    - rewrite <- PreH4.
      change UINT_MOD with 4294967296.
      change UINT_MAX with 4294967295 in *.
      change (4294967296 ^ 2) with 18446744073709551616.
      nia.
    - right; split; [lia|].
      change (2 - 2) with 0.
      rewrite Z.pow_0_r, Z.div_1_r.
      exact PreH4.
    - exact PreH5.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH11.
    - destruct (Z.eq_dec 2 1) as [Hbad|_]; [lia|].
      replace (d1_orig * UINT_MOD + d0_orig)
        with (UINT_MOD * d1_orig + d0_orig) by ring.
      exact PreH12.
  }
  Exists l_done (r0 :: r1 :: nil) (sublist 2 nn0 l_cur) qv_done (r1 * UINT_MOD + r0).
  split_pure_spatial.
  -
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    destruct (Z.eq_dec 2 1) as [Heq|Hneq]; [lia|].
    assert (Hi : i = -1) by lia.
    rewrite Hi in *.
    assert (Hhead := sublist_replace_two_head l_cur r0 r1 ltac:(rewrite PreH19; lia)).
    assert (Htail := sublist_replace_two_tail l_cur r0 r1 nn0 ltac:(rewrite PreH19; lia)).
    sep_apply UIntArray.full_to_seg.
    sep_apply (UIntArray.seg_split_to_seg np0 0 2 nn0
      (replace_Znth 0 r0 (replace_Znth 1 r1 l_cur))).
    2: { lia. }
    replace (2 - 0) with 2 by lia.
    replace (nn0 - 0) with nn0 by lia.
    rewrite Hhead, Htail.
    replace (-1 + 1) with 0 by lia.
    sep_apply_l_atomic (UIntArray.seg_to_full qp0 0 (nn0 - 1) l_done).
    replace (qp0 + 0 * sizeof(UINT)) with qp0 by lia.
    replace (nn0 - 1 - 0) with (nn0 - 1) by lia.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial; exact Hvalid.
  -
    split_pures; dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    1: (rewrite PreH20; lia).
    1: (
        rewrite Zlength_sublist by (rewrite PreH19; lia); lia).
    1: (simpl; repeat split; try exact I;
        try (change UINT_MOD with 4294967296;
             change UINT_MAX with 4294967295 in *; lia)).
    1: (
        apply list_within_bound_sublist; [lia | rewrite PreH19; lia | exact PreH21]).
    1: (
        rewrite list_to_Z_cons; rewrite list_to_Z_cons; rewrite list_to_Z_nil; ring).
    1: (
        assert (Hi : i = -1) by lia;
        assert (Hden : d1_orig * UINT_MOD + d0_orig = d_orig);
        [ rewrite PreH34 in PreH4;
          rewrite Z.pow_0_r in PreH4;
          replace (d_orig * 1) with d_orig in PreH4 by ring;
          exact PreH4
        | ];
        rewrite Hi in PreH33;
        replace (-1 + 1) with 0 in PreH33 by lia;
        rewrite PreH35 in PreH33;
        rewrite Z.mul_0_l, Z.add_0_l in PreH33;
        rewrite (sublist_self l_cur nn0) in PreH33 by (symmetry; exact PreH19);
        rewrite PreH36 in PreH33;
        rewrite Hden in PreH33;
        rewrite <- PreH24 in PreH33;
        ring_simplify in PreH33;
        replace (qv_done * d_orig + (r1 * UINT_MOD + r0))
          with (qv_done * d_orig + r1 * UINT_MOD + r0) by ring;
        exact PreH33).
    1: (rewrite PreH24; exact PreH31).
    1: (
        assert (Hden : d1_orig * UINT_MOD + d0_orig = d_orig);
        [ rewrite PreH34 in PreH4;
          rewrite Z.pow_0_r in PreH4;
          replace (d_orig * 1) with d_orig in PreH4 by ring;
          exact PreH4
        | rewrite PreH24; rewrite <- Hden; exact PreH32 ]).
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_bare_entail_optional : mpn_div_qr_2_preinv_bare_entail_optional.
Proof.
  unfold mpn_div_qr_2_preinv_bare_entail_optional.
  intros qp0 np0 nn0 inv0 l_np d_orig qp np nn inv.
  LLM_pre_process ltac:(int_auto).
  unfold optional_q_undef.
  Split.
  - Intros_p Hnull.
    Exists qp np nn inv l_np d_orig.
    Right.
    split_pure_spatial.
    + cancel (UIntArray.full np nn l_np).
      cancel (store_div_inverse inv 2 d_orig).
      apply derivable1_wand_sepcon_adjoint.
      Split.
      * Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        Intros.
        Intros.
        Exists l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        unfold optional_q_full.
        Left.
        split_pure_spatial.
        -- rewrite H0, H1, H2.
           cancel (UIntArray.seg np 0 2 l_rem_2).
           cancel (UIntArray.seg np 2 nn l_tail_2).
           cancel (store_div_inverse inv 2 d_orig).
        -- split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
      * Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        Intros.
        Intros.
        exfalso.
        unfold NULL in *.
        tauto.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
  - Intros_p Hnonnull.
    Exists qp np nn inv l_np d_orig.
    Left.
    split_pure_spatial.
    + cancel (UIntArray.undef_full qp (nn - 1)).
      cancel (UIntArray.full np nn l_np).
      cancel (store_div_inverse inv 2 d_orig).
      apply derivable1_wand_sepcon_adjoint.
      Split.
      * Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        Intros.
        Intros.
        exfalso.
        unfold NULL in *.
        tauto.
      * Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        Intros.
        Intros.
        Exists l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        unfold optional_q_full.
        Right.
        split_pure_spatial.
        -- rewrite H, H0, H1, H2.
           cancel (UIntArray.full qp (nn - 1) l_q_2).
           cancel (UIntArray.seg np 0 2 l_rem_2).
           cancel (UIntArray.seg np 2 nn l_tail_2).
           cancel (store_div_inverse inv 2 d_orig).
        -- split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
Qed.
