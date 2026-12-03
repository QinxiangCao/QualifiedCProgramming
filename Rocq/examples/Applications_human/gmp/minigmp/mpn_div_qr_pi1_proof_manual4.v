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

Lemma proof_of_mpn_div_qr_pi1_return_wit_1 : mpn_div_qr_pi1_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_done (sublist 0 dn0 (replace_Znth (dn0 - 1) n1 l_cur)) (sublist dn0 nn0 (replace_Znth (dn0 - 1) n1 l_cur)) qv_done remv.
  split_pure_spatial.
  -
    assert (Hi : i = -1) by lia.
    rewrite Hi in *.
    replace (-1 + 1) with 0 by lia.
    sep_apply_l_atomic (UIntArray.seg_to_full qp0 0 (nn0 - dn0 + 1) l_done).
    replace (qp0 + 0 * sizeof(UINT)) with qp0 by lia.
    replace (nn0 - dn0 + 1 - 0) with (nn0 - dn0 + 1) by lia.
    sep_apply_l_atomic (UIntArray.full_to_seg np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np0 0 dn0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    + dump_pre_spatial; lia.
    + replace (dn0 - 0) with dn0 by lia.
      replace (nn0 - 0) with nn0 by lia.
      cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
    assert (Hi : i = -1) by lia.
    rewrite PreH11.
    lia.
    + dump_pre_spatial.
    rewrite Zlength_sublist0.
    * reflexivity.
    * rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    + dump_pre_spatial.
    rewrite Zlength_sublist.
    * ring.
    * split; [lia |].
      rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    + sep_apply_l_atomic (UIntArray_full_list_within_bound_preserve np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    Intros_p Hrep_bound.
    dump_pre_spatial.
    apply list_within_bound_sublist.
    * lia.
    * rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    * exact Hrep_bound.
    + sep_apply_l_atomic (UIntArray_full_list_within_bound_preserve np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    Intros_p Hrep_bound.
    dump_pre_spatial.
    apply list_within_bound_sublist.
    * lia.
    * rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    * exact Hrep_bound.
    + sep_apply_l_atomic (UIntArray_full_list_within_bound_preserve np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    Intros_p Hrep_bound.
    dump_pre_spatial.
    assert (Hi : i = -1) by lia.
    rewrite PreH28, Hi.
    replace (dn0 + -1) with (dn0 - 1) by ring.
    replace dn0 with (dn0 - 1 + 1) by ring.
    replace (dn0 - 1 + 1 - 1) with (dn0 - 1) by ring.
    assert (Happend :
      list_to_Z UINT_MOD
        (sublist 0 (dn0 - 1 + 1)
          (replace_Znth (dn0 - 1) n1 l_cur)) =
      list_to_Z UINT_MOD
        (sublist 0 (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur)) +
      Znth (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur) 0 *
      UINT_MOD ^ (dn0 - 1)).
    {
      apply list_to_Z_list_append.
      - exact UINT_MOD_pos.
      - rewrite Zlength_replace_Znth.
        rewrite PreH9.
        clear -PreH4 PreH5.
        lia.
      - exact Hrep_bound.
    }
    rewrite Happend.
    assert (Hznth :
      Znth (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur) 0 = n1).
    {
      apply Znth_replace_Znth_Same.
      rewrite PreH9.
      clear -PreH4 PreH5.
      lia.
    }
    rewrite Hznth.
    assert (Hprefix :
      sublist 0 (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur) =
      sublist 0 (dn0 - 1) l_cur).
    {
      apply list_eq_ext with (d := 0).
      split.
      - rewrite (Zlength_sublist0 (dn0 - 1)
          (replace_Znth (dn0 - 1) n1 l_cur))
          by (rewrite Zlength_replace_Znth; rewrite PreH9; lia).
        rewrite (Zlength_sublist0 (dn0 - 1) l_cur)
          by (rewrite PreH9; lia).
        reflexivity.
      - intros j Hj.
        assert (Hj' : 0 <= j < dn0 - 1).
        {
          rewrite (Zlength_sublist0 (dn0 - 1)
            (replace_Znth (dn0 - 1) n1 l_cur)) in Hj.
          - exact Hj.
          - rewrite Zlength_replace_Znth.
            rewrite PreH9.
            lia.
        }
        assert (Hdiff :
          Znth j (replace_Znth (dn0 - 1) n1 l_cur) 0 =
          Znth j l_cur 0).
        {
          apply Znth_replace_Znth_Diff.
          - rewrite PreH9; clear -Hj' PreH4 PreH5; nia.
          - rewrite PreH9; clear -Hj' PreH4 PreH5; nia.
          - clear -Hj'; nia.
        }
        rewrite !Znth_sublist by (clear -Hj'; lia).
        replace (j + 0) with j by ring.
        exact Hdiff.
    }
    rewrite Hprefix.
    ring.
    + dump_pre_spatial.
    assert (Hi0 : i = -1) by lia.
    rewrite Hi0 in PreH31.
    replace (-1 + 1) with 0 in PreH31 by ring.
    rewrite Z.pow_0_r in PreH31.
    replace (qv_done * 1 * dval + remv)
      with (qv_done * dval + remv) in PreH31 by ring.
    exact PreH31.
    + dump_pre_spatial.
    assert (Hi1 : i = -1) by lia.
    rewrite Hi1 in PreH30.
    replace (-1 + 1) with 0 in PreH30 by ring.
    rewrite Z.pow_0_r in PreH30.
    replace (dval * 1) with dval in PreH30 by ring.
    exact PreH30.
Qed.

Lemma proof_of_mpn_div_qr_pi1_return_wit_2 : mpn_div_qr_pi1_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists l_done (sublist 0 dn0 (replace_Znth (dn0 - 1) n1 l_cur)) (sublist dn0 nn0 (replace_Znth (dn0 - 1) n1 l_cur)) qv_done remv.
  split_pure_spatial.
  -
    assert (Hi : i = -1) by lia.
    rewrite Hi in *.
    sep_apply_l_atomic (UIntArray.full_to_seg np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    sep_apply_l_atomic (UIntArray.seg_split_to_seg np0 0 dn0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    + dump_pre_spatial; lia.
    + replace (dn0 - 0) with dn0 by lia.
      replace (nn0 - 0) with nn0 by lia.
      cancel.
  -
    split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
    assert (Hi : i = -1) by lia.
    rewrite PreH11.
    lia.
    + dump_pre_spatial.
    rewrite Zlength_sublist0.
    * reflexivity.
    * rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    + dump_pre_spatial.
    rewrite Zlength_sublist.
    * ring.
    * split; [lia |].
      rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    + sep_apply_l_atomic (UIntArray_full_list_within_bound_preserve np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    Intros_p Hrep_bound.
    dump_pre_spatial.
    apply list_within_bound_sublist.
    * lia.
    * rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    * exact Hrep_bound.
    + sep_apply_l_atomic (UIntArray_full_list_within_bound_preserve np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    Intros_p Hrep_bound.
    dump_pre_spatial.
    apply list_within_bound_sublist.
    * lia.
    * rewrite Zlength_replace_Znth.
      rewrite PreH9.
      lia.
    * exact Hrep_bound.
    + sep_apply_l_atomic (UIntArray_full_list_within_bound_preserve np0 nn0
      (replace_Znth (dn0 - 1) n1 l_cur)).
    Intros_p Hrep_bound.
    dump_pre_spatial.
    assert (Hi : i = -1) by lia.
    rewrite PreH28, Hi.
    replace (dn0 + -1) with (dn0 - 1) by ring.
    replace dn0 with (dn0 - 1 + 1) by ring.
    replace (dn0 - 1 + 1 - 1) with (dn0 - 1) by ring.
    assert (Happend :
      list_to_Z UINT_MOD
        (sublist 0 (dn0 - 1 + 1)
          (replace_Znth (dn0 - 1) n1 l_cur)) =
      list_to_Z UINT_MOD
        (sublist 0 (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur)) +
      Znth (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur) 0 *
      UINT_MOD ^ (dn0 - 1)).
    {
      apply list_to_Z_list_append.
      - exact UINT_MOD_pos.
      - rewrite Zlength_replace_Znth.
        rewrite PreH9.
        clear -PreH4 PreH5.
        lia.
      - exact Hrep_bound.
    }
    rewrite Happend.
    assert (Hznth :
      Znth (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur) 0 = n1).
    {
      apply Znth_replace_Znth_Same.
      rewrite PreH9.
      clear -PreH4 PreH5.
      lia.
    }
    rewrite Hznth.
    assert (Hprefix :
      sublist 0 (dn0 - 1) (replace_Znth (dn0 - 1) n1 l_cur) =
      sublist 0 (dn0 - 1) l_cur).
    {
      apply list_eq_ext with (d := 0).
      split.
      - rewrite (Zlength_sublist0 (dn0 - 1)
          (replace_Znth (dn0 - 1) n1 l_cur))
          by (rewrite Zlength_replace_Znth; rewrite PreH9; lia).
        rewrite (Zlength_sublist0 (dn0 - 1) l_cur)
          by (rewrite PreH9; lia).
        reflexivity.
      - intros j Hj.
        assert (Hj' : 0 <= j < dn0 - 1).
        {
          rewrite (Zlength_sublist0 (dn0 - 1)
            (replace_Znth (dn0 - 1) n1 l_cur)) in Hj.
          - exact Hj.
          - rewrite Zlength_replace_Znth.
            rewrite PreH9.
            lia.
        }
        assert (Hdiff :
          Znth j (replace_Znth (dn0 - 1) n1 l_cur) 0 =
          Znth j l_cur 0).
        {
          apply Znth_replace_Znth_Diff.
          - rewrite PreH9; clear -Hj' PreH4 PreH5; nia.
          - rewrite PreH9; clear -Hj' PreH4 PreH5; nia.
          - clear -Hj'; nia.
        }
        rewrite !Znth_sublist by (clear -Hj'; lia).
        replace (j + 0) with j by ring.
        exact Hdiff.
    }
    rewrite Hprefix.
    ring.
    + dump_pre_spatial.
    assert (Hi0 : i = -1) by lia.
    rewrite Hi0 in PreH31.
    replace (-1 + 1) with 0 in PreH31 by ring.
    rewrite Z.pow_0_r in PreH31.
    replace (qv_done * 1 * dval + remv)
      with (qv_done * dval + remv) in PreH31 by ring.
    exact PreH31.
    + dump_pre_spatial.
    assert (Hi1 : i = -1) by lia.
    rewrite Hi1 in PreH30.
    replace (-1 + 1) with 0 in PreH30 by ring.
    rewrite Z.pow_0_r in PreH30.
    replace (dval * 1) with dval in PreH30 by ring.
    exact PreH30.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_1 :
  mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH27; lia) PreH33).
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_2 :
  mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH27; lia) PreH33).
  unfold UINT_MOD in *.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_3 :
  mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (mpn_div_qr_pi1_trial_le
                l_cur l_mid l_dp dn0 nn0 i n1 remv dval d1 d0
                PreH15 PreH18 PreH19 PreH20 PreH21 PreH24
                PreH29 PreH30 PreH35 PreH13 PreH14 PreH48
                PreH50 PreH38) as Htrial_le.
  apply (mpn_div_qr_pi1_trial_lt_neq
           n1 d1 (Znth (dn0 - 1) l_mid 0) d0).
  + lia.
  + unfold UINT_MOD in *; lia.
  + exact PreH42.
  + unfold UINT_MOD in *; lia.
  + exact PreH12.
  + exact Htrial_le.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure :
  mpn_div_qr_pi1_partial_solve_wit_15_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_1.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_2.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_15_pure_split_goal_3.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_1 :
  mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH27; lia) PreH33).
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_2 :
  mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH27; lia) PreH33).
  unfold UINT_MOD in *.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_3 :
  mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (mpn_div_qr_pi1_trial_le
                l_cur l_mid l_dp dn0 nn0 i n1 remv dval d1 d0
                PreH15 PreH18 PreH19 PreH20 PreH21 PreH24
                PreH29 PreH30 PreH35 PreH13 PreH14 PreH48
                PreH50 PreH38) as Htrial_le.
  apply (mpn_div_qr_pi1_trial_lt_neq
           n1 d1 (Znth (dn0 - 1) l_mid 0) d0).
  + lia.
  + unfold UINT_MOD in *; lia.
  + exact PreH42.
  + unfold UINT_MOD in *; lia.
  + exact PreH12.
  + exact Htrial_le.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure :
  mpn_div_qr_pi1_partial_solve_wit_16_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_1.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_2.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_16_pure_split_goal_3.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_1 :
  mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH28; lia) PreH34).
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_2 :
  mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH28; lia) PreH34).
  unfold UINT_MOD in *.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_3 :
  mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (mpn_div_qr_pi1_trial_le
                l_cur l_mid l_dp dn0 nn0 i n1 remv dval d1 d0
                PreH16 PreH19 PreH20 PreH21 PreH22 PreH25
                PreH30 PreH31 PreH36 PreH14 PreH15 PreH49
                PreH51 PreH39) as Htrial_le.
  rewrite PreH13 in Htrial_le.
  unfold UINT_MOD in *; lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure :
  mpn_div_qr_pi1_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_1.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_2.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_17_pure_split_goal_3.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_1 :
  mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH28; lia) PreH34).
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_2 :
  mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_mid (dn0 - 2)
                ltac:(rewrite PreH28; lia) PreH34).
  unfold UINT_MOD in *.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_3 :
  mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (mpn_div_qr_pi1_trial_le
                l_cur l_mid l_dp dn0 nn0 i n1 remv dval d1 d0
                PreH16 PreH19 PreH20 PreH21 PreH22 PreH25
                PreH30 PreH31 PreH36 PreH14 PreH15 PreH49
                PreH51 PreH39) as Htrial_le.
  rewrite PreH13 in Htrial_le.
  unfold UINT_MOD in *; lia.
Qed.

Lemma proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure :
  mpn_div_qr_pi1_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_1.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_2.
  + Goal_apply proof_of_mpn_div_qr_pi1_partial_solve_wit_18_pure_split_goal_3.
Qed.

Lemma proof_of_mpn_div_qr_pi1_bare_entail_optional : mpn_div_qr_pi1_bare_entail_optional.
Proof.
  unfold mpn_div_qr_pi1_bare_entail_optional.
  intros qp0 np0 dp0 nn0 dn0 n1_orig l_np l_dp dval qp np nn n1 dp dn local_dinv.
  LLM_pre_process ltac:(int_auto).
  unfold optional_q_undef.
  Split.
  - Intros_p Hnull.
    Exists qp np dp nn dn n1
           l_np l_dp dval.
    Right.
    split_pure_spatial.
    + cancel (UIntArray.full np nn l_np).
      cancel (UIntArray.full dp dn l_dp).
      apply derivable1_wand_sepcon_adjoint.
      Split.
      * normalize.
        Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        Exists l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        unfold optional_q_full.
        Left.
        split_pure_spatial.
        -- rewrite H0, H1, H2, H3.
           cancel (UIntArray.seg np 0 dn l_rem_2).
           cancel (UIntArray.seg np dn nn l_tail_2).
           cancel (UIntArray.full dp dn l_dp).
        -- split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
           rewrite H4, H2; assumption.
      * normalize.
        Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        exfalso.
        unfold NULL in *; tauto.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
  - Intros_p Hnonnull.
    Exists qp np dp nn dn n1
           l_np l_dp dval.
    Left.
    split_pure_spatial.
    + cancel (UIntArray.undef_full qp ((nn - dn) + 1)).
      cancel (UIntArray.full np nn l_np).
      cancel (UIntArray.full dp dn l_dp).
      apply derivable1_wand_sepcon_adjoint.
      Split.
      * normalize.
        Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        exfalso.
        unfold NULL in *; tauto.
      * normalize.
        Intros l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        Exists l_q_2 l_rem_2 l_tail_2 qv_2 rv_2.
        unfold optional_q_full.
        Right.
        split_pure_spatial.
        -- rewrite H, H0, H1, H2, H3.
           cancel (UIntArray.full qp ((nn - dn) + 1) l_q_2).
           cancel (UIntArray.seg np 0 dn l_rem_2).
           cancel (UIntArray.seg np dn nn l_tail_2).
           cancel (UIntArray.full dp dn l_dp).
        -- split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
           rewrite H4, H2; assumption.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity; try tauto.
Qed.
