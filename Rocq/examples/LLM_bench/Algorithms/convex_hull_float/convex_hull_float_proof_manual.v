From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.convex_hull_float Require Import convex_hull_float_goal.
From SimpleC.EE.LLM_bench.Algorithms.convex_hull_float Require Import convex_hull_float_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib.
Local Open Scope sac.

Lemma proof_of_point_cmp_xy_safety_wit_1_split_goal_1 : point_cmp_xy_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_1_split_goal_2 : point_cmp_xy_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_1 : point_cmp_xy_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_4_split_goal_1 : point_cmp_xy_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_4_split_goal_2 : point_cmp_xy_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_4 : point_cmp_xy_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_6_split_goal_1 : point_cmp_xy_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_6_split_goal_2 : point_cmp_xy_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_6 : point_cmp_xy_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_9_split_goal_1 : point_cmp_xy_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_9_split_goal_2 : point_cmp_xy_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cmp_xy_safety_wit_9 : point_cmp_xy_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_point_cmp_xy_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_1_split_goal_1 : point_cmp_xy_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pointf_cmp_xy, fp32_le, fp32_ge in *; simpl in *.
  destruct (fp32_compare ax bx) as [[]|] eqn:Hx; simpl in *; try contradiction.
  destruct (fp32_compare ay b_y) as [[]|] eqn:Hy; simpl in *; try contradiction;
    reflexivity.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_1 : point_cmp_xy_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_2_split_goal_1 : point_cmp_xy_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pointf_cmp_xy, fp32_le, fp32_ge, fp32_gt in *; simpl in *.
  destruct (fp32_compare ax bx) as [[]|] eqn:Hx; simpl in *; try contradiction.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_2 : point_cmp_xy_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_3_split_goal_1 : point_cmp_xy_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pointf_cmp_xy, fp32_le, fp32_ge, fp32_lt in *; simpl in *.
  destruct (fp32_compare ax bx) as [[]|] eqn:Hx; simpl in *; try contradiction.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_3 : point_cmp_xy_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_4_split_goal_1 : point_cmp_xy_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pointf_cmp_xy, fp32_gt in *; simpl in *.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_4 : point_cmp_xy_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_5_split_goal_1 : point_cmp_xy_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pointf_cmp_xy, fp32_lt in *; simpl in *.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_point_cmp_xy_return_wit_5 : point_cmp_xy_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_point_cmp_xy_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_1_split_goal_1 : point_cross_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_1 : point_cross_safety_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_1_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_2_split_goal_1 : point_cross_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_2 : point_cross_safety_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_2_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_3_split_goal_1 : point_cross_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_3 : point_cross_safety_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_3_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_4_split_goal_1 : point_cross_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_4 : point_cross_safety_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_4_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_5_split_goal_1 : point_cross_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_5 : point_cross_safety_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_5_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_6_split_goal_1 : point_cross_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_6 : point_cross_safety_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_6_split_goal_1.
Qed.

Lemma proof_of_point_cross_safety_wit_7_split_goal_1 : point_cross_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial; assumption.
Qed.

Lemma proof_of_point_cross_safety_wit_7 : point_cross_safety_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_safety_wit_7_split_goal_1.
Qed.

Lemma proof_of_point_cross_return_wit_1_split_goal_1 : point_cross_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold fp32_eq, fp32_compare.
  rewrite Binary.Bcompare_correct by assumption.
  rewrite Raux.Rcompare_Eq by reflexivity.
  reflexivity.
Qed.

Lemma proof_of_point_cross_return_wit_1 : point_cross_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_point_cross_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_swap_points_return_wit_1_split_goal_1 : swap_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).

  destruct (Z.eq_dec i j) as [Hij | Hij].
  - subst j.
    unfold pointf_swap.
    repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    repeat rewrite replace_Znth_Znth by lia.
    repeat rewrite (Znth_indep l i inhabitant default_pointf) by lia.
    destruct (Znth i l default_pointf) eqn:Hzi.
    cbn.
    repeat rewrite <- Hzi.
    repeat rewrite replace_Znth_Znth by lia.
    reflexivity.
  - unfold pointf_swap.
    repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    repeat rewrite replace_Znth_Znth by lia.
    repeat rewrite (Znth_indep l i inhabitant default_pointf) by lia.
    repeat rewrite (Znth_indep l j inhabitant default_pointf) by lia.
    destruct (Znth i l default_pointf) eqn:Hzi.
    destruct (Znth j l default_pointf) eqn:Hzj.
    cbn.
    repeat rewrite <- Hzi.
    repeat rewrite <- Hzj.
    apply (proj2 (list_eq_ext _ _ default_pointf)).
    split.
    + repeat rewrite Zlength_replace_Znth. reflexivity.
    + intros k Hk.
      repeat rewrite Zlength_replace_Znth in Hk.
      destruct (Z.eq_dec k j) as [Hkj | Hkj].
      * subst k.
        repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
        reflexivity.
      * destruct (Z.eq_dec k i) as [Hki | Hki].
        -- subst k.
           repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
           repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
           repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
           repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
           reflexivity.
        -- repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
           reflexivity.
Qed.

Lemma proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_swap_points_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_1 : partition_xy_points_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply (proj2 (pointf_partition_scan_math_iff l l low high _ (low - 1) low
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).

  assert (Hpivot :
      Znth high l default_pointf =
      pointf_mk (pointf_get_x (Znth high l inhabitant))
        (pointf_get_y (Znth high l inhabitant))).
  {
    unfold pointf_get_x, pointf_get_y.
    rewrite <- (Znth_indep l high inhabitant default_pointf) by lia.
    destruct (Znth high l inhabitant); reflexivity.
  }
  rewrite <- Hpivot.
  apply pointf_partition_scan_inv_init__swap_partition; lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_2 : partition_xy_points_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  try dump_pre_spatial.
  assert (Hfin : pointsf_finite l) by (apply pointsf_finite_fields; split; assumption).
  pose proof (pointsf_finite_Znth__swap_partition l high Hfin ltac:(lia)) as Hpoint.
  rewrite <- (Znth_indep l high inhabitant default_pointf) in Hpoint by lia.
  unfold pointf_finite in Hpoint. cbn [pointf_get_x pointf_get_y] in *. tauto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_3 : partition_xy_points_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  try dump_pre_spatial.
  assert (Hfin : pointsf_finite l) by (apply pointsf_finite_fields; split; assumption).
  pose proof (pointsf_finite_Znth__swap_partition l high Hfin ltac:(lia)) as Hpoint.
  rewrite <- (Znth_indep l high inhabitant default_pointf) in Hpoint by lia.
  unfold pointf_finite in Hpoint. cbn [pointf_get_x pointf_get_y] in *. tauto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_4 : partition_xy_points_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  try dump_pre_spatial.
  assert (Hfin : pointsf_finite l) by (apply pointsf_finite_fields; split; assumption).
  pose proof (pointsf_finite_Znth__swap_partition l high Hfin ltac:(lia)) as Hpoint.
  rewrite <- (Znth_indep l high inhabitant default_pointf) in Hpoint by lia.
  unfold pointf_get_y. apply pointf_y_eq_self__partition. exact Hpoint.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_1_split_goal_5 : partition_xy_points_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  try dump_pre_spatial.
  assert (Hfin : pointsf_finite l) by (apply pointsf_finite_fields; split; assumption).
  pose proof (pointsf_finite_Znth__swap_partition l high Hfin ltac:(lia)) as Hpoint.
  rewrite <- (Znth_indep l high inhabitant default_pointf) in Hpoint by lia.
  unfold pointf_get_x. apply pointf_x_eq_self__partition. exact Hpoint.
Qed.











Lemma proof_of_partition_xy_points_entail_wit_1 : partition_xy_points_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_partition_xy_points_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_1 : partition_xy_points_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | H : pointf_xy_partition_scan_inv ?b ?c ?lo ?hi ?pivot ?i ?j |- _ =>
    pose proof (proj1 (pointf_partition_scan_math_iff b c lo hi pivot i j
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H) as Hscan
  end.
  match goal with |- pointf_xy_partition_scan_inv ?b ?c ?lo ?hi ?pv ?i ?j =>
  apply (proj2 (pointf_partition_scan_math_iff b c lo hi pv i j
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(try rewrite pointf_swap_length__swap_partition; lia))) end.

  assert (Hcmp_le :
      pointf_cmp_xy (Znth j cur default_pointf)
        (pointf_mk pivot_x pivot_y) <= 0).
  {
    rewrite <- (Znth_indep cur j inhabitant default_pointf) by lia.
    replace (Znth j cur inhabitant)
      with (pointf_mk (pointf_get_x (Znth j cur inhabitant))
            (pointf_get_y (Znth j cur inhabitant))).
    - rewrite <- PreH3. exact PreH2.
    - unfold pointf_get_x, pointf_get_y.
      destruct (Znth j cur inhabitant); reflexivity.
  }
  eapply pointf_partition_scan_inv_step_le__swap_partition; eauto; try lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_2 : partition_xy_points_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply PreH18.
  pose proof (Permutation_sym (pointf_swap_permutation__swap_partition cur (i+1) j ltac:(lia) ltac:(lia))) as Hperm.
  destruct H as [[Ha Hb] Hc].
  repeat split; eapply Permutation_in; eauto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_3 : partition_xy_points_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (HF : pointsf_finite cur) by
    (apply (proj2 (pointsf_finite_fields cur)); split; assumption).
  pose proof (pointsf_finite_permutation__swap_partition _ _
    (pointf_swap_permutation__swap_partition cur (i+1) j ltac:(lia) ltac:(lia)) HF) as HS.
  apply pointsf_finite_fields in HS. tauto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_4 : partition_xy_points_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (HF : pointsf_finite cur) by
    (apply (proj2 (pointsf_finite_fields cur)); split; assumption).
  pose proof (pointsf_finite_permutation__swap_partition _ _
    (pointf_swap_permutation__swap_partition cur (i+1) j ltac:(lia) ltac:(lia)) HF) as HS.
  apply pointsf_finite_fields in HS. tauto.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_5 : partition_xy_points_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  

  rewrite (Znth_indep (pointf_swap cur (i + 1) j) high
             inhabitant default_pointf)
    by (rewrite pointf_swap_length__swap_partition; lia).
  rewrite pointf_swap_Znth_other__swap_partition by lia.
  rewrite (Znth_indep cur high default_pointf inhabitant) by lia.
  exact PreH15.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_6 : partition_xy_points_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  

  rewrite (Znth_indep (pointf_swap cur (i + 1) j) high
             inhabitant default_pointf)
    by (rewrite pointf_swap_length__swap_partition; lia).
  rewrite pointf_swap_Znth_other__swap_partition by lia.
  rewrite (Znth_indep cur high default_pointf inhabitant) by lia.
  exact PreH14.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1_split_goal_7 : partition_xy_points_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  

  rewrite pointf_swap_length__swap_partition. exact PreH13.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_1 : partition_xy_points_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_1_split_goal_7.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_2_split_goal_1 : partition_xy_points_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | H : pointf_xy_partition_scan_inv ?b ?c ?lo ?hi ?pivot ?i ?j |- _ =>
    pose proof (proj1 (pointf_partition_scan_math_iff b c lo hi pivot i j
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H) as Hscan
  end.
  match goal with |- pointf_xy_partition_scan_inv ?b ?c ?lo ?hi ?pv ?i ?j =>
  apply (proj2 (pointf_partition_scan_math_iff b c lo hi pv i j
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(try rewrite pointf_swap_length__swap_partition; lia))) end.

  replace cur with (pointf_swap cur (i + 1) j).
  2:{
    rewrite PreH1.
    apply pointf_swap_same__swap_partition. lia.
  }
  assert (Hcmp_le :
    pointf_cmp_xy (Znth j cur default_pointf)
      (pointf_mk pivot_x pivot_y) <= 0).
  {
    rewrite <- (Znth_indep cur j inhabitant default_pointf) by lia.
    replace (Znth j cur inhabitant)
      with (pointf_mk (pointf_get_x (Znth j cur inhabitant))
            (pointf_get_y (Znth j cur inhabitant))).
    - rewrite <- PreH3. exact PreH2.
    - unfold pointf_get_x, pointf_get_y.
      destruct (Znth j cur inhabitant); reflexivity.
  }
  symmetry in PreH1; subst j.
  eapply pointf_partition_scan_inv_step_le__swap_partition; eauto; try lia.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_2 : partition_xy_points_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_3_split_goal_1 : partition_xy_points_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | H : pointf_xy_partition_scan_inv ?b ?c ?lo ?hi ?pivot ?i ?j |- _ =>
    pose proof (proj1 (pointf_partition_scan_math_iff b c lo hi pivot i j
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) H) as Hscan
  end.
  match goal with |- pointf_xy_partition_scan_inv ?b ?c ?lo ?hi ?pv ?i ?j =>
  apply (proj2 (pointf_partition_scan_math_iff b c lo hi pv i j
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(try rewrite pointf_swap_length__swap_partition; lia))) end.

  assert (Hcmp :
    pointf_cmp_xy (Znth j cur default_pointf)
      (pointf_mk pivot_x pivot_y) > 0).
  {
    rewrite <- (Znth_indep cur j inhabitant default_pointf) by lia.
    replace (pointf_mk (pointf_get_x (Znth j cur inhabitant))
              (pointf_get_y (Znth j cur inhabitant)))
      with (Znth j cur inhabitant) in PreH2.
    - rewrite <- PreH2. exact PreH1.
    - unfold pointf_get_x, pointf_get_y.
      destruct (Znth j cur inhabitant); reflexivity.
  }
  eapply pointf_partition_scan_inv_step_gt__swap_partition; eauto; try lia.
  apply pointf_cmp_xy_gt_flip__partition. exact Hcmp.
Qed.

Lemma proof_of_partition_xy_points_entail_wit_2_3 : partition_xy_points_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_1 : partition_xy_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : pointf_xy_partition_scan_inv ?l ?l_2 ?lo ?hi ?p ?i ?j |- _ =>
      pose proof (proj1 (pointf_partition_scan_math_iff l l_2 lo hi p i j
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Hinv) as Hscan
  end.

  eapply pointf_partition_scan_final_partitioned__swap_partition; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_2 : partition_xy_points_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : pointf_xy_partition_scan_inv ?l ?l_2 ?lo ?hi ?p ?i ?j |- _ =>
      pose proof (proj1 (pointf_partition_scan_math_iff l l_2 lo hi p i j
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Hinv) as Hscan
  end.

  eapply pointf_partition_scan_final_same_outside__swap_partition; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1_split_goal_3 : partition_xy_points_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : pointf_xy_partition_scan_inv ?l ?l_2 ?lo ?hi ?p ?i ?j |- _ =>
      pose proof (proj1 (pointf_partition_scan_math_iff l l_2 lo hi p i j
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Hinv) as Hscan
  end.

  eapply pointf_partition_scan_final_permutation__swap_partition; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_1 : partition_xy_points_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_1.
  - Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_2.
  - Goal_apply proof_of_partition_xy_points_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2_split_goal_1 : partition_xy_points_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : pointf_xy_partition_scan_inv ?l ?cur ?lo ?hi ?p ?i ?j |- _ =>
      pose proof (proj1 (pointf_partition_scan_math_iff l cur lo hi p i j
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Hinv) as Hscan
  end.

  replace cur with (pointf_swap cur (i + 1) high).
  2:{
    rewrite PreH1.
    apply pointf_swap_same__swap_partition. lia.
  }
  symmetry in PreH1; subst high.
  eapply pointf_partition_scan_final_partitioned__swap_partition; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2_split_goal_2 : partition_xy_points_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : pointf_xy_partition_scan_inv ?l ?cur ?lo ?hi ?p ?i ?j |- _ =>
      pose proof (proj1 (pointf_partition_scan_math_iff l cur lo hi p i j
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Hinv) as Hscan
  end.

  replace cur with (pointf_swap cur (i + 1) high).
  2:{
    rewrite PreH1.
    apply pointf_swap_same__swap_partition. lia.
  }
  symmetry in PreH1; subst high.
  eapply pointf_partition_scan_final_same_outside__swap_partition; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2_split_goal_3 : partition_xy_points_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : pointf_xy_partition_scan_inv ?l ?cur ?lo ?hi ?p ?i ?j |- _ =>
      pose proof (proj1 (pointf_partition_scan_math_iff l cur lo hi p i j
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Hinv) as Hscan
  end.

  replace cur with (pointf_swap cur (i + 1) high).
  2:{
    rewrite PreH1.
    apply pointf_swap_same__swap_partition. lia.
  }
  symmetry in PreH1; subst high.
  eapply pointf_partition_scan_final_permutation__swap_partition; eauto; lia.
Qed.

Lemma proof_of_partition_xy_points_return_wit_2 : partition_xy_points_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_return_wit_2_split_goal_1.
  - Goal_apply proof_of_partition_xy_points_return_wit_2_split_goal_2.
  - Goal_apply proof_of_partition_xy_points_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_partition_xy_points_partial_solve_wit_5_pure_split_goal_1 : partition_xy_points_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  try dump_pre_spatial.
  assert (Hfin : pointsf_finite cur) by (apply pointsf_finite_fields; split; assumption).
  pose proof (pointsf_finite_Znth__swap_partition cur j Hfin ltac:(lia)) as Hpoint.
  rewrite <- (Znth_indep cur j inhabitant default_pointf) in Hpoint by lia.
  unfold pointf_finite in Hpoint. cbn [pointf_get_x pointf_get_y] in *. tauto.
Qed.

Lemma proof_of_partition_xy_points_partial_solve_wit_5_pure_split_goal_2 : partition_xy_points_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  try dump_pre_spatial.
  assert (Hfin : pointsf_finite cur) by (apply pointsf_finite_fields; split; assumption).
  pose proof (pointsf_finite_Znth__swap_partition cur j Hfin ltac:(lia)) as Hpoint.
  rewrite <- (Znth_indep cur j inhabitant default_pointf) in Hpoint by lia.
  unfold pointf_finite in Hpoint. cbn [pointf_get_x pointf_get_y] in *. tauto.
Qed.

Lemma proof_of_partition_xy_points_partial_solve_wit_5_pure : partition_xy_points_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_xy_points_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_partition_xy_points_partial_solve_wit_5_pure_split_goal_2.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1_split_goal_1 : quicksort_xy_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (proj1 PreH12) as Len0.
  pose proof (proj1 PreH6) as Len1.
  pose proof (proj1 PreH2) as Len2.
  assert (OldPreH2 : (pointsf_finite out_3 )) by
    (assert (pointsf_finite l) by (apply (proj2 (pointsf_finite_fields l)); auto);
     eauto 8 using pointsf_finite_permutation__swap_partition).
  assert (OldPreH1 : ((Zlength (out_3)) = n)) by lia.
  assert (OldPreH17 : ((Zlength (out)) = n)) by lia.
  assert (OldPreH8 : ((Zlength (out_2)) = n)) by lia.

  assert (Hpart3 : pointf_xy_partitioned_at out_2 left right retval).
  {
    pose proof PreH6 as [Hlen23 _].
    eapply pointf_xy_partitioned_at_preserved_by_left__quicksort_top.
    - exact PreH5.
    - exact PreH17.
    - exact PreH6.
    - rewrite OldPreH17. lia.
    - exact PreH13.
  }
  assert (Hpart4 : pointf_xy_partitioned_at out_3 left right retval).
  {
    pose proof PreH2 as [Hlen34 _].
    eapply pointf_xy_partitioned_at_preserved_by_right__quicksort_top.
    - exact PreH1.
    - exact PreH17.
    - exact PreH2.
    - rewrite OldPreH8. lia.
    - exact Hpart3.
  }
  assert (Hsorted_left4 : pointf_xy_sorted_range out_3 left (retval - 1)).
  {
    pose proof (proj1 (pointf_same_outside_range_unfold _ _ _ _) PreH2) as [Hlen34 Heq34].
    eapply pointf_xy_sorted_range_ext__quicksort_top.
    - exact PreH17.
    - rewrite Hlen34, OldPreH1. lia.
    - exact Hlen34.
    - intros k Hk. apply Heq34.
      + rewrite Hlen34, OldPreH1. lia.
      + left. lia.
    - exact PreH7.
  }
  eapply pointf_xy_sorted_range_from_partition__quicksort_top with (p := retval).
  - exact OldPreH2.
  - exact PreH17.
  - rewrite OldPreH1. lia.
  - exact Hpart4.
  - exact Hsorted_left4.
  - exact PreH3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1_split_goal_2 : quicksort_xy_points_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hsame23_full : pointf_same_outside_range out out_2 left right).
  {
    eapply (pointf_same_outside_range_weaken__quicksort_top
      out out_2 left (retval - 1) left right).
    - lia.
    - lia.
    - exact PreH6.
  }
  assert (Hsame34_full : pointf_same_outside_range out_2 out_3 left right).
  {
    eapply (pointf_same_outside_range_weaken__quicksort_top
      out_2 out_3 (retval + 1) right left right).
    - lia.
    - lia.
    - exact PreH2.
  }
  eapply pointf_same_outside_range_trans__quicksort_top.
  - exact PreH12.
  - eapply pointf_same_outside_range_trans__quicksort_top;
    [exact Hsame23_full | exact Hsame34_full].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1_split_goal_3 : quicksort_xy_points_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).

  eapply Permutation.Permutation_trans.
  - exact PreH11.
  - eapply Permutation.Permutation_trans; [exact PreH5 | exact PreH1].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_1 : quicksort_xy_points_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_1_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_1_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2_split_goal_1 : quicksort_xy_points_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (proj1 PreH9) as Len0.
  pose proof (proj1 PreH2) as Len1.
  assert (OldPreH2 : (pointsf_finite out_2 )) by
    (assert (pointsf_finite l) by (apply (proj2 (pointsf_finite_fields l)); auto);
     eauto 8 using pointsf_finite_permutation__swap_partition).
  assert (OldPreH1 : ((Zlength (out_2)) = n)) by lia.
  assert (OldPreH11 : ((Zlength (out)) = n)) by lia.

  assert (Hpart3 : pointf_xy_partitioned_at out_2 left right retval).
  {
    pose proof PreH2 as [Hlen23 _].
    eapply pointf_xy_partitioned_at_preserved_by_right__quicksort_top.
    - exact PreH1.
    - exact PreH14.
    - exact PreH2.
    - rewrite OldPreH11. lia.
    - exact PreH10.
  }
  eapply pointf_xy_sorted_range_from_partition__quicksort_top with (p := retval).
  - exact OldPreH2.
  - exact PreH14.
  - rewrite OldPreH1. lia.
  - exact Hpart3.
  - apply pointf_xy_sorted_range_base__quicksort_top; auto; lia.
  - exact PreH3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2_split_goal_2 : quicksort_xy_points_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hsame23_full : pointf_same_outside_range out out_2 left right).
  {
    eapply (pointf_same_outside_range_weaken__quicksort_top
      out out_2 (retval + 1) right left right).
    - lia.
    - lia.
    - exact PreH2.
  }
  eapply pointf_same_outside_range_trans__quicksort_top.
  - exact PreH9.
  - exact Hsame23_full.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2_split_goal_3 : quicksort_xy_points_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).

  eapply Permutation.Permutation_trans; [exact PreH8 | exact PreH1].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_2 : quicksort_xy_points_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_2_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_2_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3_split_goal_1 : quicksort_xy_points_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (proj1 PreH9) as Len0.
  pose proof (proj1 PreH3) as Len1.
  assert (OldPreH2 : ((Zlength (out_2)) = n)) by lia.
  assert (OldPreH11 : ((Zlength (out)) = n)) by lia.
  assert (OldPreH3 : (pointsf_finite out_2 )) by
    (assert (pointsf_finite l) by (apply (proj2 (pointsf_finite_fields l)); auto);
     eauto 8 using pointsf_finite_permutation__swap_partition).

  assert (Hpart3 : pointf_xy_partitioned_at out_2 left right retval).
  {
    pose proof PreH3 as [Hlen23 _].
    eapply pointf_xy_partitioned_at_preserved_by_left__quicksort_top.
    - exact PreH2.
    - exact PreH14.
    - exact PreH3.
    - rewrite OldPreH11. lia.
    - exact PreH10.
  }
  eapply pointf_xy_sorted_range_from_partition__quicksort_top with (p := retval).
  - exact OldPreH3.
  - exact PreH14.
  - rewrite OldPreH2. lia.
  - exact Hpart3.
  - exact PreH4.
  - apply pointf_xy_sorted_range_base__quicksort_top; auto; lia.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3_split_goal_2 : quicksort_xy_points_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hsame23_full : pointf_same_outside_range out out_2 left right).
  {
    eapply (pointf_same_outside_range_weaken__quicksort_top
      out out_2 left (retval - 1) left right).
    - lia.
    - lia.
    - exact PreH3.
  }
  eapply pointf_same_outside_range_trans__quicksort_top.
  - exact PreH9.
  - exact Hsame23_full.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3_split_goal_3 : quicksort_xy_points_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).

  eapply Permutation.Permutation_trans; [exact PreH8 | exact PreH2].
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_3 : quicksort_xy_points_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_3_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_3_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_3_split_goal_3.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4_split_goal_1 : quicksort_xy_points_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).

  apply pointf_xy_sorted_range_base__quicksort_top.
  - apply (proj2 (pointsf_finite_fields l)); auto.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4_split_goal_2 : quicksort_xy_points_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  apply pointf_same_outside_range_refl__swap_partition.
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4_split_goal_3 : quicksort_xy_points_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_quicksort_xy_points_return_wit_4 : quicksort_xy_points_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_4_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_4_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_return_wit_4_split_goal_3.
Qed.



Lemma proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_1 : quicksort_xy_points_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: rewrite <- PreH21.
  rewrite !Zlength_correct. now rewrite (Permutation_length PreH12).
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_2 : quicksort_xy_points_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact PreH12 | eassumption].
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_3 : quicksort_xy_points_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact PreH12 | eassumption].
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_4 : quicksort_xy_points_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial. intros pa pb pc Hin.
  apply PreH24. unfold pointf_permutation in PreH12.
  destruct Hin as [[Hpa Hpb] Hpc].
  pose proof (Permutation_in pa (Permutation_sym PreH12) Hpa) as Hpa'.
  pose proof (Permutation_in pb (Permutation_sym PreH12) Hpb) as Hpb'.
  pose proof (Permutation_in pc (Permutation_sym PreH12) Hpc) as Hpc'.
  auto.
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_2_pure : quicksort_xy_points_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_2_pure_split_goal_4.
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_1 : quicksort_xy_points_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: rewrite <- PreH25.
  rewrite !Zlength_correct. now rewrite (Permutation_length (Permutation_trans PreH16 PreH10)).
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_2 : quicksort_xy_points_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact (Permutation_trans PreH16 PreH10) | eassumption].
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_3 : quicksort_xy_points_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact (Permutation_trans PreH16 PreH10) | eassumption].
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_4 : quicksort_xy_points_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial. intros pa pb pc Hin.
  apply PreH28. unfold pointf_permutation in PreH10, PreH16.
  pose proof (Permutation_trans PreH16 PreH10) as Hperm.
  destruct Hin as [[Hpa Hpb] Hpc].
  pose proof (Permutation_in pa (Permutation_sym Hperm) Hpa) as Hpa'.
  pose proof (Permutation_in pb (Permutation_sym Hperm) Hpb) as Hpb'.
  pose proof (Permutation_in pc (Permutation_sym Hperm) Hpc) as Hpc'.
  auto.
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_3_pure : quicksort_xy_points_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_3_pure_split_goal_4.
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_1 : quicksort_xy_points_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: rewrite <- PreH22.
  rewrite !Zlength_correct. now rewrite (Permutation_length PreH13).
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_2 : quicksort_xy_points_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact PreH13 | eassumption].
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_3 : quicksort_xy_points_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact PreH13 | eassumption].
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_4 : quicksort_xy_points_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial. intros pa pb pc Hin.
  apply PreH25. unfold pointf_permutation in PreH13.
  destruct Hin as [[Hpa Hpb] Hpc].
  pose proof (Permutation_in pa (Permutation_sym PreH13) Hpa) as Hpa'.
  pose proof (Permutation_in pb (Permutation_sym PreH13) Hpb) as Hpb'.
  pose proof (Permutation_in pc (Permutation_sym PreH13) Hpc) as Hpc'.
  auto.
Qed.

Lemma proof_of_quicksort_xy_points_partial_solve_wit_4_pure : quicksort_xy_points_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_quicksort_xy_points_partial_solve_wit_4_pure_split_goal_4.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_4_split_goal_1 : andrew_build_from_sorted_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_4_split_goal_2 : andrew_build_from_sorted_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial. exact fp32_of_real_zero_finite__andrew.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_4 : andrew_build_from_sorted_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_5_split_goal_1 : andrew_build_from_sorted_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_5 : andrew_build_from_sorted_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_5_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_6_split_goal_1 : andrew_build_from_sorted_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_6 : andrew_build_from_sorted_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_6_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_7_split_goal_1 : andrew_build_from_sorted_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_7 : andrew_build_from_sorted_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_7_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_9_split_goal_1 : andrew_build_from_sorted_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_9 : andrew_build_from_sorted_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_9_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_12_split_goal_1 : andrew_build_from_sorted_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_12 : andrew_build_from_sorted_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_12_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_13_split_goal_1 : andrew_build_from_sorted_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_13 : andrew_build_from_sorted_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_13_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_15_split_goal_1 : andrew_build_from_sorted_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view.
    split; [lia |]. split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  assert (Hin : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply pointf_lower_pop_inv_chain_member_sorted__andrew_lower;
      [exact Hpop | apply Znth_In_sublist0__andrew; lia]. }
  assert (Hi : In (Znth i sorted inhabitant) sorted)
    by (apply Znth_In_range__andrew; lia).
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k - 2) hull_all inhabitant) (Znth (k - 1) hull_all inhabitant)
                  (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hin; lia | exact Hi])) as Hcross
  end.
  unfold pointf_cross, pointf_get_x, pointf_get_y in *; tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_15 : andrew_build_from_sorted_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_15_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_37_split_goal_1 : andrew_build_from_sorted_safety_wit_37_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_37_split_goal_2 : andrew_build_from_sorted_safety_wit_37_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial. exact fp32_of_real_zero_finite__andrew.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_37 : andrew_build_from_sorted_safety_wit_37.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_37_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_37_split_goal_2.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_38_split_goal_1 : andrew_build_from_sorted_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_38 : andrew_build_from_sorted_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_38_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_39_split_goal_1 : andrew_build_from_sorted_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_39 : andrew_build_from_sorted_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_39_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_40_split_goal_1 : andrew_build_from_sorted_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_40 : andrew_build_from_sorted_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_40_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_42_split_goal_1 : andrew_build_from_sorted_safety_wit_42_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_42 : andrew_build_from_sorted_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_42_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_45_split_goal_1 : andrew_build_from_sorted_safety_wit_45_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_45 : andrew_build_from_sorted_safety_wit_45.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_45_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_46_split_goal_1 : andrew_build_from_sorted_safety_wit_46_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_46 : andrew_build_from_sorted_safety_wit_46.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_46_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_48_split_goal_1 : andrew_build_from_sorted_safety_wit_48_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  assert (Hmember : forall j, 0 <= j < k -> In (Znth j hull_all inhabitant) sorted).
  { intros j Hj. eapply (hull_point_in_sorted__upper_cross sorted lower before hull_all i k lower_n);
      try assumption; try lia. unfold pointf_upper_capacity. repeat split; intros; lia. }
  match goal with
  | H : forall a b c : PointF, _ |- _ =>
    pose proof (H (Znth (k-2) hull_all inhabitant) (Znth (k-1) hull_all inhabitant)
      (Znth i sorted inhabitant) ltac:(repeat split; first [apply Hmember; lia |
        apply Znth_In_range__andrew; lia])) as Hfinite
  end.
  unfold pointf_cross in Hfinite. cbn [pointf_get_x pointf_get_y] in *.
  tauto.
Qed.

Lemma proof_of_andrew_build_from_sorted_safety_wit_48 : andrew_build_from_sorted_safety_wit_48.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_safety_wit_48_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_1 : andrew_build_from_sorted_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pointf_lower_scan_inv. apply pointf_scan_from_equiv. simpl. constructor.
Qed.



Lemma proof_of_andrew_build_from_sorted_entail_wit_1 : andrew_build_from_sorted_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_2 : andrew_build_from_sorted_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (sublist 0 k hull_all) hull_all.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
  split; [exact PreH16 | apply pointf_pop_trace_equiv; constructor].
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_3 : andrew_build_from_sorted_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before hull_all.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
  destruct PreH17 as [Hscan Htrace].
  split; [exact Hscan |].
  assert (Hsub_remove:
    sublist 0 (k - 1) hull_all =
    removelast (sublist 0 k hull_all)).
  {
    rewrite (sublist_split 0 k (k - 1) hull_all) by lia.
    replace (sublist (k - 1) k hull_all)
      with (sublist (k - 1) ((k - 1) + 1) hull_all)
      by (f_equal; lia).
    rewrite (sublist_single default_pointf (k - 1) hull_all) by lia.
    rewrite removelast_last.
    reflexivity.
  }
  rewrite Hsub_remove.
  apply pointf_pop_trace_equiv. apply pointf_pop_trace_equiv in Htrace.
  eapply pointf_pop_trace_pop; [exact Htrace | rewrite Zlength_sublist by lia; lia |].
unfold pointf_ccw, pointf_cross.
    simpl.
    unfold pointf_get_x, pointf_get_y in PreH1.
    unfold fp32_le in PreH1.
    unfold fp32_gt.
    intros Hgt.
    rewrite fp32_compare_zero_of_real__andrew_lower in Hgt.
    rewrite ?Zlength_sublist in Hgt by lia.
    rewrite !Znth_sublist0 in Hgt by lia.
    rewrite ?Zlength_sublist in Hgt by lia.
    repeat rewrite <- (Znth_indep hull_all _ inhabitant default_pointf) in Hgt by lia.
    rewrite <- (Znth_indep sorted i inhabitant default_pointf) in Hgt by lia.
    replace (k - 0 - 1) with (k - 1) in Hgt by lia.
    replace (k - 0 - 2) with (k - 2) in Hgt by lia.
    rewrite Hgt in PreH1.
    simpl in PreH1.
    contradiction.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_1 : andrew_build_from_sorted_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view. split; [lia |].
    split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  pose proof (convex_lower_pop_positive__lower_store _ _ _ _ _ Hpop). lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_2 : andrew_build_from_sorted_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view. split; [lia |].
    split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  apply pointf_lower_scan_math_of_legacy.
  eapply lower_scan_after_store_short__andrew_lower; eassumption.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_3 : andrew_build_from_sorted_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hhull : pointsf_finite hull_all)
    by (apply pointsf_finite_fields; split; assumption).
  assert (Hsorted : pointsf_finite sorted)
    by (apply pointsf_finite_fields; split; assumption).
  match goal with |- Forall _ (map _ ?values) =>
    apply (proj2 (proj1 (pointsf_finite_fields values)
      (pointsf_finite_lower_store__andrew_lower hull_all sorted k i inhabitant
        Hhull
        Hsorted
        ltac:(lia) ltac:(lia))))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_4 : andrew_build_from_sorted_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hhull : pointsf_finite hull_all)
    by (apply pointsf_finite_fields; split; assumption).
  assert (Hsorted : pointsf_finite sorted)
    by (apply pointsf_finite_fields; split; assumption).
  match goal with |- Forall _ (map _ ?values) =>
    apply (proj1 (proj1 (pointsf_finite_fields values)
      (pointsf_finite_lower_store__andrew_lower hull_all sorted k i inhabitant
        Hhull
        Hsorted
        ltac:(lia) ltac:(lia))))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_5 : andrew_build_from_sorted_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat rewrite Zlength_replace_Znth. assumption.
Qed.











Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1 : andrew_build_from_sorted_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_1_split_goal_5.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_1 : andrew_build_from_sorted_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hpop : pointf_lower_pop_inv_legacy sorted before (sublist 0 k hull_all) i k).
  { apply pointf_lower_pop_legacy_view. split; [lia |].
    split; [rewrite Zlength_sublist by lia; lia |].
    split; [lia | assumption]. }
  apply pointf_lower_scan_math_of_legacy.
  eapply lower_scan_after_store_ccw__andrew_lower; eassumption.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_2 : andrew_build_from_sorted_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hhull : pointsf_finite hull_all)
    by (apply pointsf_finite_fields; split; assumption).
  assert (Hsorted : pointsf_finite sorted)
    by (apply pointsf_finite_fields; split; assumption).
  match goal with |- Forall _ (map _ ?values) =>
    apply (proj2 (proj1 (pointsf_finite_fields values)
      (pointsf_finite_lower_store__andrew_lower hull_all sorted k i inhabitant
        Hhull
        Hsorted
        ltac:(lia) ltac:(lia))))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_3 : andrew_build_from_sorted_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hhull : pointsf_finite hull_all)
    by (apply pointsf_finite_fields; split; assumption).
  assert (Hsorted : pointsf_finite sorted)
    by (apply pointsf_finite_fields; split; assumption).
  match goal with |- Forall _ (map _ ?values) =>
    apply (proj1 (proj1 (pointsf_finite_fields values)
      (pointsf_finite_lower_store__andrew_lower hull_all sorted k i inhabitant
        Hhull
        Hsorted
        ltac:(lia) ltac:(lia))))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_4 : andrew_build_from_sorted_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  repeat rewrite Zlength_replace_Znth. assumption.
Qed.









Lemma proof_of_andrew_build_from_sorted_entail_wit_4_2 : andrew_build_from_sorted_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_4_2_split_goal_4.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_1 : andrew_build_from_sorted_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (OldPreH14 : (pointf_lower_scan_inv_legacy sorted (sublist (0) (k) (hull_all)) i k )) by
    (timeout 12 apply pointf_lower_scan_legacy_view; repeat split; try assumption; repeat rewrite Zlength_sublist by lia; lia).

  unfold pointf_lower_scan_inv_legacy in OldPreH14.
  destruct OldPreH14 as [[Hread_low Hread_high] [Htop [Hscan Hdone]]].
  assert (Hi_eq : i = n) by lia. subst i.
  assert (Hk_len : k = Zlength (sublist 0 k hull_all)) by lia.
  assert (Hlower_len :
    k = Zlength (sublist 0 k (sublist 0 k hull_all))).
  {
    rewrite Zlength_sublist.
    - lia.
    - rewrite Zlength_sublist by lia. lia.
  }
  apply pointf_upper_scan_math_of_legacy.
  unfold pointf_upper_scan_inv_legacy, pointf_upper_capacity.
  repeat split; try lia; try exact Hk_len; try exact Hlower_len;
    try solve [rewrite Zlength_sublist by lia; lia];
    try solve [let H := fresh in intro H; rewrite Zlength_sublist by lia; lia];
    try solve [intro Hbad; lia].
  - replace (sublist 0 k (sublist 0 k hull_all))
      with (sublist 0 k hull_all) by
      (symmetry; apply sublist_self; rewrite Zlength_sublist by lia; lia).
    replace (sublist 0 n sorted) with sorted in Hscan.
    + exact Hscan.
    + rewrite sublist_self by lia. reflexivity.
  - replace (rev (sublist (n - 2 + 1) (Zlength sorted - 1) sorted))
      with (@nil PointF).
    + replace (sublist 0 k (sublist 0 k hull_all))
        with (sublist 0 k hull_all) by
        (symmetry; apply sublist_self; rewrite Zlength_sublist by lia; lia).
      constructor.
    + symmetry.
      rewrite PreH8.
      replace (n - 2 + 1) with (n - 1) by lia.
      rewrite (@Zsublist_nil PointF sorted (n - 1) (n - 1)) by lia.
      reflexivity.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_2 : andrew_build_from_sorted_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  rewrite Zlength_sublist.
  - lia.
  - rewrite Zlength_sublist by lia. lia.
Qed.





Lemma proof_of_andrew_build_from_sorted_entail_wit_5 : andrew_build_from_sorted_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_6 : andrew_build_from_sorted_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (OldPreH17 : (pointf_upper_scan_inv_legacy sorted lower (sublist (0) (k) (hull_all)) (i + 1 ) k lower_n )) by
    (timeout 12 apply pointf_upper_scan_legacy_view; match goal with H : pointf_upper_scan_inv _ _ _ _ _ _ |- _ => unfold pointf_upper_scan_inv in H end; repeat split; try tauto; try unfold pointf_upper_capacity; repeat split; try assumption; repeat rewrite Zlength_sublist by lia; lia).

  assert (Hk_lt_2n : k < 2 * n).
  {
    pose proof OldPreH17 as Hupper_inv.
    unfold pointf_upper_scan_inv_legacy in Hupper_inv.
    destruct Hupper_inv as
      [_ [Htop_inv [_ [_ [_ [_ [_ Hcap]]]]]]].
    unfold pointf_upper_capacity in Hcap.
    destruct Hcap as [_ [_ [Hstrict _]]].
    rewrite <- PreH11.
    rewrite Htop_inv.
    apply Hstrict. lia.
  }
  Exists lower (sublist 0 k hull_all) hull_all.
  assert (Hlower_len :
    Zlength (sublist 0 lower_n (sublist 0 k hull_all)) = lower_n).
  {
    rewrite Zlength_sublist by
      (rewrite Zlength_sublist by lia; lia).
    lia.
  }
  assert (Hlower_norm :
    sublist 0 (Zlength (sublist 0 lower_n (sublist 0 k hull_all)))
      (sublist 0 k hull_all) = lower).
  {
    rewrite Hlower_len.
    symmetry. exact PreH10.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia;
      try solve [rewrite Zlength_sublist by lia; lia];
      try solve [rewrite Zlength_sublist by
        (rewrite Zlength_sublist by lia; lia); lia].
    try solve
      [ rewrite Hlower_len;
        rewrite Zlength_sublist by
          (rewrite Zlength_sublist by lia; lia);
        lia ].
    replace (sublist 0
      (Zlength (sublist 0 lower_n (sublist 0 k hull_all)))
      (sublist 0 k hull_all)) with lower by
      (symmetry; exact Hlower_norm).
    replace (Zlength (sublist 0 lower_n (sublist 0 k hull_all)))
      with lower_n by (symmetry; exact Hlower_len).
    apply pointf_upper_pop_math_of_legacy.
    unfold pointf_upper_pop_inv_legacy.
    replace (Zlength (sublist 0 k hull_all)) with k by
      (rewrite Zlength_sublist by lia; lia).
    split; [exact OldPreH17 |].
    split; [constructor |].
    split; [reflexivity |].
    split; [exact PreH10 | lia].
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_7 : andrew_build_from_sorted_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (OldPreH18 : (pointf_upper_pop_inv_legacy sorted lower before (sublist (0) (k) (hull_all)) i k lower_n )) by
    (timeout 12 apply pointf_upper_pop_legacy_view; match goal with H : pointf_upper_pop_inv _ _ _ _ _ _ _ |- _ => unfold pointf_upper_pop_inv, pointf_upper_scan_inv in H end; repeat split; try tauto; try unfold pointf_upper_capacity; repeat split; try assumption; repeat rewrite Zlength_sublist by lia; lia).

  Exists lower before hull_all.
  assert (Hsub_remove:
    sublist 0 (k - 1) hull_all =
    removelast (sublist 0 k hull_all)).
  {
    rewrite (sublist_split 0 k (k - 1) hull_all) by lia.
    replace (sublist (k - 1) k hull_all)
      with (sublist (k - 1) ((k - 1) + 1) hull_all) by
      (f_equal; lia).
    rewrite sublist_single with (d := default_pointf) by lia.
    rewrite removelast_last by (rewrite Zlength_sublist by lia; lia).
    reflexivity.
  }
  assert (Hlower_prefix:
    sublist 0 lower_n (sublist 0 (k - 1) hull_all) = lower).
  {
    rewrite PreH11.
    rewrite Zsublist_Zsublist00 by lia.
    rewrite Zsublist_Zsublist00 by lia.
    reflexivity.
  }
  assert (Hnccw :
    ~ pointf_ccw
        (Znth (Zlength (sublist 0 k hull_all) - 2)
          (sublist 0 k hull_all) default_pointf)
        (Znth (Zlength (sublist 0 k hull_all) - 1)
          (sublist 0 k hull_all) default_pointf)
        (Znth i sorted default_pointf)).
  {
    rewrite Zlength_sublist by lia.
    rewrite !Znth_sublist by lia.
    replace (k - 2 + 0) with (k - 2) by lia.
    replace (k - 1 + 0) with (k - 1) by lia.
    unfold pointf_ccw, pointf_cross.
    repeat rewrite (Znth_indep hull_all _ default_pointf inhabitant) by lia.
    rewrite (Znth_indep sorted i default_pointf inhabitant) by lia.
    replace (k - 0 - 2 + 0) with (k - 2) by lia.
    replace (k - 0 - 1 + 0) with (k - 1) by lia.
    unfold pointf_get_x, pointf_get_y in PreH1.
    unfold fp32_le in PreH1.
    unfold fp32_gt.
    rewrite fp32_compare_zero_of_real__andrew_upper.
    match type of PreH1 with
    | context [fp32_compare ?e ?z] =>
      intro Hgt; rewrite Hgt in PreH1; exact PreH1
    end.
  }
  assert (Hlower_len :
    Zlength (sublist 0 lower_n (sublist 0 k hull_all)) = lower_n).
  {
    rewrite Zlength_sublist by
      (rewrite Zlength_sublist by lia; lia).
    lia.
  }
  assert (Hlower_norm :
    sublist 0 (Zlength (sublist 0 lower_n (sublist 0 k hull_all)))
      (sublist 0 (k - 1) hull_all) = lower).
  {
    rewrite Hlower_len.
    exact Hlower_prefix.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia;
      try solve [rewrite Zlength_sublist by lia; lia];
      try solve [rewrite Zlength_sublist by
        (rewrite Zlength_sublist by lia; lia); lia].
    try solve
      [ rewrite Hlower_len;
        rewrite Zlength_sublist by
          (rewrite Zlength_sublist by lia; lia);
        lia ].
    replace (sublist 0
      (Zlength (sublist 0 lower_n (sublist 0 k hull_all)))
      (sublist 0 (k - 1) hull_all)) with lower by
      (symmetry; exact Hlower_norm).
    replace (Zlength (sublist 0 lower_n (sublist 0 k hull_all)))
      with lower_n by (symmetry; exact Hlower_len).
    apply pointf_upper_pop_math_of_legacy.
    unfold pointf_upper_pop_inv_legacy in *.
    destruct OldPreH18 as [Hscan [Htrace [Htop [Hlower Hle]]]].
    replace (Zlength (sublist 0 (k - 1) hull_all)) with (k - 1) by
      (rewrite Zlength_sublist by lia; lia).
    split.
    + exact Hscan.
    + split.
      * rewrite Hsub_remove.
        eapply pointf_upper_pop_trace_pop; eauto; try lia.
      * split.
        -- lia.
        -- split; [symmetry; exact Hlower_prefix | lia].
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_1 : andrew_build_from_sorted_entail_wit_8_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (OldPreH17 : (pointf_upper_pop_inv_legacy sorted lower before (sublist (0) (k) (hull_all)) i k lower_n )) by (
    apply (proj2 (pointf_upper_pop_legacy_view _ _ _ _ _ _ _));
    unfold pointf_upper_capacity;
    repeat split; try assumption; try (rewrite Zlength_sublist by lia); try lia;
    unfold pointf_upper_pop_inv, pointf_upper_scan_inv in *; tauto).
  apply pointf_upper_scan_math_of_legacy.

  set (new_all :=
    replace_Znth k
      (pointf_mk
        (pointf_get_x
          (Znth k
            (replace_Znth k
              (pointf_mk (pointf_get_x (Znth i sorted inhabitant))
                (pointf_get_y (Znth k hull_all inhabitant))) hull_all)
            inhabitant))
        (pointf_get_y (Znth i sorted inhabitant)))
      (replace_Znth k
        (pointf_mk (pointf_get_x (Znth i sorted inhabitant))
          (pointf_get_y (Znth k hull_all inhabitant))) hull_all)).
  assert (Hprefix :
    sublist 0 (k + 1) new_all =
    sublist 0 k hull_all ++ Znth i sorted default_pointf :: nil).
  {
    subst new_all.
    apply upper_store_prefix__andrew_upper; lia.
  }
  assert (Hlower_new :
    sublist 0 lower_n (sublist 0 (k + 1) new_all) = lower).
  {
    rewrite Hprefix.
    rewrite (sublist_app_prefix__andrew_upper
      (sublist 0 k hull_all) (Znth i sorted default_pointf) lower_n).
    2:{ rewrite Zlength_sublist by lia; lia. }
    rewrite PreH10.
    reflexivity.
  }
  assert (Hinv :
    pointf_upper_scan_inv_legacy sorted lower
      (sublist 0 k hull_all ++ Znth i sorted default_pointf :: nil)
      i (k + 1) lower_n).
  {
    eapply pointf_upper_scan_inv_after_append__andrew_upper
      with (before := before) (top := k).
    - rewrite PreH11. lia.
    - exact OldPreH17.
    - apply pointf_upper_pop_until_boundary.
      rewrite Zlength_sublist by lia. lia.
  }
  split_pures; auto; try lia;
    try solve [subst new_all; rewrite Zlength_replace_Znth; lia];
    try solve [rewrite Zlength_sublist by lia; lia].
  rewrite Hlower_new.
  rewrite Hprefix.
  replace ((i - 1) + 1) with i by lia.
  exact Hinv.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_2 : andrew_build_from_sorted_entail_wit_8_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with |- Forall _ (map _ ?l) =>
    assert (Hfin : pointsf_finite l) by
      (eapply pointsf_finite_upper_store__andrew_upper;
       [apply pointsf_finite_fields; auto |apply pointsf_finite_fields; auto |lia |lia]);
    exact (proj2 (proj1 (pointsf_finite_fields l) Hfin))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_3 : andrew_build_from_sorted_entail_wit_8_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with |- Forall _ (map _ ?l) =>
    assert (Hfin : pointsf_finite l) by
      (eapply pointsf_finite_upper_store__andrew_upper;
       [apply pointsf_finite_fields; auto |apply pointsf_finite_fields; auto |lia |lia]);
    exact (proj1 (proj1 (pointsf_finite_fields l) Hfin))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_4 : andrew_build_from_sorted_entail_wit_8_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).


  repeat rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_5 : andrew_build_from_sorted_entail_wit_8_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).


  rewrite Zlength_sublist.
  - lia.
  - rewrite Zlength_sublist.
    + lia.
    + repeat rewrite Zlength_replace_Znth. lia.
Qed.











Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1 : andrew_build_from_sorted_entail_wit_8_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_2.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_3.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_4.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_1_split_goal_5.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_1 : andrew_build_from_sorted_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: assert (Hpop : pointf_upper_pop_inv_legacy sorted lower before (sublist 0 k hull_all) i k lower_n) by (
    apply (proj2 (pointf_upper_pop_legacy_view _ _ _ _ _ _ _));
    unfold pointf_upper_capacity;
    repeat split; try assumption; try (rewrite Zlength_sublist by lia); try lia;
    unfold pointf_upper_pop_inv, pointf_upper_scan_inv in *; tauto).
  all: destruct Hpop as [_ [Htrace _]];
    pose proof (pointf_upper_pop_trace_length_le__andrew_upper _ _ _ _ Htrace) as Hlen;
    rewrite Zlength_sublist in Hlen by lia; lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_2 : andrew_build_from_sorted_entail_wit_8_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: assert (Hpop : pointf_upper_pop_inv_legacy sorted lower before (sublist 0 k hull_all) i k lower_n) by (
    apply (proj2 (pointf_upper_pop_legacy_view _ _ _ _ _ _ _));
    unfold pointf_upper_capacity;
    repeat split; try assumption; try (rewrite Zlength_sublist by lia); try lia;
    unfold pointf_upper_pop_inv, pointf_upper_scan_inv in *; tauto).
  all: destruct Hpop as [_ [Htrace _]];
    pose proof (pointf_upper_pop_trace_length_le__andrew_upper _ _ _ _ Htrace) as Hlen;
    rewrite Zlength_sublist in Hlen by lia; lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_3 : andrew_build_from_sorted_entail_wit_8_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (OldPreH18 : (pointf_upper_pop_inv_legacy sorted lower before (sublist (0) (k) (hull_all)) i k lower_n )) by (
    apply (proj2 (pointf_upper_pop_legacy_view _ _ _ _ _ _ _));
    unfold pointf_upper_capacity;
    repeat split; try assumption; try (rewrite Zlength_sublist by lia); try lia;
    unfold pointf_upper_pop_inv, pointf_upper_scan_inv in *; tauto).
  apply pointf_upper_scan_math_of_legacy.

  set (new_all :=
    replace_Znth k
      (pointf_mk
        (pointf_get_x
          (Znth k
            (replace_Znth k
              (pointf_mk (pointf_get_x (Znth i sorted inhabitant))
                (pointf_get_y (Znth k hull_all inhabitant))) hull_all)
            inhabitant))
        (pointf_get_y (Znth i sorted inhabitant)))
      (replace_Znth k
        (pointf_mk (pointf_get_x (Znth i sorted inhabitant))
          (pointf_get_y (Znth k hull_all inhabitant))) hull_all)).
  assert (Hprefix :
    sublist 0 (k + 1) new_all =
    sublist 0 k hull_all ++ Znth i sorted default_pointf :: nil).
  {
    subst new_all.
    apply upper_store_prefix__andrew_upper; lia.
  }
  assert (Hlower_new :
    sublist 0 lower_n (sublist 0 (k + 1) new_all) = lower).
  {
    rewrite Hprefix.
    rewrite (sublist_app_prefix__andrew_upper
      (sublist 0 k hull_all) (Znth i sorted default_pointf) lower_n).
    2:{ rewrite Zlength_sublist by lia; lia. }
    rewrite PreH11.
    reflexivity.
  }
  assert (Hccw :
    pointf_ccw
      (Znth (Zlength (sublist 0 k hull_all) - 2)
        (sublist 0 k hull_all) default_pointf)
      (Znth (Zlength (sublist 0 k hull_all) - 1)
        (sublist 0 k hull_all) default_pointf)
      (Znth i sorted default_pointf)).
  {
    unfold pointf_ccw, pointf_cross.
    rewrite ?Zlength_sublist by lia.
    rewrite !Znth_sublist0 by lia.
    repeat rewrite <- (Znth_indep hull_all _ inhabitant default_pointf)
      by lia.
    rewrite <- (Znth_indep sorted i inhabitant default_pointf) by lia.
    unfold fp32_gt in *.
    rewrite fp32_compare_zero_of_real__andrew_upper.
    replace (k - 0 - 2) with (k - 2) by lia.
    replace (k - 0 - 1) with (k - 1) by lia.
    exact PreH1.
  }
  assert (Hinv :
    pointf_upper_scan_inv_legacy sorted lower
      (sublist 0 k hull_all ++ Znth i sorted default_pointf :: nil)
      i (k + 1) lower_n).
  {
    eapply pointf_upper_scan_inv_after_append__andrew_upper
      with (before := before) (top := k).
    - rewrite PreH12. lia.
    - exact OldPreH18.
    - apply pointf_upper_pop_until_ccw.
      + rewrite Zlength_sublist by lia. lia.
      + rewrite Zlength_sublist by lia. lia.
      + exact Hccw.
  }
  split_pures; auto; try lia;
    try solve [subst new_all; rewrite Zlength_replace_Znth; lia];
    try solve [rewrite Zlength_sublist by lia; lia].
  rewrite Hlower_new.
  rewrite Hprefix.
  replace ((i - 1) + 1) with i by lia.
  exact Hinv.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_4 : andrew_build_from_sorted_entail_wit_8_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with |- Forall _ (map _ ?l) =>
    assert (Hfin : pointsf_finite l) by
      (eapply pointsf_finite_upper_store__andrew_upper;
       [apply pointsf_finite_fields; auto |apply pointsf_finite_fields; auto |lia |lia]);
    exact (proj2 (proj1 (pointsf_finite_fields l) Hfin))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_5 : andrew_build_from_sorted_entail_wit_8_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with |- Forall _ (map _ ?l) =>
    assert (Hfin : pointsf_finite l) by
      (eapply pointsf_finite_upper_store__andrew_upper;
       [apply pointsf_finite_fields; auto |apply pointsf_finite_fields; auto |lia |lia]);
    exact (proj1 (proj1 (pointsf_finite_fields l) Hfin))
  end.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_6 : andrew_build_from_sorted_entail_wit_8_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).


  repeat rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_7 : andrew_build_from_sorted_entail_wit_8_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto).


  rewrite Zlength_sublist.
  - lia.
  - rewrite Zlength_sublist.
    + lia.
    + repeat rewrite Zlength_replace_Znth. lia.
Qed.















Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2 : andrew_build_from_sorted_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_2.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_3.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_4.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_5.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_6.
  - Goal_apply proof_of_andrew_build_from_sorted_entail_wit_8_2_split_goal_7.
Qed.

Lemma proof_of_andrew_build_from_sorted_return_wit_1_split_goal_1 : andrew_build_from_sorted_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (OldPreH17 : (pointf_upper_scan_inv_legacy sorted lower (sublist (0) (k) (hull_all)) (i + 1 ) k lower_n )) by
    (apply pointf_upper_scan_legacy_view; unfold pointf_upper_capacity;
     assert (Hlen : Zlength (sublist 0 k hull_all) = k) by (rewrite Zlength_sublist by lia; lia); repeat first [assumption | lia | split]).
  apply (proj2 (is_andrew_hull_float_equiv _ _ _)).

  assert (Hread0 : i + 1 = 0) by lia.
  replace (sublist 0 (k - 1) hull_all)
    with (pointf_drop_last (sublist 0 k hull_all)).
  2:{
    apply pointf_drop_last_sublist_prefix__andrew_upper.
    rewrite PreH16. lia.
  }
  eapply upper_scan_final_is_andrew_hull__andrew_upper.
  - rewrite PreH11. lia.
  - exact PreH15.
  - replace (sublist (i + 1) k hull_all)
      with (sublist 0 k hull_all) by
      (replace (i + 1) with 0 by lia; reflexivity).
    pose proof OldPreH17 as Hfinal_inv.
    replace (i + 1) with 0 in Hfinal_inv by lia.
    exact Hfinal_inv.
Qed.

Lemma proof_of_andrew_build_from_sorted_return_wit_1_split_goal_2 : andrew_build_from_sorted_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  rewrite Zlength_sublist by lia. lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_return_wit_1 : andrew_build_from_sorted_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_andrew_build_from_sorted_return_wit_1_split_goal_1.
  - Goal_apply proof_of_andrew_build_from_sorted_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_convex_hull_float_return_wit_1_split_goal_1 : convex_hull_float_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct PreH3 as [Hperm Hrest].
  split; [eapply Permutation_trans; eassumption | exact Hrest].
Qed.

Lemma proof_of_convex_hull_float_return_wit_1 : convex_hull_float_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_convex_hull_float_return_wit_1_split_goal_1.
Qed.



Lemma proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_1 : convex_hull_float_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial.
  all: destruct PreH4 as [Hlen _]; lia.
Qed.

Lemma proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_2 : convex_hull_float_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact PreH3 | exact PreH9].
Qed.

Lemma proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_3 : convex_hull_float_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial.
  all: eapply Permutation_Forall; [apply Permutation_map; exact PreH3 | exact PreH10].
Qed.

Lemma proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_4 : convex_hull_float_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: try dump_pre_spatial.
  all: intros a b c [[Ha Hb] Hc]. apply PreH11.
  repeat split.
  all: eapply Permutation_in; [apply Permutation_sym; exact PreH3 | eassumption].
Qed.

Lemma proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_5 : convex_hull_float_partial_solve_wit_2_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  unfold pointf_xy_sorted.
  replace (Zlength out) with n.
  - exact PreH5.
  - destruct PreH4 as [Hlength _]; lia.
Qed.

Lemma proof_of_convex_hull_float_partial_solve_wit_2_pure : convex_hull_float_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_4.
  - Goal_apply proof_of_convex_hull_float_partial_solve_wit_2_pure_split_goal_5.
Qed.

