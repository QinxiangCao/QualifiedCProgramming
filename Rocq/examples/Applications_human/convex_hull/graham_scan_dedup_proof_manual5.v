From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_dedup_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_dedup_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import Idents relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.
#[local] Existing Instance PointCEnv.

Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual1.
Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual2.
Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual3.
Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_dedup_proof_manual4.

Lemma proof_of_graham_scan_dedup_entail_wit_1_split_goal_1 : graham_scan_dedup_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply dedup_not_all_same_unique_n_ge_2; eauto.
Qed.

Lemma proof_of_graham_scan_dedup_entail_wit_1 : graham_scan_dedup_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_graham_scan_dedup_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_graham_scan_dedup_entail_wit_2_1 : graham_scan_dedup_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH10 as Hresult.
  destruct PreH10 as [Hscan [_ [Hleft _]]].
  unfold point_dedup_scan_inv in Hscan.
  destruct Hscan as [_ [_ [_ [_ [Hnodup _]]]]].
  set (pts_pivoted := point_swap pts_dedup 0 pivot_out).
  assert (Hlen_pivoted : Zlength pts_pivoted = n).
  {
    unfold pts_pivoted.
    rewrite Zlength_point_swap.
    lia.
  }
  assert (Hbound_pivoted : points_in_bound pts_pivoted).
  {
    unfold pts_pivoted.
    eapply points_in_bound_point_swap; eauto; lia.
  }
  assert (Hbound_prefix : points_in_bound (sublist 0 unique_n pts_pivoted)).
  {
    eapply points_in_bound_sublist; eauto; lia.
  }
  assert (Hpivot_bound :
    point_in_bound
      (point_mk (point_x (Znth 0 pts_pivoted inhabitant))
        (point_y (Znth 0 pts_pivoted inhabitant)))).
  {
    eapply points_in_bound_Znth_point_mk; eauto.
    rewrite Hlen_pivoted.
    lia.
  }
  assert (Hlookup : forall k,
    0 <= k < unique_n ->
    exists k',
      0 <= k' < unique_n /\
      Znth k pts_pivoted default_point = Znth k' pts_dedup default_point /\
      ((k = 0 /\ k' = pivot_out) \/
       (k = pivot_out /\ k' = 0) \/
       (k <> 0 /\ k <> pivot_out /\ k' = k))).
  {
    intros k Hk.
    unfold pts_pivoted.
    destruct (Z.eq_dec k 0) as [Hk0 | Hk0].
    - subst k.
      exists pivot_out.
      split; [lia |].
      split.
      + apply point_swap_Znth_left_index; lia.
      + left. split; reflexivity.
    - destruct (Z.eq_dec k pivot_out) as [Hkp | Hkp].
      + subst k.
        exists 0.
        split; [lia |].
        split.
        * apply point_swap_Znth_right_index; lia.
        * right. left. split; reflexivity.
      + exists k.
        split; [lia |].
        split.
        * apply point_swap_Znth_other_index; lia.
        * right. right. repeat split; auto.
  }
  assert (Hnodup_pivoted : point_no_dup_prefix pts_pivoted unique_n).
  {
    unfold point_no_dup_prefix in *.
    destruct Hnodup as [_ Hnodup_no].
    split; [rewrite Hlen_pivoted; lia |].
    intros i local_j Hij Hj Hsame.
    destruct (Hlookup i ltac:(lia)) as [i' [Hi' [Hi_eq Hi_case]]].
    destruct (Hlookup local_j ltac:(lia)) as [local_j' [Hj' [Hj_eq Hj_case]]].
    rewrite Hi_eq in Hsame.
    rewrite Hj_eq in Hsame.
    assert (Hij'_neq : i' <> local_j').
    {
      destruct Hi_case as [[Hi0 Hi_map] | [[Hip Hi_map] | [Hi0 [Hip Hi_map]]]];
      destruct Hj_case as [[Hj0 Hj_map] | [[Hjp Hj_map] | [Hj0 [Hjp Hj_map]]]];
      subst; lia.
    }
    destruct (Z_lt_ge_dec i' local_j') as [Hlt | Hge].
    - exact ((Hnodup_no i' local_j' ltac:(lia) ltac:(lia)) Hsame).
    - assert (Hlt : local_j' < i') by lia.
      apply (Hnodup_no local_j' i' ltac:(lia) ltac:(lia)).
      unfold point_same in *.
      destruct Hsame as [Hsame_x Hsame_y].
      split; symmetry; assumption.
  }
  assert (Hleft_sub :
    leftmost
      (point_mk (point_x (Znth 0 pts_pivoted inhabitant))
        (point_y (Znth 0 pts_pivoted inhabitant)))
      (sublist 0 unique_n pts_pivoted)).
  {
    rewrite point_mk_eta.
    rewrite (Znth_indep pts_pivoted 0 inhabitant default_point)
      by (rewrite Hlen_pivoted; lia).
    unfold point_leftmost_prefix in Hleft.
    destruct Hleft as [_ [_ Hmin]].
    unfold leftmost.
    apply Forall_Znth_intro with (d := default_point).
    intros k Hk.
    rewrite Zlength_sublist in Hk by (rewrite Hlen_pivoted; lia).
    rewrite Znth_sublist by lia.
    replace (k + 0) with k by lia.
    unfold pts_pivoted.
    rewrite point_swap_Znth_left_index by lia.
    destruct (Z.eq_dec k 0) as [Hk0 | Hk0].
    - subst k.
      rewrite point_swap_Znth_left_index by lia.
      apply Hmin; lia.
    - destruct (Z.eq_dec k pivot_out) as [Hkp | Hkp].
      + subst k.
        rewrite point_swap_Znth_right_index by lia.
        apply Hmin; lia.
      + rewrite point_swap_Znth_other_index by lia.
        apply Hmin; lia.
  }
  assert (Hpolar_safe :
    point_polar_cmp_safe_range
      (point_mk (point_x (Znth 0 pts_pivoted inhabitant))
        (point_y (Znth 0 pts_pivoted inhabitant)))
      (sublist 0 unique_n pts_pivoted) 1 (unique_n - 1)).
  {
    unfold point_polar_cmp_safe_range.
    intros i local_j Hi Hj.
    unfold point_polar_cmp_safe_pair.
    rewrite (Znth_indep pts_pivoted 0 inhabitant default_point)
      by (rewrite Hlen_pivoted; lia).
    rewrite point_mk_eta.
    rewrite !Znth_sublist by lia.
    replace (i + 0) with i by lia.
    replace (local_j + 0) with local_j by lia.
    intros Hcol Hmid.
    unfold point_no_dup_prefix in Hnodup_pivoted.
    destruct Hnodup_pivoted as [_ Hnodup_no].
    destruct (Z.eq_dec i local_j) as [Hij_eq | Hij_neq].
    - subst local_j.
      apply point_cmp_xy_eq; reflexivity.
    - assert (Hnot_pivot_i :
        ~ point_same (Znth 0 pts_pivoted default_point)
          (Znth i pts_pivoted default_point)).
      { apply Hnodup_no; lia. }
      destruct (Znth 0 pts_pivoted default_point) as [gx gy] eqn:Hgp.
      destruct (Znth i pts_pivoted default_point) as [ax ay] eqn:Ha.
      destruct (Znth local_j pts_pivoted default_point) as [bx by0] eqn:Hb.
      unfold point_colinear in Hcol.
      rewrite point_cross_unfold in Hcol.
      simpl in Hcol.
      unfold point_at_mid in Hmid.
      rewrite point_dot_unfold in Hmid.
      simpl in Hmid.
      change ((ax - gx) * (by0 - gy) - (ay - gy) * (bx - gx) = 0)
        in Hcol.
      change ((bx - ax) * (gx - ax) + (by0 - ay) * (gy - ay) = 0)
        in Hmid.
      assert (Hcross' :
        (ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax) = 0).
      {
        replace ((ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax))
          with ((ax - gx) * (by0 - gy) - (ay - gy) * (bx - gx))
          by ring.
        exact Hcol.
      }
      assert (Hdot' :
        (bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy) = 0).
      {
        replace ((bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy))
          with (- ((bx - ax) * (gx - ax) + (by0 - ay) * (gy - ay)))
          by ring.
        lia.
      }
      assert (Hnorm_pos :
        0 < (ax - gx) * (ax - gx) + (ay - gy) * (ay - gy)).
      {
        pose proof (Z.square_nonneg (ax - gx)).
        pose proof (Z.square_nonneg (ay - gy)).
        assert (ax <> gx \/ ay <> gy).
        {
          destruct (Z.eq_dec ax gx) as [Hax | Hax];
            destruct (Z.eq_dec ay gy) as [Hay | Hay]; try tauto.
          exfalso; apply Hnot_pivot_i.
          unfold point_same.
          simpl.
          split; symmetry; assumption.
        }
        nia.
      }
      set (diff := (bx - ax) * (bx - ax) + (by0 - ay) * (by0 - ay)).
      set (norm := (ax - gx) * (ax - gx) + (ay - gy) * (ay - gy)).
      assert (Hid :
        diff * norm =
        ((bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy)) *
        ((bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy)) +
        ((ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax)) *
        ((ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax))).
      { unfold diff, norm. ring. }
      rewrite Hdot', Hcross' in Hid.
      assert (Hprod_zero : diff * norm = 0) by lia.
      assert (Hdiff_nonneg : 0 <= diff).
      {
        unfold diff.
        pose proof (Z.square_nonneg (bx - ax)).
        pose proof (Z.square_nonneg (by0 - ay)).
        lia.
      }
      assert (Hnorm_pos' : 0 < norm) by (unfold norm; exact Hnorm_pos).
      assert (Hdiff_zero : diff = 0).
      {
        destruct (Z.eq_dec diff 0) as [Hz | Hnz]; [exact Hz |].
        assert (0 < diff) by lia.
        pose proof (Z.mul_pos_pos diff norm ltac:(lia) ltac:(lia)).
        lia.
      }
      unfold diff in Hdiff_zero.
      assert (bx = ax).
      {
        pose proof (Z.square_nonneg (bx - ax)).
        pose proof (Z.square_nonneg (by0 - ay)).
        nia.
      }
      assert (by0 = ay).
      {
        pose proof (Z.square_nonneg (bx - ax)).
        pose proof (Z.square_nonneg (by0 - ay)).
        nia.
      }
      subst bx by0.
      apply point_cmp_xy_eq; reflexivity.
  }
  Exists pts_dedup pts_pivoted (sublist 0 unique_n pts_pivoted) (sublist unique_n n pts_pivoted) (point_mk (point_x (Znth 0 pts_pivoted inhabitant))
      (point_y (Znth 0 pts_pivoted inhabitant))).
  fold pts_pivoted.
  sep_apply_l_atomic (PointArray.full_split_to_seg pts unique_n n pts_pivoted).
  1:{ dump_pre_spatial; lia. }
  sep_apply_l_atomic (PointArray.seg_to_full pts 0 unique_n
    (sublist 0 unique_n pts_pivoted)).
  replace (pts + 0 * sizeof("Point")) with pts by lia.
  replace (unique_n - 0) with unique_n by lia.
  split_pure_spatial.
  - cancel (PointArray.full pts unique_n
      (sublist 0 unique_n pts_pivoted)).
    cancel (PointArray.seg pts unique_n n
      (sublist unique_n n pts_pivoted)).
    cancel (PointArray.undef_full hull n).
  - split_pures; dump_pre_spatial;
      try (rewrite Zlength_sublist; rewrite ?Hlen_pivoted; lia);
      try exact Hlen_pivoted;
      try exact Hbound_pivoted;
      try exact Hbound_prefix;
      try exact Hpivot_bound;
      try exact Hresult;
      try exact Hnodup_pivoted;
      try exact Hleft_sub;
      try exact Hpolar_safe;
      try lia; try nia; eauto.
Qed.
Lemma proof_of_graham_scan_dedup_entail_wit_2_2 : graham_scan_dedup_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH9 as Hresult.
  destruct PreH9 as [Hscan [_ [Hleft _]]].
  unfold point_dedup_scan_inv in Hscan.
  destruct Hscan as [_ [_ [_ [_ [Hnodup _]]]]].
  assert (Hleft_sub :
    leftmost
      (point_mk (point_x (Znth 0 pts_dedup inhabitant))
        (point_y (Znth 0 pts_dedup inhabitant)))
      (sublist 0 unique_n pts_dedup)).
  {
    rewrite point_mk_eta.
    rewrite (Znth_indep pts_dedup 0 inhabitant default_point) by lia.
    unfold point_leftmost_prefix in Hleft.
    destruct Hleft as [_ [Hretval_len Hmin]].
    unfold leftmost.
    apply Forall_Znth_intro with (d := default_point).
    intros i Hi.
    rewrite Zlength_sublist in Hi by lia.
    rewrite Znth_sublist by lia.
    replace (i + 0) with i by lia.
    rewrite <- PreH1.
    apply Hmin.
    lia.
  }
  Exists pts_dedup (point_swap pts_dedup 0 pivot_out) (sublist 0 unique_n pts_dedup) (sublist unique_n n pts_dedup) (point_mk (point_x (Znth 0 pts_dedup inhabitant))
      (point_y (Znth 0 pts_dedup inhabitant))).
  rewrite PreH1.
  repeat rewrite point_swap_0_0.
  sep_apply_l_atomic (PointArray.full_split_to_seg pts unique_n n pts_dedup).
  1:{ dump_pre_spatial; lia. }
  sep_apply_l_atomic (PointArray.seg_to_full pts 0 unique_n
    (sublist 0 unique_n pts_dedup)).
  replace (pts + 0 * sizeof("Point")) with pts by lia.
  replace (unique_n - 0) with unique_n by lia.
  split_pure_spatial.
  - cancel (PointArray.full pts unique_n
      (sublist 0 unique_n pts_dedup)).
    cancel (PointArray.seg pts unique_n n
      (sublist unique_n n pts_dedup)).
    cancel (PointArray.undef_full hull n).
  - split_pures; dump_pre_spatial;
      try (rewrite Zlength_sublist; lia);
      try (eapply points_in_bound_sublist; eauto; lia);
      try (eapply points_in_bound_Znth_point_mk; eauto; lia);
      try exact Hresult;
      try exact Hnodup;
      try exact Hleft_sub;
      try lia; try nia; eauto.
    + rewrite <- PreH1. exact Hresult.
    + unfold point_polar_cmp_safe_range.
      intros i j Hi Hj.
  unfold point_polar_cmp_safe_pair.
  rewrite (Znth_indep pts_dedup 0 inhabitant default_point) by lia.
  rewrite point_mk_eta.
  rewrite !Znth_sublist by lia.
  replace (i + 0) with i by lia.
  replace (j + 0) with j by lia.
  intros Hcol Hmid.
  unfold point_no_dup_prefix in Hnodup.
  destruct Hnodup as [_ Hnodup_no].
  destruct (Z.eq_dec i j) as [Hij_eq | Hij_neq].
  * subst j.
    apply point_cmp_xy_eq; reflexivity.
  * assert (Hnot_pivot_i :
      ~ point_same (Znth 0 pts_dedup default_point)
        (Znth i pts_dedup default_point)).
    { apply Hnodup_no; lia. }
    destruct (Znth 0 pts_dedup default_point) as [gx gy] eqn:Hgp.
    destruct (Znth i pts_dedup default_point) as [ax ay] eqn:Ha.
    destruct (Znth j pts_dedup default_point) as [bx by0] eqn:Hb.
    unfold point_colinear in Hcol.
    rewrite point_cross_unfold in Hcol.
    simpl in Hcol.
    unfold point_at_mid in Hmid.
    rewrite point_dot_unfold in Hmid.
    simpl in Hmid.
    change ((ax - gx) * (by0 - gy) - (ay - gy) * (bx - gx) = 0)
      in Hcol.
    change ((bx - ax) * (gx - ax) + (by0 - ay) * (gy - ay) = 0)
      in Hmid.
    assert (Hcross' :
      (ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax) = 0).
    {
      replace ((ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax))
        with ((ax - gx) * (by0 - gy) - (ay - gy) * (bx - gx))
        by ring.
      exact Hcol.
    }
    assert (Hdot' :
      (bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy) = 0).
    {
      replace ((bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy))
        with (- ((bx - ax) * (gx - ax) + (by0 - ay) * (gy - ay)))
        by ring.
      lia.
    }
    assert (Hnorm_pos :
      0 < (ax - gx) * (ax - gx) + (ay - gy) * (ay - gy)).
    {
      pose proof (Z.square_nonneg (ax - gx)).
      pose proof (Z.square_nonneg (ay - gy)).
      assert (ax <> gx \/ ay <> gy).
      {
        destruct (Z.eq_dec ax gx) as [Hax | Hax];
          destruct (Z.eq_dec ay gy) as [Hay | Hay]; try tauto.
        exfalso; apply Hnot_pivot_i.
        unfold point_same.
        simpl.
        split; symmetry; assumption.
      }
      nia.
    }
    set (diff := (bx - ax) * (bx - ax) + (by0 - ay) * (by0 - ay)).
    set (norm := (ax - gx) * (ax - gx) + (ay - gy) * (ay - gy)).
    assert (Hid :
      diff * norm =
      ((bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy)) *
      ((bx - ax) * (ax - gx) + (by0 - ay) * (ay - gy)) +
      ((ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax)) *
      ((ax - gx) * (by0 - ay) - (ay - gy) * (bx - ax))).
    { unfold diff, norm. ring. }
    rewrite Hdot', Hcross' in Hid.
    assert (Hprod_zero : diff * norm = 0) by lia.
    assert (Hdiff_nonneg : 0 <= diff).
    {
      unfold diff.
      pose proof (Z.square_nonneg (bx - ax)).
      pose proof (Z.square_nonneg (by0 - ay)).
      lia.
    }
    assert (Hnorm_pos' : 0 < norm) by (unfold norm; exact Hnorm_pos).
    assert (Hdiff_zero : diff = 0).
    {
      destruct (Z.eq_dec diff 0) as [Hz | Hnz]; [exact Hz |].
      assert (0 < diff) by lia.
      pose proof (Z.mul_pos_pos diff norm ltac:(lia) ltac:(lia)).
      lia.
    }
    unfold diff in Hdiff_zero.
    assert (bx = ax).
    {
      pose proof (Z.square_nonneg (bx - ax)).
      pose proof (Z.square_nonneg (by0 - ay)).
      nia.
    }
    assert (by0 = ay).
    {
      pose proof (Z.square_nonneg (bx - ax)).
      pose proof (Z.square_nonneg (by0 - ay)).
      nia.
    }
    subst bx by0.
    apply point_cmp_xy_eq; reflexivity.
Qed.

Lemma proof_of_graham_scan_dedup_entail_wit_3 : graham_scan_dedup_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hfirst_same :
    Znth 0 pts_out default_point = Znth 0 pts_pivot default_point).
  {
    unfold point_same_outside_range in PreH5.
    destruct PreH5 as [_ Hsame_out].
    specialize (Hsame_out 0 ltac:(rewrite PreH18; lia) ltac:(left; lia)).
    rewrite PreH19 in Hsame_out.
    rewrite Znth_sublist in Hsame_out by lia.
    replace (0 + 0) with 0 in Hsame_out by lia.
    exact Hsame_out.
  }
  assert (Hfirst_x : point_x (Znth 0 pts_out inhabitant) = gx).
  {
    rewrite (Znth_indep pts_out 0 inhabitant default_point) by lia.
    rewrite Hfirst_same.
    rewrite <- (Znth_indep pts_pivot 0 inhabitant default_point)
      by lia.
    exact PreH29.
  }
  assert (Hfirst_y : point_y (Znth 0 pts_out inhabitant) = gy).
  {
    rewrite (Znth_indep pts_out 0 inhabitant default_point) by lia.
    rewrite Hfirst_same.
    rewrite <- (Znth_indep pts_pivot 0 inhabitant default_point)
      by lia.
    exact PreH30.
  }
  assert (Hpts_out_cons :
    pts_out = point_mk gx gy :: sublist 1 unique_n pts_out).
  {
    eapply point_list_cons_sublist_1_by_fields
      with (n := unique_n) (d := inhabitant).
    - exact PreH1.
    - lia.
    - reflexivity.
    - exact Hfirst_x.
    - exact Hfirst_y.
  }
  assert (Htail_bound : points_in_bound (sublist 1 unique_n pts_out)).
  {
    eapply points_in_bound_sublist; eauto; lia.
  }
  assert (Hpivot_bound : point_in_bound (point_mk gx gy)).
  {
    rewrite <- PreH14.
    exact PreH24.
  }
  assert (Htail_polar_sorted :
    point_polar_sorted (point_mk gx gy) (sublist 1 unique_n pts_out)).
  {
    eapply point_sorted_range_tail_point_polar_sorted; eauto.
  }
  assert (Hleft_rev_tail :
    leftmost (point_mk gx gy) (rev (sublist 1 unique_n pts_out))).
  {
    apply leftmost_rev.
    eapply leftmost_sublist; eauto; lia.
  }
  Exists pts_dedup pts_pivot pts_out unique_prefix (sublist 1 unique_n pts_out) suffix (point_mk gx gy).
  sep_apply_l_atomic (PointArray.full_split_to_missing_i pts 0
    unique_n pts_out inhabitant).
  1:{ dump_pre_spatial; lia. }
  change (StorePointAsElement.storeA pts 0 (Znth 0 pts_out inhabitant))
    with (store_point (pts + 0 * sizeof("Point"))
      (Znth 0 pts_out inhabitant)).
  replace (pts + 0 * sizeof("Point")) with pts by lia.
  replace (Znth 0 pts_out inhabitant) with (point_mk gx gy).
  2:{
    apply point_eq_by_xy; simpl; symmetry; assumption.
  }
  rewrite Hpts_out_cons at 1.
  sep_apply_l_atomic (PointArray.missing_i_to_seg_head pts 0
    unique_n (point_mk gx gy) (sublist 1 unique_n pts_out)).
  sep_apply_l_atomic (PointArray.seg_to_full pts 1 unique_n
    (sublist 1 unique_n pts_out)).
  change (sizeof(struct "Point")) with (sizeof("Point")).
  sep_apply_l_atomic (PointArray.undef_full_split_to_undef_seg
    hull unique_n n).
  1:{ dump_pre_spatial; lia. }
  replace (unique_n - 1 + 1) with unique_n by lia.
  split_pure_spatial; [cancel |].
  repeat split_pures; dump_pre_spatial;
    try (rewrite Zlength_sublist; lia);
    try exact PreH4;
    try exact PreH7;
    try exact PreH8;
    try exact PreH9;
    try exact PreH10;
    try exact PreH15;
    try exact PreH16;
    try exact PreH18;
    try exact PreH19;
    try exact PreH20;
    try exact PreH25;
    try exact Hfirst_x;
    try exact Hfirst_y;
    try exact Htail_bound;
    try exact Hpivot_bound;
    try exact Htail_polar_sorted;
    try exact Hleft_rev_tail;
    try lia; try nia; eauto.
Qed.
Lemma proof_of_graham_scan_dedup_entail_wit_4 : graham_scan_dedup_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst tail.
  replace (unique_n - 1 + 1) with unique_n by lia.
  prop_apply (PointArray.undef_seg_valid hull retval unique_n); Intros.
  assert (Hret_nonneg : 0 <= retval).
  {
    rewrite PreH1.
    apply Zlength_nonneg.
  }
  assert (Hpts_pivot_len : Zlength pts_pivot = n).
  {
    rewrite PreH10.
    rewrite Zlength_point_swap.
    exact PreH11.
  }
  pose proof PreH22 as Hdedup.
  unfold point_dedup_result in Hdedup.
  destruct Hdedup as [Hscan [_ [Hleft Hall]]].
  unfold point_dedup_scan_inv in Hscan.
  destruct Hscan as [_ [_ [_ [Hperm_l_dedup _]]]].
  assert (Hpivot_bounds : 0 <= pivot_idx < unique_n).
  {
    unfold point_leftmost_prefix in Hleft.
    lia.
  }
  assert (Hsorted_cons : pts_sorted = pivot0 :: tail_sorted).
  {
    eapply point_list_cons_sublist_1_by_fields
      with (n := unique_n) (d := inhabitant).
    - exact PreH12.
    - lia.
    - exact PreH16.
    - rewrite PreH9. exact PreH28.
    - rewrite PreH9. exact PreH29.
  }
  unfold point_permutation in PreH24.
  assert (Hprefix_in_unique :
    forall j,
      0 <= j < unique_n ->
      In (Znth j pts_dedup default_point) unique_prefix).
  {
    intros j Hj.
    assert (Hj_len : 0 <= j < Zlength pts_dedup) by lia.
    assert (Hpiv_len : 0 <= pivot_idx < Zlength pts_dedup) by lia.
    destruct (Z.eq_dec j 0) as [Hj0 | Hj0].
    - subst j.
      assert (Hidx : 0 <= pivot_idx < Zlength unique_prefix) by lia.
      pose proof (Znth_In_range unique_prefix pivot_idx default_point Hidx)
        as Hin.
      replace (Znth pivot_idx unique_prefix default_point)
        with (Znth 0 pts_dedup default_point) in Hin.
      + exact Hin.
      + rewrite PreH15.
        rewrite Znth_sublist by lia.
        replace (pivot_idx + 0) with pivot_idx by lia.
        rewrite PreH10.
        symmetry.
        apply point_swap_Znth_right_index; lia.
    - destruct (Z.eq_dec j pivot_idx) as [Hjp | Hjp].
      + subst j.
        assert (Hidx : 0 <= 0 < Zlength unique_prefix) by lia.
        pose proof (Znth_In_range unique_prefix 0 default_point Hidx)
          as Hin.
        replace (Znth 0 unique_prefix default_point)
          with (Znth pivot_idx pts_dedup default_point) in Hin.
        * exact Hin.
        * rewrite PreH15.
          rewrite Znth_sublist by lia.
          replace (0 + 0) with 0 by lia.
          rewrite PreH10.
          symmetry.
          apply point_swap_Znth_left_index; lia.
      + assert (Hidx : 0 <= j < Zlength unique_prefix) by lia.
        pose proof (Znth_In_range unique_prefix j default_point Hidx)
          as Hin.
        replace (Znth j unique_prefix default_point)
          with (Znth j pts_dedup default_point) in Hin.
        * exact Hin.
        * rewrite PreH15.
          rewrite Znth_sublist by lia.
          replace (j + 0) with j by lia.
          rewrite PreH10.
          symmetry.
          apply point_swap_Znth_other_index; lia.
  }
  assert (Hprefix_in_base :
    forall j,
      0 <= j < unique_n ->
      In (Znth j pts_dedup default_point) (pivot0 :: tail_sorted)).
  {
    intros j Hj.
    assert (Hin_sorted : In (Znth j pts_dedup default_point) pts_sorted).
    {
      eapply Permutation_in.
      - exact PreH24.
      - apply Hprefix_in_unique. exact Hj.
    }
    rewrite Hsorted_cons in Hin_sorted.
    exact Hin_sorted.
  }
  assert (Hbase_bound : points_in_bound (pivot0 :: tail_sorted)).
  {
    unfold points_in_bound.
    constructor; assumption.
  }
  assert (Hbase_bound_forall :
    forall p, In p (pivot0 :: tail_sorted) -> point_in_bound p).
  {
    unfold points_in_bound in Hbase_bound.
    rewrite Forall_forall in Hbase_bound.
    exact Hbase_bound.
  }
  pose proof Hall as Hall_all.
  unfold point_unique_prefix_represents_all in Hall_all.
  destruct Hall_all as [_ Hall_all].
  assert (Hdedup_bound : points_in_bound pts_dedup).
  {
    unfold points_in_bound.
    apply Forall_Znth_intro with (d := default_point).
    intros k Hk.
    destruct (Hall_all k Hk) as [j [Hj Hsame]].
    assert (Hrep_bound :
      point_in_bound (Znth j pts_dedup default_point)).
    {
      apply Hbase_bound_forall.
      apply Hprefix_in_base.
      exact Hj.
    }
    assert (Hsame_eq :
      Znth k pts_dedup default_point = Znth j pts_dedup default_point).
    {
      unfold point_same in Hsame.
      destruct Hsame as [Hx Hy].
      apply point_eq_by_xy; symmetry; assumption.
    }
    rewrite Hsame_eq.
    exact Hrep_bound.
  }
  assert (Hpts_pivot_bound : points_in_bound pts_pivot).
  {
    rewrite PreH10.
    eapply points_in_bound_point_swap; eauto; lia.
  }
  assert (Hsuffix_bound : points_in_bound suffix).
  {
    rewrite PreH17.
    eapply points_in_bound_sublist; eauto.
    - lia.
    - rewrite Hpts_pivot_len. lia.
  }
  assert (Hpts_out_bound :
    points_in_bound ((pivot0 :: tail_sorted) ++ suffix)).
  {
    unfold points_in_bound.
    apply Forall_app.
    split.
    - exact Hbase_bound.
    - exact Hsuffix_bound.
  }
  assert (Hpts_out_len :
    Zlength ((pivot0 :: tail_sorted) ++ suffix) = n).
  {
    rewrite Zlength_app, Zlength_cons.
    rewrite PreH14.
    rewrite PreH17.
    rewrite Zlength_sublist by lia.
    lia.
  }
  assert (Hcovered :
    forall q,
      In q pts_l ->
      exists r, In r (pivot0 :: tail_sorted) /\ q = r).
  {
    intros q Hqin.
    assert (Hq_dedup : In q pts_dedup).
    {
      eapply Permutation_in.
      - exact Hperm_l_dedup.
      - exact Hqin.
    }
    destruct (In_Znth_Zlength pts_dedup q default_point Hq_dedup)
      as [k [Hk Hkq]].
    destruct (Hall_all k Hk) as [j [Hj Hsame]].
    exists (Znth j pts_dedup default_point).
    split.
    - apply Hprefix_in_base. exact Hj.
    - rewrite <- Hkq.
      unfold point_same in Hsame.
      destruct Hsame as [Hx Hy].
      apply point_eq_by_xy; symmetry; assumption.
  }
  assert (Hdedup_hull : is_convex_hull pts_l hull_out).
  {
    unfold is_convex_hull in *.
    destruct PreH4 as [Hhull | Hhull].
    - left.
      unfold Maximality.is_convex_hull in *.
      destruct Hhull as [Hconv Hmax].
      split; [exact Hconv |].
      unfold Maximality.is_max_hull'_edges in *.
      rewrite Forall_forall in *.
      intros q Hqin.
      destruct (Hcovered q Hqin) as [r [Hr Hqr]].
      subst q.
      apply Hmax.
      exact Hr.
    - right.
      unfold Maximality.is_convex_hull in *.
      destruct Hhull as [Hconv Hmax].
      split; [exact Hconv |].
      unfold Maximality.is_max_hull'_edges in *.
      rewrite Forall_forall in *.
      intros q Hqin.
      destruct (Hcovered q Hqin) as [r [Hr Hqr]].
      subst q.
      apply Hmax.
      exact Hr.
  }
  Exists ((pivot0 :: tail_sorted) ++ suffix) hull_out.
  change (sizeof(struct "Point")) with (sizeof("Point")).
  replace (pts + 1 * sizeof("Point"))
    with (pts + sizeof("Point")) by ring.
  sep_apply_l_atomic (point_array_cons_full pts unique_n pivot0 tail_sorted).
  1:{ dump_pre_spatial; lia. }
  sep_apply_l_atomic (PointArray.seg_to_full pts unique_n n suffix).
  sep_apply_l_atomic (PointArray.full_merge_to_full pts unique_n n
    (pivot0 :: tail_sorted) suffix).
  1:{ dump_pre_spatial; lia. }
  sep_apply_l_atomic (PointArray.undef_seg_merge_to_undef_seg
    hull retval unique_n n).
  1:{ dump_pre_spatial; lia. }
  split_pure_spatial; [cancel |].
  repeat split_pures; dump_pre_spatial;
    try exact Hpts_out_len;
    try exact Hret_nonneg;
    try exact Hpts_out_bound;
    try exact Hdedup_hull;
    try lia.
Qed.
Lemma proof_of_build_hull_from_sorted_tail_dedup_low_level_spec_entail_high_level_spec : build_hull_from_sorted_tail_dedup_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists pivot0 l n_full
    (fun _ stk => is_convex_hull
       (pivot0 :: l) (rev stk)).
  split_pure_spatial.
  - cancel (store_point pivot pivot0).
    cancel (PointArray.full sorted_tail tail_n l).
    cancel (PointArray.undef_seg hull 0 (tail_n + 1)).
    cancel (PointArray.undef_seg hull (tail_n + 1)
      n_full).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros stk. Intros.
    Exists (rev stk).
    repeat progress (split_pure_spatial || split_pures).
    + cancel (store_point pivot pivot0).
      cancel (PointArray.full sorted_tail tail_n l).
      cancel (PointArray.seg hull 0 retval (rev stk)).
      cancel (PointArray.undef_seg hull retval (tail_n + 1)).
      cancel (PointArray.undef_seg hull (tail_n + 1)
        n_full).
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      apply safeExec_ret in H11 as (stk_final & Hstk & Hpost).
      sets_unfold in Hpost.
      hnf in Hstk. subst stk_final.
      exact Hpost.
  - repeat progress (split_pure_spatial || split_pures).
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      eapply safeExec_X_subset.
      * apply Hoare_result_state.
        apply point_polar_sorted_build_hull_convex_hull_rev_stack.
        -- exact H4.
        -- intro Hnil.
           subst l.
           rewrite Zlength_nil in H2.
           lia.
        -- exact H3.
      * apply safeExec_result_state.
        exists empty_point_stack.
        unfold empty_point_stack.
        reflexivity.
Qed.

