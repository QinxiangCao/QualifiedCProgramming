From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import graham_scan_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.convex_hull.graham_scan_proof_manual2.

Lemma proof_of_swap_points_return_wit_1_split_goal_1 : swap_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_swap.
  repeat rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite replace_Znth_twice by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite (Znth_indep pts_l i inhabitant default_point) by lia.
  repeat rewrite (Znth_indep pts_l j inhabitant default_point) by lia.
  simpl.
  replace (point_mk (Znth i pts_l default_point).(x)
                    (Znth i pts_l default_point).(y))
    with (Znth i pts_l default_point)
    by (apply point_eq_by_xy; reflexivity).
  replace (point_mk (Znth j pts_l default_point).(x)
                    (Znth j pts_l default_point).(y))
    with (Znth j pts_l default_point)
    by (apply point_eq_by_xy; reflexivity).
  reflexivity.
Qed.

Lemma proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_swap_points_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_1_split_goal_1 : partition_polar_points_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv.
  unfold point_permutation.
  unfold point_same_outside_range.
  split.
  - apply Permutation_refl.
  - split.
    + split.
      * reflexivity.
      * intros k Hk _. reflexivity.
    + split.
      * rewrite (Znth_indep pts_l high inhabitant default_point) by lia.
        destruct (Znth high pts_l default_point); reflexivity.
      * split; intros k Hk; lia.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_1_split_goal_2 : partition_polar_points_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply points_in_bound_Znth_point_mk; eauto; lia.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_1_split_goal_3 : partition_polar_points_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_partition_polar_points_entail_wit_1_split_goal_4 : partition_polar_points_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_partition_polar_points_entail_wit_1 : partition_polar_points_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_polar_points_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_partition_polar_points_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_partition_polar_points_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_partition_polar_points_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1_split_goal_1 : partition_polar_points_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  split.
  - eapply Permutation_trans.
    + exact Hperm.
    + eapply point_swap_permutation; lia.
  - split.
    + eapply point_same_outside_range_point_swap_inside; eauto; lia.
    + split.
      * rewrite point_swap_Znth_other_index by lia.
        exact Hpivot.
      * split.
        -- intros k Hk.
           destruct (Z.eq_dec k (i + 1)) as [Hki | Hki].
           ++ subst k.
              rewrite point_swap_Znth_left_index by lia.
              replace (Znth j pts_cur default_point)
                with (point_mk (point_x (Znth j pts_cur inhabitant))
                               (point_y (Znth j pts_cur inhabitant))).
              2:{
                rewrite (Znth_indep pts_cur j inhabitant default_point)
                  by lia.
                destruct (Znth j pts_cur default_point); reflexivity.
              }
              match goal with
              | Hret_le : retval <= 0,
                Hret_eq : retval =
                  point_cmp_polar (point_mk gx gy)
                    (point_mk (point_x (Znth j pts_cur inhabitant))
                              (point_y (Znth j pts_cur inhabitant)))
                    (point_mk pivot_x pivot_y) |- _ =>
                  rewrite <- Hret_eq; exact Hret_le
              end.
           ++ rewrite point_swap_Znth_other_index by lia.
              apply Hle. lia.
        -- intros k Hk.
           destruct (Z.eq_dec k j) as [Hkj | Hkj].
           ++ subst k.
              rewrite point_swap_Znth_right_index by lia.
              apply Hgt. lia.
           ++ rewrite point_swap_Znth_other_index by lia.
              apply Hgt. lia.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1_split_goal_2 : partition_polar_points_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply leftmost_permutation.
  - eapply point_swap_permutation; lia.
  - assumption.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1_split_goal_3 : partition_polar_points_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply points_in_bound_point_swap; eauto; lia.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1_split_goal_4 : partition_polar_points_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (Znth_indep (point_swap pts_cur (i + 1) j)
            high inhabitant default_point)
    by (rewrite Zlength_point_swap; lia).
  rewrite point_swap_Znth_other_index by lia.
  rewrite <- (Znth_indep pts_cur high inhabitant default_point)
    by lia.
  assumption.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1_split_goal_5 : partition_polar_points_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (Znth_indep (point_swap pts_cur (i + 1) j)
            high inhabitant default_point)
    by (rewrite Zlength_point_swap; lia).
  rewrite point_swap_Znth_other_index by lia.
  rewrite <- (Znth_indep pts_cur high inhabitant default_point)
    by lia.
  assumption.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1_split_goal_6 : partition_polar_points_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_point_swap. assumption.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_1 : partition_polar_points_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_polar_points_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_partition_polar_points_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_partition_polar_points_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_partition_polar_points_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_partition_polar_points_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_partition_polar_points_entail_wit_2_1_split_goal_6.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_2_split_goal_1 : partition_polar_points_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  split; [exact Hperm|].
  split; [exact Hsame|].
  split; [exact Hpivot|].
  split.
  - intros k Hk.
    destruct (Z_lt_ge_dec k (i + 1)) as [Hklt | Hkge].
    + apply Hle. lia.
    + assert (k = i + 1) by lia.
      subst k.
      match goal with
      | Hij : i + 1 = j |- _ => rewrite Hij
      end.
      replace (Znth j pts_cur default_point)
        with (point_mk (point_x (Znth j pts_cur inhabitant))
                       (point_y (Znth j pts_cur inhabitant))).
	      2:{
	        rewrite (Znth_indep pts_cur j inhabitant default_point) by lia.
	        destruct (Znth j pts_cur default_point); reflexivity.
	      }
	      match goal with
	      | Hret_le : retval <= 0,
	        Hret_eq : retval =
	          point_cmp_polar (point_mk gx gy)
	            (point_mk (point_x (Znth j pts_cur inhabitant))
	                      (point_y (Znth j pts_cur inhabitant)))
	            (point_mk pivot_x pivot_y) |- _ =>
	          rewrite <- Hret_eq; exact Hret_le
	      end.
  - intros k Hk.
    lia.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_2 : partition_polar_points_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_partition_polar_points_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_3_split_goal_1 : partition_polar_points_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  split; [exact Hperm|].
  split; [exact Hsame|].
  split; [exact Hpivot|].
  split.
  - intros k Hk.
    apply Hle. lia.
  - intros k Hk.
    destruct (Z.eq_dec k j) as [Hkj | Hkj].
    + subst k.
      rewrite <- Hpivot.
      replace (Znth j pts_cur default_point)
        with (point_mk (point_x (Znth j pts_cur inhabitant))
                       (point_y (Znth j pts_cur inhabitant))).
      2:{
        rewrite (Znth_indep pts_cur j inhabitant default_point) by lia.
        destruct (Znth j pts_cur default_point); reflexivity.
      }
      eapply point_cmp_polar_gt_flip_under_leftmost
        with (l := pts_cur).
      * eassumption.
      * replace (point_mk (point_x (Znth j pts_cur inhabitant))
                         (point_y (Znth j pts_cur inhabitant)))
          with (Znth j pts_cur default_point).
        -- apply Znth_In_range. lia.
        -- rewrite (Znth_indep pts_cur j inhabitant default_point)
             by lia.
           destruct (Znth j pts_cur default_point); reflexivity.
	      * apply Znth_In_range. lia.
	      * rewrite Hpivot.
	        match goal with
	        | Hret_gt : retval > 0,
	          Hret_eq : retval =
	            point_cmp_polar (point_mk gx gy)
	              (point_mk (point_x (Znth j pts_cur inhabitant))
	                        (point_y (Znth j pts_cur inhabitant)))
	              (point_mk pivot_x pivot_y) |- _ =>
	            rewrite <- Hret_eq; exact Hret_gt
	        end.
    + apply Hgt. lia.
Qed.

Lemma proof_of_partition_polar_points_entail_wit_2_3 : partition_polar_points_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_partition_polar_points_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1_split_goal_1 : partition_polar_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  unfold point_polar_partitioned_at.
  assert (Hj_high : j = high) by lia.
  subst j.
  rewrite point_swap_Znth_left_index by lia.
  rewrite Hpivot.
  repeat split; try lia.
  - apply Forall_Znth_intro with (d := default_point).
    intros k Hk.
    rewrite Zlength_sublist in Hk by (try rewrite Zlength_point_swap; lia).
    rewrite Znth_sublist by (try rewrite Zlength_point_swap; lia).
    rewrite point_swap_Znth_other_index by lia.
    apply Hle. lia.
  - apply Forall_Znth_intro with (d := default_point).
    intros k Hk.
    rewrite Zlength_sublist in Hk by (try rewrite Zlength_point_swap; lia).
    rewrite Znth_sublist by (try rewrite Zlength_point_swap; lia).
    destruct (Z.eq_dec (i + 1 + 1 + k) high) as [Hkh | Hkh].
    + replace (k + (i + 1 + 1)) with high by lia.
      rewrite point_swap_Znth_right_index by lia.
      apply Hgt. lia.
    + rewrite point_swap_Znth_other_index by lia.
      apply Hgt. lia.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1_split_goal_2 : partition_polar_points_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  eapply point_same_outside_range_point_swap_inside; eauto; lia.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1_split_goal_3 : partition_polar_points_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  eapply Permutation_trans; [exact Hperm |].
  eapply point_swap_permutation; lia.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1_split_goal_4 : partition_polar_points_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply leftmost_permutation.
  - eapply point_swap_permutation; lia.
  - eauto.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1_split_goal_5 : partition_polar_points_return_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply points_in_bound_point_swap; eauto; lia.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1_split_goal_6 : partition_polar_points_return_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_point_swap. assumption.
Qed.

Lemma proof_of_partition_polar_points_return_wit_1 : partition_polar_points_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_polar_points_return_wit_1_split_goal_1.
  - Goal_apply proof_of_partition_polar_points_return_wit_1_split_goal_2.
  - Goal_apply proof_of_partition_polar_points_return_wit_1_split_goal_3.
  - Goal_apply proof_of_partition_polar_points_return_wit_1_split_goal_4.
  - Goal_apply proof_of_partition_polar_points_return_wit_1_split_goal_5.
  - Goal_apply proof_of_partition_polar_points_return_wit_1_split_goal_6.
Qed.

Lemma proof_of_partition_polar_points_return_wit_2_split_goal_1 : partition_polar_points_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  unfold point_polar_partitioned_at.
  assert (Hj_high : j = high) by lia.
  assert (Hpivot_idx : i + 1 = high) by lia.
  rewrite Hpivot_idx.
  rewrite Hpivot.
  repeat split; try lia.
  - apply Forall_Znth_intro with (d := default_point).
    intros k Hk.
    rewrite Zlength_sublist in Hk by lia.
    rewrite Znth_sublist by lia.
    apply Hle.
    lia.
  - rewrite (@Zsublist_nil Point pts_cur (high + 1) (high + 1))
      by lia.
    constructor.
Qed.

Lemma proof_of_partition_polar_points_return_wit_2_split_goal_2 : partition_polar_points_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  rewrite PreH1.
  exact Hsame.
Qed.

Lemma proof_of_partition_polar_points_return_wit_2_split_goal_3 : partition_polar_points_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_polar_partition_scan_inv in *.
  match goal with
  | Hscan : point_permutation _ _ /\ _ |- _ =>
      destruct Hscan as [Hperm [Hsame [Hpivot [Hle Hgt]]]]
  end.
  exact Hperm.
Qed.

Lemma proof_of_partition_polar_points_return_wit_2 : partition_polar_points_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_partition_polar_points_return_wit_2_split_goal_1.
  - Goal_apply proof_of_partition_polar_points_return_wit_2_split_goal_2.
  - Goal_apply proof_of_partition_polar_points_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_partition_polar_points_partial_solve_wit_5_pure_split_goal_1 : partition_polar_points_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  eapply points_in_bound_Znth_point_mk; eauto; lia.
Qed.

Lemma proof_of_partition_polar_points_partial_solve_wit_5_pure : partition_polar_points_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_partition_polar_points_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_1_split_goal_1 : quicksort_polar_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hpart3 :
      point_polar_partitioned_at (point_mk gx gy)
        pts_out_2 left right retval).
  {
    eapply point_polar_partitioned_at_preserved_by_left;
      [exact PreH11 | lia | exact PreH12 | lia | exact PreH22].
  }
  assert (Hpart4 :
      point_polar_partitioned_at (point_mk gx gy)
        pts_out_3 left right retval).
  {
    eapply point_polar_partitioned_at_preserved_by_right;
      [exact PreH4 | lia | exact PreH5 | lia | exact Hpart3].
  }
  assert (Hleft_sorted4 :
      point_sorted_range (point_mk gx gy)
        pts_out_3 left (retval - 1)).
  {
    eapply point_sorted_range_ext with (l := pts_out_2).
    - lia.
    - lia.
    - destruct PreH5 as [Hlen34 _]. exact Hlen34.
    - intros k Hk.
      destruct PreH5 as [_ Hsame34].
      apply Hsame34; [lia | left; lia].
    - exact PreH13.
  }
  eapply point_sorted_range_partition_merge with (p := retval);
    try eassumption; lia.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_1_split_goal_2 : quicksort_polar_points_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_trans; [exact PreH21 |].
  eapply point_same_outside_range_trans.
  - eapply (point_same_outside_range_weaken
              pts_out pts_out_2 left (retval - 1) left right);
      [lia | lia | exact PreH12].
  - eapply (point_same_outside_range_weaken
              pts_out_2 pts_out_3 (retval + 1) right left right);
      [lia | lia | exact PreH5].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_1_split_goal_3 : quicksort_polar_points_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_permutation in *.
  eapply Permutation_trans; [eassumption |].
  eapply Permutation_trans; [eassumption | eassumption].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_1 : quicksort_polar_points_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_1_split_goal_1.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_1_split_goal_2.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_2_split_goal_1 : quicksort_polar_points_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hpart3 :
      point_polar_partitioned_at (point_mk gx gy)
        pts_out_2 left right retval).
  {
    eapply point_polar_partitioned_at_preserved_by_right;
      [exact PreH4 | lia | exact PreH5 | lia | exact PreH16].
  }
  eapply point_sorted_range_from_right_boundary with (p := retval);
    [lia | lia | lia | exact Hpart3 | exact PreH6].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_2_split_goal_2 : quicksort_polar_points_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_trans; [exact PreH15 |].
  eapply (point_same_outside_range_weaken
            pts_out pts_out_2 (retval + 1) right left right);
    [lia | lia | exact PreH5].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_2_split_goal_3 : quicksort_polar_points_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_permutation in *.
  eapply Permutation_trans; [eassumption | eassumption].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_2 : quicksort_polar_points_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_2_split_goal_1.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_2_split_goal_2.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_3_split_goal_1 : quicksort_polar_points_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hpart3 :
      point_polar_partitioned_at (point_mk gx gy)
        pts_out_2 left right retval).
  {
    eapply point_polar_partitioned_at_preserved_by_left;
      [exact PreH5 | lia | exact PreH6 | lia | exact PreH16].
  }
  eapply point_sorted_range_from_left_boundary with (p := retval);
    [lia | lia | lia | exact Hpart3 | exact PreH7].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_3_split_goal_2 : quicksort_polar_points_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply point_same_outside_range_trans; [exact PreH15 |].
  eapply (point_same_outside_range_weaken
            pts_out pts_out_2 left (retval - 1) left right);
    [lia | lia | exact PreH6].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_3_split_goal_3 : quicksort_polar_points_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_permutation in *.
  eapply Permutation_trans; [eassumption | eassumption].
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_3 : quicksort_polar_points_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_3_split_goal_1.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_3_split_goal_2.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_3_split_goal_3.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_4_split_goal_1 : quicksort_polar_points_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_sorted_range. intros.
  assert (i = j) as Hij.
  { lia. }
  subst.
  rewrite point_cmp_polar_refl. lia.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_4_split_goal_2 : quicksort_polar_points_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_same_outside_range.
  split; [reflexivity|]. intros; reflexivity.
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_4_split_goal_3 : quicksort_polar_points_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_quicksort_polar_points_return_wit_4 : quicksort_polar_points_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_4_split_goal_1.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_4_split_goal_2.
  - Goal_apply proof_of_quicksort_polar_points_return_wit_4_split_goal_3.
Qed.
