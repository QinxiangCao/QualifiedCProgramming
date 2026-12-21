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

Lemma proof_of_cmp_polar_entail_wit_2_split_goal_1 : cmp_polar_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_colinear.
  rewrite <- point_cross_by_value_point.
  simpl in *.
  nia.
Qed.

Lemma proof_of_cmp_polar_entail_wit_2_split_goal_2 : cmp_polar_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite <- point_cross_by_value_point.
  simpl in *.
  nia.
Qed.

Lemma proof_of_cmp_polar_entail_wit_2 : cmp_polar_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_cmp_polar_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_cmp_polar_entail_wit_3_split_goal_1 : cmp_polar_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_cmp_polar_entail_wit_3 : cmp_polar_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_1_split_goal_1 : cmp_polar_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  unfold point_colinear in PreH5.
  rewrite PreH5.
  destruct (Z_gt_dec 0 0); [nia |].
  destruct (Z_lt_dec 0 0); [nia |].
  rewrite <- PreH3.
  destruct (Z_gt_dec mid 0); [nia |].
  destruct (Z_lt_dec mid 0); [nia |].
  assert (Hmid0 :
    point_at_mid (point_mk gp_x gp_y)
      (point_mk a_x a_y) (point_mk b_x b_y) = 0) by nia.
  pose proof (PreH9 PreH5 Hmid0) as Hxy.
  rewrite Hxy.
  reflexivity.
Qed.

Lemma proof_of_cmp_polar_return_wit_1 : cmp_polar_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_2_split_goal_1 : cmp_polar_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  unfold point_colinear in PreH5.
  rewrite PreH5.
  destruct (Z_gt_dec 0 0); [nia |].
  destruct (Z_lt_dec 0 0); [nia |].
  rewrite <- PreH3.
  destruct (Z_gt_dec mid 0); [nia |].
  destruct (Z_lt_dec mid 0); [reflexivity | nia].
Qed.

Lemma proof_of_cmp_polar_return_wit_2 : cmp_polar_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_3_split_goal_1 : cmp_polar_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  unfold point_colinear in PreH4.
  rewrite PreH4.
  destruct (Z_gt_dec 0 0); [nia |].
  destruct (Z_lt_dec 0 0); [nia |].
  rewrite <- PreH2.
  destruct (Z_gt_dec mid 0); [reflexivity | nia].
Qed.

Lemma proof_of_cmp_polar_return_wit_3 : cmp_polar_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_4_split_goal_1 : cmp_polar_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  replace (point_cross (point_mk gp_x gp_y)
             (point_mk a_x a_y) (point_mk b_x b_y))
    with retval.
  - destruct (Z_gt_dec retval 0); [nia |].
    destruct (Z_lt_dec retval 0); nia.
  - rewrite <- point_cross_by_value_point.
    simpl.
    nia.
Qed.

Lemma proof_of_cmp_polar_return_wit_4 : cmp_polar_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_return_wit_5_split_goal_1 : cmp_polar_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold point_cmp_polar.
  replace (point_cross (point_mk gp_x gp_y)
             (point_mk a_x a_y) (point_mk b_x b_y))
    with retval.
  - destruct (Z_gt_dec retval 0); nia.
  - rewrite <- point_cross_by_value_point.
    simpl.
    nia.
Qed.

Lemma proof_of_cmp_polar_return_wit_5 : cmp_polar_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_polar_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_1 : cmp_polar_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_2 : cmp_polar_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_3 : cmp_polar_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_4 : cmp_polar_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_5 : cmp_polar_partial_solve_wit_1_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_6 : cmp_polar_partial_solve_wit_1_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_7 : cmp_polar_partial_solve_wit_1_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_8 : cmp_polar_partial_solve_wit_1_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_9 : cmp_polar_partial_solve_wit_1_pure_split_goal_9.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_10 : cmp_polar_partial_solve_wit_1_pure_split_goal_10.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_11 : cmp_polar_partial_solve_wit_1_pure_split_goal_11.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_12 : cmp_polar_partial_solve_wit_1_pure_split_goal_12.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_1_pure : cmp_polar_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_4.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_5.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_6.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_7.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_8.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_9.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_10.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_11.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_1_pure_split_goal_12.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_1 : cmp_polar_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_2 : cmp_polar_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_3 : cmp_polar_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_4 : cmp_polar_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_5 : cmp_polar_partial_solve_wit_2_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_6 : cmp_polar_partial_solve_wit_2_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_7 : cmp_polar_partial_solve_wit_2_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_8 : cmp_polar_partial_solve_wit_2_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_9 : cmp_polar_partial_solve_wit_2_pure_split_goal_9.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_10 : cmp_polar_partial_solve_wit_2_pure_split_goal_10.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_11 : cmp_polar_partial_solve_wit_2_pure_split_goal_11.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_12 : cmp_polar_partial_solve_wit_2_pure_split_goal_12.
Proof.
  LLM_pre_process ltac:(int_auto);
    unfold point_in_bound, Point_Order.point_in_bound in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    assumption.
Qed.

Lemma proof_of_cmp_polar_partial_solve_wit_2_pure : cmp_polar_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_4.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_5.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_6.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_7.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_8.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_9.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_10.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_11.
  - Goal_apply proof_of_cmp_polar_partial_solve_wit_2_pure_split_goal_12.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_entail_wit_1 : build_hull_from_sorted_tail_dedup_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (pivot0 :: nil).
  cbn [rev app].
  split_pure_spatial.
  - cancel (PointArray.full sorted_tail tail_n l).
    cancel (PointArray.undef_seg hull (tail_n + 1) n_full).
    cancel (PointArray.undef_seg hull (0 + 1) (tail_n + 1)).
    pose proof (store_point_fold pivot pivot0) as Hpivot.
    simpl eval_addr_expr in Hpivot |- *.
    sep_apply_l_atomic Hpivot.
    cancel (store_point pivot pivot0).
    exact (PointArray.seg_single hull 0 pivot0).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + simpl. unfold points_in_bound. constructor; auto.
    + match goal with
    | Hsafe : safeExec _ (build_hull _ _) _ |- _ =>
        unfold build_hull in Hsafe at 1;
        unfold Graham_Scan_M.build_hull in Hsafe
    end.
    unfold build_hull_c_iter.
    rewrite sublist_self.
    2: reflexivity.
    match goal with
    | Hsafe : safeExec _ (_ ;; _) _ |- _ =>
        eapply safeExec_update'_bind in Hsafe
    end.
    eapply safeExec_conseq; try eassumption.
    intros s [s0 [Hs _]]. subst s. reflexivity.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_entail_wit_2 : build_hull_from_sorted_tail_dedup_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists stk.
  split_pure_spatial.
  - cancel (PointArray.full sorted_tail tail_n l).
    cancel (PointArray.seg hull 0 (top + 1) (rev stk)).
    cancel (PointArray.undef_seg hull (top + 1) (tail_n + 1)).
    cancel (PointArray.undef_seg hull (tail_n + 1) n_full).
    unfold store_point. cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    match goal with
    | Hsafe : safeExec _ (build_hull_c_iter _ _) _ |- _ =>
        unfold build_hull_c_iter in Hsafe at 1;
        rewrite (sublist_split i (Zlength l) (i + 1) l) in Hsafe
    end.
    2: lia.
    match goal with
    | Hsafe : safeExec _ _ _ |- _ =>
        rewrite (sublist_single default_point i l) in Hsafe
    end.
    2: lia.
    all: try lia.
    match goal with
    | Hsafe : safeExec _ _ _ |- _ =>
        simpl in Hsafe;
        unfold Graham_Scan_M.step_p at 1 in Hsafe
    end.
    unfold build_hull_c_step, build_hull_c_next, build_hull_c_iter.
    eapply safeExec_proequiv.
    + eapply bind_equiv.
      * reflexivity.
      * intros []. reflexivity.
    + match goal with
      | Hsafe : safeExec _ _ _ |- _ => exact Hsafe
      end.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_entail_wit_3 : build_hull_from_sorted_tail_dedup_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hlen : top + 1 = Zlength (rev stk) |- _ =>
      pose proof Hlen as Hstk_len
  | Hlen : Zlength (rev stk) = top + 1 |- _ =>
      pose proof eq_sym Hlen as Hstk_len
  end.
  destruct stk as [| t [| s T]].
  - simpl in Hstk_len. rewrite Zlength_nil in Hstk_len. lia.
  - simpl in Hstk_len. rewrite Zlength_cons, Zlength_nil in Hstk_len. lia.
  - pose proof (rev_stack_pop_top t s T top Hstk_len) as Htop_pop.
    Exists (s :: T).
    split_pure_spatial.
    + change (rev (t :: s :: T)) with (rev (s :: T) ++ t :: nil).
      replace (top - 1 + 1) with top by lia.
      pose proof (store_point_fold pivot pivot0) as Hpivot.
      simpl eval_addr_expr in Hpivot |- *.
      sep_apply_l_atomic Hpivot.
	      cancel (store_point pivot pivot0).
	      cancel (PointArray.full sorted_tail tail_n l).
	      cancel (PointArray.undef_seg hull (tail_n + 1)
	                n_full).
	      assert (Htail_hi : top + 1 <= tail_n + 1) by lia.
	      apply (point_array_seg_pop_tail hull top (tail_n + 1)
	               (rev (s :: T)) t Htop_pop Htail_hi).
    + repeat split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
	      * dump_pre_spatial. lia.
	      * dump_pre_spatial. lia.
	      * dump_pre_spatial. lia.
	      * dump_pre_spatial. exact PreH9.
	      * dump_pre_spatial. lia.
	      * dump_pre_spatial. exact PreH11.
	      * dump_pre_spatial. exact PreH12.
	      * dump_pre_spatial. exact PreH13.
	      * dump_pre_spatial. exact PreH14.
	      * dump_pre_spatial.
	        apply points_in_bound_app_l with (l2 := t :: nil).
	        match goal with
	        | Hpoints_stk : points_in_bound (rev (t :: s :: T)) |- _ =>
	            change (rev (t :: s :: T)) with (rev (s :: T) ++ t :: nil) in Hpoints_stk;
	            exact Hpoints_stk
	        end.
	      * dump_pre_spatial.
	      assert (Hnccw : ~ ccw s t (Znth i l default_point)).
	      { match goal with
	        | Hcross : retval =
	                   point_cross_by_value
	                     (point_x (Znth (top - 1 - 0) (rev (t :: s :: T)) inhabitant))
	                     (point_y (Znth (top - 1 - 0) (rev (t :: s :: T)) inhabitant))
	                     (point_x (Znth (top - 0) (rev (t :: s :: T)) inhabitant))
	                     (point_y (Znth (top - 0) (rev (t :: s :: T)) inhabitant))
	                     (point_x (Znth i l inhabitant))
	                     (point_y (Znth i l inhabitant)) |- _ =>
	            rewrite (Znth_rev_stack_prev inhabitant t s T top Hstk_len) in Hcross;
	            rewrite (Znth_rev_stack_top inhabitant t s T top Hstk_len) in Hcross;
	            rewrite (Znth_indep l i inhabitant default_point) in Hcross by lia;
	            rewrite point_cross_by_value_point in Hcross
	        end.
	        apply point_cross_le_0_not_ccw_local.
	        lia. }
	      eapply safeExec_build_hull_c_step_pop.
	      -- exact Hnccw.
	      -- match goal with
	         | Hsafe : safeExec (equiv (t :: s :: T))
	                      (build_hull_c_step l i) X |- _ =>
	             exact Hsafe
	         end.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_entail_wit_4_1 : build_hull_from_sorted_tail_dedup_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hlen : top + 1 = Zlength (rev stk) |- _ =>
      pose proof Hlen as Hstk_len
  | Hlen : Zlength (rev stk) = top + 1 |- _ =>
      pose proof eq_sym Hlen as Hstk_len
  end.
  destruct stk as [| t [| s T]].
  - change (Zlength (rev nil)) with 0 in Hstk_len.
    Exists (Znth i l inhabitant :: nil).
    split_pure_spatial.
    + change (rev (Znth i l inhabitant :: nil))
        with (rev nil ++ Znth i l inhabitant :: nil).
      assert (Hhi_nonneg : 0 <= top + 1) by lia.
      assert (Hhi_bound : top + 1 + 1 <= tail_n + 1) by lia.
      pose proof (store_point_fold pivot pivot0) as Hpivot.
      pose proof (store_point_fold (hull + (top + 1) * sizeof(struct "Point"))
        (Znth i l inhabitant)) as Hpoint.
      simpl eval_addr_expr in Hpivot, Hpoint |- *.
      simpl sizeof_front_end_type in Hpoint |- *.
      sep_apply_l_atomic Hpivot.
      cancel (store_point pivot pivot0).
      cancel (PointArray.full sorted_tail tail_n l).
      sep_apply_l_atomic Hpoint.
	      cancel (PointArray.undef_seg hull (tail_n + 1)
	                n_full).
	      eapply (point_array_seg_snoc_store_undef hull (top + 1)
	               (tail_n + 1) (rev nil)
	               (Znth i l inhabitant));
        [exact Hhi_nonneg | exact Hhi_bound].
    + repeat split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial.
        change (rev (Znth i l inhabitant :: nil))
          with (rev nil ++ Znth i l inhabitant :: nil).
        rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite Hstk_len.
        change (Zlength nil) with 0.
        lia.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial.
	        change (rev (Znth i l inhabitant :: nil))
	          with (rev nil ++ Znth i l inhabitant :: nil).
        apply points_in_bound_snoc_Znth; try assumption; lia.
      * dump_pre_spatial.
        rewrite (Znth_indep l i inhabitant default_point) by lia.
        apply safeExec_build_hull_c_step_nil_push.
        assumption.
  - change (Zlength (rev (t :: nil))) with 1 in Hstk_len.
    Exists (Znth i l inhabitant :: t :: nil).
    split_pure_spatial.
    + change (rev (Znth i l inhabitant :: t :: nil))
        with (rev (t :: nil) ++ Znth i l inhabitant :: nil).
      assert (Hhi_nonneg : 0 <= top + 1) by lia.
      assert (Hhi_bound : top + 1 + 1 <= tail_n + 1) by lia.
      pose proof (store_point_fold pivot pivot0) as Hpivot.
      pose proof (store_point_fold (hull + (top + 1) * sizeof(struct "Point"))
        (Znth i l inhabitant)) as Hpoint.
      simpl eval_addr_expr in Hpivot, Hpoint |- *.
      simpl sizeof_front_end_type in Hpoint |- *.
      sep_apply_l_atomic Hpivot.
      cancel (store_point pivot pivot0).
      cancel (PointArray.full sorted_tail tail_n l).
      sep_apply_l_atomic Hpoint.
	      cancel (PointArray.undef_seg hull (tail_n + 1)
	                n_full).
	      eapply (point_array_seg_snoc_store_undef hull (top + 1)
	               (tail_n + 1) (rev (t :: nil))
	               (Znth i l inhabitant));
        [exact Hhi_nonneg | exact Hhi_bound].
    + repeat split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial.
        change (rev (Znth i l inhabitant :: t :: nil))
          with (rev (t :: nil) ++ Znth i l inhabitant :: nil).
        rewrite Zlength_app.
        change (Zlength (rev (t :: nil))) with 1.
        rewrite Zlength_cons, Zlength_nil.
        rewrite Hstk_len.
        change (Zlength nil) with 0.
        lia.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial.
	        change (rev (Znth i l inhabitant :: t :: nil))
	          with (rev (t :: nil) ++ Znth i l inhabitant :: nil).
        apply points_in_bound_snoc_Znth; try assumption; lia.
      * dump_pre_spatial.
        rewrite (Znth_indep l i inhabitant default_point) by lia.
        apply safeExec_build_hull_c_step_single_push.
        assumption.
  - pose proof (rev_stack_two_len_ge t s T).
    lia.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_entail_wit_4_2 : build_hull_from_sorted_tail_dedup_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hlen : top + 1 = Zlength (rev stk) |- _ =>
      pose proof Hlen as Hstk_len
  | Hlen : Zlength (rev stk) = top + 1 |- _ =>
      pose proof eq_sym Hlen as Hstk_len
  end.
  destruct stk as [| t [| s T]].
  - simpl in Hstk_len. rewrite Zlength_nil in Hstk_len. lia.
  - simpl in Hstk_len. rewrite Zlength_cons, Zlength_nil in Hstk_len. lia.
  - Exists (Znth i l inhabitant :: t :: s :: T).
    split_pure_spatial.
    + change (rev (Znth i l inhabitant :: t :: s :: T))
        with (rev (t :: s :: T) ++ Znth i l inhabitant :: nil).
      pose proof (store_point_fold pivot pivot0) as Hpivot.
      pose proof (store_point_fold (hull + (top + 1) * sizeof(struct "Point"))
        (Znth i l inhabitant)) as Hpoint.
      simpl eval_addr_expr in Hpivot, Hpoint |- *.
      simpl sizeof_front_end_type in Hpoint |- *.
      sep_apply_l_atomic Hpivot.
      cancel (store_point pivot pivot0).
      cancel (PointArray.full sorted_tail tail_n l).
      sep_apply_l_atomic Hpoint.
	      cancel (PointArray.undef_seg hull (tail_n + 1)
	                n_full).
	      apply (point_array_seg_snoc_store_undef hull (top + 1)
	               (tail_n + 1) (rev (t :: s :: T))
	               (Znth i l inhabitant)); lia.
    + repeat split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. assumption.
      * dump_pre_spatial.
        change (rev (Znth i l inhabitant :: t :: s :: T))
          with (rev (t :: s :: T) ++ Znth i l inhabitant :: nil).
        rewrite Zlength_app, Zlength_cons, Zlength_nil.
        lia.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial. assumption.
	      * dump_pre_spatial.
	        change (rev (Znth i l inhabitant :: t :: s :: T))
	          with (rev (t :: s :: T) ++ Znth i l inhabitant :: nil).
        apply points_in_bound_snoc_Znth; try assumption; lia.
      * dump_pre_spatial.
        assert (Hccw : ccw s t (Znth i l default_point)).
        { match goal with
          | Hcross : retval =
                     point_cross_by_value
                       (point_x (Znth (top - 1 - 0) (rev (t :: s :: T)) inhabitant))
                       (point_y (Znth (top - 1 - 0) (rev (t :: s :: T)) inhabitant))
                       (point_x (Znth (top - 0) (rev (t :: s :: T)) inhabitant))
                       (point_y (Znth (top - 0) (rev (t :: s :: T)) inhabitant))
                       (point_x (Znth i l inhabitant))
                       (point_y (Znth i l inhabitant)) |- _ =>
              rewrite (Znth_rev_stack_prev inhabitant t s T top Hstk_len) in Hcross;
              rewrite (Znth_rev_stack_top inhabitant t s T top Hstk_len) in Hcross;
              rewrite (Znth_indep l i inhabitant default_point) in Hcross by lia;
              rewrite point_cross_by_value_point in Hcross
          end.
          apply point_cross_gt_0_ccw_local.
          lia. }
        rewrite (Znth_indep l i inhabitant default_point) by lia.
        eapply safeExec_build_hull_c_step_ccw_push.
        -- exact Hccw.
        -- assumption.
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_return_wit_1 : build_hull_from_sorted_tail_dedup_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = Zlength l) by lia.
  unfold build_hull_c_iter in PreH14 at 1.
  rewrite Hi, (@Zsublist_nil Point l
               (Zlength l) (Zlength l)) in PreH14 by lia.
  simpl in PreH14.
  Exists stk.
  entailer_with ltac:(assumption || lia).
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_1 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_2 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_3 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_4 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_5 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_6 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_7 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_8 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_9 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_10 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_11 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_12 : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hbound : points_in_bound ?l |- context [Znth ?idx ?l ?d] =>
      pose proof (points_in_bound_Znth l idx d Hbound ltac:(lia)) as H_pt_bound
  end.
  unfold point_in_bound, Point_Order.point_in_bound in H_pt_bound.
  destruct H_pt_bound as [[Hxlo Hxhi] [Hylo Hyhi]].
  dump_pre_spatial.
  first [exact Hxlo | exact Hxhi | exact Hylo | exact Hyhi].
Qed.

Lemma proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure : build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_2.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_3.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_4.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_5.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_6.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_7.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_8.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_9.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_10.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_11.
  - Goal_apply proof_of_build_hull_from_sorted_tail_dedup_partial_solve_wit_9_pure_split_goal_12.
Qed.

Lemma proof_of_swap_points_return_wit_1_split_goal_1 : swap_points_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (Znth_indep pts_l i inhabitant default_point) by lia.
  rewrite (Znth_indep pts_l j inhabitant default_point) by lia.
  unfold point_swap.
  repeat rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  repeat rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  repeat rewrite replace_Znth_Znth by lia.
  repeat rewrite replace_Znth_twice by (rewrite ?Zlength_replace_Znth; lia).
  rewrite (Znth_indep pts_l j inhabitant default_point) by lia.
  destruct (Znth i pts_l default_point).
  destruct (Znth j pts_l default_point).
  reflexivity.
Qed.

Lemma proof_of_swap_points_return_wit_1 : swap_points_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_swap_points_return_wit_1_split_goal_1.
Qed.

