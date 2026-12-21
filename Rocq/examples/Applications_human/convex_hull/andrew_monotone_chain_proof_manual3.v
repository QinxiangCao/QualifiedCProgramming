From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.convex_hull Require Import andrew_monotone_chain_goal.
From SimpleC.EE.Applications_human.convex_hull Require Import andrew_monotone_chain_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.convex_hull.convex_hull_lib.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope monad.
From AUXLib Require Import Idents relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.
#[local] Existing Instance PointCEnv.

Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual2.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_1 : andrew_build_from_sorted_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH10 as Hlen_sorted.
  assert (Hk_lower : k = lower_n) by lia.
  assert (HZnth_default :
    Znth i pts_sorted inhabitant =
    Znth i pts_sorted default_point).
  {
    apply Znth_indep.
    rewrite Hlen_sorted; lia.
  }
  rewrite HZnth_default in *.
  pose proof PreH15 as Hupper_inv.
  unfold andrew_upper_scan_inv in Hupper_inv.
  destruct Hupper_inv as
    [Hread [Htop_bounds [Htop [Hprogress [Hbound [Hin Hcap]]]]]].
  destruct Hcap as [Hlower_len [Hcap_len Hcap_strict]].
  assert (Hlen_hull : Zlength hull_cur = lower_n) by lia.
  set (new_pt := Znth i pts_sorted default_point).
  set (new_hull := hull_cur ++ new_pt :: nil).
  assert (Hold_stack :
    rev (sublist (lower_n - 1) (Zlength hull_cur) hull_cur) =
    Znth (lower_n - 1) hull_cur default_point :: nil).
  {
    rewrite Hlen_hull.
    replace (sublist (lower_n - 1) lower_n hull_cur)
      with (sublist (lower_n - 1) ((lower_n - 1) + 1) hull_cur)
      by (f_equal; lia).
    rewrite (sublist_single default_point (lower_n - 1) hull_cur)
      by (rewrite Hlen_hull; lia).
    simpl.
    reflexivity.
  }
  assert (Hnew_suffix :
    sublist (lower_n - 1) (Zlength new_hull) new_hull =
    Znth (lower_n - 1) hull_cur default_point :: new_pt :: nil).
  {
    subst new_hull.
    replace (Zlength (hull_cur ++ new_pt :: nil)) with (lower_n + 1)
      by (rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen_hull; lia).
    rewrite (sublist_split (lower_n - 1) (lower_n + 1) lower_n
               (hull_cur ++ new_pt :: nil)) by
      (try rewrite Zlength_app; try rewrite Zlength_cons;
       try rewrite Zlength_nil; try rewrite Hlen_hull; lia).
    rewrite (sublist_split_app_l (lower_n - 1) lower_n
               hull_cur (new_pt :: nil)) by (try rewrite Hlen_hull; lia).
    replace (sublist (lower_n - 1) lower_n hull_cur)
      with (sublist (lower_n - 1) ((lower_n - 1) + 1) hull_cur)
      by (f_equal; lia).
    rewrite (sublist_single default_point (lower_n - 1) hull_cur)
      by (rewrite Hlen_hull; lia).
    rewrite (sublist_split_app_r lower_n (lower_n + 1) lower_n
               hull_cur (new_pt :: nil)) by (try rewrite Hlen_hull; lia).
    replace (lower_n - lower_n) with 0 by lia.
    replace (lower_n + 1 - lower_n) with 1 by lia.
    replace (sublist 0 1 (new_pt :: nil)) with (new_pt :: nil).
    - reflexivity.
    - symmetry.
      apply sublist_self.
      rewrite Zlength_cons, Zlength_nil; lia.
  }
  assert (Hnew_stack :
    rev (sublist (lower_n - 1) (Zlength new_hull) new_hull) =
    new_pt :: Znth (lower_n - 1) hull_cur default_point :: nil).
  {
    rewrite Hnew_suffix.
    simpl.
    reflexivity.
  }
  assert (Hlower_prefix_new :
    sublist 0 lower_n new_hull = sublist 0 lower_n hull_cur).
  {
    subst new_hull.
    rewrite (sublist_split_app_l 0 lower_n hull_cur (new_pt :: nil))
      by (try rewrite Hlen_hull; lia).
    reflexivity.
  }
  assert (Hcont_single :
    safeExec
      (equiv (Znth (lower_n - 1) hull_cur default_point :: nil))
      (andrew_upper_cont pts_sorted (sublist 0 lower_n hull_cur)
        (i + 1)) X).
  {
    rewrite <- Hold_stack.
    exact PreH16.
  }
  assert (Hcont_push_raw :
    safeExec
      (equiv (new_pt :: Znth (lower_n - 1) hull_cur default_point :: nil))
      (andrew_upper_cont pts_sorted (sublist 0 lower_n hull_cur) i)
      X).
  {
    subst new_pt.
    replace i with ((i + 1) - 1) by lia.
    eapply (safeExec_andrew_upper_cont_single_push
              pts_sorted (sublist 0 lower_n hull_cur) (i + 1)
              (Znth (lower_n - 1) hull_cur default_point)
              X).
    - lia.
    - rewrite Hlen_sorted; lia.
    - exact Hcont_single.
  }
  assert (Hcont_push :
    safeExec
      (equiv (rev (sublist (lower_n - 1) (Zlength new_hull) new_hull)))
      (andrew_upper_cont pts_sorted (sublist 0 lower_n new_hull)
        ((i - 1) + 1)) X).
  {
    rewrite Hnew_stack.
    rewrite Hlower_prefix_new.
    replace ((i - 1) + 1) with i by lia.
    exact Hcont_push_raw.
  }
  assert (Hcap_push :
    andrew_upper_capacity pts_sorted new_hull i lower_n).
  {
    subst new_hull new_pt.
    unfold andrew_upper_capacity.
    split.
    - exact Hlower_len.
    - split.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite Hlen_sorted.
        lia.
      + intro Hread_pos.
        rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite Hlen_sorted.
        lia.
  }
  assert (Hinv_push :
    andrew_upper_scan_inv pts_sorted new_hull i (k + 1) lower_n).
  {
    subst new_hull new_pt.
    unfold andrew_upper_scan_inv.
    split.
    - split; [lia | rewrite Hlen_sorted; lia].
    - split.
      + split; [lia | rewrite Hlen_sorted; lia].
      + split.
        * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
        * split.
          -- intro Hread_done; lia.
          -- split.
             ++ apply points_in_bound_snoc_Znth; try assumption.
                rewrite Hlen_sorted; lia.
             ++ split.
                ** apply Forall_app.
                   split; [exact Hin |].
                   constructor.
                   --- apply Znth_In_range.
                       rewrite Hlen_sorted; lia.
                   --- constructor.
                ** exact Hcap_push.
  }
  Exists pts_sorted new_hull.
  split_pure_spatial.
  - subst new_hull new_pt.
    pose proof (store_point_fold (hull + k * sizeof(struct "Point"))
         (Znth i pts_sorted default_point)) as Hpoint.
    simpl eval_addr_expr in Hpoint |- *.
    simpl sizeof_front_end_type in Hpoint |- *.
    sep_apply_l_atomic Hpoint.
    cancel (PointArray.full pts n pts_sorted).
    eapply (point_array_seg_snoc_store_undef hull k (2 * n)
             hull_cur (Znth i pts_sorted default_point)); lia.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact Hlen_sorted.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial.
      replace ((i - 1) + 1) with i by lia.
      exact Hinv_push.
    + dump_pre_spatial. exact Hcont_push.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_8_2 : andrew_build_from_sorted_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH12 as Hlen_sorted.
  assert (HZnth_default :
    Znth i pts_sorted inhabitant =
    Znth i pts_sorted default_point).
  {
    apply Znth_indep.
    rewrite Hlen_sorted; lia.
  }
  rewrite HZnth_default in *.
  pose proof PreH17 as Hupper_inv.
  unfold andrew_upper_scan_inv in Hupper_inv.
  destruct Hupper_inv as
    [Hread [Htop_bounds [Htop [Hprogress [Hbound [Hin Hcap]]]]]].
  destruct Hcap as [Hlower_len [Hcap_len Hcap_strict]].
  assert (Hlen_hull : Zlength hull_cur = k) by lia.
  set (new_pt := Znth i pts_sorted default_point).
  set (new_hull := hull_cur ++ new_pt :: nil).
  assert (Hcross_gen :
    point_cross
      (Znth (k - 2 - 0) hull_cur inhabitant)
      (Znth (k - 1 - 0) hull_cur inhabitant)
      (Znth i pts_sorted default_point) > 0).
  {
    rewrite point_cross_unfold.
    unfold point_cross_by_value in PreH2.
    simpl in *.
    rewrite PreH2 in PreH1.
    exact PreH1.
  }
  assert (Hcross :
    point_cross
      (Znth (k - 2) hull_cur default_point)
      (Znth (k - 1) hull_cur default_point)
      (Znth i pts_sorted default_point) > 0).
  {
    replace (Znth (k - 2) hull_cur default_point)
      with (Znth (k - 2 - 0) hull_cur inhabitant)
      by (rewrite (Znth_indep hull_cur (k - 2) default_point inhabitant)
            by lia; f_equal; lia).
    replace (Znth (k - 1) hull_cur default_point)
      with (Znth (k - 1 - 0) hull_cur inhabitant)
      by (rewrite (Znth_indep hull_cur (k - 1) default_point inhabitant)
            by lia; f_equal; lia).
    exact Hcross_gen.
  }
  assert (Hnew_suffix :
    sublist (lower_n - 1) (Zlength new_hull) new_hull =
    sublist (lower_n - 1) (Zlength hull_cur) hull_cur ++ new_pt :: nil).
  {
    subst new_hull.
    replace (Zlength (hull_cur ++ new_pt :: nil)) with (k + 1)
      by (rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen_hull; lia).
    rewrite (sublist_split (lower_n - 1) (k + 1) k
               (hull_cur ++ new_pt :: nil)) by
      (try rewrite Zlength_app; try rewrite Zlength_cons;
       try rewrite Zlength_nil; try rewrite Hlen_hull; lia).
    rewrite (sublist_split_app_l (lower_n - 1) k
               hull_cur (new_pt :: nil)) by (try rewrite Hlen_hull; lia).
    rewrite (sublist_split_app_r k (k + 1) k
               hull_cur (new_pt :: nil)) by (try rewrite Hlen_hull; lia).
    replace (k - k) with 0 by lia.
    replace (k + 1 - k) with 1 by lia.
    replace (sublist 0 1 (new_pt :: nil)) with (new_pt :: nil).
    - rewrite Hlen_hull.
      reflexivity.
    - symmetry.
      apply sublist_self.
      rewrite Zlength_cons, Zlength_nil; lia.
  }
  assert (Hlower_prefix_new :
    sublist 0 lower_n new_hull = sublist 0 lower_n hull_cur).
  {
    subst new_hull.
    rewrite (sublist_split_app_l 0 lower_n hull_cur (new_pt :: nil))
      by (try rewrite Hlen_hull; lia).
    reflexivity.
  }
  assert (Hcross_suffix :
    point_cross
      (Znth (Zlength (sublist (lower_n - 1) (Zlength hull_cur) hull_cur) - 2)
         (sublist (lower_n - 1) (Zlength hull_cur) hull_cur) default_point)
      (Znth (Zlength (sublist (lower_n - 1) (Zlength hull_cur) hull_cur) - 1)
         (sublist (lower_n - 1) (Zlength hull_cur) hull_cur) default_point)
      (Znth ((i + 1) - 1) pts_sorted default_point) > 0).
  {
    rewrite Zlength_sublist by lia.
    replace (k - (lower_n - 1) - 2) with (k - lower_n - 1) by lia.
    replace (k - (lower_n - 1) - 1) with (k - lower_n) by lia.
    replace (Znth ((i + 1) - 1) pts_sorted default_point)
      with (Znth i pts_sorted default_point) by (f_equal; lia).
    rewrite Znth_sublist by lia.
    rewrite Znth_sublist by lia.
    replace (Zlength hull_cur - (lower_n - 1) - 2 + (lower_n - 1))
      with (k - 2) by lia.
    replace (Zlength hull_cur - (lower_n - 1) - 1 + (lower_n - 1))
      with (k - 1) by lia.
    exact Hcross.
  }
  assert (Hcont_push_raw :
    safeExec
      (equiv (rev (sublist (lower_n - 1) (Zlength hull_cur) hull_cur ++
                    Znth ((i + 1) - 1) pts_sorted default_point :: nil)))
      (andrew_upper_cont pts_sorted (sublist 0 lower_n hull_cur)
        ((i + 1) - 1)) X).
  {
    eapply (safeExec_andrew_upper_cont_ccw_push
              pts_sorted (sublist 0 lower_n hull_cur)
              (sublist (lower_n - 1) (Zlength hull_cur) hull_cur)
              (i + 1)
              (Zlength (sublist (lower_n - 1) (Zlength hull_cur) hull_cur))
              X).
    - reflexivity.
    - rewrite Zlength_sublist by lia. lia.
    - lia.
    - rewrite Hlen_sorted; lia.
    - exact Hcross_suffix.
    - exact PreH18.
  }
  assert (Hcont_push :
    safeExec
      (equiv (rev (sublist (lower_n - 1) (Zlength new_hull) new_hull)))
      (andrew_upper_cont pts_sorted (sublist 0 lower_n new_hull)
        ((i - 1) + 1)) X).
  {
    rewrite Hnew_suffix.
    rewrite Hlower_prefix_new.
    replace ((i - 1) + 1) with ((i + 1) - 1) by lia.
    subst new_pt.
    replace (Znth i pts_sorted default_point)
      with (Znth ((i + 1) - 1) pts_sorted default_point) by (f_equal; lia).
    exact Hcont_push_raw.
  }
  assert (Hcap_push :
    andrew_upper_capacity pts_sorted new_hull i lower_n).
  {
    subst new_hull new_pt.
    unfold andrew_upper_capacity.
    split.
    - exact Hlower_len.
    - split.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite Hlen_sorted.
        lia.
      + intro Hread_pos.
        rewrite Zlength_app, Zlength_cons, Zlength_nil.
        rewrite Hlen_sorted.
        lia.
  }
  assert (Hinv_push :
    andrew_upper_scan_inv pts_sorted new_hull i (k + 1) lower_n).
  {
    subst new_hull new_pt.
    unfold andrew_upper_scan_inv.
    split.
    - split; [lia | rewrite Hlen_sorted; lia].
    - split.
      + split; [lia | rewrite Hlen_sorted; lia].
      + split.
        * rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
        * split.
          -- intro Hread_done; lia.
          -- split.
             ++ apply points_in_bound_snoc_Znth; try assumption.
                rewrite Hlen_sorted; lia.
             ++ split.
                ** apply Forall_app.
                   split; [exact Hin |].
                   constructor.
                   --- apply Znth_In_range.
                       rewrite Hlen_sorted; lia.
                   --- constructor.
                ** exact Hcap_push.
  }
  Exists pts_sorted new_hull.
  split_pure_spatial.
  - subst new_hull new_pt.
    pose proof (store_point_fold (hull + k * sizeof(struct "Point"))
         (Znth i pts_sorted default_point)) as Hpoint.
    simpl eval_addr_expr in Hpoint |- *.
    simpl sizeof_front_end_type in Hpoint |- *.
    sep_apply_l_atomic Hpoint.
    cancel (PointArray.full pts n pts_sorted).
    eapply (point_array_seg_snoc_store_undef hull k (2 * n)
             hull_cur (Znth i pts_sorted default_point)); lia.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact Hlen_sorted.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial.
      replace ((i - 1) + 1) with i by lia.
      exact Hinv_push.
    + dump_pre_spatial. exact Hcont_push.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_9 : andrew_build_from_sorted_entail_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists pts_sorted (point_drop_last hull_cur).
  assert (Hread0 : i + 1 = 0) by lia.
  pose proof PreH14 as Hupper_inv.
  unfold andrew_upper_scan_inv in Hupper_inv.
  destruct Hupper_inv as
    [Hread [Htop_bounds [Htop [Hprogress [Hbound [Hin Hcap]]]]]].
  assert (Hlower_lt : lower_n < k).
  {
    specialize (Hprogress ltac:(lia)).
    lia.
  }
  assert (Hfinal :
    safeExec (equiv (rev (point_drop_last hull_cur)))
      (return tt) X).
  {
    rewrite Hread0 in PreH15.
    eapply (safeExec_andrew_upper_cont_done_point_drop_last
              pts_sorted hull_cur lower_n X).
    - rewrite PreH10. lia.
    - lia.
    - rewrite <- Htop. exact Hlower_lt.
    - exact PreH15.
  }
  split_pure_spatial.
  - destruct (point_drop_last_decompose hull_cur) as [prefix [last [Hhull Hdrop]]].
    { lia. }
    rewrite Hhull at 1.
    rewrite Hdrop.
    sep_apply_l_atomic (point_array_seg_pop_tail_at_k hull k (2 * n) prefix last).
    + dump_pre_spatial.
      rewrite <- Hdrop.
      rewrite point_drop_last_Zlength; lia.
    + dump_pre_spatial.
      lia.
    + cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial.
      rewrite point_drop_last_Zlength; lia.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact Hfinal.
Qed.
