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

Require Import SimpleC.EE.Applications_human.convex_hull.andrew_monotone_chain_proof_manual1.

Lemma proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_1 : andrew_build_from_sorted_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto). dump_pre_spatial.
  unfold andrew_lower_cont, build_hull_c_iter.
  rewrite (sublist_self pts_l (Zlength pts_l)) by reflexivity.
  unfold andrew_monotone_chain_m in PreH7 at 1.
  unfold Andrew_Monotone_Chain_M.andrew_monotone_chain in PreH7 at 1.
  unfold Andrew_Monotone_Chain_M.build_andrew_hull in PreH7 at 1.
  prog_nf in PreH7.
  unfold Andrew_Monotone_Chain_M.build_lower_chain in PreH7 at 1.
  prog_nf in PreH7.
  unfold Andrew_Monotone_Chain_M.build_chain in PreH7 at 1.
  prog_nf in PreH7.
  apply safeExec_update'_bind in PreH7.
  eapply safeExec_conseq.
  - eapply (@safeExec_proequiv (list Point) unit
      (Graham_Scan_M.iter Graham_Scan_M.step_p pts_l tt ;;
       lower <- (T <- get' id ;; StateRelMonad.ret (rev T)) ;;
       upper <- Andrew_Monotone_Chain_M.build_upper_chain pts_l ;;
       update' (fun _ : list Point =>
         Andrew_Monotone_Chain.andrew_merge pts_l lower upper))
      (Graham_Scan_M.iter Graham_Scan_M.step_p pts_l tt ;;
       T <- get' id ;;
       upper <- Andrew_Monotone_Chain_M.build_upper_chain pts_l ;;
       update' (fun _ : list Point =>
         Andrew_Monotone_Chain.andrew_merge pts_l (rev T) upper))
      (fun s : list Point =>
         exists s0 : list Point, s = nil /\ equiv empty_point_stack s0)
      X).
    + apply common_step_equiv; intros [].
      etransitivity.
      * apply bind_assoc.
      * apply common_step_equiv; intro T.
        apply (@bind_ret_left (list Point) (list Point) unit (rev T)
          (fun lower =>
             upper <- Andrew_Monotone_Chain_M.build_upper_chain pts_l ;;
             update' (fun _ : list Point =>
               Andrew_Monotone_Chain.andrew_merge pts_l lower upper))).
    + exact PreH7.
  - intros s [s0 [Hs Heq]].
    subst s.
    reflexivity.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_2 : andrew_build_from_sorted_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto). dump_pre_spatial.
  apply andrew_lower_scan_inv_nil.
  - rewrite PreH3. exact PreH1.
  - exact PreH4.
  - exact PreH5.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_3 : andrew_build_from_sorted_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_spatial : andrew_build_from_sorted_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply PointArray.undef_full_to_undef_seg.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_1 : andrew_build_from_sorted_entail_wit_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_spatial.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_1.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_2.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_2_split_goal_1 : andrew_build_from_sorted_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply points_in_bound_Znth; auto; lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_2 : andrew_build_from_sorted_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_andrew_build_from_sorted_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_3 : andrew_build_from_sorted_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists pts_sorted (point_drop_last lower).
  assert (Htop_for_cross : k = Zlength lower).
  {
    pose proof PreH17 as Hinv0.
    unfold andrew_lower_scan_inv in Hinv0.
    tauto.
  }
  assert (Hcross_gen :
    point_cross
      (Znth (k - 2 - 0) lower inhabitant)
      (Znth (k - 1 - 0) lower inhabitant)
      (Znth i pts_sorted inhabitant) <= 0).
  {
    rewrite point_cross_unfold.
    unfold point_cross_by_value in PreH2.
    simpl in *.
    rewrite PreH2 in PreH1.
    exact PreH1.
  }
  assert (Hcross :
    point_cross
      (Znth (k - 2) lower default_point)
      (Znth (k - 1) lower default_point)
      (Znth i pts_sorted default_point) <= 0).
  {
    replace (Znth (k - 2) lower default_point)
      with (Znth (k - 2 - 0) lower inhabitant)
      by (rewrite (Znth_indep lower (k - 2) default_point inhabitant) by lia;
          f_equal; lia).
    replace (Znth (k - 1) lower default_point)
      with (Znth (k - 1 - 0) lower inhabitant)
      by (rewrite (Znth_indep lower (k - 1) default_point inhabitant) by lia;
          f_equal; lia).
    replace (Znth i pts_sorted default_point)
      with (Znth i pts_sorted inhabitant)
      by (apply Znth_indep; rewrite PreH12; lia).
    exact Hcross_gen.
	  }
	  assert (Hinv_pop : andrew_lower_scan_inv pts_sorted (point_drop_last lower) i (k - 1)).
  {
    unfold andrew_lower_scan_inv in PreH17.
    destruct PreH17 as
      [Hread [Htop [Htop_bounds [Hbound [Hin Hexit_len]]]]].
    unfold andrew_lower_scan_inv.
    split; [exact Hread |].
    split; [rewrite point_drop_last_Zlength by lia; lia |].
    split; [lia |].
    split; [apply points_in_bound_drop_last; [lia | exact Hbound] |].
    split; [apply Forall_point_drop_last; [lia | exact Hin] |].
    intro Hdone.
    lia.
  }
  assert (Hcont_pop :
    safeExec (equiv (rev (point_drop_last lower)))
      (andrew_lower_cont pts_sorted i) X).
  {
    eapply safeExec_andrew_lower_cont_drop_last with (top := k);
      [exact Hcross | lia | lia | exact Htop_for_cross | rewrite PreH12; exact PreH5 | exact PreH18].
  }
  split_pure_spatial.
  - destruct (point_drop_last_decompose lower) as [prefix [last [Hlower Hdrop]]].
    { unfold andrew_lower_scan_inv in PreH17.
      destruct PreH17 as [_ [Htop _]].
      lia. }
    rewrite Hlower at 1.
    rewrite Hdrop.
    sep_apply_l_atomic (point_array_seg_pop_tail_at_k hull k (2 * n) prefix last).
    + dump_pre_spatial.
      rewrite <- Hdrop.
      rewrite point_drop_last_Zlength.
      * unfold andrew_lower_scan_inv in PreH17.
        destruct PreH17 as [_ [Htop _]].
        lia.
      * unfold andrew_lower_scan_inv in PreH17.
        destruct PreH17 as [_ [Htop _]].
        lia.
    + dump_pre_spatial.
      lia.
    + cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact Hinv_pop.
    + dump_pre_spatial. exact Hcont_pop.
    + dump_pre_spatial.
      intro Hdone.
      rewrite PreH12 in Hdone.
      lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_1 : andrew_build_from_sorted_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH10 as Hlen_sorted.
  assert (HZnth_default :
    Znth i pts_sorted inhabitant =
    Znth i pts_sorted default_point).
  {
    apply Znth_indep.
    rewrite Hlen_sorted; lia.
  }
  rewrite HZnth_default in *.
  pose proof PreH15 as Hlower_inv.
  unfold andrew_lower_scan_inv in Hlower_inv.
  destruct Hlower_inv as
    [Hread [Hk_len [Htop [Hlower_bound [Hlower_in Hlower_done]]]]].
  Exists pts_sorted (lower ++ Znth i pts_sorted default_point :: nil).
  split_pure_spatial.
  - pose proof (store_point_fold (hull + k * sizeof(struct "Point"))
         (Znth i pts_sorted default_point)) as Hpoint.
    simpl eval_addr_expr in Hpoint |- *.
    simpl sizeof_front_end_type in Hpoint |- *.
    sep_apply_l_atomic Hpoint.
    cancel (PointArray.full pts n pts_sorted).
    eapply (point_array_seg_snoc_store_undef hull k (2 * n)
             lower (Znth i pts_sorted default_point));
      lia.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact Hlen_sorted.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial.
      unfold andrew_lower_scan_inv.
      repeat split.
      * lia.
      * rewrite Hlen_sorted; lia.
      * replace (Zlength (lower ++ Znth i pts_sorted default_point :: nil))
          with (Zlength lower + 1)
          by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        lia.
      * lia.
      * lia.
      * apply points_in_bound_snoc_Znth; try assumption.
        rewrite Hlen_sorted; lia.
      * apply Forall_app.
        split; [exact Hlower_in |].
        constructor.
        -- apply Znth_In_range.
           rewrite Hlen_sorted; lia.
        -- constructor.
      * intros Hdone_new.
        assert (Hi_pos : 0 < i) by (rewrite Hlen_sorted in Hdone_new; lia).
        specialize (PreH6 Hi_pos).
        lia.
    + dump_pre_spatial.
      eapply (safeExec_andrew_lower_cont_short_push
                pts_sorted lower i k X).
      * exact Hk_len.
      * exact PreH1.
      * exact PreH2.
      * rewrite Hlen_sorted; lia.
      * exact PreH16.
    + dump_pre_spatial.
      intros Hdone_new.
      assert (Hread_end : i + 1 = Zlength pts_sorted)
        by (rewrite Hlen_sorted in Hdone_new; lia).
      replace (sublist ((k + 1) - 1)
                 (Zlength (lower ++
                   Znth i pts_sorted default_point :: nil))
                 (lower ++ Znth i pts_sorted default_point :: nil))
        with (Znth i pts_sorted default_point :: nil).
      2:{
        replace ((k + 1) - 1) with k by lia.
        rewrite (sublist_split_app_r k
                   (Zlength (lower ++
                     Znth i pts_sorted default_point :: nil))
                   k lower
                   (Znth i pts_sorted default_point :: nil)).
        - replace (k - k) with 0 by lia.
          replace (Zlength (lower ++
                    Znth i pts_sorted default_point :: nil) - k)
            with (Zlength (Znth i pts_sorted default_point :: nil))
            by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          symmetry.
          apply sublist_self.
          reflexivity.
        - symmetry; exact Hk_len.
        - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
      }
      replace (sublist 0 (k + 1)
                 (lower ++ Znth i pts_sorted default_point :: nil))
        with (lower ++ Znth i pts_sorted default_point :: nil).
      2:{
        symmetry.
        apply sublist_self.
        rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
      }
      simpl.
      eapply (safeExec_andrew_lower_cont_done_snoc_to_upper
                pts_sorted lower i X).
      * exact Hread_end.
      * exact PreH2.
      * eapply (safeExec_andrew_lower_cont_short_push
                  pts_sorted lower i k X).
        -- exact Hk_len.
        -- exact PreH1.
        -- exact PreH2.
        -- rewrite Hlen_sorted; lia.
        -- exact PreH16.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_4_2 : andrew_build_from_sorted_entail_wit_4_2.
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
  pose proof PreH17 as Hlower_inv.
  unfold andrew_lower_scan_inv in Hlower_inv.
  destruct Hlower_inv as
    [Hread [Hk_len [Htop [Hlower_bound [Hlower_in Hlower_done]]]]].
  assert (Hcross_gen :
    point_cross
      (Znth (k - 2 - 0) lower inhabitant)
      (Znth (k - 1 - 0) lower inhabitant)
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
      (Znth (k - 2) lower default_point)
      (Znth (k - 1) lower default_point)
      (Znth i pts_sorted default_point) > 0).
  {
    replace (Znth (k - 2) lower default_point)
      with (Znth (k - 2 - 0) lower inhabitant)
      by (rewrite (Znth_indep lower (k - 2) default_point inhabitant) by lia;
          f_equal; lia).
    replace (Znth (k - 1) lower default_point)
      with (Znth (k - 1 - 0) lower inhabitant)
      by (rewrite (Znth_indep lower (k - 1) default_point inhabitant) by lia;
          f_equal; lia).
    exact Hcross_gen.
  }
  Exists pts_sorted (lower ++ Znth i pts_sorted default_point :: nil).
  split_pure_spatial.
  - pose proof (store_point_fold (hull + k * sizeof(struct "Point"))
         (Znth i pts_sorted default_point)) as Hpoint.
    simpl eval_addr_expr in Hpoint |- *.
    simpl sizeof_front_end_type in Hpoint |- *.
    sep_apply_l_atomic Hpoint.
    cancel (PointArray.full pts n pts_sorted).
    eapply (point_array_seg_snoc_store_undef hull k (2 * n)
             lower (Znth i pts_sorted default_point)); lia.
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
      unfold andrew_lower_scan_inv.
      repeat split.
      * lia.
      * rewrite Hlen_sorted; lia.
      * replace (Zlength (lower ++ Znth i pts_sorted default_point :: nil))
          with (Zlength lower + 1)
          by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        lia.
      * lia.
      * lia.
      * apply points_in_bound_snoc_Znth; try assumption.
        rewrite Hlen_sorted; lia.
      * apply Forall_app.
        split; [exact Hlower_in |].
        constructor.
        -- apply Znth_In_range.
           rewrite Hlen_sorted; lia.
        -- constructor.
      * intros Hdone_new.
        assert (Hi_pos : 0 < i) by (rewrite Hlen_sorted in Hdone_new; lia).
        specialize (PreH8 Hi_pos).
        lia.
    + dump_pre_spatial.
      eapply (safeExec_andrew_lower_cont_ccw_push
                pts_sorted lower i k X).
      * exact Hk_len.
      * lia.
      * exact PreH4.
      * rewrite Hlen_sorted; lia.
      * exact Hcross.
      * exact PreH18.
    + dump_pre_spatial.
      intros Hdone_new.
      assert (Hread_end : i + 1 = Zlength pts_sorted)
        by (rewrite Hlen_sorted in Hdone_new; lia).
      replace (sublist ((k + 1) - 1)
                 (Zlength (lower ++
                   Znth i pts_sorted default_point :: nil))
                 (lower ++ Znth i pts_sorted default_point :: nil))
        with (Znth i pts_sorted default_point :: nil).
      2:{
        replace ((k + 1) - 1) with k by lia.
        rewrite (sublist_split_app_r k
                   (Zlength (lower ++
                     Znth i pts_sorted default_point :: nil))
                   k lower
                   (Znth i pts_sorted default_point :: nil)).
        - replace (k - k) with 0 by lia.
          replace (Zlength (lower ++
                    Znth i pts_sorted default_point :: nil) - k)
            with (Zlength (Znth i pts_sorted default_point :: nil))
            by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
          symmetry.
          apply sublist_self.
          reflexivity.
        - symmetry; exact Hk_len.
        - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
      }
      replace (sublist 0 (k + 1)
                 (lower ++ Znth i pts_sorted default_point :: nil))
        with (lower ++ Znth i pts_sorted default_point :: nil).
      2:{
        symmetry.
        apply sublist_self.
        rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
      }
      simpl.
      eapply (safeExec_andrew_lower_cont_done_snoc_to_upper
                pts_sorted lower i X).
      * exact Hread_end.
      * exact PreH4.
      * eapply (safeExec_andrew_lower_cont_ccw_push
                  pts_sorted lower i k X).
        -- exact Hk_len.
        -- lia.
        -- exact PreH4.
        -- rewrite Hlen_sorted; lia.
        -- exact Hcross.
        -- exact PreH18.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_1 : andrew_build_from_sorted_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  specialize (PreH16 ltac:(rewrite PreH10; lia)) as Hupper.
  replace (n - 2 + 1) with (Zlength pts_sorted - 1) by lia.
  exact Hupper.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_2 : andrew_build_from_sorted_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi_eq : i = n) by lia.
  subst i.
  unfold andrew_lower_scan_inv in PreH14.
  destruct PreH14 as [_ [Hk_len [_ [Hbound [Hin Hexit]]]]].
  unfold andrew_upper_scan_inv, andrew_upper_capacity.
  repeat split.
  - lia.
  - rewrite PreH10; lia.
  - lia.
  - rewrite PreH10; lia.
  - exact Hk_len.
  - intro Hread_nonpos; lia.
  - exact Hbound.
  - exact Hin.
  - rewrite PreH10; lia.
  - rewrite <- Hk_len.
    rewrite PreH10.
    lia.
  - intro Hread_pos.
    rewrite <- Hk_len.
    rewrite PreH10.
    lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_3 : andrew_build_from_sorted_entail_wit_5_split_goal_3.
Proof.
	LLM_pre_process ltac:(int_auto).
  match goal with
  | Hinv : andrew_lower_scan_inv _ _ _ _ |- _ =>
      unfold andrew_lower_scan_inv in Hinv;
      destruct Hinv as [_ [_ [_ [_ [_ Hexit_len]]]]]
  end.
  apply Hexit_len.
  rewrite PreH10.
  lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_5 : andrew_build_from_sorted_entail_wit_5.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_1.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_2.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_6_split_goal_1 : andrew_build_from_sorted_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply points_in_bound_Znth; auto.
  rewrite PreH10; lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_6_split_goal_2 : andrew_build_from_sorted_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold andrew_upper_scan_inv, andrew_upper_capacity in PreH14.
  intuition subst; rewrite PreH10 in *; lia.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_6 : andrew_build_from_sorted_entail_wit_6.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_6_split_goal_1.
  + Goal_apply proof_of_andrew_build_from_sorted_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_andrew_build_from_sorted_entail_wit_7 : andrew_build_from_sorted_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists pts_sorted (point_drop_last hull_cur).
  assert (Htop_for_cross : k = Zlength hull_cur).
  {
    pose proof PreH17 as Hinv0.
    unfold andrew_upper_scan_inv in Hinv0.
    tauto.
  }
  assert (Hcross_gen :
    point_cross
      (Znth (k - 2 - 0) hull_cur inhabitant)
      (Znth (k - 1 - 0) hull_cur inhabitant)
      (Znth i pts_sorted inhabitant) <= 0).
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
      (Znth i pts_sorted default_point) <= 0).
  {
    replace (Znth (k - 2) hull_cur default_point)
      with (Znth (k - 2 - 0) hull_cur inhabitant)
      by (rewrite (Znth_indep hull_cur (k - 2) default_point inhabitant) by lia;
          f_equal; lia).
    replace (Znth (k - 1) hull_cur default_point)
      with (Znth (k - 1 - 0) hull_cur inhabitant)
      by (rewrite (Znth_indep hull_cur (k - 1) default_point inhabitant) by lia;
          f_equal; lia).
    replace (Znth i pts_sorted default_point)
      with (Znth i pts_sorted inhabitant)
      by (apply Znth_indep; rewrite PreH12; lia).
    exact Hcross_gen.
  }
  assert (Hinv_pop :
    andrew_upper_scan_inv pts_sorted (point_drop_last hull_cur)
      (i + 1) (k - 1) lower_n).
  {
    unfold andrew_upper_scan_inv in PreH17.
    destruct PreH17 as
      [Hread [Htop_bounds [Htop [Hprogress [Hbound [Hin Hcap]]]]]].
    unfold andrew_upper_scan_inv.
    split; [exact Hread |].
    split; [lia |].
    split; [rewrite point_drop_last_Zlength by lia; lia |].
    split; [intro Hdone; lia |].
    split; [apply points_in_bound_drop_last; [lia | exact Hbound] |].
    split; [apply Forall_point_drop_last; [lia | exact Hin] |].
    unfold andrew_upper_capacity in *.
    destruct Hcap as [Hlower_len [Hcap_len Hcap_strict]].
    repeat split; try lia.
    - rewrite point_drop_last_Zlength by lia.
      lia.
    - intro Hread_pos.
      rewrite point_drop_last_Zlength by lia.
      lia.
  }
  assert (Hlower_prefix :
    sublist 0 lower_n (point_drop_last hull_cur) =
    sublist 0 lower_n hull_cur).
  {
    unfold point_drop_last.
    rewrite Zsublist_Zsublist00 by lia.
    reflexivity.
  }
  assert (Hdrop_suffix :
    sublist (lower_n - 1) (Zlength (point_drop_last hull_cur))
      (point_drop_last hull_cur) =
    sublist (lower_n - 1) (k - 1) hull_cur).
  {
    rewrite point_drop_last_Zlength by lia.
    rewrite <- Htop_for_cross.
    unfold point_drop_last.
    rewrite Zsublist_Zsublist0 by lia.
    reflexivity.
  }
  assert (Hstack_len :
    2 <= Zlength (sublist (lower_n - 1) (Zlength hull_cur) hull_cur)).
  {
    rewrite Zlength_sublist by lia.
    lia.
  }
  destruct (rev (sublist (lower_n - 1) (Zlength hull_cur) hull_cur))
    as [| t rest] eqn:Hstack.
  {
    apply (f_equal (@rev Point)) in Hstack.
    rewrite rev_involutive in Hstack.
    simpl in Hstack.
    rewrite Hstack in Hstack_len.
    rewrite Zlength_nil in Hstack_len.
    lia.
  }
  destruct rest as [| s T].
  {
    apply (f_equal (@rev Point)) in Hstack.
    rewrite rev_involutive in Hstack.
    simpl in Hstack.
    rewrite Hstack in Hstack_len.
    rewrite Zlength_cons, Zlength_nil in Hstack_len.
    lia.
  }
  assert (Hsuffix_eq :
    sublist (lower_n - 1) (Zlength hull_cur) hull_cur =
    rev (t :: s :: T)).
  {
    apply (f_equal (@rev Point)) in Hstack.
    rewrite rev_involutive in Hstack.
    simpl in Hstack.
    exact Hstack.
  }
  assert (Htail_stack :
    rev (sublist (lower_n - 1) (k - 1) hull_cur) = s :: T).
  {
    assert (Horig_snoc :
      sublist (lower_n - 1) (Zlength hull_cur) hull_cur =
      sublist (lower_n - 1) (k - 1) hull_cur ++
      Znth (k - 1) hull_cur default_point :: nil).
    {
      rewrite (sublist_split (lower_n - 1) (Zlength hull_cur) (k - 1) hull_cur)
        by lia.
      replace (sublist (k - 1) (Zlength hull_cur) hull_cur)
        with (sublist (k - 1) (k - 1 + 1) hull_cur)
        by (rewrite <- Htop_for_cross; f_equal; lia).
      rewrite (sublist_single default_point (k - 1) hull_cur)
        by (rewrite <- Htop_for_cross; lia).
      reflexivity.
    }
    rewrite Horig_snoc in Hstack.
    rewrite rev_app_distr in Hstack.
    simpl in Hstack.
    inversion Hstack.
    reflexivity.
  }
  assert (Hnccw :
    ~ ccw s t (Znth ((i + 1) - 1) pts_sorted default_point)).
  {
    replace (Znth ((i + 1) - 1) pts_sorted default_point)
      with (Znth i pts_sorted default_point) by (f_equal; lia).
    apply point_cross_le_0_not_ccw_local.
    assert (Hlen_for_rev :
      k - lower_n + 1 = Zlength (rev (t :: s :: T))).
    {
      rewrite <- Hsuffix_eq.
      rewrite Zlength_sublist by lia.
      lia.
    }
    replace (Znth (k - 2) hull_cur default_point)
      with (Znth (k - lower_n - 1 - 0) (rev (t :: s :: T)) default_point)
      in Hcross.
    2:{
      rewrite <- Hsuffix_eq.
      rewrite Znth_sublist by lia.
      replace (k - lower_n - 1 - 0 + (lower_n - 1)) with (k - 2) by lia.
      reflexivity.
    }
    replace (Znth (k - 1) hull_cur default_point)
      with (Znth (k - lower_n - 0) (rev (t :: s :: T)) default_point)
      in Hcross.
    2:{
      rewrite <- Hsuffix_eq.
      rewrite Znth_sublist by lia.
      replace (k - lower_n - 0 + (lower_n - 1)) with (k - 1) by lia.
      reflexivity.
    }
    rewrite (Znth_rev_stack_prev default_point t s T (k - lower_n)) in Hcross
      by exact Hlen_for_rev.
    rewrite (Znth_rev_stack_top default_point t s T (k - lower_n)) in Hcross
      by exact Hlen_for_rev.
    exact Hcross.
  }
  assert (Hcont_pop_raw :
    safeExec (equiv (s :: T))
      (andrew_upper_cont pts_sorted (sublist 0 lower_n hull_cur) (i + 1))
      X).
  {
    eapply safeExec_andrew_upper_cont_pop with (t := t).
    - lia.
    - rewrite PreH12; lia.
    - exact Hnccw.
    - exact PreH18.
  }
  assert (Hcont_pop :
    safeExec
      (equiv (rev (sublist (lower_n - 1)
        (Zlength (point_drop_last hull_cur)) (point_drop_last hull_cur))))
      (andrew_upper_cont pts_sorted
        (sublist 0 lower_n (point_drop_last hull_cur)) (i + 1))
      X).
  {
    rewrite Hdrop_suffix.
    rewrite Htail_stack.
    rewrite Hlower_prefix.
    exact Hcont_pop_raw.
  }
  split_pure_spatial.
  - destruct (point_drop_last_decompose hull_cur) as [prefix [last [Hhull Hdrop]]].
    { lia. }
    rewrite Hhull at 1.
    rewrite Hdrop.
    sep_apply_l_atomic (point_array_seg_pop_tail_at_k hull k (2 * n) prefix last).
    + dump_pre_spatial.
      rewrite <- Hdrop.
      rewrite point_drop_last_Zlength.
      * lia.
      * lia.
    + dump_pre_spatial.
      lia.
    + cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact Hinv_pop.
    + dump_pre_spatial. exact Hcont_pop.
Qed.
