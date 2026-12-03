From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib.
Require Import ListLib.Base.Positional.
Require Import SumLib.ZRange.
Local Open Scope sac.

Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual1.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_manual2.

Lemma proof_of_prim_entail_wit_21_1_running : prim_entail_wit_21_1_running.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 s_2.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    apply min_vertex_in_range_empty.
Qed.

Lemma proof_of_prim_entail_wit_21_2_running : prim_entail_wit_21_2_running.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 s_2.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    apply min_vertex_in_range_empty.
Qed.

Lemma proof_of_prim_entail_wit_22_1_running : prim_entail_wit_22_1_running.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hcandidate_next :
    (i + 1 < n) ->
    candidate_vertex_exists_in_range
      n g s_after
      l_lowcost_next l_edge_parent_next 1000000000).
  {
    intros Hlt.
    eapply unfinished_connected_state_has_candidate_vertex_by_count with
      (m := m) (from := lf)
      (to := lt) (wt := lw).
    - exact PreH15.
    - exact (prim_connected g src PreH16).
    - exact PreH30.
    - exists minIndex.
      eapply selected_state_after_add_minIndex_vvalid; eauto.
    - rewrite PreH27.
      lia.
    - exact PreH33.
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost_next (replace_Znth minIndex 1 l_visited) l_edge_parent_next s_after.
  replace ((i + 1) - 1) with i by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_22_2_running : prim_entail_wit_22_2_running.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hcandidate_next :
    (i + 1 < n) ->
    candidate_vertex_exists_in_range
      n g s_after
      l_lowcost_next l_edge_parent_next 1000000000).
  {
    intros Hlt.
    eapply unfinished_connected_state_has_candidate_vertex_by_count with
      (m := m) (from := lf)
      (to := lt) (wt := lw).
    - exact PreH15.
    - exact (prim_connected g src PreH16).
    - exact PreH39.
    - exists minIndex.
      eapply selected_state_after_add_minIndex_vvalid; eauto.
    - rewrite PreH36.
      lia.
    - exact PreH42.
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost_next (replace_Znth minIndex 1 l_visited) l_edge_parent_next s_after.
  replace ((i + 1) - 1) with i by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_23_1_running : prim_entail_wit_23_1_running.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hsafe_ret :
    safeExec (prim_state_is s_2) (return tt) X).
  {
    eapply Prim2_loop_finish with
      (n := n) (m := m)
      (from := lf) (to := lt)
      (wt := lw) (i := i_2); eauto.
    exact (prim_graph_valid g src PreH13).
  }
  assert (Hstate_full : state_vertex_count s_2 = n).
  { rewrite PreH18; lia. }
  assert (Hparent_all :
    forall v,
      1 <= v < n ->
      0 <= Znth v l_edge_parent_2 0 < 2 * m).
  {
    intros v Hv.
    eapply (parent_edges_match_state_all_range
      n m lf lt lw
      g src s_2 l_edge_parent_2 v); eauto; lia.
  }
  assert (Hparent_one :
    1 < n ->
      0 <= Znth 1 l_edge_parent_2 0 < 2 * m).
  { intro Hlt; apply Hparent_all; lia. }
  assert (Hprefix :
    prim_result_graph_matches_array_prefix
      n 0 nil nil nil g s_2.(Prim.graph_in_state)
      l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2).
  {
    unfold prim_result_graph_matches_array_prefix.
    split; [lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    intros k0 Hk0.
    simpl in Hk0.
    contradiction.
  }
  Exists l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 nil nil nil s_2 s_2.(Prim.graph_in_state).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_u (n - 1)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_v (n - 1)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_wt (n - 1)).
    rewrite (IntArray.seg_empty out_u 0 0).
    rewrite (IntArray.seg_empty out_v 0 0).
    rewrite (IntArray.seg_empty out_wt 0 0).
    cancel (IntArray.full from_arr m lf).
    cancel (IntArray.full to_arr m lt).
    cancel (IntArray.full weight_arr m lw).
    cancel (IntArray.undef_seg out_u 0 (n - 1)).
    cancel (IntArray.undef_seg out_v 0 (n - 1)).
    cancel (IntArray.undef_seg out_wt 0 (n - 1)).
    cancel (IntArray.full from_new (2 * m) l_from_new_2).
    cancel (IntArray.full to_new (2 * m) l_to_new_2).
    cancel (IntArray.full weight_new (2 * m) l_weight_new_2).
    cancel (IntArray.full first n l_first_2).
    cancel (IntArray.full link (2 * m) l_link_2).
    cancel (IntArray.full lowcost n l_lowcost_2).
    cancel (IntArray.full visited n l_visited_2).
    cancel (IntArray.full edge_parent n l_edge_parent_2).
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; exact Hstate_full);
      try (dump_pre_spatial; exact Hparent_all);
      try (dump_pre_spatial; exact Hparent_one);
      try (dump_pre_spatial; exact Hsafe_ret);
      try (dump_pre_spatial; exact Hprefix);
      try (dump_pre_spatial; unfold prim_state_graph_matches; reflexivity);
      try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_prim_entail_wit_23_2_running : prim_entail_wit_23_2_running.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsafe_ret :
    safeExec (prim_state_is s_2) (return tt) X).
  {
    eapply Prim2_loop_finish with
      (n := n) (m := m)
      (from := lf) (to := lt)
      (wt := lw) (i := i_2); eauto.
    exact (prim_graph_valid g src PreH13).
  }
  assert (Hstate_full : state_vertex_count s_2 = n).
  { rewrite PreH18; lia. }
  assert (Hparent_all :
    forall v,
      1 <= v < n ->
      0 <= Znth v l_edge_parent_2 0 < 2 * m).
  {
    intros v Hv.
    eapply (parent_edges_match_state_all_range
      n m lf lt lw
      g src s_2 l_edge_parent_2 v); eauto; lia.
  }
  assert (Hparent_one :
    1 < n ->
      0 <= Znth 1 l_edge_parent_2 0 < 2 * m).
  { intro Hlt; apply Hparent_all; lia. }
  assert (Hprefix :
    prim_result_graph_matches_array_prefix
      n 0 nil nil nil g s_2.(Prim.graph_in_state)
      l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2).
  {
    unfold prim_result_graph_matches_array_prefix.
    split; [lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    intros k0 Hk0.
    simpl in Hk0.
    contradiction.
  }
  Exists l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2 l_lowcost_2 l_visited_2 l_edge_parent_2 nil nil nil s_2 s_2.(Prim.graph_in_state).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_u (n - 1)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_v (n - 1)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_wt (n - 1)).
    rewrite (IntArray.seg_empty out_u 0 0).
    rewrite (IntArray.seg_empty out_v 0 0).
    rewrite (IntArray.seg_empty out_wt 0 0).
    cancel (IntArray.full from_arr m lf).
    cancel (IntArray.full to_arr m lt).
    cancel (IntArray.full weight_arr m lw).
    cancel (IntArray.undef_seg out_u 0 (n - 1)).
    cancel (IntArray.undef_seg out_v 0 (n - 1)).
    cancel (IntArray.undef_seg out_wt 0 (n - 1)).
    cancel (IntArray.full from_new (2 * m) l_from_new_2).
    cancel (IntArray.full to_new (2 * m) l_to_new_2).
    cancel (IntArray.full weight_new (2 * m) l_weight_new_2).
    cancel (IntArray.full first n l_first_2).
    cancel (IntArray.full link (2 * m) l_link_2).
    cancel (IntArray.full lowcost n l_lowcost_2).
    cancel (IntArray.full visited n l_visited_2).
    cancel (IntArray.full edge_parent n l_edge_parent_2).
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; exact Hstate_full);
      try (dump_pre_spatial; exact Hparent_all);
      try (dump_pre_spatial; exact Hparent_one);
      try (dump_pre_spatial; exact Hsafe_ret);
      try (dump_pre_spatial; exact Hprefix);
      try (dump_pre_spatial; unfold prim_state_graph_matches; reflexivity);
      try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_prim_entail_wit_24_running : prim_entail_wit_24_running.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (de := Znth i l_edge_parent 0).
  set (new_u := Znth de l_from_new 0).
  set (new_v := Znth de l_to_new 0).
  set (new_w := Znth de l_weight_new 0).
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent (l_out_u ++ (new_u :: nil)) (l_out_v ++ (new_v :: nil)) (l_out_wt ++ (new_w :: nil)) s rg.
  split_pure_spatial.
  - cancel (IntArray.full from_arr m lf).
    cancel (IntArray.full to_arr m lt).
    cancel (IntArray.full weight_arr m lw).
    replace (mst_idx + 1) with i by lia.
    cancel (IntArray.seg out_u 0 i (l_out_u ++ (new_u :: nil))).
    cancel (IntArray.undef_seg out_u i (n - 1)).
    cancel (IntArray.seg out_v 0 i (l_out_v ++ (new_v :: nil))).
    cancel (IntArray.undef_seg out_v i (n - 1)).
    cancel (IntArray.seg out_wt 0 i (l_out_wt ++ (new_w :: nil))).
    cancel (IntArray.undef_seg out_wt i (n - 1)).
    cancel (IntArray.full from_new (2 * m) l_from_new).
    cancel (IntArray.full to_new (2 * m) l_to_new).
    cancel (IntArray.full weight_new (2 * m) l_weight_new).
    cancel (IntArray.full first n l_first).
    cancel (IntArray.full link (2 * m) l_link).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full visited n l_visited).
    cancel (IntArray.full edge_parent n l_edge_parent).
  - assert (Hprefix_next :
      prim_result_graph_matches_array_prefix
        n (mst_idx + 1)
        (l_out_u ++ (new_u :: nil))
        (l_out_v ++ (new_v :: nil))
        (l_out_wt ++ (new_w :: nil))
        g rg
        l_edge_parent l_from_new l_to_new l_weight_new).
    {
      unfold prim_result_graph_matches_array_prefix in *.
      destruct PreH28 as [Hidx_range [Hlen_u [Hlen_v [Hlen_w Hslots]]]].
      split; [lia|].
      split.
      { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
      split.
      { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
      split.
      { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
      intros k0 Hk.
        assert (Hk_cases : In k0 (Zrange 0 mst_idx) \/ k0 = mst_idx).
        {
          rewrite <- In_Zrange in Hk.
          destruct (Z_lt_ge_dec k0 mst_idx).
          - left. apply In_Zrange. lia.
          - right. lia.
        }
        destruct Hk_cases as [Hk_old | Hk_new].
        + specialize (Hslots k0 Hk_old).
          destruct Hslots as [Hevalid [Hstep [Hweight [Hfrom [Hto Hwt]]]]].
          split; [exact Hevalid|].
          split.
          * rewrite Znth_app_l_local by (rewrite Hlen_u; rewrite <- In_Zrange in Hk_old; lia).
            rewrite Znth_app_l_local by (rewrite Hlen_v; rewrite <- In_Zrange in Hk_old; lia).
            exact Hstep.
          * split.
            -- rewrite Znth_app_l_local by (rewrite Hlen_w; rewrite <- In_Zrange in Hk_old; lia).
               exact Hweight.
            -- split.
               ++ rewrite Znth_app_l_local by (rewrite Hlen_u; rewrite <- In_Zrange in Hk_old; lia).
                  exact Hfrom.
               ++ split.
                  ** rewrite Znth_app_l_local by (rewrite Hlen_v; rewrite <- In_Zrange in Hk_old; lia).
                     exact Hto.
                  ** rewrite Znth_app_l_local by (rewrite Hlen_w; rewrite <- In_Zrange in Hk_old; lia).
                     exact Hwt.
        + subst k0.
          assert (Hi_eq : i = mst_idx + 1) by lia.
          subst de new_u new_v new_w.
          rewrite Hi_eq in *.
          set (de1 := Znth (mst_idx + 1) l_edge_parent 0).
          assert (Hde_range : 0 <= de1 < 2 * graph_edge_count g).
          {
            pose proof (array_graph_edge_count _ _ _ _ _ _ PreH18) as Hecount.
            rewrite Hecount.
            subst de1.
            split; [exact PreH3 | exact PreH2].
          }
          assert (He_rg : graph_basic.evalid rg (de1 / 2)).
          {
            unfold prim_state_graph_matches in PreH27.
            subst rg.
            destruct PreH25 as [_ [_ Hparent_exact]].
            apply Hparent_exact.
            exists (mst_idx + 1).
            split.
            - eapply array_graph_vertex_in; eauto; lia.
            - split.
              + lia.
              + split.
                * eapply completed_growing_subgraph_vvalid; eauto.
                  eapply array_graph_vertex_in; eauto; lia.
                * reflexivity.
          }
          assert (Hstep_g :
            graph_basic.step_aux g (de1 / 2)
              (Znth de1 l_from_new 0) (Znth de1 l_to_new 0)).
          {
            eapply (directed_array_graph_step
              g l_from_new l_to_new l_weight_new de1).
            - exact PreH20.
            - apply (prim_graph_valid _ _ PreH19).
            - exact Hde_range.
            - eapply array_graph_directed_edge_valid.
              + exact PreH18.
              + subst de1.
                split; [exact PreH3 | exact PreH2].
          }
          assert (Hstep_rg :
            graph_basic.step_aux rg (de1 / 2)
              (Znth de1 l_from_new 0) (Znth de1 l_to_new 0)).
          {
            unfold prim_state_graph_matches in PreH27.
            subst rg.
            destruct PreH25 as [_ [_ Hparent_exact]].
            apply Hparent_exact in He_rg.
            destruct He_rg as [v [Hv_in [Hv_not_src [Hv_valid Heq]]]].
            rewrite Heq.
            destruct PreH22 as [Hgvalid_s [_ Hsub_sg]].
            specialize (Hgvalid_s (Znth v l_edge_parent 0 / 2)).
            assert (He_s : graph_basic.evalid s.(Prim.graph_in_state)
                            (Znth v l_edge_parent 0 / 2)).
            {
              apply Hparent_exact.
              exists v; repeat split; auto.
            }
            specialize (Hgvalid_s He_s).
            destruct Hgvalid_s as [u0 [v0 Hstep_any]].
            destruct Hsub_sg as [_ Hsub_step].
            pose proof (Hsub_step u0 v0 (Znth v l_edge_parent 0 / 2)
              Hstep_any) as Hstep_g_any.
            rewrite Heq in Hstep_g.
            pose proof (graph_basic.step_aux_unique_undirected
              g (Znth v l_edge_parent 0 / 2)
              u0 v0 (Znth de1 l_from_new 0) (Znth de1 l_to_new 0)
              (prim_graph_valid _ _ PreH19) Hstep_g_any Hstep_g) as Hunq.
            destruct Hunq as [[Hu Hv] | [Hu Hv]]; subst.
            - exact Hstep_any.
            - apply graph_basic.step_sym. exact Hstep_any.
          }
          split; [exact He_rg|].
          split.
          { rewrite Znth_app_r_local.
            - rewrite Hlen_u.
              replace (mst_idx - mst_idx) with 0 by lia.
              rewrite Znth_app_r_local.
              + rewrite Hlen_v.
                replace (mst_idx - mst_idx) with 0 by lia.
                unfold Znth; simpl.
                exact Hstep_rg.
              + lia.
            - lia. }
          split.
          * rewrite Znth_app_r_local.
            -- rewrite Hlen_w.
               replace (mst_idx - mst_idx) with 0 by lia.
               unfold Znth; simpl.
               eapply directed_array_graph_weight.
               ++ exact PreH20.
               ++ exact Hde_range.
            -- lia.
          * split.
            -- rewrite Znth_app_r_local.
               ++ rewrite Hlen_u.
                  replace (mst_idx - mst_idx) with 0 by lia.
                  unfold Znth; simpl. reflexivity.
               ++ lia.
            -- split.
               ++ rewrite Znth_app_r_local.
                  ** rewrite Hlen_v.
                     replace (mst_idx - mst_idx) with 0 by lia.
                     unfold Znth; simpl. reflexivity.
                  ** lia.
               ++ rewrite Znth_app_r_local.
                  ** rewrite Hlen_w.
                     replace (mst_idx - mst_idx) with 0 by lia.
                     unfold Znth; simpl. reflexivity.
                  ** lia.
    }
    unfold new_u, new_v, new_w, de in Hprefix_next.
    split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; exact Hprefix_next);
      try (dump_pre_spatial; lia);
      try (dump_pre_spatial; reflexivity);
      try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel];
      try solve [
        apply derivable1s_coq_prop_r;
        intro Hnext;
        apply PreH29;
        lia
      ].
Qed.

Lemma proof_of_prim_return_wit_1_running : prim_return_wit_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hidx_full : mst_idx = n - 1) by lia.
  assert (Hsafe_ret : safeExec (prim_state_graph_matches rg)
    (return tt) X).
  {
    eapply safeExec_conseq; [exact PreH28 |].
    intros st Hst. unfold prim_state_is in Hst. subst st. exact PreH24.
  }
  assert (Hresult : prim_result_graph_matches_array
    n l_out_u l_out_v l_out_wt g rg).
  {
    rewrite Hidx_full in PreH25.
    eapply prim_result_graph_matches_array_of_full_prefix; eauto.
  }
  Exists l_out_u l_out_v l_out_wt rg
    from_new to_new weight_new first link lowcost visited edge_parent
    l_from_new l_to_new l_weight_new l_first l_link
    l_lowcost l_visited l_edge_parent out_u out_v out_wt.
  split_pure_spatial.
  - rewrite Hidx_full.
    sep_apply_l_atomic (IntArray.seg_to_full out_u 0 (n - 1) l_out_u).
    sep_apply_l_atomic (IntArray.seg_to_full out_v 0 (n - 1) l_out_v).
    sep_apply_l_atomic (IntArray.seg_to_full out_wt 0 (n - 1) l_out_wt).
    sepcon_assoc_change; cancel.
    simpl; rewrite !Z.add_0_r, !Z.sub_0_r.
    cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_prim_low_level_spec_entail_high_level_spec : prim_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists lf lt lw
         g src X.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia).
  cancel (IntArray.full from_arr m lf).
  cancel (IntArray.full to_arr m lt).
  cancel (IntArray.full weight_arr m lw).
  Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
  Intros lru lrv lrwt rg rfrom rto rweight rfirst rlink rlow rvis redge
    lfrom lto lweight lfirst llink llow lvis ledge retu retv retwt.
  Exists lru lrv lrwt rg rfrom rto rweight rfirst rlink rlow rvis redge
    lfrom lto lweight lfirst llink llow lvis ledge retu retv retwt.
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; lia).
Qed.
