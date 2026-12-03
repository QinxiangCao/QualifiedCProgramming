From SimpleC.Verification Require Import VCPrelude.
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_heap_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_heap_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import GraphLib.graph_basic.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib.
From ListLib.Base Require Import Positional.
Local Open Scope sac.

Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_proof_manual1.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_1 : prim_forward_star_heap_entail_wit_19_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hscan_loop :
    prim_heap_scan_state
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      l_lowcost_next l_edge_parent_next (Znth cur_edge l_link 0)
      selected min queue_map_before l_lowcost_next l_edge_parent_next
      queue_map_next X).
  { rewrite <- PreH23. exact PreH27. }
  Exists selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next queue_map_before queue_map_next s s_after.
  split_pure_spatial.
  - sepcon_assoc_change.
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_2 : prim_forward_star_heap_entail_wit_19_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hnot_cut :
    ~ is_cut_edge_to_vertex g s_after
        (Znth current_edge l_to_new 0) (current_edge / 2)).
  {
    eapply prim_heap_scan_state_current_edge_not_cut_when_visited; eauto.
  }
  assert (Hscan_loop :
    prim_heap_scan_state
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link 0)
      selected min queue_map_before l_lowcost_cur l_edge_parent_cur
      queue_map_cur X).
  {
    eapply (prim_heap_scan_state_step_no_update
      n m lf lt lw
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      l_lowcost_cur l_edge_parent_cur current_edge selected min
      queue_map_before queue_map_cur X).
    - exact PreH25.
    - exact PreH22.
    - exact PreH23.
    - intros e He. specialize (PreH24 e He). lia.
    - exact PreH27.
    - exact PreH6.
    - exact PreH21.
    - left. exact Hnot_cut.
  }
  Exists selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after.
  split_pure_spatial.
  - sepcon_assoc_change.
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_3 : prim_forward_star_heap_entail_wit_19_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hto_range :
    0 <= Znth current_edge l_to_new 0 < n).
  {
    eapply directed_array_graph_to_range; eauto; lia.
  }
  assert (Hfalse : False) by lia.
  contradiction.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_4 : prim_forward_star_heap_entail_wit_19_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hto_range :
    0 <= Znth current_edge l_to_new 0 < n).
  {
    eapply directed_array_graph_to_range; eauto; lia.
  }
  assert (Hfalse : False) by lia.
  contradiction.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_5 : prim_forward_star_heap_entail_wit_19_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hscan_loop :
    prim_heap_scan_state
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link 0)
      selected min queue_map_before l_lowcost_cur l_edge_parent_cur
      queue_map_cur X).
  {
    eapply (prim_heap_scan_state_step_no_update
      n m lf lt lw
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      l_lowcost_cur l_edge_parent_cur current_edge selected min
      queue_map_before queue_map_cur X).
    - exact PreH26.
    - exact PreH23.
    - exact PreH24.
    - intros e He. specialize (PreH25 e He). lia.
    - exact PreH28.
    - exact PreH7.
    - exact PreH22.
    - right.
      set (w := Znth current_edge l_weight_new 0) in *.
      set (lc :=
        Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0) in *.
      change (lc <= w).
      destruct (Z.compare w lc) eqn:Hcmp.
      + apply Z.compare_eq_iff in Hcmp.
        rewrite Hcmp.
        apply Z.le_refl.
      + exfalso.
        unfold Z.ge in PreH1.
        rewrite Hcmp in PreH1.
        apply PreH1; reflexivity.
      + apply Z.compare_gt_iff in Hcmp.
        apply Z.lt_le_incl.
        exact Hcmp.
  }
  Exists selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur queue_map_before queue_map_cur s s_after.
  split_pure_spatial.
  - sepcon_assoc_change.
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_6 : prim_forward_star_heap_entail_wit_19_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  pose proof (prim_heap_scan_state_current_edge_range
    g src chosen s s_after
    l_from_new l_first l_link l_to_new l_weight_new
    l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
    l_lowcost_cur l_edge_parent_cur current_edge selected min
    queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur
    X PreH2 PreH17) as Hrange.
  assert (Hfalse : False) by lia.
  contradiction.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_19_7 : prim_forward_star_heap_entail_wit_19_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  pose proof (prim_heap_scan_state_current_edge_range
    g src chosen s s_after
    l_from_new l_first l_link l_to_new l_weight_new
    l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
    l_lowcost_cur l_edge_parent_cur current_edge selected min
    queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur
    X PreH3 PreH18) as Hrange.
  pose proof (array_graph_edge_count
    n m lf lt lw
    g PreH22) as Hcount.
  assert (Hfalse : False) by lia.
  contradiction.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_20 : prim_forward_star_heap_entail_wit_20.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hloop :
    prim_heap_loop_state g src chosen
      s_after l_lowcost_cur (replace_Znth selected 1 l_visited)
      l_edge_parent_cur queue_map_cur X).
  {
    subst current_edge.
    eapply prim_heap_scan_state_finish_loop.
    - exact PreH20.
    - exact PreH22.
    - exact PreH17.
    - exact PreH18.
    - exact PreH16.
  }
  unfold store_heap at 1.
  Intros key_values data_values pos_values.
  assert (Hheap_nonempty : chosen < n -> heap_size > 0).
  {
    intro Hchosen_lt.
    destruct (prim_heap_loop_state_present_if_unfinished
      n m lf lt lw
      g src chosen s_after
      l_lowcost_cur (replace_Znth selected 1 l_visited)
      l_edge_parent_cur queue_map_cur X
      PreH20 PreH21 Hchosen_lt Hloop) as [v [key Hpresent]].
    eapply heap_representation_present_size_positive; eauto.
  }
  unfold store_heap.
  Exists l_first l_link l_from_new l_to_new l_weight_new
    l_lowcost_cur (replace_Znth selected 1 l_visited) l_edge_parent_cur
    queue_map_cur s_after.
  Exists key_values data_values pos_values.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_21_1 : prim_forward_star_heap_entail_wit_21_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hchosen_eq : chosen = n).
  {
    destruct (Z_lt_ge_dec chosen n) as [Hlt | Hge].
    - specialize (PreH22 Hlt). lia.
    - lia.
  }
  subst chosen.
  prop_apply (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlow_len.
  assert (Hdone :
    prim_heap_done_state g src s
      l_lowcost l_visited l_edge_parent queue_map
      X).
  {
    eapply prim_heap_loop_state_done; eauto; lia.
  }
  pose proof Hdone as Hdone_contents.
  unfold prim_heap_done_state in Hdone_contents.
  destruct Hdone_contents as
    [Hgrow [Hvisited [Hcount [Hselected [Hlow [Hmap Hsafe]]]]]].
  assert (Hstate_full : state_vertex_count s = n).
  { rewrite Hcount, Hlow_len. reflexivity. }
  assert (Hparent_all :
    forall v,
      1 <= v < n ->
      0 <= Znth v l_edge_parent 0 < 2 * m).
  {
    intros v Hv.
    eapply (parent_edges_match_state_all_range
      n m lf lt lw
      g src s l_edge_parent v);
      eauto; subst src; lia.
  }
  assert (Hparent_one :
    1 < n ->
      0 <= Znth 1 l_edge_parent 0 < 2 * m).
  { intro Hlt; apply Hparent_all; lia. }
  assert (Hprefix :
    prim_result_graph_matches_array_prefix
      n 0 nil nil nil g s.(Prim.graph_in_state)
      l_edge_parent l_from_new l_to_new l_weight_new).
  {
    unfold prim_result_graph_matches_array_prefix.
    split; [lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    intros k Hk.
    simpl in Hk.
    contradiction.
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent nil nil nil queue_map s s.(Prim.graph_in_state).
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
    cancel (IntArray.full from_new (2 * m) l_from_new).
    cancel (IntArray.full to_new (2 * m) l_to_new).
    cancel (IntArray.full weight_new (2 * m) l_weight_new).
    cancel (IntArray.full first n l_first).
    cancel (IntArray.full link (2 * m) l_link).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full visited n l_visited).
    cancel (IntArray.full edge_parent n l_edge_parent).
    cancel (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size).
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; exact Hdone);
      try (dump_pre_spatial; exact Hgrow);
      try (dump_pre_spatial; exact Hvisited);
      try (dump_pre_spatial; exact Hstate_full);
      try (dump_pre_spatial; exact Hselected);
      try (dump_pre_spatial; exact Hlow);
      try (dump_pre_spatial; exact Hsafe);
      try (dump_pre_spatial; exact Hprefix);
      try (dump_pre_spatial; exact Hparent_all);
      try (dump_pre_spatial; exact Hparent_one);
      try (dump_pre_spatial; unfold prim_state_graph_matches; reflexivity);
      try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_21_2 : prim_forward_star_heap_entail_wit_21_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hchosen_eq : chosen = n) by lia.
  subst chosen.
  prop_apply (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlow_len.
  assert (Hdone :
    prim_heap_done_state g src s
      l_lowcost l_visited l_edge_parent queue_map
      X).
  {
    eapply prim_heap_loop_state_done; eauto; lia.
  }
  pose proof Hdone as Hdone_contents.
  unfold prim_heap_done_state in Hdone_contents.
  destruct Hdone_contents as
    [Hgrow [Hvisited [Hcount [Hselected [Hlow [Hmap Hsafe]]]]]].
  assert (Hstate_full : state_vertex_count s = n).
  { rewrite Hcount, Hlow_len. reflexivity. }
  assert (Hparent_all :
    forall v,
      1 <= v < n ->
      0 <= Znth v l_edge_parent 0 < 2 * m).
  {
    intros v Hv.
    eapply (parent_edges_match_state_all_range
      n m lf lt lw
      g src s l_edge_parent v);
      eauto; subst src; lia.
  }
  assert (Hparent_one :
    1 < n ->
      0 <= Znth 1 l_edge_parent 0 < 2 * m).
  { intro Hlt; apply Hparent_all; lia. }
  assert (Hprefix :
    prim_result_graph_matches_array_prefix
      n 0 nil nil nil g s.(Prim.graph_in_state)
      l_edge_parent l_from_new l_to_new l_weight_new).
  {
    unfold prim_result_graph_matches_array_prefix.
    split; [lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    split; [rewrite Zlength_nil; lia|].
    intros k Hk.
    simpl in Hk.
    contradiction.
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent nil nil nil queue_map s s.(Prim.graph_in_state).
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
    cancel (IntArray.full from_new (2 * m) l_from_new).
    cancel (IntArray.full to_new (2 * m) l_to_new).
    cancel (IntArray.full weight_new (2 * m) l_weight_new).
    cancel (IntArray.full first n l_first).
    cancel (IntArray.full link (2 * m) l_link).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full visited n l_visited).
    cancel (IntArray.full edge_parent n l_edge_parent).
    cancel (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size).
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; exact Hdone);
      try (dump_pre_spatial; exact Hgrow);
      try (dump_pre_spatial; exact Hvisited);
      try (dump_pre_spatial; exact Hstate_full);
      try (dump_pre_spatial; exact Hselected);
      try (dump_pre_spatial; exact Hlow);
      try (dump_pre_spatial; exact Hsafe);
      try (dump_pre_spatial; exact Hprefix);
      try (dump_pre_spatial; exact Hparent_all);
      try (dump_pre_spatial; exact Hparent_one);
      try (dump_pre_spatial; unfold prim_state_graph_matches; reflexivity);
      try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_22 : prim_forward_star_heap_entail_wit_22.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  sep_apply_l_atomic (IntArray.full_split_to_missing_i
    edge_parent out_i n l_edge_parent 0);
    [apply derivable1s_coq_prop_r; lia |].
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_out_u l_out_v l_out_wt queue_map s rg.
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i
       from_new (Znth out_i l_edge_parent 0)
       (2 * m) l_from_new 0);
    [apply derivable1s_coq_prop_r; lia |].
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i
       to_new (Znth out_i l_edge_parent 0)
       (2 * m) l_to_new 0);
    [apply derivable1s_coq_prop_r; lia |].
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i
       weight_new (Znth out_i l_edge_parent 0)
       (2 * m) l_weight_new 0);
    [apply derivable1s_coq_prop_r; lia |].
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; reflexivity);
      try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_23 : prim_forward_star_heap_entail_wit_23.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  pose proof PreH22 as Hdirected.
  unfold directed_array_graph, directed_array_graph_prefix in PreH22.
  destruct PreH22 as [_ [Hfrom_len [Hto_len [Hwt_len _]]]].
  pose proof (array_graph_edge_count
    n m lf lt lw
    g PreH20) as Hedge_count.
  rewrite Hedge_count in Hfrom_len, Hto_len, Hwt_len.
  pose proof PreH29 as Hlow_orig.
  destruct PreH29 as [Hlp_len _].
  assert (Hout_graph : In out_i (graph_vertices g)).
  { eapply array_graph_vertex_in; eauto; lia. }
  pose proof (Hlp_len out_i Hout_graph) as [_ Hparent_out_idx].
  assert (Hde_from_range :
    0 <= edge_id < Zlength l_from_new).
  {
    split; [exact PreH1 |].
    replace (Zlength l_from_new) with (2 * m) by (symmetry; exact Hfrom_len).
    exact PreH2.
  }
  assert (Hde_to_range :
    0 <= edge_id < Zlength l_to_new).
  {
    split; [exact PreH1 |].
    replace (Zlength l_to_new) with (2 * m) by (symmetry; exact Hto_len).
    exact PreH2.
  }
  assert (Hde_wt_range :
    0 <= edge_id < Zlength l_weight_new).
  {
    split; [exact PreH1 |].
    replace (Zlength l_weight_new) with (2 * m) by (symmetry; exact Hwt_len).
    exact PreH2.
  }
  set (de := edge_id).
  set (new_u := Znth de l_from_new 0).
  set (new_v := Znth de l_to_new 0).
  set (new_w := Znth de l_weight_new 0).
  assert (Hprefix_next :
    prim_result_graph_matches_array_prefix
      n (mst_idx + 1)
      (l_out_u ++ (new_u :: nil))
      (l_out_v ++ (new_v :: nil))
      (l_out_wt ++ (new_w :: nil))
      g rg
      l_edge_parent l_from_new l_to_new l_weight_new).
  {
    subst de new_u new_v new_w.
    rewrite PreH4.
    eapply prim_result_graph_matches_array_prefix_snoc__prim_loop_close
      with (m := m) (from := lf)
           (to := lt) (wt := lw)
           (src := src) (s := s)
           (idx := mst_idx) (v := out_i); eauto; lia.
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent (l_out_u ++ (new_u :: nil)) (l_out_v ++ (new_v :: nil)) (l_out_wt ++ (new_w :: nil)) queue_map s rg.
  split_pure_spatial.
  - subst de new_u new_v new_w.
    sepcon_assoc_change.
    cancel (IntArray.full from_arr m lf).
    cancel (IntArray.full to_arr m lt).
    cancel (IntArray.full weight_arr m lw).
    cancel (IntArray.seg out_u 0 (mst_idx + 1)
      (l_out_u ++ Znth edge_id l_from_new 0 :: nil)).
    cancel (IntArray.undef_seg out_u (mst_idx + 1) (n - 1)).
    cancel (IntArray.seg out_v 0 (mst_idx + 1)
      (l_out_v ++ Znth edge_id l_to_new 0 :: nil)).
    cancel (IntArray.undef_seg out_v (mst_idx + 1) (n - 1)).
    cancel (IntArray.seg out_wt 0 (mst_idx + 1)
      (l_out_wt ++ Znth edge_id l_weight_new 0 :: nil)).
    cancel (IntArray.undef_seg out_wt (mst_idx + 1) (n - 1)).
    cancel (IntArray.full from_new (2 * m) l_from_new).
    cancel (IntArray.full to_new (2 * m) l_to_new).
    cancel (IntArray.full weight_new (2 * m) l_weight_new).
    cancel (IntArray.full first n l_first).
    cancel (IntArray.full link (2 * m) l_link).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full visited n l_visited).
    cancel (IntArray.full edge_parent n l_edge_parent).
    cancel (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size).
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; exact Hdirected);
      try (dump_pre_spatial; exact Hlow_orig);
      try (dump_pre_spatial; exact Hprefix_next);
      try (dump_pre_spatial; lia);
      try solve [
        apply derivable1s_coq_prop_r;
        intro Hnext;
        apply PreH32;
        lia
      ].
Qed.

Lemma proof_of_prim_forward_star_heap_return_wit_1 : prim_forward_star_heap_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hidx_full : mst_idx = n - 1) by lia.
  assert (Hsafe_ret : safeExec (prim_state_graph_matches rg)
    (return tt) X).
  {
    eapply safeExec_conseq; [exact PreH32 |].
    intros st Hst. unfold prim_state_is in Hst. subst st. exact PreH28.
  }
  assert (Hresult : prim_result_graph_matches_array
    n l_out_u l_out_v l_out_wt g rg).
  {
    rewrite Hidx_full in PreH29.
    eapply prim_result_graph_matches_array_of_full_prefix; eauto.
  }
  Exists l_out_u l_out_v l_out_wt rg
    from_new to_new weight_new first link lowcost visited edge_parent
    heap_cost heap_vertex heap_pos heap_size queue_map
    l_from_new l_to_new l_weight_new l_first l_link
    l_lowcost l_visited l_edge_parent out_u out_v out_wt.
  split_pure_spatial.
  - rewrite Hidx_full, PreH10.
    sep_apply_l_atomic (IntArray.seg_to_full out_u 0 (n - 1) l_out_u).
    sep_apply_l_atomic (IntArray.seg_to_full out_v 0 (n - 1) l_out_v).
    sep_apply_l_atomic (IntArray.seg_to_full out_wt 0 (n - 1) l_out_wt).
    sepcon_assoc_change; cancel.
    simpl; rewrite !Z.add_0_r, !Z.sub_0_r.
    cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.





Lemma proof_of_prim_forward_star_heap_partial_solve_wit_38_pure : prim_forward_star_heap_partial_solve_wit_38_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto || auto).
Qed.





Lemma proof_of_prim_forward_star_heap_partial_solve_wit_39_pure : prim_forward_star_heap_partial_solve_wit_39_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto || auto).
Qed.











Lemma proof_of_prim_forward_star_heap_partial_solve_wit_46_pure : prim_forward_star_heap_partial_solve_wit_46_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto || auto).
  assert (Hupdate : partial_map_update_or_add_pre queue_map_cur
    (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0)).
  {
    eapply prim_heap_scan_state_update_or_add_pre.
    - exact PreH22.
    - reflexivity.
    - reflexivity.
    - exact PreH1.
  }
  sep_apply_l_atomic (store_heap_size_le_data_bound heap_cost heap_vertex heap_pos
    n heap_capacity_2 queue_map_cur heap_size).
  Intros_p Hheap_size_le_n.
  pose proof (connected_array_graph_vertex_count_le_twice_edges
    n m lf lt lw
    g PreH26
    (prim_connected g src PreH27) PreH8) as Hn_edges.
  repeat split_pures; dump_pre_spatial; unfold heap_capacity; auto; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_low_level_spec_entail_high_level_spec : prim_forward_star_heap_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists lf lt lw
         g src
         (result_state (initStPred g src)
            (Prim2 g)).
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try (dump_pre_spatial;
      apply safeExec_result_state;
      exists (initSt g src);
      reflexivity).
  cancel (IntArray.full from_arr m lf).
  cancel (IntArray.full to_arr m lt).
  cancel (IntArray.full weight_arr m lw).
  Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
  Intros lru lrv lrwt rg rfrom rto rweight rfirst rlink rlow rvis redge
    rheapc rheapv rheappos rsize rqmap lfrom lto lweight lfirst llink llow lvis ledge
    retu retv retwt.
  Exists lru lrv lrwt rg rfrom rto rweight rfirst rlink rlow rvis redge
    rheapc rheapv rheappos rsize rqmap lfrom lto lweight lfirst llink llow lvis ledge
    retu retv retwt.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures;
      try (dump_pre_spatial; assumption);
      try (dump_pre_spatial; lia).
    apply derivable1s_coq_prop_r.
    match goal with
    | Hsafe : safeExec (prim_state_graph_matches ?rg0) (return tt) ?X,
      Henv : PrimEnv ?g0 ?src0 |- return_is_mst ?g0 ?rg0 =>
        unfold safeExec, safe in Hsafe;
        destruct Hsafe as [sigma [Hgraph Hsafe]];
        rewrite wp_ret in Hsafe;
        sets_unfold in Hsafe;
        unfold result_state in Hsafe;
        destruct Hsafe as [s0 [Hinit Hrun]];
        pose proof (Prim2_correct_concrete g0 src0 Henv) as Hhoare;
        unfold Hoare in Hhoare;
        specialize (Hhoare s0 tt sigma Hinit Hrun);
        unfold prim_state_graph_matches in Hgraph;
        rewrite <- Hgraph;
        exact Hhoare
    end.
Qed.
