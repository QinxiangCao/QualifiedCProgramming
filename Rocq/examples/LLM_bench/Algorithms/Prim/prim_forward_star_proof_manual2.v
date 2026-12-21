From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_forward_star_c_program.
#[local] Existing Instance prim_forward_star_c_program.ProgramCEnv | 0.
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

Lemma proof_of_prim_entail_wit_18_1_boot : prim_entail_wit_18_1_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (array_graph_edge_count
    n m lf lt lw
    g PreH19) as Hcount.
  assert (Hde_range_m : 0 <= current_e < 2 * m) by lia.
  assert (Hde_range_g : 0 <= current_e < 2 * graph_edge_count g) by lia.
  pose proof (scan_minIndex_adjacency_prefix_current_in
    g s_after l_from_new l_first l_link
    l_to_new l_weight_new minIndex current_e
    l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur
    PreH7 PreH42) as Hcurrent_in.
  assert (Hfrom_eq : Znth current_e l_from_new 0 = minIndex).
  {
    rewrite vertex_directed_edges_In in Hcurrent_in.
    exact (proj2 Hcurrent_in).
  }
  assert (Hedge_valid : edge_valid g (current_e / 2)).
  { eapply array_graph_directed_edge_valid; eauto. }
  pose proof (selected_state_after_add_minIndex_vvalid
    g src i n s s_after
    l_from_new l_to_new l_edge_parent l_lowcost
    l_visited minIndex PreH38) as Hmin_valid_after.
  assert (Hv_graph : In (Znth current_e l_to_new 0) (graph_vertices g)).
  {
    eapply array_graph_vertex_in; [exact PreH19 |].
    split; [exact PreH4 | exact PreH3].
  }
  pose proof (selected_state_after_add_visited
    g src i n s s_after
    l_from_new l_to_new l_edge_parent l_lowcost
    l_visited minIndex PreH38) as Hvisited_after.
  pose proof
    (fun Hto_valid =>
       let Hvalid_to_visited :=
         proj2 (Hvisited_after (Znth current_e l_to_new 0) Hv_graph) in
       let Hvisited_nonzero := Hvalid_to_visited Hto_valid in
       Hvisited_nonzero PreH2)
    as Hto_not_valid.
  assert (Hcut :
    is_cut_edge_to_vertex g s_after
      (Znth current_e l_to_new 0) (current_e / 2)).
  {
    eapply directed_edge_is_cut_edge_to_vertex.
    - exact PreH21.
    - eapply array_graph_gvalid; eauto.
    - exact Hde_range_g.
    - exact Hedge_valid.
    - exact
        (eq_rect minIndex
           (fun v => graph_basic.vvalid s_after.(Prim.graph_in_state) v)
           Hmin_valid_after
           (Znth current_e l_from_new 0)
           (eq_sym Hfrom_eq)).
    - exact Hto_not_valid.
  }
  assert (Hone :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_e
      (replace_Znth (Znth current_e l_to_new 0)
        (Znth current_e l_weight_new 0) l_lowcost_cur)
      (replace_Znth (Znth current_e l_to_new 0)
        current_e l_edge_parent_cur)).
  {
    unfold scan_one_directed_edge_update.
    left.
    refine (conj Hcut _).
    refine (conj PreH1 _).
    split; reflexivity.
  }
  assert (Hscan_next :
    scan_minIndex_adjacency_prefix_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      (Znth current_e l_link 0)
      l_lowcost l_edge_parent
      (replace_Znth (Znth current_e l_to_new 0)
        (Znth current_e l_weight_new 0) l_lowcost_cur)
      (replace_Znth (Znth current_e l_to_new 0)
        current_e l_edge_parent_cur)).
  {
    eapply scan_minIndex_adjacency_prefix_step; eauto.
  }
  assert (Hparent_updated :
    parent_edges_match_state
      g src s_after
      (replace_Znth (Znth current_e l_to_new 0)
         current_e l_edge_parent_cur)).
  {
    unfold parent_edges_match_state in *.
    destruct PreH41 as [Hsrc_after [Hparent_range_old Hparent_exact_old]].
    split; [exact Hsrc_after|].
    split.
    - intros v Hv_in Hv_not_src Hv_valid.
      destruct (Z.eq_dec v (Znth current_e l_to_new 0)) as [Hv_eq | Hv_neq].
      + subst v.
        contradiction.
      + rewrite Znth_replace_Znth_diff_nonneg_local.
        * eapply Hparent_range_old; eauto.
        * exact PreH4.
        * eapply array_graph_vertex_range; eauto.
        * congruence.
    - intros e.
      split.
      + intro He.
        apply Hparent_exact_old in He.
        destruct He as [v [Hv_graph_parent [Hv_not_src [Hv_valid Heq]]]].
        exists v.
        split; [exact Hv_graph_parent|].
        split; [exact Hv_not_src|].
        split; [exact Hv_valid|].
        destruct (Z.eq_dec v (Znth current_e l_to_new 0)) as [Hv_eq | Hv_neq].
        * subst v; contradiction.
        * rewrite Znth_replace_Znth_diff_nonneg_local.
          -- exact Heq.
          -- exact PreH4.
          -- eapply array_graph_vertex_range; eauto.
          -- congruence.
      + intros [v [Hv_graph_parent [Hv_not_src [Hv_valid Heq]]]].
        apply Hparent_exact_old.
        exists v.
        split; [exact Hv_graph_parent|].
        split; [exact Hv_not_src|].
        split; [exact Hv_valid|].
        destruct (Z.eq_dec v (Znth current_e l_to_new 0)) as [Hv_eq | Hv_neq].
        * subst v; contradiction.
        * rewrite Znth_replace_Znth_diff_nonneg_local in Heq.
          -- exact Heq.
          -- exact PreH4.
          -- eapply array_graph_vertex_range; eauto.
          -- congruence.
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent (replace_Znth (Znth current_e l_to_new 0)
           (Znth current_e l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_e l_to_new 0)
           current_e l_edge_parent_cur) s s_after x_u x_v s_next.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; exact Hparent_updated);
    try (dump_pre_spatial; lia).
  all: try solve [
      LLM_pre_process ltac:(lia || nia || int_auto)
    | sep_apply store_int_undef_store_int;
      sep_apply store_int_undef_store_int;
      cancel
    | cancel
    ].
Qed.

Lemma proof_of_prim_entail_wit_18_2_boot : prim_entail_wit_18_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (array_graph_edge_count
    n m lf lt lw
    g PreH19) as Hcount.
  assert (Hde_range_m : 0 <= current_e < 2 * m) by lia.
  assert (Hde_range_g : 0 <= current_e < 2 * graph_edge_count g) by lia.
  pose proof (scan_minIndex_adjacency_prefix_current_in
    g s_after l_from_new l_first l_link
    l_to_new l_weight_new minIndex current_e
    l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur
    PreH7 PreH33) as Hcurrent_in.
  assert (Hfrom_eq : Znth current_e l_from_new 0 = minIndex).
  {
    rewrite vertex_directed_edges_In in Hcurrent_in.
    exact (proj2 Hcurrent_in).
  }
  assert (Hedge_valid : edge_valid g (current_e / 2)).
  { eapply array_graph_directed_edge_valid; eauto. }
  pose proof (selected_state_after_add_minIndex_vvalid
    g src i n s s_after
    l_from_new l_to_new l_edge_parent l_lowcost
    l_visited minIndex PreH29) as Hmin_valid_after.
  assert (Hv_graph : In (Znth current_e l_to_new 0) (graph_vertices g)).
  {
    eapply array_graph_vertex_in; [exact PreH19 |].
    split; [exact PreH4 | exact PreH3].
  }
  pose proof (selected_state_after_add_visited
    g src i n s s_after
    l_from_new l_to_new l_edge_parent l_lowcost
    l_visited minIndex PreH29) as Hvisited_after.
  pose proof
    (fun Hto_valid =>
       let Hvalid_to_visited :=
         proj2 (Hvisited_after (Znth current_e l_to_new 0) Hv_graph) in
       let Hvisited_nonzero := Hvalid_to_visited Hto_valid in
       Hvisited_nonzero PreH2)
    as Hto_not_valid.
  assert (Hcut :
    is_cut_edge_to_vertex g s_after
      (Znth current_e l_to_new 0) (current_e / 2)).
  {
    eapply directed_edge_is_cut_edge_to_vertex.
    - exact PreH21.
    - eapply array_graph_gvalid; eauto.
    - exact Hde_range_g.
    - exact Hedge_valid.
    - exact
        (eq_rect minIndex
           (fun v => graph_basic.vvalid s_after.(Prim.graph_in_state) v)
           Hmin_valid_after
           (Znth current_e l_from_new 0)
           (eq_sym Hfrom_eq)).
    - exact Hto_not_valid.
  }
  assert (Hone :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_e
      (replace_Znth (Znth current_e l_to_new 0)
        (Znth current_e l_weight_new 0) l_lowcost_cur)
      (replace_Znth (Znth current_e l_to_new 0)
        current_e l_edge_parent_cur)).
  {
    unfold scan_one_directed_edge_update.
    left.
    refine (conj Hcut _).
    refine (conj PreH1 _).
    split; reflexivity.
  }
  assert (Hscan_next :
    scan_minIndex_adjacency_prefix_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      (Znth current_e l_link 0)
      l_lowcost l_edge_parent
      (replace_Znth (Znth current_e l_to_new 0)
        (Znth current_e l_weight_new 0) l_lowcost_cur)
      (replace_Znth (Znth current_e l_to_new 0)
        current_e l_edge_parent_cur)).
  {
    eapply scan_minIndex_adjacency_prefix_step; eauto.
  }
  assert (Hparent_updated :
    parent_edges_match_state
      g src s_after
      (replace_Znth (Znth current_e l_to_new 0)
         current_e l_edge_parent_cur)).
  {
    unfold parent_edges_match_state in *.
    destruct PreH32 as [Hsrc_after [Hparent_range_old Hparent_exact_old]].
    split; [exact Hsrc_after|].
    split.
    - intros v Hv_in Hv_not_src Hv_valid.
      destruct (Z.eq_dec v (Znth current_e l_to_new 0)) as [Hv_eq | Hv_neq].
      + subst v.
        contradiction.
      + rewrite Znth_replace_Znth_diff_nonneg_local.
        * eapply Hparent_range_old; eauto.
        * exact PreH4.
        * eapply array_graph_vertex_range; eauto.
        * congruence.
    - intros e.
      split.
      + intro He.
        apply Hparent_exact_old in He.
        destruct He as [v [Hv_graph_parent [Hv_not_src [Hv_valid Heq]]]].
        exists v.
        split; [exact Hv_graph_parent|].
        split; [exact Hv_not_src|].
        split; [exact Hv_valid|].
        destruct (Z.eq_dec v (Znth current_e l_to_new 0)) as [Hv_eq | Hv_neq].
        * subst v; contradiction.
        * rewrite Znth_replace_Znth_diff_nonneg_local.
          -- exact Heq.
          -- exact PreH4.
          -- eapply array_graph_vertex_range; eauto.
          -- congruence.
      + intros [v [Hv_graph_parent [Hv_not_src [Hv_valid Heq]]]].
        apply Hparent_exact_old.
        exists v.
        split; [exact Hv_graph_parent|].
        split; [exact Hv_not_src|].
        split; [exact Hv_valid|].
        destruct (Z.eq_dec v (Znth current_e l_to_new 0)) as [Hv_eq | Hv_neq].
        * subst v; contradiction.
        * rewrite Znth_replace_Znth_diff_nonneg_local in Heq.
          -- exact Heq.
          -- exact PreH4.
          -- eapply array_graph_vertex_range; eauto.
          -- congruence.
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent (replace_Znth (Znth current_e l_to_new 0)
           (Znth current_e l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_e l_to_new 0)
           current_e l_edge_parent_cur) s s_after.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; exact Hparent_updated);
    try (dump_pre_spatial; lia).
  all: try solve [
      LLM_pre_process ltac:(lia || nia || int_auto)
    | sep_apply store_int_undef_store_int;
      sep_apply store_int_undef_store_int;
      cancel
    | cancel
    ].
Qed.

Lemma proof_of_prim_entail_wit_18_3_boot : prim_entail_wit_18_3_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hv_graph : In (Znth current_e l_to_new 0) (graph_vertices g)).
  {
    eapply array_graph_vertex_in; [exact PreH18 |].
    split; [exact PreH3 | exact PreH2].
  }
  pose proof (selected_state_after_add_visited
    g src i n s s_after
    l_from_new l_to_new l_edge_parent l_lowcost
    l_visited minIndex PreH28) as Hvisited_after.
  assert (Hnot_cut :
    ~ is_cut_edge_to_vertex g s_after
        (Znth current_e l_to_new 0) (current_e / 2)).
  {
    eapply visited_nonzero_not_cut_edge_to_vertex.
    - exact Hvisited_after.
    - exact Hv_graph.
    - exact PreH1.
  }
  assert (Hone :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_e
      l_lowcost_cur l_edge_parent_cur).
  {
    right.
    split.
    - left; exact Hnot_cut.
    - split; reflexivity.
  }
  assert (Hscan_next :
    scan_minIndex_adjacency_prefix_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      (Znth current_e l_link 0)
      l_lowcost l_edge_parent
      l_lowcost_cur l_edge_parent_cur).
  {
    eapply scan_minIndex_adjacency_prefix_step; eauto.
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia).
  all: try solve [
      LLM_pre_process ltac:(lia || nia || int_auto)
    | sep_apply store_int_undef_store_int;
      sep_apply store_int_undef_store_int;
      cancel
    | cancel
    ].
Qed.

Lemma proof_of_prim_entail_wit_18_4_boot : prim_entail_wit_18_4_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (selected_state_after_add_visited
    g src i n s s_after
    l_from_new l_to_new l_edge_parent l_lowcost
    l_visited minIndex PreH37) as Hvisited_after.
  assert (Hv_graph : In (Znth current_e l_to_new 0) (graph_vertices g)).
  {
    eapply array_graph_vertex_in; [exact PreH18 |].
    split; [exact PreH3 | exact PreH2].
  }
  assert (Hnot_cut :
    ~ is_cut_edge_to_vertex g s_after
        (Znth current_e l_to_new 0) (current_e / 2)).
  {
    eapply visited_nonzero_not_cut_edge_to_vertex.
    - exact Hvisited_after.
    - exact Hv_graph.
    - exact PreH1.
  }
  assert (Hone :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_e
      l_lowcost_cur l_edge_parent_cur).
  {
    right.
    split.
    - left; exact Hnot_cut.
    - split; reflexivity.
  }
  assert (Hscan_next :
    scan_minIndex_adjacency_prefix_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      (Znth current_e l_link 0)
      l_lowcost l_edge_parent
      l_lowcost_cur l_edge_parent_cur).
  {
    eapply scan_minIndex_adjacency_prefix_step; eauto.
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after x_u x_v s_next.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia).
  all: try solve [
      LLM_pre_process ltac:(lia || nia || int_auto)
    | sep_apply store_int_undef_store_int;
      sep_apply store_int_undef_store_int;
      cancel
    | cancel
    ].
Qed.

Lemma proof_of_prim_entail_wit_18_5_boot : prim_entail_wit_18_5_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hfalse : False).
  {
    assert (Hde : 0 <= current_e < 2 * m) by lia.
    pose proof (directed_array_graph_to_range
      n m lf lt lw
      g l_from_new l_to_new l_weight_new current_e
      PreH16 PreH18 PreH13 PreH14 Hde) as Hto_range.
    destruct Hto_range as [Hto_ge _].
    apply (Z.lt_irrefl 0).
    eapply Z.le_lt_trans; [exact Hto_ge | apply Z.gt_lt; exact PreH1].
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after.
  repeat (split_pure_spatial || split_pures);
    try contradiction;
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try cancel.
Qed.

Lemma proof_of_prim_entail_wit_18_6_boot : prim_entail_wit_18_6_boot.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hfalse : False).
  {
    assert (Hde : 0 <= current_e < 2 * m) by lia.
    pose proof (directed_array_graph_to_range
      n m lf lt lw
      g l_from_new l_to_new l_weight_new current_e
      PreH16 PreH18 PreH13 PreH14 Hde) as Hto_range.
    destruct Hto_range as [Hto_ge _].
    apply (Z.lt_irrefl 0).
    eapply Z.le_lt_trans; [exact Hto_ge | apply Z.gt_lt; exact PreH1].
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after x_u x_v s_next.
  repeat (split_pure_spatial || split_pures);
    try contradiction;
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try cancel.
Qed.

Lemma proof_of_prim_entail_wit_18_7_boot : prim_entail_wit_18_7_boot.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hfalse : False).
  {
    assert (Hde : 0 <= current_e < 2 * m) by lia.
    pose proof (directed_array_graph_to_range
      n m lf lt lw
      g l_from_new l_to_new l_weight_new current_e
      PreH17 PreH19 PreH14 PreH15 Hde) as Hto_range.
    destruct Hto_range as [_ Hto_lt].
    apply (Z.lt_irrefl n).
    eapply Z.le_lt_trans; [apply Z.ge_le; exact PreH1 | exact Hto_lt].
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after x_u x_v s_next.
  repeat (split_pure_spatial || split_pures);
    try contradiction;
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try cancel.
Qed.

Lemma proof_of_prim_entail_wit_18_8_boot : prim_entail_wit_18_8_boot.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hfalse : False).
  {
    assert (Hde : 0 <= current_e < 2 * m) by lia.
    pose proof (directed_array_graph_to_range
      n m lf lt lw
      g l_from_new l_to_new l_weight_new current_e
      PreH17 PreH19 PreH14 PreH15 Hde) as Hto_range.
    destruct Hto_range as [_ Hto_lt].
    apply (Z.lt_irrefl n).
    eapply Z.le_lt_trans; [apply Z.ge_le; exact PreH1 | exact Hto_lt].
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after.
  repeat (split_pure_spatial || split_pures);
    try contradiction;
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try cancel.
Qed.

Lemma proof_of_prim_entail_wit_18_9_boot : prim_entail_wit_18_9_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hone :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_e
      l_lowcost_cur l_edge_parent_cur).
  {
    right.
    split.
    - right. apply Z.ge_le. exact PreH1.
    - split; reflexivity.
  }
  assert (Hscan_next :
    scan_minIndex_adjacency_prefix_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      (Znth current_e l_link 0)
      l_lowcost l_edge_parent
      l_lowcost_cur l_edge_parent_cur).
  {
    eapply scan_minIndex_adjacency_prefix_step; eauto.
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new
    l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur
    s s_after x_u x_v s_next.
  subst src i.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
    sep_apply (store_int_undef_store_int (&("edge_weight"))
      (Znth current_e l_weight_new 0)).
    sep_apply (store_int_undef_store_int (&("to_node"))
      (Znth current_e l_to_new 0)).
    cancel.
  - split_pures; dump_pre_spatial; auto; try reflexivity; lia.
Qed.

Lemma proof_of_prim_entail_wit_18_10_boot : prim_entail_wit_18_10_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst src i min minIndex l_lowcost l_visited l_edge_parent.
  assert (Hone :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_e
      l_lowcost_cur l_edge_parent_cur).
  {
    right.
    split.
    - right. apply Z.ge_le. exact PreH1.
    - split; reflexivity.
  }
  assert (Hscan_next :
    scan_minIndex_adjacency_prefix_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new 0
      (Znth current_e l_link 0)
      (replace_Znth 0 0 (repeat_Z 1000000000 n)) (repeat_Z (-1) n)
      l_lowcost_cur l_edge_parent_cur).
  {
    eapply scan_minIndex_adjacency_prefix_step; eauto.
  }
  Exists current_e l_first l_link l_from_new l_to_new l_weight_new
    (replace_Znth 0 0 (repeat_Z 1000000000 n))
    (repeat_Z 0 n) (repeat_Z (-1) n)
    l_lowcost_cur l_edge_parent_cur s s_after.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
    sep_apply (store_int_undef_store_int (&("edge_weight"))
      (Znth current_e l_weight_new 0)).
    sep_apply (store_int_undef_store_int (&("to_node"))
      (Znth current_e l_to_new 0)).
    cancel.
  - split_pures; dump_pre_spatial; auto; try reflexivity;
      try lia; try exact Hscan_next.
Qed.

Lemma proof_of_prim_entail_wit_19_1_boot : prim_entail_wit_19_1_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_19_2_boot : prim_entail_wit_19_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_next l_edge_parent_next s s_after x_u x_v s_next.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_19_3_boot : prim_entail_wit_19_3_boot.
Proof.
  LLM_pre_process ltac:(auto).
  pose proof (scan_minIndex_adjacency_prefix_current_in
    g s_after l_from_new l_first l_link
    l_to_new l_weight_new minIndex current_e
    l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur
    PreH2 PreH28) as Hcurrent_in.
  pose proof (vertex_directed_edges_range
    g l_from_new minIndex current_e Hcurrent_in)
    as [Hcur_ge _].
  assert (Hfalse : False) by lia.
  destruct Hfalse.
Qed.

Lemma proof_of_prim_entail_wit_19_4_boot : prim_entail_wit_19_4_boot.
Proof.
  LLM_pre_process ltac:(auto).
  pose proof (scan_minIndex_adjacency_prefix_current_in
    g s_after l_from_new l_first l_link
    l_to_new l_weight_new minIndex current_e
    l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur
    PreH2 PreH37) as Hcurrent_in.
  pose proof (vertex_directed_edges_range
    g l_from_new minIndex current_e Hcurrent_in)
    as [Hcur_ge _].
  assert (Hfalse : False) by lia.
  destruct Hfalse.
Qed.

Lemma proof_of_prim_entail_wit_19_5_boot : prim_entail_wit_19_5_boot.
Proof.
  LLM_pre_process ltac:(auto).
  pose proof (array_graph_edge_count
    n m lf lt lw
    g PreH15) as Hcount.
  pose proof (scan_minIndex_adjacency_prefix_current_in
    g s_after l_from_new l_first l_link
    l_to_new l_weight_new minIndex current_e
    l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur
    PreH3 PreH38) as Hcurrent_in.
  pose proof (vertex_directed_edges_range
    g l_from_new minIndex current_e Hcurrent_in)
    as [_ Hcur_lt].
  assert (Hfalse : False) by lia.
  destruct Hfalse.
Qed.

Lemma proof_of_prim_entail_wit_19_6_boot : prim_entail_wit_19_6_boot.
Proof.
  LLM_pre_process ltac:(auto).
  pose proof (array_graph_edge_count
    n m lf lt lw
    g PreH15) as Hcount.
  pose proof (scan_minIndex_adjacency_prefix_current_in
    g s_after l_from_new l_first l_link
    l_to_new l_weight_new minIndex current_e
    l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur
    PreH3 PreH29) as Hcurrent_in.
  pose proof (vertex_directed_edges_range
    g l_from_new minIndex current_e Hcurrent_in)
    as [_ Hcur_lt].
  assert (Hfalse : False) by lia.
  destruct Hfalse.
Qed.

Lemma proof_of_prim_entail_wit_20_1_boot : prim_entail_wit_20_1_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hscan_done :
    scan_minIndex_adjacency_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur).
  {
    eapply scan_minIndex_adjacency_prefix_finish.
    rewrite <- PreH1.
    exact PreH36.
  }
  assert (Hgrowing_after : growing_subgraph_state g s_after).
  {
    eapply selected_state_after_add_growing with
      (n := n) (m := m)
      (from := lf) (to := lt)
      (wt := lw)
      (src := src) (i := i)
      (s_before := s)
      (from_new := l_from_new) (to_new := l_to_new)
      (edge_parent := l_edge_parent)
      (lowcost := l_lowcost) (visited := l_visited)
      (minIndex := minIndex); eauto.
    eapply array_graph_vertex_in; eauto; lia.
  }
  assert (Hvisited_after :
    visited_matches_state g s_after
      (replace_Znth minIndex 1 l_visited)).
  { eapply selected_state_after_add_visited; eauto. }
  assert (Hlowcost_after :
    lowcost_parent_match
      g s_after l_lowcost_cur l_edge_parent_cur
      1000000000).
		  {
		    eapply scan_minIndex_adjacency_update_lowcost_parent_match; try eassumption.
		    - intros e He. apply PreH12; exact He.
		    - eapply array_graph_vertex_in; eauto; lia.
		  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after x_u x_v s_next.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_20_2_boot : prim_entail_wit_20_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).

  assert (Hscan_done :
    scan_minIndex_adjacency_update
      g s_after l_from_new l_first l_link
      l_to_new l_weight_new minIndex
      l_lowcost l_edge_parent l_lowcost_cur l_edge_parent_cur).
  {
    eapply scan_minIndex_adjacency_prefix_finish.
    rewrite <- PreH1.
    exact PreH27.
  }
  assert (Hgrowing_after : growing_subgraph_state g s_after).
  {
    eapply selected_state_after_add_growing with
      (n := n) (m := m)
      (from := lf) (to := lt)
      (wt := lw)
      (src := src) (i := i)
      (s_before := s)
      (from_new := l_from_new) (to_new := l_to_new)
      (edge_parent := l_edge_parent)
      (lowcost := l_lowcost) (visited := l_visited)
      (minIndex := minIndex); eauto.
    eapply array_graph_vertex_in; eauto; lia.
  }
  assert (Hvisited_after :
    visited_matches_state g s_after
      (replace_Znth minIndex 1 l_visited)).
  { eapply selected_state_after_add_visited; eauto. }
  assert (Hlowcost_after :
    lowcost_parent_match
      g s_after l_lowcost_cur l_edge_parent_cur
      1000000000).
		  {
		    eapply scan_minIndex_adjacency_update_lowcost_parent_match; try eassumption.
		    - intros e He. apply PreH12; exact He.
		    - eapply array_graph_vertex_in; eauto; lia.
		  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur l_edge_parent_cur s s_after.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.
