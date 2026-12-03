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


Lemma proof_of_prim_entail_wit_1 : prim_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).

  Exists (@nil Z) (@nil Z) (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 (2 * m)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_5 (2 * m)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_6 (2 * m)).
    change (2 * 0) with 0.
    rewrite (IntArray.seg_empty retval_4 0 0).
    rewrite (IntArray.seg_empty retval_5 0 0).
    rewrite (IntArray.seg_empty retval_6 0 0).
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    LLM_pre_process ltac:(lia || nia || int_auto).
    dump_pre_spatial.
    apply directed_array_graph_prefix_0_nil.
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH10).
    lia.
Qed.

Lemma proof_of_prim_entail_wit_2 : prim_entail_wit_2.
Proof.
   LLM_pre_process ltac:(int_auto).
  Exists ((l_from_new_prefix ++ (Znth i lf 0 :: nil)) ++
            (Znth i lt 0 :: nil))
         ((l_to_new_prefix ++ (Znth i lt 0 :: nil)) ++
            (Znth i lf 0 :: nil))
         ((l_weight_new_prefix ++ (Znth i lw 0 :: nil)) ++
            (Znth i lw 0 :: nil)).
  split_pure_spatial.
  - replace (2 * (i + 1)) with (2 * i + 1 + 1) by lia.
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    LLM_pre_process ltac:(lia || nia || int_auto).
    dump_pre_spatial.
    apply (directed_array_graph_prefix_snoc
             n m lf lt lw
             g i); [assumption | assumption | lia].
Qed.

Lemma proof_of_prim_entail_wit_3_split_goal_1 : prim_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply (directed_array_graph_prefix_finish
           g
           l_from_new_prefix l_to_new_prefix l_weight_new_prefix i);
    try assumption.
  - rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH12).
    lia.
  - rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH12).
    lia.
Qed.

Lemma proof_of_prim_entail_wit_3_split_goal_2 : prim_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

















Lemma proof_of_prim_entail_wit_3 : prim_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_prim_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_prim_entail_wit_4_split_goal_1 : prim_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite <- repeat_Z_tail by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_4 : prim_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_entail_wit_4_split_goal_1.
Qed.









Lemma proof_of_prim_entail_wit_5_split_goal_1 : prim_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  f_equal; lia.
Qed.

Lemma proof_of_prim_entail_wit_5_split_goal_2 : prim_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.









Lemma proof_of_prim_entail_wit_5 : prim_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_prim_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_prim_entail_wit_6_split_goal_1 : prim_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite <- repeat_Z_tail by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_6 : prim_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_entail_wit_6_split_goal_1.
Qed.








Lemma proof_of_prim_entail_wit_7 : prim_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace i with (2 * m) by lia.
  Exists (repeat_Z (-1) n) (repeat_Z (-1) (2 * m))
    l_from_new l_to_new l_weight_new.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    LLM_pre_process ltac:(lia || nia || int_auto).
  - split_pures.
    all: try (dump_pre_spatial; first [assumption | lia]).
    dump_pre_spatial.
    apply first_link_matches_inserted_vertex_directed_edges_empty.
    + unfold repeat_Z.
      rewrite Zlength_correct, repeat_length.
      pose proof (array_graph_vertex_count _ _ _ _ _ _ PreH12).
      lia.
    + unfold repeat_Z.
      rewrite Zlength_correct, repeat_length.
      pose proof (array_graph_edge_count _ _ _ _ _ _ PreH12).
      lia.
    + intros v Hv.
      assert (Hv_range : 0 <= v < n) by
        (eapply array_graph_vertex_range; eauto).
      unfold repeat_Z.
      rewrite Znth_repeat_lt.
      * reflexivity.
      * rewrite Z2Nat.id by lia.
        lia.
Qed.









Lemma proof_of_prim_entail_wit_8 : prim_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (directed_array_graph_from_range
    n m lf lt lw
    g l_from_new l_to_new l_weight_new i
    PreH12 PreH14
    (fun e He => PreH9 e He)
    (fun e He => PreH10 e He)
    ltac:(lia)) as Hrange.
  Exists l_first l_link l_from_new l_to_new l_weight_new.
  LLM_pre_process ltac:(lia || nia || int_auto); auto.
Qed.








Lemma proof_of_prim_entail_wit_9 : prim_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmatch :
    first_link_matches_inserted_vertex_directed_edges
      g (i + 1) l_from_new
      (replace_Znth u i l_first)
      (replace_Znth i (Znth u l_first 0) l_link)).
  - eapply first_link_matches_inserted_vertex_directed_edges_insert; eauto.
    + eapply array_graph_vertex_in; eauto; lia.
    + intros v Hv.
      pose proof PreH17 as Hmatch_len.
      destruct Hmatch_len as [Hfirst_len _].
      pose proof (array_graph_vertex_count _ _ _ _ _ _ PreH14) as Hvertex_count.
      pose proof (array_graph_vertex_range
        n m lf lt lw
        g v PreH14 Hv) as Hv_range.
      lia.
    + pose proof PreH17 as Hmatch_len.
      destruct Hmatch_len as [_ [Hlink_len _]].
      pose proof (array_graph_edge_count _ _ _ _ _ _ PreH14) as Hedge_count.
      lia.
  - Exists (replace_Znth u i l_first)
      (replace_Znth i (Znth u l_first 0) l_link)
      l_from_new l_to_new l_weight_new.
    LLM_pre_process ltac:(lia || nia || int_auto); auto; lia.
Qed.














Lemma proof_of_prim_entail_wit_10 : prim_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfinished :
    first_link_matches_vertex_directed_edges
      g l_from_new l_first l_link).
  - assert (Hi_eq : i = 2 * graph_edge_count g) by
      (pose proof (array_graph_edge_count _ _ _ _ _ _ PreH12) as Hedge_count;
       lia).
    rewrite Hi_eq in PreH15.
    apply first_link_matches_inserted_vertex_directed_edges_finish.
    exact PreH15.
  - Exists l_first l_link l_from_new l_to_new l_weight_new.
    split_pure_spatial.
    + sep_apply_l_atomic
        (IntArray.undef_full_to_undef_seg retval_2 n).
      sep_apply_l_atomic
        (IntArray.undef_full_to_undef_seg retval n).
      sep_apply_l_atomic
        (IntArray.undef_full_to_undef_seg retval_3 n).
      rewrite (IntArray.seg_empty retval_2 0 0).
      rewrite (IntArray.seg_empty retval 0 0).
      rewrite (IntArray.seg_empty retval_3 0 0).
      LLM_pre_process ltac:(lia || nia || int_auto).
    + LLM_pre_process ltac:(lia || nia || int_auto); auto; lia.
Qed.

Lemma proof_of_prim_entail_wit_11_split_goal_1 : prim_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite <- repeat_Z_tail by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_11_split_goal_2 : prim_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite <- repeat_Z_tail by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_11_split_goal_3 : prim_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite <- repeat_Z_tail by lia.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_11 : prim_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_prim_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_prim_entail_wit_11_split_goal_3.
Qed.










Lemma proof_of_prim_entail_wit_12 : prim_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace i with n by lia.
  Exists l_first l_link l_from_new l_to_new l_weight_new.
  rewrite !IntArray.undef_seg_empty.
  LLM_pre_process ltac:(lia || nia || int_auto); auto.
Qed.







Lemma proof_of_prim_entail_wit_14_boot : prim_entail_wit_14_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_first_2 l_link_2 l_from_new_2 l_to_new_2 l_weight_new_2
    (replace_Znth 0 0 (repeat_Z 1000000000 n))
    (repeat_Z 0 n) (repeat_Z (-1) n) (initSt g src).
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.



Lemma proof_of_prim_entail_wit_15_1_boot : prim_entail_wit_15_1_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hj : j = 0).
  { destruct (Z.eq_dec j 0) as [Hj | Hj]; auto.
    destruct (PreH21 ltac:(lia)) as [Hmin _].
    rewrite PreH23 in PreH1.
    rewrite Znth_replace_Znth_diff_nonneg_local in PreH1 by lia.
    unfold repeat_Z in PreH1.
    rewrite Znth_repeat_lt in PreH1 by (rewrite Z2Nat.id by lia; lia).
    lia. }
  subst j.
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s.
  assert (Hlow : Znth 0 l_lowcost 0 = 0) by
    (rewrite PreH23; apply Znth_replace_Znth_same_local;
     unfold repeat_Z; rewrite Zlength_correct, repeat_length, Z2Nat.id by lia; lia).
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_15_2_boot : prim_entail_wit_15_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hmin_next :
    min_vertex_in_range
      g s (j + 1) 1000000000 j
      l_lowcost l_edge_parent).
  {
    eapply min_vertex_in_range_take_current;
	      [ exact PreH14
	      | exact PreH22
	      | exact PreH25
	      | exact PreH27
	      | lia
	      | exact PreH2
	      | exact PreH1
	      | exact PreH28
	      | exact PreH29 ].
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel].
  Unshelve.
  all: try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel | lia | assumption | reflexivity].
Qed.



Lemma proof_of_prim_entail_wit_15_3_boot : prim_entail_wit_15_3_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s.
  assert (HJ : 1 <= j).
  { destruct (Z.eq_dec j 0) as [HJ|HJ]; [|lia].
    subst j l_lowcost.
    match goal with H : 0 = 0 -> _ |- _ => specialize (H eq_refl) end.
    match goal with H : Znth 0 (replace_Znth _ _ _) _ >= _ |- _ =>
      rewrite Znth_replace_Znth_same_local in H end.
    - lia.
    - unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia. }
  destruct (PreH21 HJ) as [Hmin Hidx].
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_prim_entail_wit_15_4_boot : prim_entail_wit_15_4_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hmin_next :
    min_vertex_in_range
      g s (j + 1) 1000000000 minIndex
      l_lowcost l_edge_parent).
  {
    eapply min_vertex_in_range_skip_not_better;
	      [ exact PreH14
	      | exact PreH22
	      | exact PreH25
	      | exact PreH27
	      | lia
	      | exact PreH2
	      | exact PreH1
	      | exact PreH28
	      | exact PreH29 ].
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel].
  Unshelve.
  all: try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel | dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.



Lemma proof_of_prim_entail_wit_15_5_boot : prim_entail_wit_15_5_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l_visited. unfold repeat_Z in *.
  match goal with H : Znth _ (repeat _ _) _ <> _ |- _ =>
    rewrite Znth_repeat_lt in H by (rewrite Z2Nat.id by lia; lia); contradiction end.
Qed.

Lemma proof_of_prim_entail_wit_15_6_boot : prim_entail_wit_15_6_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hmin_next :
    min_vertex_in_range
      g s (j + 1) 1000000000 minIndex
      l_lowcost l_edge_parent).
  {
    eapply min_vertex_in_range_skip_visited;
	      [ exact PreH13
	      | exact PreH21
	      | exact PreH26
	      | lia
	      | exact PreH1 ].
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel].
  Unshelve.
  all: try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel | dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.







Lemma proof_of_prim_entail_wit_16_1_boot : prim_entail_wit_16_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 ltac:(lia)) as Hmin.
  assert (Hj : j = n) by lia; subst j.
  Exists l_first l_link l_from_new l_to_new l_weight_new
    l_lowcost l_visited l_edge_parent s.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_entail_wit_16_2_boot : prim_entail_wit_16_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hj_eq : j = n) by lia.
  subst j.
  assert (Hcand_exists :
    candidate_vertex_exists_in_range
      n g s l_lowcost l_edge_parent 1000000000).
  { apply PreH24; lia. }
  assert (HminIndex_not_minus_one : minIndex <> -1).
  {
    eapply min_vertex_in_range_not_minus_one; eauto.
  }
  assert (HminIndex_range : 0 <= minIndex < n).
  {
    pose proof PreH28 as Hrange.
    apply Hrange in HminIndex_not_minus_one.
    lia.
  }
  assert (Hmin_value : min = Znth minIndex l_lowcost 0).
  { apply PreH27; exact HminIndex_not_minus_one. }
  assert (Hselected :
    selected_parent_edge_is_min_cut_edge
      g s l_edge_parent minIndex).
  {
    eapply min_vertex_parent_is_min_cut_edge; eauto.
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent s.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel].
  Unshelve.
  all: try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel | lia | assumption | reflexivity].
Qed.

Lemma proof_of_prim_entail_wit_17_1_boot : prim_entail_wit_17_1_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hsrc_graph : In src (graph_vertices g)).
  {
    subst src.
    eapply array_graph_vertex_in; eauto; lia.
  }
  assert (Hvisited_init :
    visited_matches_state g
      (initSt g src)
      (replace_Znth minIndex 1 l_visited)).
  {
    rewrite PreH19, PreH21.
    unfold visited_matches_state.
    intros v Hv.
    rewrite initSt_vvalid.
    rewrite PreH6.
    destruct (Z.eq_dec v 0) as [Hv0 | Hv0].
    - subst v.
      rewrite Znth_replace_Znth_same_local.
      + split; intros _; [reflexivity | lia].
      + unfold repeat_Z.
        rewrite Zlength_correct, repeat_length.
        rewrite Z2Nat.id by lia.
        lia.
    - assert (Hv_range : 0 <= v < n)
        by (eapply array_graph_vertex_range; eauto).
      rewrite Znth_replace_Znth_diff_local.
      + unfold repeat_Z.
        rewrite Znth_repeat_lt by lia.
        split; intros H; [contradiction | contradiction].
      + unfold repeat_Z.
        rewrite Zlength_correct, repeat_length.
        rewrite Z2Nat.id by lia.
        lia.
      + unfold repeat_Z.
        rewrite Zlength_correct, repeat_length.
        rewrite Z2Nat.id by lia.
        lia.
      + intro Heq; apply Hv0; symmetry; exact Heq.
  }
  assert (Hstate_after :
    selected_state_after_add
      g src i n
      (initSt g src)
      (initSt g src)
      l_from_new l_to_new (repeat_Z (-1) n)
      (replace_Znth 0 0 (repeat_Z 1000000000 n))
      (repeat_Z 0 n) minIndex).
  {
    left.
    split.
    - exact PreH16.
    - split.
      + rewrite PreH19, PreH6. reflexivity.
      + split.
        * unfold initStPred. reflexivity.
        * split.
          -- rewrite PreH6. reflexivity.
          -- split.
             ++ reflexivity.
             ++ split.
                ** reflexivity.
                ** rewrite <- PreH21. exact Hvisited_init.
  }
  assert (Hsafe :
    safeExec
      (prim_state_is (initSt g src))
      (Prim2_loop g i) X).
  {
    rewrite PreH16.
    unfold Prim2, Prim2_loop, initStPred, prim_state_is in *.
    exact PreH17.
  }
	  assert (Hstate_count_after :
	    state_vertex_count (initSt g src) = i + 1).
	  {
	    rewrite PreH16.
	    rewrite initSt_state_vertex_count.
	    lia.
	  }
  assert (Hparent_after :
    parent_edges_match_state
      g src
      (initSt g src) l_edge_parent).
  {
    unfold parent_edges_match_state.
    split.
    - apply initSt_vvalid; reflexivity.
    - split.
      + intros v _ Hv_not_src Hv_valid.
        apply initSt_vvalid in Hv_valid.
        contradiction.
      + intros e.
        split.
        * intro He.
          unfold initSt in He.
          simpl in He.
          unfold empty_graph_of, graph_instance, edge_valid in He.
          simpl in He.
          contradiction.
        * intros [v [_ [Hv_not_src [Hv _]]]].
          apply initSt_vvalid in Hv.
          contradiction.
  }
	  assert (Hscan :
    scan_minIndex_adjacency_prefix_update
      g
      (initSt g src)
      l_from_new l_first l_link l_to_new l_weight_new
      minIndex (Znth minIndex l_first 0)
      (replace_Znth 0 0 (repeat_Z 1000000000 n))
      (repeat_Z (-1) n)
      l_lowcost l_edge_parent).
  {
    rewrite PreH19, PreH20, PreH22.
    eapply scan_minIndex_adjacency_prefix_start; eauto.
    rewrite <- PreH19.
    eapply array_graph_vertex_in; eauto.
  }
	  Exists l_first l_link l_from_new l_to_new l_weight_new (replace_Znth 0 0 (repeat_Z 1000000000 n)) (repeat_Z 0 n) (repeat_Z (-1) n) l_lowcost l_edge_parent (initSt g src) (initSt g src).
	  rewrite PreH20, PreH21, PreH22.
  rewrite PreH20 in Hscan.
  rewrite PreH22 in Hscan.
  rewrite PreH22 in Hparent_after.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; exact Hstate_after);
    try (dump_pre_spatial; exact Hsafe);
    try (dump_pre_spatial; exact Hstate_count_after);
    try (dump_pre_spatial; exact Hparent_after);
    try (dump_pre_spatial; exact Hscan);
    try (dump_pre_spatial; lia);
    try solve [LLM_pre_process ltac:(lia || nia || int_auto) | cancel].
Qed.

Lemma proof_of_prim_entail_wit_17_2_boot : prim_entail_wit_17_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (IntArray.full_Zlength visited n (replace_Znth minIndex 1 l_visited)).
  Intros_p Hvisited_replace_len.
  assert (Hvisited_len : Zlength l_visited = n).
  {
    rewrite <- Hvisited_replace_len.
    symmetry.
    apply Zlength_replace_Znth_local.
  }
	  assert (Hcand_minIndex :
	    candidate_vertex
	      g s l_lowcost l_edge_parent
	      1000000000 minIndex).
	  {
	    destruct PreH28 as [[Hminus _] | [Hcand _]].
	    - contradiction.
	    - exact Hcand.
	  }
  pose proof Hcand_minIndex as Hcand_minIndex_for_graph.
  destruct Hcand_minIndex_for_graph as [HminIndex_graph _].
  assert (Hg_valid : graph_wf g).
  {
    eapply array_graph_gvalid; eauto.
  }
	  destruct (selected_parent_add_to_mst_exists
	    n m lf lt lw
	    g s l_from_new l_to_new
	    l_lowcost l_edge_parent minIndex
	    PreH12 PreH9 PreH10 PreH19 PreH28 PreH1)
	    as [x_u [x_v [s_next [Hpair [Hadd Hcount_next]]]]].
  assert (Hstate_count_next : state_vertex_count s_next = i + 1).
  {
    rewrite Hcount_next.
    rewrite PreH21.
    lia.
  }
  assert (Hsafe_next :
    safeExec (prim_state_is s_next)
      (Prim2_loop g i) X).
  {
    eapply selected_parent_prim2_loop_step; eauto.
  }
	  assert (Hvisited_next :
	    visited_matches_state g s_next
	      (replace_Znth minIndex 1 l_visited)).
	  {
	    eapply selected_parent_add_to_mst_visited_matches; eauto.
	  }
  assert (Hparent_next :
    parent_edges_match_state
      g src s_next l_edge_parent).
  {
    unfold parent_edges_match_state in *.
    destruct PreH22 as [Hsrc_old [Hparent_range_old Hparent_exact_old]].
    pose proof Hadd as Hadd_for_edge.
    destruct Hadd_for_edge as [u_add [v_add [Hpair_add Hadd_edge]]].
    destruct Hadd_edge as [Hadd_vvalid Hadd_evalid Hadd_step].
    split.
    - eapply selected_parent_add_to_mst_old_vvalid; eauto.
    - split.
      + intros v Hv_in Hv_not_src Hv_next.
        rewrite (selected_parent_add_to_mst_vvalid
          g s s_next
          l_from_new l_to_new l_edge_parent minIndex v Hadd)
          in Hv_next.
        destruct Hv_next as [Hv_old | Hv_new].
        * eapply Hparent_range_old; eauto.
        * subst v.
          destruct Hcand_minIndex as [_ [_ [_ [Hde_range _]]]].
          exact Hde_range.
      + intros e.
        split.
        * intro He_next.
          apply Hadd_evalid in He_next as [He_old | He_new].
          -- apply Hparent_exact_old in He_old.
             destruct He_old as [v [Hv_graph [Hv_not_src [Hv_old Heq]]]].
             exists v.
             split; [exact Hv_graph |].
             split; [exact Hv_not_src |].
             split; [| exact Heq].
             eapply selected_parent_add_to_mst_old_vvalid; eauto.
          -- subst e.
             exists minIndex.
             split; [exact HminIndex_graph |].
             split.
             ++ intro Hsrc_eq.
                subst minIndex.
                destruct Hcand_minIndex as [_ [Hnot_valid _]].
                contradiction.
             ++ split.
                ** eapply selected_parent_add_to_mst_minIndex_vvalid; eauto.
                ** reflexivity.
        * intros [v [Hv_graph [Hv_not_src [Hv_next Heq]]]].
          apply Hadd_evalid.
          rewrite (selected_parent_add_to_mst_vvalid
            g s s_next
            l_from_new l_to_new l_edge_parent minIndex v Hadd)
            in Hv_next.
          destruct Hv_next as [Hv_old | Hv_new].
          -- left.
             apply Hparent_exact_old.
             exists v.
             split; [exact Hv_graph |].
             split; [exact Hv_not_src |].
             split; [exact Hv_old | exact Heq].
          -- subst v.
             right.
             exact Heq.
  }
  assert (Hstate_after :
    selected_state_after_add g src i n
      s s_next l_from_new l_to_new l_edge_parent
      l_lowcost l_visited minIndex).
  {
    right. split; [lia |].
    split; [exact PreH19 |].
    split; [exact PreH20 |].
    split; [exact PreH23 |].
    split; [exact PreH27 |].
    exists x_u, x_v.
    split; [exact Hpair |].
    split; [exact Hadd |].
    exact Hvisited_next.
  }
  assert (Hscan : scan_minIndex_adjacency_prefix_update
    g s_next l_from_new l_first l_link
    l_to_new l_weight_new minIndex (Znth minIndex l_first 0)
    l_lowcost l_edge_parent l_lowcost l_edge_parent).
  { eapply scan_minIndex_adjacency_prefix_start; eauto. }
  Exists l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost l_edge_parent s s_next x_u x_v s_next.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.
