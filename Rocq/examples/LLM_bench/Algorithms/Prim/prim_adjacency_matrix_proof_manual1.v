From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_c_program.
#[local] Existing Instance prim_adjacency_matrix_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Local Open Scope sac.

Lemma proof_of_prim_adjacency_matrix_safety_wit_77_running_split_goal_1 : prim_adjacency_matrix_safety_wit_77_running_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlen.
  dump_pre_spatial.
  rewrite PreH4.
  exact (proj2 (proj2 PreH15 i ltac:(lia))).
Qed.

Lemma proof_of_prim_adjacency_matrix_safety_wit_77_running_split_goal_2 : prim_adjacency_matrix_safety_wit_77_running_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlen.
  dump_pre_spatial.
  rewrite PreH4.
  exact (proj1 (proj2 PreH15 i ltac:(lia))).
Qed.

Lemma proof_of_prim_adjacency_matrix_safety_wit_77_running : prim_adjacency_matrix_safety_wit_77_running.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_adjacency_matrix_safety_wit_77_running_split_goal_1.
  - Goal_apply proof_of_prim_adjacency_matrix_safety_wit_77_running_split_goal_2.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_1_split_goal_1 : prim_adjacency_matrix_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_1 : prim_adjacency_matrix_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_2_split_goal_1 : prim_adjacency_matrix_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry; apply repeat_Z_tail; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_2 : prim_adjacency_matrix_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_3_split_goal_1 : prim_adjacency_matrix_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: f_equal; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_3_split_goal_2 : prim_adjacency_matrix_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_3 : prim_adjacency_matrix_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_adjacency_matrix_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_prim_adjacency_matrix_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_4_split_goal_1 : prim_adjacency_matrix_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry; apply repeat_Z_tail; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_4 : prim_adjacency_matrix_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_5_split_goal_1 : prim_adjacency_matrix_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: f_equal; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_5 : prim_adjacency_matrix_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_entail_wit_5_split_goal_1.
Qed.



Lemma proof_of_prim_adjacency_matrix_entail_wit_7_boot : prim_adjacency_matrix_entail_wit_7_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (repeat_Z 0 n) (replace_Znth 0 0 (repeat_Z 1000000000 n)) (default_edge_list n) (initSt g src).
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    apply init_lowcost_values_in_range; lia.
Qed.





Lemma proof_of_prim_adjacency_matrix_entail_wit_8_1_boot : prim_adjacency_matrix_entail_wit_8_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength l_lowcost = n).
  { match goal with H : l_lowcost = _ |- _ => rewrite H end.
    rewrite Zlength_replace_Znth. unfold repeat_Z.
    rewrite Zlength_correct, repeat_length. lia. }
  assert (HB : 0 <= Znth j l_lowcost 0).
  { match goal with H : lowcost_values_in_range _ l_lowcost |- _ =>
      pose proof (H j ltac:(lia)) as Hrange; lia end. }
  assert (HJ : j = 0).
  { destruct (Z.eq_dec j 0); auto.
    match goal with H : 1 <= j -> _ |- _ => pose proof (H ltac:(lia)) as Hmin; lia end. }
  subst j.
  assert (HZ : Znth 0 l_lowcost 0 = 0).
  { subst l_lowcost. rewrite Znth_replace_Znth_same_local; auto.
    unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia. }
  Exists l_visited l_lowcost l_edge_parent s.
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_8_2_boot : prim_adjacency_matrix_entail_wit_8_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_edge_parent s.  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  prop_apply_p (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlen.
  assert (Hbounds : 0 <= Znth j l_lowcost 0 <= 1000000000).
  { apply PreH24. lia. }
  assert (Hnext : min_vertex_in_range g s (j+1) 1000000000 j l_lowcost l_edge_parent).
  { eapply min_vertex_in_range_take_current_from_arrays; eauto; lia. }
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_8_3_boot : prim_adjacency_matrix_entail_wit_8_3_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_edge_parent s.
  assert (Hnot : ~ candidate_vertex g s l_lowcost l_edge_parent 1000000000 j).
  { intros [Hv [Hout Hp]]. apply Hout. apply (proj1 (PreH18 j Hv)). exact PreH1. }
  assert (Hnext : min_vertex_in_range g s (j+1) 1000000000 minIndex l_lowcost l_edge_parent).
  { eapply min_vertex_in_range_skip_not_candidate; eauto. }
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.



Lemma proof_of_prim_adjacency_matrix_entail_wit_8_4_boot : prim_adjacency_matrix_entail_wit_8_4_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l_visited. unfold repeat_Z in *.
  match goal with H : Znth _ (repeat _ _) _ <> _ |- _ =>
    rewrite Znth_repeat_lt in H by lia; contradiction end.
Qed.



Lemma proof_of_prim_adjacency_matrix_entail_wit_8_5_boot : prim_adjacency_matrix_entail_wit_8_5_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_edge_parent s.
  split_pure_spatial.
  - repeat progress cancel.
  - assert (HJ : 1 <= j) by
      (destruct (Z.eq_dec j 0) as [E|E];
       [subst j l_lowcost; specialize (PreH17 eq_refl);
        rewrite Znth_replace_Znth_same_local in PreH1;
        [lia | unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia]
       |lia]).
    specialize (PreH18 HJ).
    subst l_lowcost.
    split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_8_6_boot : prim_adjacency_matrix_entail_wit_8_6_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_edge_parent s.
  assert (Hnext : min_vertex_in_range g s (j+1) 1000000000 minIndex l_lowcost l_edge_parent).
  { eapply min_vertex_in_range_skip_not_better_from_value; eauto. }
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_9_1_boot : prim_adjacency_matrix_entail_wit_9_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HJ : j = n) by lia.
  assert (Hmin : min = 0 /\ minIndex = 0).
  { match goal with H : 1 <= j -> _ |- _ => apply H; lia end. }
  Exists l_visited l_lowcost l_edge_parent s.
  split_pure_spatial.
  - rewrite HJ. LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_9_2_boot : prim_adjacency_matrix_entail_wit_9_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (@graph_matrix_lib.GraphMatrixPtr.store_graph_model n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_p Hgraph_model.
  unfold prim_adjacency_matrix_graph_model in Hgraph_model.
  assert (Hj : j = n) by lia.
  subst j.
  assert (Hcand_exists :
    candidate_vertex_exists_in_range
        n g s l_lowcost l_edge_parent
        1000000000).
    { apply PreH23; lia. }
    assert (HminIndex_ne : minIndex <> -1).
    {
      eapply min_vertex_in_range_not_minus_one;
        [exact Hcand_exists | exact PreH24].
    }
  assert (Hselected_min :
    selected_parent_edge_is_min_cut_edge
      g s l_edge_parent minIndex).
    {
      eapply min_vertex_parent_is_min_cut_edge;
        [exact Hgraph_model | exact PreH20 | exact PreH24 | exact HminIndex_ne].
    }
    destruct (min_vertex_parent_pair_exists
      n g s l_lowcost l_edge_parent
      1000000000 minIndex PreH24 HminIndex_ne)
      as [u Hpair].
    assert (Hmin_eq : min = Znth minIndex l_lowcost 0)
      by (apply PreH26; exact HminIndex_ne).
    assert (HminIndex_range : 0 <= minIndex < n)
      by (pose proof (PreH27 HminIndex_ne); lia).
    Exists l_visited l_lowcost l_edge_parent s u minIndex.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; solve [assumption | lia].
Qed.















Lemma proof_of_prim_adjacency_matrix_entail_wit_10_1_boot : prim_adjacency_matrix_entail_wit_10_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (GraphMatrixPtr.store_graph_split_row n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix minIndex ltac:(lia)).
  Intros rp.
  unfold GraphMatrixPtr.row_rep.
  Intros_p Hmodel.
  Exists l_visited l_lowcost l_edge_parent s (initSt g src) rp.
  split_pure_spatial.
  - cancel (IntPtrArray2.missing_i graph n minIndex rp matrix).
    cancel (IntArray.full rp (Zlength (Znth minIndex matrix nil))
      (Znth minIndex matrix nil)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    all: try solve [apply initSt_growing_subgraph_state; auto].
    all: try solve [subst minIndex src l_visited;
                    eapply initSt_visited_matches_state_zero_repeat; eauto].
    all: try solve [apply initSt_state_vertex_count; auto; lia].
    all: try solve [subst l_lowcost;
                    apply initSt_lowcost_sum_matches_state; auto; lia].
    all: try solve [unfold prim_adjacency_matrix_graph_model,
                    adjacency_matrix_model, adjacency_matrix_shape in Hmodel;
                    destruct Hmodel as [[Hlen Hrows] HT]; apply Hrows; lia].
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_10_2_boot : prim_adjacency_matrix_entail_wit_10_2_boot.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply IntArray.full_Zlength.
  Intros_p Hvisited_replace_len.
  prop_apply (@graph_matrix_lib.GraphMatrixPtr.store_graph_model n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_p Hgraph_model.
  unfold prim_adjacency_matrix_graph_model in Hgraph_model.
  assert (Henv0 : PrimEnv g 0).
  {
    rewrite <- PreH7.
    exact PreH11.
  }
    destruct (selected_parent_add_to_mst_exists
      g 0 s l_edge_parent minIndex u v
      Henv0 PreH17 PreH28) as [s_after Hadd].
  assert (Hgrow_after :
    growing_subgraph_state g s_after).
  {
    eapply selected_parent_add_to_mst_growing; eauto.
  }
  assert (Hvisited_after :
    visited_matches_state g s_after
      (replace_Znth minIndex 1 l_visited)).
  {
    eapply selected_parent_add_to_mst_visited_matches_replaced_len; eauto.
  }
    assert (Hcount_after : state_vertex_count s_after = i + 1).
    {
      rewrite <- PreH19.
      eapply selected_parent_add_to_mst_state_vertex_count; eauto.
    }
  assert (Hparent_after :
    selected_edges_match_state
      g src s_after l_edge_parent).
  {
    eapply (selected_parent_add_to_mst_parent_edges_match
      g src s s_after
      l_edge_parent minIndex); eauto.
  }
    sep_apply (@graph_matrix_lib.GraphMatrixPtr.store_graph_elim n
      (prim_adjacency_matrix_graph_model n g 1000000000)
      graph matrix).
    Intros_p Hgraph_model_rows.
    prop_apply (IntPtrArray2.full_Zlength graph n matrix).
    Intros_p Hmatrix_len.
  pose proof Hgraph_model as Hgraph_model_shape.
  unfold adjacency_matrix_model in Hgraph_model_shape.
  destruct Hgraph_model_shape as [[_ Hrow_len] _].
    sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
      graph minIndex n matrix).
  - dump_pre_spatial. lia.
    - Intros row_ptr.
      Exists l_visited l_lowcost l_edge_parent s s_after u v row_ptr.
      change (IntPtrArray2.ElemArray.full row_ptr
        (Zlength (Znth minIndex matrix nil))
        (Znth minIndex matrix nil))
        with (IntArray.full row_ptr
          (Zlength (Znth minIndex matrix nil))
          (Znth minIndex matrix nil)).
    split_pure_spatial.
    + cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
      cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil))
        (Znth minIndex matrix nil)).
      cancel.
    + split_pures; dump_pre_spatial; try assumption; try lia.
      * apply Hrow_len; lia.
      * eapply (selected_parent_prim2_loop_step
          n matrix g 1000000000
          i X s s_after l_edge_parent minIndex); eauto.
        exact (prim_graph_valid g 0 Henv0).
      * eapply (selected_parent_add_to_mst_lowcost_sum_matches_state
          g s s_after l_lowcost l_edge_parent
          1000000000 minIndex); eauto.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_11_1_boot : prim_adjacency_matrix_entail_wit_11_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost0 l_edge_parent0 l_edge_parent0 s s_after.
  split_pure_spatial; [solve [repeat progress cancel]|].
  split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try apply scan_matrix_row_prefix_update_zero.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_11_2_boot : prim_adjacency_matrix_entail_wit_11_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost0 l_edge_parent0 l_edge_parent0 s s_after u v.
  split_pure_spatial; [solve [repeat progress cancel]|].
  split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try apply scan_matrix_row_prefix_update_zero.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_12_1_boot : prim_adjacency_matrix_entail_wit_12_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after.
  sep_apply (IntArray.full_split_to_missing_i row_ptr j (Zlength (Znth minIndex matrix nil)) (Znth minIndex matrix nil) 0 ltac:(lia)).
  sep_apply (IntArray.full_split_to_missing_i visited j n (replace_Znth minIndex 1 l_visited) 0 ltac:(lia)).
  sep_apply (IntArray.full_split_to_missing_i lowcost j n l_lowcost 0 ltac:(lia)).
  split_pure_spatial; [solve [repeat progress cancel]|].
  split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try apply scan_matrix_row_prefix_update_zero.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_12_2_boot : prim_adjacency_matrix_entail_wit_12_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v.
  sep_apply (IntArray.full_split_to_missing_i row_ptr j (Zlength (Znth minIndex matrix nil)) (Znth minIndex matrix nil) 0 ltac:(lia)).
  sep_apply (IntArray.full_split_to_missing_i visited j n (replace_Znth minIndex 1 l_visited) 0 ltac:(lia)).
  sep_apply (IntArray.full_split_to_missing_i lowcost j n l_lowcost 0 ltac:(lia)).
  split_pure_spatial; [solve [repeat progress cancel]|].
  split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try apply scan_matrix_row_prefix_update_zero.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_1_boot : prim_adjacency_matrix_entail_wit_13_1_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH11 as Hmodel.
  unfold prim_adjacency_matrix_graph_model in Hmodel.
		  assert (Hrow_len :
			    Zlength (Znth minIndex matrix nil) = n) by
			    (unfold adjacency_matrix_model in Hmodel;
			     destruct Hmodel as [[_ Hrow_len_all] _];
			     apply Hrow_len_all; lia).
	  assert (Hj_row :
	    0 <= j < Zlength (Znth minIndex matrix nil)) by
	    (rewrite Hrow_len; lia).
  subst w.
		  sep_apply (int_array_missing_store_merge_to_full
		    selected_row j
		    (Zlength (Znth minIndex matrix nil))
		    (Znth j (Znth minIndex matrix nil) 0)
		    (Znth minIndex matrix nil)); try exact Hj_row.
  rewrite replace_Znth_Znth by exact Hj_row.
  sep_apply (IntArray.missing_i_merge_to_full
    visited j n
	    (Znth j (replace_Znth minIndex 1 l_visited) 0)
	    (replace_Znth minIndex 1 l_visited)); try lia.
			  rewrite replace_Znth_Znth by lia.
  prop_apply (IntArray.missing_i_Zlength lowcost j 0 n l_lowcost).
  Intros.
  assert (Hlowcost2_len : Zlength l_lowcost = n) by lia.
			  sep_apply (IntArray.missing_i_merge_to_full
			    lowcost j n (Znth j (Znth minIndex matrix nil) 0)
			    l_lowcost); try lia.
  assert (Hmin_bounds : INT_MIN <= min /\ min <= INT_MAX).
  {
    assert (Hmin_vertex : In minIndex (graph_vertices g)).
    {
      eapply adjacency_matrix_vertex_in_graph; eauto; lia.
    }
    pose proof PreH25 as Hlowcost_parent_match.
    destruct Hlowcost_parent_match as [Hlowcost_parent_range _].
    pose proof (Hlowcost_parent_range minIndex Hmin_vertex)
      as [Hmin_lowcost_range _].
    pose proof (PreH34 minIndex Hmin_lowcost_range) as Hmin_value_range.
    rewrite PreH19.
    split; lia.
  }
  assert (Hj_not_state : ~ graph_basic.vvalid s_after.(Prim.graph_in_state) j).
  {
    intro Hv_valid.
    assert (Hj_graph : In j (graph_vertices g)).
    {
      eapply adjacency_matrix_vertex_in_graph; eauto; lia.
    }
    destruct (PreH30 j Hj_graph) as [_ Hvalid_to_visited].
    apply Hvalid_to_visited in Hv_valid.
    apply Hv_valid. exact PreH2.
  }
  assert (Hvalue_bound :
    0 <= Znth j (Znth minIndex matrix nil) 0 <= 1000000000).
  {
    pose proof Hmodel as Hmodel_entry.
    unfold adjacency_matrix_model in Hmodel_entry.
    destruct Hmodel_entry as [_ [_ [Hentry _]]].
    specialize (Hentry minIndex j ltac:(lia) ltac:(lia)).
    unfold matrix_entry in Hentry.
    destruct Hentry as [Heq | Hrange].
    - exfalso. apply PreH4. exact Heq.
    - lia.
  }
  assert (Hlowcost2_bound :
    forall k, 0 <= k < n -> 0 <= Znth k l_lowcost 0 <= 1000000000).
  {
    intros k Hk. apply PreH37. rewrite Hlowcost2_len. exact Hk.
  }
  assert (Hgraph_vertices_range :
    forall local_v, In local_v (graph_vertices g) -> 0 <= local_v < Zlength l_lowcost).
  {
    intros local_v Hv.
    rewrite Hlowcost2_len.
    pose proof Hmodel as Hmodel_vertices.
    unfold adjacency_matrix_model in Hmodel_vertices.
    destruct Hmodel_vertices as [_ [Hvertices _]].
    rewrite Hvertices in Hv.
    rewrite <- ZRange.In_Zrange in Hv.
    lia.
  }
				  Exists l_visited l_lowcost0 (replace_Znth j (Znth j (Znth minIndex matrix nil) 0) l_lowcost) l_edge_parent0 (replace_Znth j (undirected_edge minIndex j) l_edge_parent) s s_after u v.
  repeat (split_pure_spatial || split_pures);
    try (apply derivable1s_coq_prop_r; destruct Hmin_bounds; lia);
    try (apply derivable1s_coq_prop_r;
         unfold lowcost_values_in_range; intros k Hk;
         destruct (Z.eq_dec k j) as [-> | Hneq];
	         [ rewrite Znth_replace_Znth_same_local;
	           [ exact Hvalue_bound | rewrite Hlowcost2_len; lia ]
	         | rewrite Znth_replace_Znth_diff_local;
	           [ apply Hlowcost2_bound;
	             rewrite Zlength_replace_Znth in Hk;
	             rewrite Hlowcost2_len in Hk; exact Hk
	           | rewrite Hlowcost2_len; lia
	           | rewrite Hlowcost2_len; lia
	           | lia ] ]);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [sepcon_assoc_change; cancel | normalize; cancel | dump_pre_spatial; reflexivity].
		  apply derivable1s_coq_prop_r.
			  eapply scan_matrix_row_prefix_update_snoc.
			  - lia.
				  - exact PreH35.
				  - change (Znth j (Znth minIndex matrix nil) 0)
				      with (matrix_entry matrix minIndex j).
				    apply scan_one_matrix_neighbor_update_take with (n := n).
				    + exact Hmodel.
	    + lia.
	    + lia.
	    + intro Hv_valid.
	      assert (Hj_graph : In j (graph_vertices g)).
	      {
	        eapply adjacency_matrix_vertex_in_graph; eauto; lia.
	      }
					      destruct (PreH30 j Hj_graph) as [_ Hvalid_to_visited].
		      apply Hvalid_to_visited in Hv_valid.
		      apply Hv_valid. exact PreH2.
			    + unfold matrix_entry. exact PreH4.
			    + unfold matrix_entry. exact PreH1.
  all: try solve [apply derivable1s_coq_prop_r; eauto].
  all: try solve [apply derivable1s_coq_prop_r; lia].
	  all: try solve [
	    apply derivable1s_coq_prop_r;
	    eapply lowcost_sum_matches_state_replace_outside
	      with (g := g) (bound := 1000000000);
			    [ exact PreH29
    | exact Hj_not_state
    | rewrite Hlowcost2_len; lia
    | exact Hvalue_bound
		    | rewrite Hlowcost2_len; exact PreH15
    | exact Hgraph_vertices_range
    | intros local_v Hv; apply Hlowcost2_bound; rewrite Hlowcost2_len in Hv; exact Hv
			    | exact PreH36 ]
	  ].
	  all: try solve [sepcon_assoc_change; cancel | normalize; cancel | dump_pre_spatial; reflexivity].
	  - apply derivable1s_coq_prop_r.
	    eapply lowcost_sum_matches_state_replace_outside
	      with (g := g) (bound := 1000000000).
			    + exact PreH29.
    + exact Hj_not_state.
    + rewrite Hlowcost2_len; lia.
    + exact Hvalue_bound.
		    + rewrite Hlowcost2_len; exact PreH15.
	    + exact Hgraph_vertices_range.
	    + intros local_v Hv. apply Hlowcost2_bound. rewrite Hlowcost2_len in Hv. exact Hv.
			    + exact PreH36.
	  - apply derivable1s_coq_prop_r.
	    unfold lowcost_values_in_range; intros k Hk.
	    rewrite Zlength_replace_Znth in Hk.
	    rewrite Hlowcost2_len in Hk.
	    destruct (Z.eq_dec k j) as [-> | Hneq].
	    + rewrite Znth_replace_Znth_same_local.
	      * exact Hvalue_bound.
	      * rewrite Hlowcost2_len; lia.
	    + rewrite Znth_replace_Znth_diff_local.
	      * apply Hlowcost2_bound. exact Hk.
	      * rewrite Hlowcost2_len; lia.
	      * rewrite Hlowcost2_len; lia.
	      * lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_2_boot : prim_adjacency_matrix_entail_wit_13_2_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH11 as Hmodel.
  unfold prim_adjacency_matrix_graph_model in Hmodel.
				  pose proof PreH27 as Hlowcost0_eq.
	  pose proof PreH28 as Hedge_parent0_eq.
	  pose proof PreH29 as Hvisited_eq.
			  subst s_after.
  try rewrite Hlowcost0_eq in *.
  try rewrite Hedge_parent0_eq in *.
  try rewrite Hvisited_eq in *.
					  assert (Hrow_len :
					    Zlength (Znth minIndex matrix nil) = n) by
					    (unfold adjacency_matrix_model in Hmodel;
					     destruct Hmodel as [[_ Hrow_len_all] _];
					     apply Hrow_len_all; lia).
	  assert (Hj_row :
	    0 <= j < Zlength (Znth minIndex matrix nil)) by
	    (rewrite Hrow_len; lia).
  subst w.
		  sep_apply (int_array_missing_store_merge_to_full
	    selected_row j
	    (Zlength (Znth minIndex matrix nil))
	    (Znth j (Znth minIndex matrix nil) 0)
    (Znth minIndex matrix nil)); try exact Hj_row.
  rewrite replace_Znth_Znth by exact Hj_row.
		  sep_apply (IntArray.missing_i_merge_to_full
		    visited j n
		    (Znth j (replace_Znth minIndex 1 (repeat_Z 0 n)) 0)
		    (replace_Znth minIndex 1 (repeat_Z 0 n))); try lia.
		  rewrite replace_Znth_Znth by lia.
  prop_apply (IntArray.missing_i_Zlength lowcost j 0 n l_lowcost).
  Intros.
  assert (Hlowcost2_len : Zlength l_lowcost = n) by lia.
		  sep_apply (IntArray.missing_i_merge_to_full
		    lowcost j n (Znth j (Znth minIndex matrix nil) 0)
		    l_lowcost); try lia.
  assert (Hvalue_bound :
    0 <= Znth j (Znth minIndex matrix nil) 0 <= 1000000000).
  {
	    pose proof Hmodel as Hmodel_entry.
    unfold adjacency_matrix_model in Hmodel_entry.
    destruct Hmodel_entry as [_ [_ [Hentry _]]].
    specialize (Hentry minIndex j ltac:(lia) ltac:(lia)).
    unfold matrix_entry in Hentry.
    destruct Hentry as [Heq | Hrange].
    - exfalso. apply PreH4. exact Heq.
    - lia.
  }
	  assert (Hj_not_state : ~ graph_basic.vvalid (Prim.graph_in_state (initSt g src)) j).
	  {
	    intro Hv_valid.
	    assert (Hj_graph : In j (graph_vertices g)).
    {
      eapply adjacency_matrix_vertex_in_graph; eauto; lia.
    }
	    destruct (PreH23 j Hj_graph) as [_ Hvalid_to_visited].
    apply Hvalid_to_visited in Hv_valid.
    apply Hv_valid. exact PreH2.
  }
		  assert (Hlowcost2_bound :
		    forall k, 0 <= k < n -> 0 <= Znth k l_lowcost 0 <= 1000000000).
		  {
			    intros k Hk. apply PreH32. rewrite Hlowcost2_len. exact Hk.
	  }
  assert (Hgraph_vertices_range :
    forall v, In v (graph_vertices g) -> 0 <= v < Zlength l_lowcost).
  {
    intros v Hv.
    rewrite Hlowcost2_len.
	    pose proof Hmodel as Hmodel_vertices.
    unfold adjacency_matrix_model in Hmodel_vertices.
    destruct Hmodel_vertices as [_ [Hvertices _]].
    rewrite Hvertices in Hv.
    rewrite <- ZRange.In_Zrange in Hv.
    lia.
  }
				  Exists (repeat_Z 0 n) (replace_Znth 0 0 (repeat_Z 1000000000 n)) (replace_Znth j (Znth j (Znth minIndex matrix nil) 0) l_lowcost) (default_edge_list n) (replace_Znth j (undirected_edge minIndex j) l_edge_parent) s (initSt g src).
	  repeat (split_pure_spatial || split_pures);
    try (apply derivable1s_coq_prop_r;
         unfold lowcost_values_in_range; intros k Hk;
         destruct (Z.eq_dec k j) as [-> | Hneq];
	         [ rewrite Znth_replace_Znth_same_local;
	           [ exact Hvalue_bound | rewrite Hlowcost2_len; lia ]
	         | rewrite Znth_replace_Znth_diff_local;
	           [ apply Hlowcost2_bound;
	             rewrite Zlength_replace_Znth in Hk;
	             rewrite Hlowcost2_len in Hk; exact Hk
	           | rewrite Hlowcost2_len; lia
	           | rewrite Hlowcost2_len; lia
	           | lia ] ]);
	    try (dump_pre_spatial; assumption);
	    try (dump_pre_spatial; lia);
	    try solve [sepcon_assoc_change; cancel | normalize; cancel | dump_pre_spatial; reflexivity].
	  apply derivable1s_coq_prop_r.
		  eapply scan_matrix_row_prefix_update_snoc.
		  - lia.
			  - exact PreH30.
			  - change (Znth j (Znth minIndex matrix nil) 0)
			      with (matrix_entry matrix minIndex j).
			    apply scan_one_matrix_neighbor_update_take with (n := n).
			    + exact Hmodel.
		    + lia.
		    + lia.
		    + intro Hv_valid.
		      assert (Hj_graph : In j (graph_vertices g)).
		      {
		        eapply adjacency_matrix_vertex_in_graph; eauto; lia.
		      }
			      destruct (PreH23 j Hj_graph) as [_ Hvalid_to_visited].
		      pose proof (Hvalid_to_visited Hv_valid).
		      lia.
			    + exact PreH4.
			    + exact PreH1.
	  all: try solve [
	    apply derivable1s_coq_prop_r;
	    eapply lowcost_sum_matches_state_replace_outside
	      with (g := g) (bound := 1000000000);
		    [ exact PreH22
    | exact Hj_not_state
    | rewrite Hlowcost2_len; lia
    | exact Hvalue_bound
	    | rewrite Hlowcost2_len; exact PreH15
    | exact Hgraph_vertices_range
    | intros v Hv; apply Hlowcost2_bound; rewrite Hlowcost2_len in Hv; exact Hv
		    | exact PreH31 ]
	  ].
	  - apply derivable1s_coq_prop_r.
	    eapply lowcost_sum_matches_state_replace_outside
	      with (g := g) (bound := 1000000000).
		    + exact PreH22.
    + exact Hj_not_state.
    + rewrite Hlowcost2_len; lia.
    + exact Hvalue_bound.
		    + rewrite Hlowcost2_len; exact PreH15.
    + exact Hgraph_vertices_range.
    + intros v Hv. apply Hlowcost2_bound. rewrite Hlowcost2_len in Hv. exact Hv.
		    + exact PreH31.
  - apply derivable1s_coq_prop_r.
    unfold lowcost_values_in_range; intros k Hk.
    rewrite Zlength_replace_Znth in Hk.
    rewrite Hlowcost2_len in Hk.
    destruct (Z.eq_dec k j) as [-> | Hneq].
    + rewrite Znth_replace_Znth_same_local.
      * exact Hvalue_bound.
      * rewrite Hlowcost2_len; lia.
    + rewrite Znth_replace_Znth_diff_local.
      * apply Hlowcost2_bound. exact Hk.
      * rewrite Hlowcost2_len; lia.
      * rewrite Hlowcost2_len; lia.
      * lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_3_boot : prim_adjacency_matrix_entail_wit_13_3_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v.
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n).
  { match goal with H : prim_adjacency_matrix_graph_model _ _ _ _ |- _ => exact (proj2 (proj1 H) minIndex ltac:(lia)) end. }
  pose proof (selected_parent_lowcost_bounds n matrix g s l_lowcost0 l_edge_parent0 1000000000 minIndex u v ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lia)) as Hmin.
  split_pure_spatial.
  - sep_apply (IntArray.missing_i_merge_to_full selected_row j (Zlength (Znth minIndex matrix nil)) (Znth j (Znth minIndex matrix nil) 0) (Znth minIndex matrix nil) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full lowcost j n (Znth j l_lowcost 0) l_lowcost ltac:(lia)).
    rewrite replace_Znth_Znth.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try int_auto.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    right; right; unfold matrix_entry; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_4_boot : prim_adjacency_matrix_entail_wit_13_4_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after.
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n).
  { match goal with H : prim_adjacency_matrix_graph_model _ _ _ _ |- _ => exact (proj2 (proj1 H) minIndex ltac:(lia)) end. }
  split_pure_spatial.
  - sep_apply (IntArray.missing_i_merge_to_full selected_row j (Zlength (Znth minIndex matrix nil)) (Znth j (Znth minIndex matrix nil) 0) (Znth minIndex matrix nil) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full lowcost j n (Znth j l_lowcost 0) l_lowcost ltac:(lia)).
    rewrite replace_Znth_Znth.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try int_auto.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    right; right; unfold matrix_entry; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_5_boot : prim_adjacency_matrix_entail_wit_13_5_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after.
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n).
  { match goal with H : prim_adjacency_matrix_graph_model _ _ _ _ |- _ => exact (proj2 (proj1 H) minIndex ltac:(lia)) end. }
  split_pure_spatial.
  - sep_apply (IntArray.missing_i_merge_to_full selected_row j (Zlength (Znth minIndex matrix nil)) (Znth j (Znth minIndex matrix nil) 0) (Znth minIndex matrix nil) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full lowcost j n (Znth j l_lowcost 0) l_lowcost ltac:(lia)).
    rewrite replace_Znth_Znth.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try int_auto.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    left.
    match goal with H : visited_matches_state _ s_after _ |- _ => apply (proj1 (H j ltac:(eapply adjacency_matrix_vertex_in_graph; [eassumption | lia]))) end.
    assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_6_boot : prim_adjacency_matrix_entail_wit_13_6_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v.
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n).
  { match goal with H : prim_adjacency_matrix_graph_model _ _ _ _ |- _ => exact (proj2 (proj1 H) minIndex ltac:(lia)) end. }
  pose proof (selected_parent_lowcost_bounds n matrix g s l_lowcost0 l_edge_parent0 1000000000 minIndex u v ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lia)) as Hmin.
  split_pure_spatial.
  - sep_apply (IntArray.missing_i_merge_to_full selected_row j (Zlength (Znth minIndex matrix nil)) (Znth j (Znth minIndex matrix nil) 0) (Znth minIndex matrix nil) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) ltac:(lia)).
    rewrite replace_Znth_Znth.
    sep_apply (IntArray.missing_i_merge_to_full lowcost j n (Znth j l_lowcost 0) l_lowcost ltac:(lia)).
    rewrite replace_Znth_Znth.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try int_auto.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    left.
    match goal with H : visited_matches_state _ s_after _ |- _ => apply (proj1 (H j ltac:(eapply adjacency_matrix_vertex_in_graph; [eassumption | lia]))) end.
    assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_7_boot : prim_adjacency_matrix_entail_wit_13_7_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after.
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n).
  { match goal with H : prim_adjacency_matrix_graph_model _ _ _ _ |- _ => exact (proj2 (proj1 H) minIndex ltac:(lia)) end. }
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try int_auto.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    right; left; unfold matrix_entry; assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_13_8_boot : prim_adjacency_matrix_entail_wit_13_8_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s s_after u v.
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n).
  { match goal with H : prim_adjacency_matrix_graph_model _ _ _ _ |- _ => exact (proj2 (proj1 H) minIndex ltac:(lia)) end. }
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try int_auto.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    right; left; unfold matrix_entry; assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_14_1_boot : prim_adjacency_matrix_entail_wit_14_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = n) by lia. subst j.
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s_after.
  split_pure_spatial.
  - cancel (&("j") # Int |-> n).
    cancel (IntArray.full visited n (replace_Znth minIndex 1 l_visited)).
    cancel (IntArray.full lowcost n l_lowcost).
    sep_apply_r_atomic (GraphMatrixPtr.store_graph_intro n
      (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix PreH9).
    pose proof (int_ptr_array2_missing_store_row_merge_to_full graph minIndex n
      row_ptr matrix (Znth minIndex matrix nil) ltac:(lia)) as Hmerge.
    rewrite replace_Znth_Znth in Hmerge by lia.
    sep_apply_r_atomic Hmerge.
    cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
    cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil))
      (Znth minIndex matrix nil)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite PreH20. apply initSt_selected_edges_match_state.
    + subst s_after l_lowcost0 l_edge_parent0 minIndex src.
      eapply scan_matrix_row_full_update_lowcost_parent_match_init; eauto.
    + subst i. exact PreH21.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_14_2_boot : prim_adjacency_matrix_entail_wit_14_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = n) by lia. subst j.
  Exists l_visited l_lowcost0 l_lowcost l_edge_parent0 l_edge_parent s_after.
  split_pure_spatial.
  - cancel (&("j") # Int |-> n).
    cancel (IntArray.full visited n (replace_Znth minIndex 1 l_visited)).
    cancel (IntArray.full lowcost n l_lowcost).
    sep_apply_r_atomic (GraphMatrixPtr.store_graph_intro n
      (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix PreH9).
    pose proof (int_ptr_array2_missing_store_row_merge_to_full graph minIndex n
      row_ptr matrix (Znth minIndex matrix nil) ltac:(lia)) as Hmerge.
    rewrite replace_Znth_Znth in Hmerge by lia.
    sep_apply_r_atomic Hmerge.
    cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
    cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil))
      (Znth minIndex matrix nil)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + eapply scan_matrix_row_update_selected_edges_match_state.
      * exact PreH32.
      * exact (proj1 PreH25).
      * intros cur Hcur. apply (proj2 (proj1 (proj2 PreH9) cur)). exact Hcur.
      * exact PreH35.
    + eapply scan_matrix_row_full_update_lowcost_parent_match_after_add; eauto.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_15_1_boot : prim_adjacency_matrix_entail_wit_15_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth minIndex 1 l_visited) l_lowcost l_edge_parent s_after.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; auto].
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_15_2_boot : prim_adjacency_matrix_entail_wit_15_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth minIndex 1 l_visited) l_lowcost l_edge_parent s_after.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; auto].
Qed.
