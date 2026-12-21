From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_c_program.
#[local] Existing Instance prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Local Open Scope sac.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_1_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_1 : prim_adjacency_matrix_return_matrix_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_2_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply repeat_Z_tail. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_2 : prim_adjacency_matrix_return_matrix_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (f_equal; lia).
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_2 : prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3 : prim_adjacency_matrix_return_matrix_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_4_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply repeat_Z_tail. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_4 : prim_adjacency_matrix_return_matrix_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (f_equal; lia).
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_2 : prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5 : prim_adjacency_matrix_return_matrix_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_6_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply repeat_Z_tail. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_6 : prim_adjacency_matrix_return_matrix_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_7_boot_split_goal_1 : prim_adjacency_matrix_return_matrix_entail_wit_7_boot_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: f_equal; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_7_boot : prim_adjacency_matrix_return_matrix_entail_wit_7_boot.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_prim_adjacency_matrix_return_matrix_entail_wit_7_boot_split_goal_1.
Qed.



Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_8_boot : prim_adjacency_matrix_return_matrix_entail_wit_8_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (repeat_Z 0 n) (replace_Znth 0 0 (repeat_Z 1000000000 n)) (repeat_Z (-1) n) (default_edge_list n) (initSt g src).
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    apply init_lowcost_values_in_range; lia.
Qed.





Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_1_boot.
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
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s.
  split_pure_spatial.
  - LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s.  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  prop_apply_p (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlen.
  assert (Hbounds : 0 <= Znth j l_lowcost 0 <= 1000000000).
  { apply PreH26. lia. }
  assert (Hnext : min_vertex_in_range g s (j+1) 1000000000 j l_lowcost l_edge_parent).
  { eapply min_vertex_in_range_take_current_from_arrays; eauto; lia. }
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_3_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s.
  assert (Hnot : ~ candidate_vertex g s l_lowcost l_edge_parent 1000000000 j).
  { intros [Hv [Hout Hp]]. apply Hout. apply (proj1 (PreH19 j Hv)). exact PreH1. }
  assert (Hnext : min_vertex_in_range g s (j+1) 1000000000 minIndex l_lowcost l_edge_parent).
  { eapply min_vertex_in_range_skip_not_candidate; eauto. }
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.



Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_4_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l_visited. unfold repeat_Z in *.
  match goal with H : Znth _ (repeat _ _) _ <> _ |- _ =>
    rewrite Znth_repeat_lt in H by lia; contradiction end.
Qed.



Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_5_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s.
  split_pure_spatial.
  - repeat progress cancel.
  - assert (HJ : 1 <= j) by
      (destruct (Z.eq_dec j 0) as [E|E];
       [subst j l_lowcost; specialize (PreH18 eq_refl);
        rewrite Znth_replace_Znth_same_local in PreH1;
        [lia | unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia]
       |lia]).
    specialize (PreH19 HJ).
    subst l_lowcost.
    split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot : prim_adjacency_matrix_return_matrix_entail_wit_9_6_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s.
  assert (Hnext : min_vertex_in_range g s (j+1) 1000000000 minIndex l_lowcost l_edge_parent).
  { eapply min_vertex_in_range_skip_not_better_from_value; eauto. }
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_10_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HJ : j = n) by lia.
  assert (Hmin : min = 0 /\ minIndex = 0).
  { match goal with H : 1 <= j -> _ |- _ => apply H; lia end. }
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s.
  split_pure_spatial.
  - rewrite HJ. LLM_pre_process ltac:(lia || int_auto).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_10_2_boot.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (j = n) by lia. subst j.
 pose proof (PreH25 PreH5) as Hcand.
 pose proof (min_vertex_in_range_not_minus_one _ _ _ _ _ _ _ Hcand PreH26) as Hidx.
 destruct (min_vertex_parent_pair_exists _ _ _ _ _ _ _ PreH26 Hidx) as [u Hpair].
 prop_apply (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
 Intros_p Hmodel.
 pose proof (min_vertex_parent_is_min_cut_edge _ _ _ _ _ _ _ _ Hmodel PreH22 PreH26 Hidx) as Hcut.
 Exists l_visited l_lowcost l_vertex_parent l_edge_parent s u minIndex.
 split_pure_spatial; [normalize; repeat progress cancel | split_pures; dump_pre_spatial; intuition lia].

Qed.

















Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_11_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (GraphMatrixPtr.store_graph_split_row n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix minIndex ltac:(lia)).
  Intros rp.
  unfold GraphMatrixPtr.row_rep.
  Intros_p Hmodel.
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s (initSt g src) rp.
  split_pure_spatial.
  - cancel (IntPtrArray2.missing_i graph n minIndex rp matrix).
    cancel (IntArray.full rp (Zlength (Znth minIndex matrix nil))
      (Znth minIndex matrix nil)).
    replace (graph + minIndex * ptr_size_Z) with (graph + minIndex * 4)
      by (rewrite ptr_size_Z_eq_4; lia).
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
    all: try solve [subst l_vertex_parent l_edge_parent;
                    eapply vertex_parent_matches_default_edge_parent; exact Hmodel].
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_11_2_boot.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct (selected_parent_add_to_mst_exists _ _ _ _ _ _ _ PreH12 PreH18 PreH30) as [sn Hadd].
 prop_apply (IntArray.full_Zlength visited n (replace_Znth minIndex 1 l_visited)). Intros_p Hlen.
 sep_apply (GraphMatrixPtr.store_graph_split_row n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix minIndex ltac:(lia)).
 Intros rp. unfold GraphMatrixPtr.row_rep. Intros_p Hmodel.
 Exists l_visited l_lowcost l_vertex_parent l_edge_parent s sn u v rp.
 split_pure_spatial.
 { cancel (IntPtrArray2.missing_i graph n minIndex rp matrix).
   repeat progress cancel. }
 split_pures; dump_pre_spatial; try assumption; try lia.
 - exact (proj2 (proj1 Hmodel) minIndex ltac:(lia)).
 - eapply selected_parent_prim2_loop_step; eauto using prim_graph_valid.
 - eapply selected_parent_add_to_mst_growing; eauto.
 - eapply selected_parent_add_to_mst_visited_matches_replaced_len; eauto.
 - rewrite <- PreH20. eapply selected_parent_add_to_mst_state_vertex_count; eauto.
 - eapply selected_parent_add_to_mst_parent_edges_match; eauto.
 - eapply selected_parent_add_to_mst_lowcost_sum_matches_state; eauto. rewrite <- PreH7. exact PreH12.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_12_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost0 l_vertex_parent l_edge_parent0 l_edge_parent0 s s_after u v.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply scan_matrix_row_prefix_update_zero.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_12_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost0 l_vertex_parent l_edge_parent0 l_edge_parent0 s s_after.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
  apply scan_matrix_row_prefix_update_zero.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_13_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_split_to_missing_i row_ptr j (Zlength (Znth minIndex matrix nil)) (Znth minIndex matrix nil) 0 ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_split_to_missing_i visited j n (replace_Znth minIndex 1 l_visited) 0 ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_split_to_missing_i lowcost j n l_lowcost 0 ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_split_to_missing_i vertex_parent j n l_vertex_parent (-1) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia].
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_13_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_split_to_missing_i row_ptr j (Zlength (Znth minIndex matrix nil)) (Znth minIndex matrix nil) 0 ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_split_to_missing_i visited j n (replace_Znth minIndex 1 l_visited) 0 ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_split_to_missing_i lowcost j n l_lowcost 0 ltac:(lia)).
    sep_apply_l_atomic (IntArray.full_split_to_missing_i vertex_parent j n l_vertex_parent (-1) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia].
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_1_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrow_len :
    Zlength (Znth minIndex matrix nil) = n).
  {
    pose proof PreH11 as Hmodel.
    unfold prim_adjacency_matrix_graph_model in Hmodel.
    unfold adjacency_matrix_model in Hmodel.
    destruct Hmodel as [[_ Hrow_len_all] _].
    apply Hrow_len_all; lia.
  }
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
  prop_apply (IntArray.missing_i_Zlength vertex_parent j 0 n l_vertex_parent).
  Intros.
  assert (Hvertex_parent_len : Zlength l_vertex_parent = n) by lia.
  sep_apply (IntArray.missing_i_merge_to_full
    vertex_parent j n minIndex l_vertex_parent); try lia.
  assert (Hmin_bounds : INT_MIN <= min /\ min <= INT_MAX).
  {
    rewrite PreH20.
    split; int_auto.
  }
  assert (Hj_graph : In j (graph_vertices g)).
  {
    pose proof PreH11 as Hmodel.
    unfold prim_adjacency_matrix_graph_model in Hmodel.
    eapply adjacency_matrix_vertex_in_graph; eauto; lia.
  }
  assert (Hj_not_state : ~ graph_basic.vvalid s_after.(Prim.graph_in_state) j).
  {
    intro Hv_valid.
    destruct (PreH24 j Hj_graph) as [_ Hvalid_to_visited].
    apply Hvalid_to_visited in Hv_valid.
    apply Hv_valid. exact PreH2.
  }
  assert (HminIndex_neq_j : minIndex <> j).
  {
    intro Heq.
    subst j.
    rewrite Znth_replace_Znth_Same in PreH2.
    - lia.
    - rewrite PreH30.
      unfold repeat_Z.
      rewrite Zlength_correct, repeat_length.
      rewrite Z2Nat.id by lia.
      lia.
  }
  assert (Hvalue_bound :
    0 <= Znth j (Znth minIndex matrix nil) 0 <= 1000000000).
  {
    pose proof PreH11 as Hmodel_entry.
    unfold prim_adjacency_matrix_graph_model in Hmodel_entry.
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
    intros k Hk. apply PreH34. rewrite Hlowcost2_len. exact Hk.
  }
  assert (Hgraph_vertices_range :
    forall v, In v (graph_vertices g) -> 0 <= v < Zlength l_lowcost).
  {
    intros v Hv.
    rewrite Hlowcost2_len.
    pose proof PreH11 as Hmodel_vertices.
    unfold prim_adjacency_matrix_graph_model in Hmodel_vertices.
    unfold adjacency_matrix_model in Hmodel_vertices.
    destruct Hmodel_vertices as [_ [Hvertices _]].
    rewrite Hvertices in Hv.
    rewrite <- SumLib.ZRange.In_Zrange in Hv.
    lia.
  }
  Exists l_visited l_lowcost0 (replace_Znth j (Znth j (Znth minIndex matrix nil) 0) l_lowcost) (replace_Znth j minIndex l_vertex_parent) l_edge_parent0 (replace_Znth j (undirected_edge minIndex j) l_edge_parent) s s_after.
  repeat (split_pure_spatial || split_pures);
    try (apply derivable1s_coq_prop_r; destruct Hmin_bounds; lia);
    try (apply derivable1s_coq_prop_r;
      unfold lowcost_values_in_range; intros k Hk;
      destruct (Z.eq_dec k j) as [-> | Hneq];
      [ rewrite Znth_replace_Znth_same_local;
        [ exact Hvalue_bound | rewrite Hlowcost2_len; lia ]
      | rewrite Znth_replace_Znth_diff_local;
        [ apply Hlowcost2_bound; exact Hk
        | rewrite Hlowcost2_len; lia
        | rewrite Hlowcost2_len; lia
        | lia ] ]);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [cancel].
  - apply derivable1s_coq_prop_r.
	    eapply scan_matrix_row_prefix_update_snoc.
	    + lia.
	    + exact PreH31.
	    + apply scan_one_matrix_neighbor_update_take with (n := n).
	      * pose proof PreH11 as Hmodel.
          unfold prim_adjacency_matrix_graph_model in Hmodel.
          exact Hmodel.
	      * lia.
	      * lia.
      * exact Hj_not_state.
      * unfold matrix_entry. exact PreH4.
      * unfold matrix_entry. exact PreH1.
  - apply derivable1s_coq_prop_r.
	    eapply (vertex_parent_matches_edge_parent_update_matrix
	      n matrix g 1000000000
	      src l_vertex_parent l_edge_parent minIndex j).
	    + pose proof PreH11 as Hmodel.
        unfold prim_adjacency_matrix_graph_model in Hmodel.
        exact Hmodel.
	    + exact PreH32.
    + lia.
    + lia.
    + exact HminIndex_neq_j.
    + intro Hjsrc.
      apply HminIndex_neq_j.
      lia.
    + unfold matrix_entry. exact PreH4.
  - apply derivable1s_coq_prop_r.
	    eapply lowcost_sum_matches_state_replace_outside
	      with (g := g) (bound := 1000000000).
	    + exact PreH23.
    + exact Hj_not_state.
    + rewrite Hlowcost2_len; lia.
    + exact Hvalue_bound.
	    + rewrite Hlowcost2_len; exact PreH16.
    + exact Hgraph_vertices_range.
    + intros v Hv. apply Hlowcost2_bound. rewrite Hlowcost2_len in Hv. exact Hv.
	    + exact PreH33.
  - apply derivable1s_coq_prop_r.
    unfold lowcost_values_in_range; intros k Hk.
    rewrite Zlength_replace_Znth_local in Hk.
    destruct (Z.eq_dec k j) as [-> | Hneq].
    + rewrite Znth_replace_Znth_same_local by lia.
      exact Hvalue_bound.
    + rewrite Znth_replace_Znth_diff_local by
        (try lia; intro Heq; apply Hneq; symmetry; exact Heq).
	      apply PreH34. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_2_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrow_len :
    Zlength (Znth minIndex matrix nil) = n).
  {
    pose proof PreH11 as Hmodel.
    unfold prim_adjacency_matrix_graph_model in Hmodel.
    unfold adjacency_matrix_model in Hmodel.
    destruct Hmodel as [[_ Hrow_len_all] _].
    apply Hrow_len_all; lia.
  }
  assert (Hj_row :
    0 <= j < Zlength (Znth minIndex matrix nil)) by
    (rewrite Hrow_len; lia).
  subst w.
  prop_apply (IntArray.missing_i_Zlength visited j 0 n
    (replace_Znth minIndex 1 l_visited)).
  Intros.
  assert (Hvisited2_len : Zlength l_visited = n).
  { rewrite <- (@Zlength_replace_Znth Z l_visited minIndex 1). lia. }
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
  prop_apply (IntArray.missing_i_Zlength vertex_parent j 0 n l_vertex_parent).
  Intros.
  assert (Hvertex_parent_len : Zlength l_vertex_parent = n) by lia.
  sep_apply (IntArray.missing_i_merge_to_full
    vertex_parent j n minIndex l_vertex_parent); try lia.
  assert (Hmin_bounds : INT_MIN <= min /\ min <= INT_MAX).
  {
    rewrite PreH20.
    pose proof (selected_parent_lowcost_bounds
      n matrix g s
      l_lowcost0 l_edge_parent0 1000000000
      minIndex u v
      ltac:(pose proof PreH11 as Hmodel;
            unfold prim_adjacency_matrix_graph_model in Hmodel;
            exact Hmodel)
      PreH26 PreH28 ltac:(lia)) as Hbounds.
    split; lia.
  }
  assert (Hj_graph : In j (graph_vertices g)).
  {
    pose proof PreH11 as Hmodel.
    unfold prim_adjacency_matrix_graph_model in Hmodel.
    eapply adjacency_matrix_vertex_in_graph; eauto; lia.
  }
  assert (Hj_not_state : ~ graph_basic.vvalid s_after.(Prim.graph_in_state) j).
  {
    intro Hv_valid.
    destruct (PreH31 j Hj_graph) as [_ Hvalid_to_visited].
    apply Hvalid_to_visited in Hv_valid.
    apply Hv_valid. exact PreH2.
  }
  assert (HminIndex_neq_j : minIndex <> j).
  {
    intro Heq.
    subst j.
    rewrite Znth_replace_Znth_Same in PreH2 by (rewrite Hvisited2_len; lia).
    lia.
  }
  assert (Hvalue_bound :
    0 <= Znth j (Znth minIndex matrix nil) 0 <= 1000000000).
  {
    pose proof PreH11 as Hmodel_entry.
    unfold prim_adjacency_matrix_graph_model in Hmodel_entry.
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
    intros k Hk. apply PreH39. rewrite Hlowcost2_len. exact Hk.
  }
  assert (Hgraph_vertices_range :
    forall local_v, In local_v (graph_vertices g) -> 0 <= local_v < Zlength l_lowcost).
  {
    intros local_v Hv.
    rewrite Hlowcost2_len.
    pose proof PreH11 as Hmodel_vertices.
    unfold prim_adjacency_matrix_graph_model in Hmodel_vertices.
    unfold adjacency_matrix_model in Hmodel_vertices.
    destruct Hmodel_vertices as [_ [Hvertices _]].
    rewrite Hvertices in Hv.
    rewrite <- SumLib.ZRange.In_Zrange in Hv.
    lia.
  }
  Exists l_visited l_lowcost0 (replace_Znth j (Znth j (Znth minIndex matrix nil) 0) l_lowcost) (replace_Znth j minIndex l_vertex_parent) l_edge_parent0 (replace_Znth j (undirected_edge minIndex j) l_edge_parent) s s_after u v.
  repeat (split_pure_spatial || split_pures);
    try (apply derivable1s_coq_prop_r; destruct Hmin_bounds; lia);
    try (apply derivable1s_coq_prop_r;
      unfold lowcost_values_in_range; intros k Hk;
      destruct (Z.eq_dec k j) as [-> | Hneq];
      [ rewrite Znth_replace_Znth_same_local;
        [ exact Hvalue_bound | rewrite Hlowcost2_len; lia ]
      | rewrite Znth_replace_Znth_diff_local;
        [ apply Hlowcost2_bound; exact Hk
        | rewrite Hlowcost2_len; lia
        | rewrite Hlowcost2_len; lia
        | lia ] ]);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [cancel].
  - apply derivable1s_coq_prop_r.
	    eapply scan_matrix_row_prefix_update_snoc.
	    + lia.
	    + exact PreH36.
	    + apply scan_one_matrix_neighbor_update_take with (n := n).
	      * pose proof PreH11 as Hmodel.
          unfold prim_adjacency_matrix_graph_model in Hmodel.
          exact Hmodel.
      * lia.
      * lia.
      * exact Hj_not_state.
      * unfold matrix_entry. exact PreH4.
      * unfold matrix_entry. exact PreH1.
  - apply derivable1s_coq_prop_r.
	    eapply (vertex_parent_matches_edge_parent_update_matrix
	      n matrix g 1000000000
	      src l_vertex_parent l_edge_parent minIndex j).
	    + pose proof PreH11 as Hmodel.
        unfold prim_adjacency_matrix_graph_model in Hmodel.
        exact Hmodel.
	    + exact PreH37.
    + lia.
    + lia.
    + exact HminIndex_neq_j.
    + intro Hjsrc.
      apply Hj_not_state.
	      destruct PreH33 as [Hsrc_valid _].
	      rewrite Hjsrc.
	      exact Hsrc_valid.
    + unfold matrix_entry. exact PreH4.
  - apply derivable1s_coq_prop_r.
	    eapply lowcost_sum_matches_state_replace_outside
	      with (g := g) (bound := 1000000000).
	    + exact PreH30.
    + exact Hj_not_state.
    + rewrite Hlowcost2_len; lia.
    + exact Hvalue_bound.
	    + rewrite Hlowcost2_len. exact PreH16.
    + exact Hgraph_vertices_range.
    + intros local_v Hv. apply Hlowcost2_bound. rewrite Hlowcost2_len in Hv. exact Hv.
	    + exact PreH38.
  - apply derivable1s_coq_prop_r.
    unfold lowcost_values_in_range; intros k Hk.
    rewrite Zlength_replace_Znth_local in Hk.
    destruct (Z.eq_dec k j) as [-> | Hneq].
    + rewrite Znth_replace_Znth_same_local by lia.
      exact Hvalue_bound.
    + rewrite Znth_replace_Znth_diff_local by
        (try lia; intro Heq; apply Hneq; symmetry; exact Heq).
	      apply PreH39. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_3_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrow_len :
    Zlength (Znth minIndex matrix nil) = n).
  {
    pose proof PreH11 as Hmodel.
    unfold prim_adjacency_matrix_graph_model in Hmodel.
    unfold adjacency_matrix_model in Hmodel.
    destruct Hmodel as [[_ Hrow_len_all] _].
    apply Hrow_len_all; lia.
  }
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
  sep_apply (IntArray.missing_i_merge_to_full
    lowcost j n (Znth j l_lowcost 0) l_lowcost); try lia.
  rewrite replace_Znth_Znth by lia.
  sep_apply (IntArray.missing_i_merge_to_full
    vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent); try lia.
  rewrite replace_Znth_Znth by lia.
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [cancel].
  - apply derivable1s_coq_prop_r.
	    eapply scan_matrix_row_prefix_update_snoc.
	    + lia.
	    + exact PreH31.
    + apply scan_one_matrix_neighbor_update_skip.
      right; right.
      unfold matrix_entry.
      lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_4_boot.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hadj_model :
    adjacency_matrix_model n matrix g 1000000000).
  {
    match goal with
    | H : prim_adjacency_matrix_graph_model n g
          1000000000 matrix |- _ =>
        pose proof H as Hmodel;
        unfold prim_adjacency_matrix_graph_model in Hmodel;
        exact Hmodel
    end.
  }
  assert (Hrow_len :
    Zlength (Znth minIndex matrix nil) = n).
  {
    pose proof Hadj_model as Hmodel.
    unfold adjacency_matrix_model in Hmodel.
    destruct Hmodel as [[_ Hrow_len_all] _].
    apply Hrow_len_all; lia.
  }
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
  sep_apply (IntArray.missing_i_merge_to_full
    lowcost j n (Znth j l_lowcost 0) l_lowcost); try lia.
  rewrite replace_Znth_Znth by lia.
  sep_apply (IntArray.missing_i_merge_to_full
    vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent); try lia.
  rewrite replace_Znth_Znth by lia.
  assert (Hmin_bounds : INT_MIN <= min /\ min <= INT_MAX).
  {
    match goal with
    | Hmin : min = Znth minIndex l_lowcost0 0,
      Hmatch : lowcost_parent_match g s l_lowcost0
                 l_edge_parent0 1000000000,
      Hpair : selected_parent_pair g s l_edge_parent0
                minIndex u v |- _ =>
        rewrite Hmin;
        pose proof (selected_parent_lowcost_bounds
          n matrix g s
          l_lowcost0 l_edge_parent0 1000000000
          minIndex u v Hadj_model Hmatch Hpair ltac:(lia)) as Hbounds;
        split; lia
    end.
  }
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v.
  repeat (split_pure_spatial || split_pures);
    try (apply derivable1s_coq_prop_r; destruct Hmin_bounds; lia);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try solve [cancel].
  - apply derivable1s_coq_prop_r.
    eapply scan_matrix_row_prefix_update_snoc.
    + lia.
    + match goal with
      | Hscan : scan_matrix_row_prefix_update g
          matrix 1000000000 s_after minIndex j
          l_lowcost0 l_edge_parent0 l_lowcost l_edge_parent |- _ =>
          exact Hscan
      end.
    + apply scan_one_matrix_neighbor_update_skip.
      right; right.
      unfold matrix_entry.
      lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_5_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmodel : adjacency_matrix_model n matrix g 1000000000) by assumption.
  destruct Hmodel as [[Hmlen Hrows] [Hverts Hrest]].
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n) by (apply Hrows; lia).
  prop_apply (IntArray.missing_i_Zlength lowcost j 0 n l_lowcost).
  Intros_p Hllen.
  assert (Hlen0 : Zlength l_lowcost0 = n).
  { match goal with H : scan_matrix_row_prefix_update _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (scan_matrix_row_update_lengths _ _ _ _ _ _ _ _ _ _ H) as [Hl He] end.
    lia. }
  assert (Hminrange : 0 <= min <= 1000000000).
  { match goal with H : lowcost_values_in_range _ l_lowcost0 |- _ =>
      pose proof (H minIndex ltac:(lia)) end; lia. }
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v.
  split_pure_spatial.
  - sep_apply (IntArray.missing_i_merge_to_full selected_row j (Zlength (Znth minIndex matrix nil)) (Znth j (Znth minIndex matrix nil) 0) (Znth minIndex matrix nil) ltac:(lia)).
    sep_apply (IntArray.missing_i_merge_to_full visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) ltac:(lia)).
    sep_apply (IntArray.missing_i_merge_to_full lowcost j n (Znth j l_lowcost 0) l_lowcost ltac:(lia)).
    sep_apply (IntArray.missing_i_merge_to_full vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent ltac:(lia)).
    repeat rewrite replace_Znth_Znth. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    left.
    assert (Hjvert : In j (graph_vertices g)).
    { apply (proj2 (Hverts j)). rewrite <- ZRange.In_Zrange. lia. }
    apply (proj1 (PreH30 j Hjvert)); assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_6_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmodel : adjacency_matrix_model n matrix g 1000000000) by assumption.
  destruct Hmodel as [[Hmlen Hrows] [Hverts Hrest]].
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n) by (apply Hrows; lia).
  prop_apply (IntArray.missing_i_Zlength lowcost j 0 n l_lowcost).
  Intros_p Hllen.
  assert (Hlen0 : Zlength l_lowcost0 = n).
  { match goal with H : scan_matrix_row_prefix_update _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (scan_matrix_row_update_lengths _ _ _ _ _ _ _ _ _ _ H) as [Hl He] end.
    lia. }
  assert (Hminrange : 0 <= min <= 1000000000).
  { match goal with H : lowcost_values_in_range _ l_lowcost0 |- _ =>
      pose proof (H minIndex ltac:(lia)) end; lia. }
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after.
  split_pure_spatial.
  - sep_apply (IntArray.missing_i_merge_to_full selected_row j (Zlength (Znth minIndex matrix nil)) (Znth j (Znth minIndex matrix nil) 0) (Znth minIndex matrix nil) ltac:(lia)).
    sep_apply (IntArray.missing_i_merge_to_full visited j n (Znth j (replace_Znth minIndex 1 l_visited) 0) (replace_Znth minIndex 1 l_visited) ltac:(lia)).
    sep_apply (IntArray.missing_i_merge_to_full lowcost j n (Znth j l_lowcost 0) l_lowcost ltac:(lia)).
    sep_apply (IntArray.missing_i_merge_to_full vertex_parent j n (Znth j l_vertex_parent (-1)) l_vertex_parent ltac:(lia)).
    repeat rewrite replace_Znth_Znth. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    left.
    assert (Hjvert : In j (graph_vertices g)).
    { apply (proj2 (Hverts j)). rewrite <- ZRange.In_Zrange. lia. }
    apply (proj1 (PreH23 j Hjvert)); assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_7_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmodel : adjacency_matrix_model n matrix g 1000000000) by assumption.
  destruct Hmodel as [[Hmlen Hrows] [Hverts Hrest]].
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n) by (apply Hrows; lia).
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after u v.
  split_pure_spatial.
  - cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil)) (Znth minIndex matrix nil)).
    cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
    cancel ((graph + minIndex * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (IntArray.full visited n (replace_Znth minIndex 1 l_visited)).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full vertex_parent n l_vertex_parent).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    right; left; unfold matrix_entry; assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot : prim_adjacency_matrix_return_matrix_entail_wit_14_8_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmodel : adjacency_matrix_model n matrix g 1000000000) by assumption.
  destruct Hmodel as [[Hmlen Hrows] [Hverts Hrest]].
  assert (Hrow : Zlength (Znth minIndex matrix nil) = n) by (apply Hrows; lia).
  Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s s_after.
  split_pure_spatial.
  - cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil)) (Znth minIndex matrix nil)).
    cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
    cancel ((graph + minIndex * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (IntArray.full visited n (replace_Znth minIndex 1 l_visited)).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full vertex_parent n l_vertex_parent).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply scan_matrix_row_prefix_update_snoc; [lia | eassumption |].
    apply scan_one_matrix_neighbor_update_skip.
    right; left; unfold matrix_entry; assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_15_1_boot.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (j = n) by lia. subst j.
 Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s_after.
 split_pure_spatial.

 - repeat progress cancel.
   sep_apply_r_atomic (GraphMatrixPtr.row_rep_merge n (prim_adjacency_matrix_graph_model n g 1000000000) graph minIndex row_ptr matrix ltac:(lia)).
   unfold GraphMatrixPtr.row_rep.
   split_pure_spatial.
   + cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
     cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil))
       (Znth minIndex matrix nil)).
     cancel.
   + dump_pre_spatial. exact PreH9.
 - split_pures; dump_pre_spatial; try assumption; try lia.
   + eapply scan_matrix_row_update_selected_edges_match_state; [exact PreH33 | exact (proj1 PreH26) | | exact PreH36].
     intros cur Hcur. apply (proj2 ((proj1 (proj2 PreH9)) cur)). exact Hcur.
   + eapply scan_matrix_row_full_update_lowcost_parent_match_after_add; eauto.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_15_2_boot.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (j = n) by lia. subst j.
 Exists l_visited l_lowcost0 l_lowcost l_vertex_parent l_edge_parent0 l_edge_parent s_after.
 split_pure_spatial.

 - repeat progress cancel.
   sep_apply_r_atomic (GraphMatrixPtr.row_rep_merge n (prim_adjacency_matrix_graph_model n g 1000000000) graph minIndex row_ptr matrix ltac:(lia)).
   unfold GraphMatrixPtr.row_rep.
   split_pure_spatial.
   + cancel (IntPtrArray2.missing_i graph n minIndex row_ptr matrix).
     cancel (IntArray.full row_ptr (Zlength (Znth minIndex matrix nil))
       (Znth minIndex matrix nil)).
     cancel.
   + dump_pre_spatial. exact PreH9.
 - split_pures; dump_pre_spatial; try assumption; try lia.
   + rewrite PreH21. apply initSt_selected_edges_match_state.
   + rewrite PreH21. eapply scan_matrix_row_full_update_lowcost_parent_match_init; [exact PreH9 | exact PreH10 | exact PreH11 |].
     subst s_after minIndex src l_lowcost0 l_edge_parent0. exact PreH31.
   + subst i. exact PreH22.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot : prim_adjacency_matrix_return_matrix_entail_wit_16_1_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth minIndex 1 l_visited) l_lowcost l_vertex_parent l_edge_parent s_after.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; assumption].
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot : prim_adjacency_matrix_return_matrix_entail_wit_16_2_boot.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth minIndex 1 l_visited) l_lowcost l_vertex_parent l_edge_parent s_after.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; assumption].
Qed.
