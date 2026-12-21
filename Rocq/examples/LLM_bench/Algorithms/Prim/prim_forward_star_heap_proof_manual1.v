Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.
#[local] Existing Instance prim_forward_star_heap_c_program.ProgramCEnv | 0.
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


Lemma proof_of_prim_forward_star_heap_entail_wit_1 : prim_forward_star_heap_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  Exists (@nil Z) (@nil Z) (@nil Z).
  assert (Hcount : 0 <= graph_edge_count g).
  {
    rewrite (array_graph_edge_count n m lf
               lt lw g PreH11).
    lia.
  }
  assert (Hprefix : directed_array_graph_prefix 0 g nil nil nil).
  { apply directed_array_graph_prefix_0_nil; exact Hcount. }
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 (2 * m)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_5 (2 * m)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_6 (2 * m)).
  split_pure_spatial.
  - simpl.
    repeat rewrite IntArray.seg_empty.
    repeat cancel.
    LLM_pre_process ltac:(lia).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_2 : prim_forward_star_heap_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  Exists ((l_from_new_prefix ++ (Znth i lf 0 :: nil)) ++
            (Znth i lt 0 :: nil))
         ((l_to_new_prefix ++ (Znth i lt 0 :: nil)) ++
            (Znth i lf 0 :: nil))
         ((l_weight_new_prefix ++ (Znth i lw 0 :: nil)) ++
            (Znth i lw 0 :: nil)).
  assert (Hnext :
    directed_array_graph_prefix (i + 1) g
      ((l_from_new_prefix ++ (Znth i lf 0 :: nil)) ++
        (Znth i lt 0 :: nil))
      ((l_to_new_prefix ++ (Znth i lt 0 :: nil)) ++
        (Znth i lf 0 :: nil))
      ((l_weight_new_prefix ++ (Znth i lw 0 :: nil)) ++
        (Znth i lw 0 :: nil))).
  {
    eapply directed_array_graph_prefix_snoc; eauto.
  }
  split_pure_spatial.
  - replace (2 * (i + 1)) with (2 * i + 1 + 1) by lia.
    repeat cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_3 : prim_forward_star_heap_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hi : i = m) by lia.
  subst i.
  assert (Hcount : graph_edge_count g = m).
  {
    eapply array_graph_edge_count; eauto.
  }
  assert (Hdir : directed_array_graph g
                   l_from_new_prefix l_to_new_prefix l_weight_new_prefix).
  {
    eapply directed_array_graph_prefix_finish; eauto; lia.
  }
  assert (Hfrom_len : Zlength l_from_new_prefix = 2 * m).
  {
    unfold directed_array_graph_prefix in PreH16.
    tauto.
  }
  assert (Hto_len : Zlength l_to_new_prefix = 2 * m).
  {
    unfold directed_array_graph_prefix in PreH16.
    tauto.
  }
  assert (Hwt_len : Zlength l_weight_new_prefix = 2 * m).
  {
    unfold directed_array_graph_prefix in PreH16.
    tauto.
  }
  Exists l_from_new_prefix l_to_new_prefix l_weight_new_prefix.
  sep_apply_l_atomic
    (IntArray.seg_to_full from_new 0 (2 * m) l_from_new_prefix).
  sep_apply_l_atomic
    (IntArray.seg_to_full to_new 0 (2 * m) l_to_new_prefix).
  sep_apply_l_atomic
    (IntArray.seg_to_full weight_new 0 (2 * m) l_weight_new_prefix).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval n).
  replace (from_new + 0 * sizeof (INT)) with from_new by lia.
  replace (to_new + 0 * sizeof (INT)) with to_new by lia.
  replace (weight_new + 0 * sizeof (INT)) with weight_new by lia.
  replace (2 * m - 0) with (2 * m) by lia.
  split_pure_spatial.
  - change (repeat_Z (-1) 0) with (@nil Z).
    rewrite Hfrom_len, Hto_len, Hwt_len.
    repeat rewrite IntArray.seg_empty.
    repeat cancel.
    LLM_pre_process ltac:(lia).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_4_split_goal_1 : prim_forward_star_heap_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  symmetry.
  apply repeat_Z_tail.
  lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_4 : prim_forward_star_heap_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_5 : prim_forward_star_heap_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists l_from_new l_to_new l_weight_new.
  assert (Hi_eq : i = n) by lia.
  assert (Hfrom_len : Zlength l_from_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH16.
    destruct PreH16 as [_ [Hlen _]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14) in Hlen.
    exact Hlen.
  }
  assert (Hto_len : Zlength l_to_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH16.
    destruct PreH16 as [_ [_ [Hlen _]]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14) in Hlen.
    exact Hlen.
  }
  assert (Hwt_len : Zlength l_weight_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH16.
    destruct PreH16 as [_ [_ [_ [Hlen _]]]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14) in Hlen.
    exact Hlen.
  }
  subst i.
  sep_apply_l_atomic
    (IntArray.seg_to_full first 0 n (repeat_Z (-1) n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg link (2 * m)).
  replace (first + 0 * sizeof(INT)) with first by lia.
  replace (n - 0) with n by lia.
  rewrite Hfrom_len, Hto_len, Hwt_len.
  rewrite (IntArray.undef_seg_empty first n).
  rewrite (IntArray.seg_empty link 0 0).
  asrt_simpl_pure.
  sepcon_assoc_change.
  andp_cancel.
  all: first [assumption | lia | nia | int_auto].
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_6_split_goal_1 : prim_forward_star_heap_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  symmetry.
  apply repeat_Z_tail.
  lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_6 : prim_forward_star_heap_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_7_split_goal_1 : prim_forward_star_heap_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  replace i with (2 * m) by lia.
  apply first_link_matches_inserted_vertex_directed_edges_empty.
  - unfold repeat_Z.
    rewrite Zlength_correct, repeat_length.
    rewrite Z2Nat.id by lia.
    unfold array_graph in PreH14.
    destruct PreH14 as [Hvertices _].
    rewrite Hvertices.
    rewrite Zlength_Zrange by lia.
    lia.
  - unfold repeat_Z.
    rewrite Zlength_correct, repeat_length.
    rewrite Z2Nat.id by lia.
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14).
    reflexivity.
  - intros v Hv.
    unfold array_graph in PreH14.
    destruct PreH14 as [Hvertices _].
    rewrite Hvertices in Hv.
    rewrite <- SumLib.ZRange.In_Zrange in Hv.
    unfold repeat_Z.
    rewrite Znth_repeat_lt by lia.
    reflexivity.
Qed.







Lemma proof_of_prim_forward_star_heap_entail_wit_7 : prim_forward_star_heap_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_8 : prim_forward_star_heap_entail_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_first l_link l_from_new l_to_new l_weight_new.
  assert (Hfrom_len : Zlength l_from_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH16.
    destruct PreH16 as [_ [Hlen _]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14) in Hlen.
    exact Hlen.
  }
  assert (Hto_len : Zlength l_to_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH16.
    destruct PreH16 as [_ [_ [Hlen _]]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14) in Hlen.
    exact Hlen.
  }
  assert (Hwt_len : Zlength l_weight_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH16.
    destruct PreH16 as [_ [_ [_ [Hlen _]]]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14) in Hlen.
    exact Hlen.
  }
  split_pure_spatial.
  - rewrite Hfrom_len, Hto_len, Hwt_len.
    cancel (IntArray.full from_new (2 * m) l_from_new).
    cancel (IntArray.full from_arr m lf).
    cancel (IntArray.full to_arr m lt).
    cancel (IntArray.full weight_arr m lw).
    cancel (IntArray.undef_full out_u (n - 1)).
    cancel (IntArray.undef_full out_v (n - 1)).
    cancel (IntArray.undef_full out_wt (n - 1)).
    cancel (IntArray.full to_new (2 * m) l_to_new).
    cancel (IntArray.full weight_new (2 * m) l_weight_new).
    cancel (IntArray.full first n l_first).
    cancel (IntArray.full link (2 * m) l_link).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < 2 * m) by lia.
      pose proof (directed_array_graph_from_range
                    n m lf lt
                    lw g
                    l_from_new l_to_new l_weight_new i
                    PreH14 PreH16 PreH11 PreH12 Hi_range) as Hrange.
      destruct Hrange as [Hlo Hlt]; first [exact Hlo | exact Hlt | lia].
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < 2 * m) by lia.
      pose proof (directed_array_graph_from_range
                    n m lf lt
                    lw g
                    l_from_new l_to_new l_weight_new i
                    PreH14 PreH16 PreH11 PreH12 Hi_range) as Hrange.
      destruct Hrange as [Hlo Hlt]; first [exact Hlo | exact Hlt | lia].
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_9 : prim_forward_star_heap_entail_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (replace_Znth u i l_first)
         (replace_Znth i (Znth u l_first 0) l_link)
         l_from_new l_to_new l_weight_new.
  assert (Hfrom_len : Zlength l_from_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH18.
    destruct PreH18 as [_ [Hlen _]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH16) in Hlen.
    exact Hlen.
  }
  assert (Hto_len : Zlength l_to_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH18.
    destruct PreH18 as [_ [_ [Hlen _]]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH16) in Hlen.
    exact Hlen.
  }
  assert (Hwt_len : Zlength l_weight_new = 2 * m).
  {
    unfold directed_array_graph, directed_array_graph_prefix in PreH18.
    destruct PreH18 as [_ [_ [_ [Hlen _]]]].
    rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH16) in Hlen.
    exact Hlen.
  }
  split_pure_spatial.
  - rewrite Hfrom_len, Hto_len, Hwt_len.
    cancel (IntArray.full from_arr m lf).
    cancel (IntArray.full to_arr m lt).
    cancel (IntArray.full weight_arr m lw).
    cancel (IntArray.undef_full out_u (n - 1)).
    cancel (IntArray.undef_full out_v (n - 1)).
    cancel (IntArray.undef_full out_wt (n - 1)).
    cancel (IntArray.full from_new (2 * m) l_from_new).
    cancel (IntArray.full to_new (2 * m) l_to_new).
    cancel (IntArray.full weight_new (2 * m) l_weight_new).
    cancel (IntArray.full first n (replace_Znth u i l_first)).
    cancel (IntArray.full link (2 * m)
              (replace_Znth i (Znth u l_first 0) l_link)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    apply (first_link_matches_inserted_vertex_directed_edges_insert
             g i l_from_new l_first l_link u);
      try assumption.
    + apply array_graph_vertex_in with
        (n := n) (m := m)
        (from := lf) (to := lt)
        (wt := lw);
        assumption || lia.
    + intros v Hv.
      assert (Hv_range : 0 <= v < n) by
        (eapply array_graph_vertex_range; eauto).
      unfold first_link_matches_inserted_vertex_directed_edges in PreH19.
      destruct PreH19 as [Hfirst_len _].
      rewrite Hfirst_len.
      rewrite (array_graph_vertex_count
                 n m lf lt
                 lw g PreH16).
      exact Hv_range.
    + unfold first_link_matches_inserted_vertex_directed_edges in PreH19.
      destruct PreH19 as [_ [Hlink_len _]].
      rewrite Hlink_len.
      rewrite (array_graph_edge_count
                 n m lf lt
                 lw g PreH16).
      lia.
    + symmetry.
      exact PreH10.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_10_split_goal_1 : prim_forward_star_heap_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(try (lia || nia || int_auto)).
  apply first_link_matches_inserted_vertex_directed_edges_finish.
  replace (2 * graph_edge_count g) with i.
  - exact PreH17.
  - rewrite (array_graph_edge_count
               n m lf lt
               lw g PreH14).
    lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_10_split_goal_2 : prim_forward_star_heap_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(try (lia || nia || int_auto)).
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_10_split_goal_3 : prim_forward_star_heap_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(try (lia || nia || int_auto)).
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_10_split_goal_4 : prim_forward_star_heap_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(try (lia || nia || int_auto)).
Qed.













Lemma proof_of_prim_forward_star_heap_entail_wit_10 : prim_forward_star_heap_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_10_split_goal_3.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_10_split_goal_4.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_11_split_goal_1 : prim_forward_star_heap_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  symmetry.
  apply repeat_Z_tail; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_11_split_goal_2 : prim_forward_star_heap_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  symmetry.
  apply repeat_Z_tail; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_11_split_goal_3 : prim_forward_star_heap_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  symmetry.
  apply repeat_Z_tail; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_11 : prim_forward_star_heap_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_11_split_goal_3.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_12_split_goal_1 : prim_forward_star_heap_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  f_equal; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_12_split_goal_2 : prim_forward_star_heap_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  f_equal; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_12_split_goal_3 : prim_forward_star_heap_entail_wit_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  f_equal; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_12_split_goal_4 : prim_forward_star_heap_entail_wit_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.















Lemma proof_of_prim_forward_star_heap_entail_wit_12 : prim_forward_star_heap_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_12_split_goal_2.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_12_split_goal_3.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_12_split_goal_4.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_13_split_goal_1 : prim_forward_star_heap_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  symmetry.
  apply repeat_Z_tail.
  lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_13 : prim_forward_star_heap_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_prim_forward_star_heap_entail_wit_13_split_goal_1.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_14 : prim_forward_star_heap_entail_wit_14.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  assert (Hpos_i : pos_i = n) by lia.
  subst pos_i.
  subst heap_size.
  Exists l_first l_link l_from_new l_to_new l_weight_new partial_map_empty (partial_map_add partial_map_empty src 0).
  sep_apply_l_atomic
    (IntArray.seg_to_full heap_pos 0 n (repeat_Z (-1) n)).
  replace (heap_pos + 0 * sizeof(INT)) with heap_pos by lia.
  replace (n - 0) with n by lia.
  change (repeat_Z (-1) n) with (repeat_Z absent n).
  unfold store_heap.
  Exists (@nil Z) (@nil Z) (repeat_Z absent n).
  rewrite !IntArray.full_empty.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + apply partial_map_empty_absent.
    + unfold prim_queue_map_initial.
      split; [reflexivity |].
      rewrite PreH8.
      reflexivity.
    + apply heap_representation_empty; lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_15 : prim_forward_star_heap_entail_wit_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst src queue_map_empty.
  assert (Hinit : prim_heap_loop_state g 0 0
    (initSt g 0)
    (replace_Znth 0 0 (repeat_Z 1000000000 n))
    (repeat_Z 0 n) (repeat_Z (-1) n)
    (partial_map_add partial_map_empty 0 0) X).
  {
    unfold prim_heap_loop_state. left.
    split; [reflexivity |]. split; [reflexivity |]. split.
    - unfold repeat_Z.
      rewrite Zlength_replace_Znth_local
        by (rewrite Zlength_correct, repeat_length, Z2Nat.id by lia; lia).
      rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity.
    - split.
      + unfold repeat_Z. rewrite Zlength_correct, repeat_length, Nat2Z.id. reflexivity.
      + split.
        * unfold repeat_Z. rewrite Zlength_correct, repeat_length, Nat2Z.id. reflexivity.
        * split; [reflexivity | exact PreH20].
  }
  Exists l_first l_link l_from_new l_to_new l_weight_new
    (replace_Znth 0 0 (repeat_Z 1000000000 n))
    (repeat_Z 0 n) (repeat_Z (-1) n)
    (partial_map_add partial_map_empty 0 0) (initSt g 0).
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_16 : prim_forward_star_heap_entail_wit_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto || auto).
  subst key_out_v data_out_v.
  assert (Hsrc_graph : In src (graph_vertices g)).
  {
    rewrite PreH12.
    eapply array_graph_vertex_in; eauto; lia.
  }
  pose proof (prim_heap_loop_pop_after
    n m lf lt lw
    g src chosen s
    l_lowcost l_visited l_edge_parent queue_map
    (item_key popped) (item_data popped) X
    PreH21 PreH20 Hsrc_graph ltac:(lia) PreH25 PreH3)
    as [Hpop [Hafter [Hvertex_range Hkey_range]]].
  Exists l_first l_link l_from_new l_to_new l_weight_new
         l_lowcost l_visited l_edge_parent queue_map
         (partial_map_remove queue_map (item_data popped)) s.
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i
       first (item_data popped) n l_first 0);
    [apply derivable1s_coq_prop_r; exact Hvertex_range |].
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i
       visited (item_data popped) n l_visited 0);
    [apply derivable1s_coq_prop_r; exact Hvertex_range |].
  split_pure_spatial.
  - sepcon_assoc_change.
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_17 : prim_forward_star_heap_entail_wit_17.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  prop_apply (IntArray.full_Zlength lowcost n l_lowcost).
  Intros_p Hlow_len.
  prop_apply (IntArray.missing_i_Zlength visited minIndex 0 n l_visited).
  Intros_p Hvisited_len0.
  assert (Hvisited_len : Zlength l_visited = n) by lia.
  prop_apply (IntArray.full_Zlength edge_parent n l_edge_parent).
  Intros_p Hparent_len.
  prop_apply (IntArray.missing_i_Zlength first minIndex 0 n l_first).
  Intros_p Hfirst_len0.
  assert (Hfirst_len : Zlength l_first = n) by lia.
  assert (Hsrc_graph :
    In src (graph_vertices g)).
  {
    rewrite PreH7.
    eapply array_graph_vertex_in; eauto; lia.
  }
  destruct (prim_heap_after_pop_scan_start
    n m lf lt lw
    g src chosen s
    l_from_new l_first l_link l_to_new l_weight_new
    l_lowcost l_visited l_edge_parent
    queue_map_before queue_map_2 minIndex min X
    PreH23 PreH20 PreH21 PreH22 PreH25 PreH26 Hsrc_graph
    Hlow_len Hvisited_len Hparent_len ltac:(lia) ltac:(lia) PreH19)
    as [s_after Hscan].
  Exists minIndex l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost l_edge_parent queue_map_2 queue_map_2 s s_after.
  sep_apply_l_atomic
    (IntArray.missing_i_merge_to_full
       first minIndex n (Znth minIndex l_first 0) l_first);
    [apply derivable1s_coq_prop_r; lia |].
  rewrite replace_Znth_Znth by lia.
  sep_apply_l_atomic
    (IntArray.missing_i_merge_to_full
       visited minIndex n 1 l_visited);
    [apply derivable1s_coq_prop_r; lia |].
  split_pure_spatial.
  - sepcon_assoc_change.
    sep_apply (store_int_undef_store_int (&( "minIndex" )) minIndex).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_forward_star_heap_entail_wit_18 : prim_forward_star_heap_entail_wit_18.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto || auto).
  sep_apply_l_atomic (store_heap_size_le_data_bound heap_cost heap_vertex heap_pos
    n heap_capacity_2
    (partial_map_update_or_add queue_map_cur
      (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0)) n_after).
  Intros_p Hn_after_le_n.
  pose proof (connected_array_graph_vertex_count_le_twice_edges
    n m lf lt lw
    g PreH27
    (prim_connected g src PreH28) PreH9) as Hn_edges.
  pose proof (directed_array_graph_weight_range
    n m lf lt lw
    g l_from_new l_to_new l_weight_new current_edge
    PreH27 PreH29 PreH26 ltac:(lia)) as Hweight_range.
  assert (Hn_after_nonneg : 0 <= n_after).
  {
    unfold partial_map_update_or_add_size in PreH1.
    destruct PreH1 as [[_ Hsize] | [_ Hsize]]; lia.
  }
  assert (Hn_after_capacity : n_after <= heap_capacity_2).
  {
    lia.
  }
  prop_apply
    (IntArray.full_Zlength visited n
       (replace_Znth selected 1 l_visited)).
  Intros_p Hvisited_after_len.
  rewrite Zlength_replace_Znth in Hvisited_after_len.
  assert (Hmin_graph :
    In selected (graph_vertices g)).
  { eapply array_graph_vertex_in; eauto; lia. }
  assert (Hmin_visited :
    Znth selected (replace_Znth selected 1 l_visited) 0 <> 0).
  {
    rewrite Znth_replace_Znth_same_local by lia.
    lia.
  }
  assert (Hmin_valid :
    vvalid s_after.(Prim.graph_in_state) selected).
  {
    eapply prim_heap_scan_state_visited_valid.
    - exact PreH23.
    - exact Hmin_graph.
    - exact Hmin_visited.
  }
  assert (Hscan_map :
    scan_one_directed_edge_update
      g s_after l_to_new l_weight_new
      l_lowcost_cur l_edge_parent_cur current_edge
      (replace_Znth (Znth current_edge l_to_new 0)
         (Znth current_edge l_weight_new 0) l_lowcost_cur)
      (replace_Znth (Znth current_edge l_to_new 0)
         current_edge l_edge_parent_cur) /\
    partial_map_update_one_directed_edge
      g s_after l_to_new l_weight_new
      l_lowcost_cur current_edge queue_map_cur
      (partial_map_update_or_add queue_map_cur
         (Znth current_edge l_to_new 0)
         (Znth current_edge l_weight_new 0))).
  {
    eapply (prim_heap_scan_state_current_edge_update
      n m lf lt lw
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      l_lowcost_cur l_edge_parent_cur current_edge selected min
      queue_map_before queue_map_cur X);
      try eassumption; try lia.
  }
  destruct Hscan_map as [Hscan_one Hmap_one].
  assert (Hscan_next :
    prim_heap_scan_state
      g src chosen s s_after
      l_from_new l_first l_link l_to_new l_weight_new
      l_lowcost (replace_Znth selected 1 l_visited) l_edge_parent
      (replace_Znth (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_edge l_to_new 0) current_edge l_edge_parent_cur)
      (Znth current_edge l_link 0) selected min
      queue_map_before (replace_Znth (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_edge l_to_new 0) current_edge l_edge_parent_cur)
      (partial_map_update_or_add queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0))
      X).
  {
    eapply prim_heap_scan_state_step_update; eauto; try lia.
    intros e He.
    specialize (PreH26 e He).
    lia.
  }
  Exists (Znth current_edge l_link 0) selected l_first l_link l_from_new l_to_new l_weight_new l_lowcost l_visited l_edge_parent l_lowcost_cur (replace_Znth (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) l_lowcost_cur) (replace_Znth (Znth current_edge l_to_new 0) current_edge l_edge_parent_cur) queue_map_before queue_map_cur (partial_map_update_or_add queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0)) s s_after.
  split_pure_spatial.
  - sepcon_assoc_change.
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
  all: destruct Hweight_range as [Hweight_lo Hweight_hi].
  + eapply Z.le_trans; [| exact Hweight_lo]. vm_compute. easy.
  + eapply Z.le_trans; [apply Z.lt_le_incl; exact Hweight_hi |]. vm_compute. easy.
Qed.
