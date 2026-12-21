From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_c_program.
#[local] Existing Instance P059_1468J_road_reform_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.
Local Open Scope sac.

Lemma proof_of_cmp_edge_entail_wit_1_split_goal_spatial : cmp_edge_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold EdgeArray.full, store_array, indexed_full.
  rewrite !indexed_seg_unfold, !indexed_seg_empty.
  unfold store_road_edge, RoadU, RoadV, RoadW.
  simpl fst; simpl snd.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  Intros.
  rewrite !eval_addr_expr_alias_Edge_u_461_424,
    !eval_addr_expr_alias_Edge_v_461_423,
    !eval_addr_expr_alias_Edge_w_461_422,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_u,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_v,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_w.
  simpl. rewrite ?Z.add_0_r.
  repeat progress cancel.
Qed.

Lemma proof_of_cmp_edge_entail_wit_1 : cmp_edge_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_cmp_edge_entail_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_cmp_edge_return_wit_1_split_goal_1 : cmp_edge_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold RoadCompareResult, RoadW; simpl in *.
  intuition lia.
Qed.

Lemma proof_of_cmp_edge_return_wit_1_split_goal_spatial : cmp_edge_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold EdgeArray.full, store_array, indexed_full.
  rewrite !indexed_seg_unfold, !indexed_seg_empty.
  unfold store_road_edge, RoadU, RoadV, RoadW.
  simpl fst; simpl snd.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  Intros.
  rewrite !eval_addr_expr_alias_Edge_u_461_424,
    !eval_addr_expr_alias_Edge_v_461_423,
    !eval_addr_expr_alias_Edge_w_461_422,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_u,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_v,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_w.
  split_pure_spatial.
  - simpl. rewrite ?Z.add_0_r. repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_cmp_edge_return_wit_1 : cmp_edge_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_edge_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_cmp_edge_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_cmp_edge_return_wit_2_split_goal_1 : cmp_edge_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold RoadCompareResult, RoadW; simpl in *.
  intuition lia.
Qed.

Lemma proof_of_cmp_edge_return_wit_2_split_goal_spatial : cmp_edge_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold EdgeArray.full, store_array, indexed_full.
  rewrite !indexed_seg_unfold, !indexed_seg_empty.
  unfold store_road_edge, RoadU, RoadV, RoadW.
  simpl fst; simpl snd.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  Intros.
  rewrite !eval_addr_expr_alias_Edge_u_461_424,
    !eval_addr_expr_alias_Edge_v_461_423,
    !eval_addr_expr_alias_Edge_w_461_422,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_u,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_v,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_w.
  split_pure_spatial.
  - simpl. rewrite ?Z.add_0_r. repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_cmp_edge_return_wit_2 : cmp_edge_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_edge_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_cmp_edge_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_cmp_edge_return_wit_3_split_goal_1 : cmp_edge_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold RoadCompareResult, RoadW; simpl in *.
  intuition lia.
Qed.

Lemma proof_of_cmp_edge_return_wit_3_split_goal_spatial : cmp_edge_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct left as [[lu lv] lw]; destruct right as [[ru rv] rw].
  unfold EdgeArray.full, store_array, indexed_full.
  rewrite !indexed_seg_unfold, !indexed_seg_empty.
  unfold store_road_edge, RoadU, RoadV, RoadW.
  simpl fst; simpl snd.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  Intros.
  rewrite !eval_addr_expr_alias_Edge_u_461_424,
    !eval_addr_expr_alias_Edge_v_461_423,
    !eval_addr_expr_alias_Edge_w_461_422,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_u,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_v,
    !record_eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_w.
  split_pure_spatial.
  - simpl. rewrite ?Z.add_0_r. repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_cmp_edge_return_wit_3 : cmp_edge_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cmp_edge_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_cmp_edge_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_find_entail_wit_1_split_goal_1 : find_entail_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 unfold FindProgress. split; auto. apply reach_refl__find_paths.
Qed.

Lemma proof_of_find_entail_wit_1_split_goal_2 : find_entail_wit_1_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 unfold DSURootsPreserved. auto.
Qed.





Lemma proof_of_find_entail_wit_1 : find_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_find_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_find_entail_wit_2_split_goal_1 : find_entail_wit_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 eapply progress_halve__find_paths; eauto; lia.
Qed.

Lemma proof_of_find_entail_wit_2_split_goal_2 : find_entail_wit_2_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 eapply preserved_halve__find_paths; eauto; try lia. destruct PreH8 as [El _]. lia.
Qed.

Lemma proof_of_find_entail_wit_2_split_goal_3 : find_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec i x_2) as [Heq | Hneq].
  - subst i. rewrite Znth_replace_Znth_Same by lia.
    apply PreH7. apply PreH7. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH7. exact H.
Qed.

Lemma proof_of_find_entail_wit_2_split_goal_4 : find_entail_wit_2_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 rewrite length_update__find_paths. auto.
Qed.

Lemma proof_of_find_entail_wit_2_split_goal_5 : find_entail_wit_2_split_goal_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 rewrite Znth_replace_Znth_Same by lia. apply PreH7. apply PreH7. lia.
Qed.

Lemma proof_of_find_entail_wit_2_split_goal_6 : find_entail_wit_2_split_goal_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 rewrite Znth_replace_Znth_Same by lia. apply PreH7. apply PreH7. lia.
Qed.









Lemma proof_of_find_entail_wit_2 : find_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_find_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_find_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_find_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_find_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_find_entail_wit_2_split_goal_6.
Qed.

Lemma proof_of_find_return_wit_1_split_goal_1 : find_return_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 destruct PreH10 as [Hs Hconn].
 unfold DSUFindResult. split; [exact PreH8|]. split; [exact Hs|]. split; [|exact PreH1].
 destruct Hs as [El [Hnd [Hi [Hex Hrel]]]].
 destruct (proj1 (Hrel x x_2 ltac:(lia) ltac:(lia)) Hconn) as [r [Hr Hxr]].
 assert (x_2=r) by (destruct Hxr as [_ [_ [Hpath _]]]; eapply fixed_reach__find_paths; eauto).
 subst r. exact Hr.
Qed.



Lemma proof_of_find_return_wit_1 : find_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_return_wit_1_split_goal_1.
Qed.
