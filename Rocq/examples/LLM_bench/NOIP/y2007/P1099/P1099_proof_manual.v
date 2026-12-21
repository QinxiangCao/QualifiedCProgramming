From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1099 Require Import P1099_goal.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1099 Require Import P1099_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1099.P1099_lib.
Local Open Scope sac.

Lemma proof_of_compute_tree_distances_safety_wit_4_split_goal_1 : compute_tree_distances_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH13 source_node via ltac:(lia)) as Hcell1.
  pose proof (PreH13 via target_node ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_compute_tree_distances_safety_wit_4_split_goal_2 : compute_tree_distances_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH13 source_node via ltac:(lia)) as Hcell1.
  pose proof (PreH13 via target_node ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_compute_tree_distances_safety_wit_4 : compute_tree_distances_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_compute_tree_distances_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_compute_tree_distances_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_1 : compute_tree_distances_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists edges metric interior.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try solve [assumption | lia].
  apply floyd_empty_prefix__floyd_control.
  intros u v Hu Hv.
  eapply restricted_tree_distance_base; eassumption.
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_2 : compute_tree_distances_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists partial metric interior.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_3 : compute_tree_distances_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists partial metric interior.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_4_1 : compute_tree_distances_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (candidate := Znth via (Znth source_node partial (@inhabitant (list Z) _)) 0
                    + Znth target_node (Znth via partial (@inhabitant (list Z) _)) 0).
  set (updated := replace_Znth source_node
                    (replace_Znth target_node candidate (Znth source_node partial (@inhabitant (list Z) _)))
                    partial).
  Exists updated metric interior.
  split_pure_spatial.
  - cancel (IntArray2.full distances 300 300 updated).
  - prop_apply_p (IntArray2.full_Zlength distances 300 300 updated).
    Intros_p Hupdated.
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i distances source_node 300 300 updated ltac:(lia)).
    prop_apply_p (IntArray2.ElemArray.full_Zlength
      (IntArray2.row_addr distances 300 source_node) 300 (Znth source_node updated nil)).
    Intros_p Hrow.
    assert (Hold : Zlength partial = 300).
    { unfold updated in Hupdated. rewrite Zlength_replace_Znth in Hupdated. exact Hupdated. }
    assert (Hrow_old : Zlength (Znth source_node partial nil) = 300).
    { unfold updated in Hrow.
      rewrite Znth_replace_Znth_Same in Hrow by lia.
      rewrite Zlength_replace_Znth in Hrow.
      rewrite (Znth_indep partial source_node (@inhabitant (list Z) _) nil) in Hrow by lia.
      exact Hrow. }
    assert (Hdiff : forall u v, 0 <= u < node_count -> 0 <= v < node_count ->
                  TreeCell updated u v =
                    if Z.eq_dec u source_node then
                      if Z.eq_dec v target_node then candidate else TreeCell partial u v
                    else TreeCell partial u v).
    { intros u v Hu Hv. unfold updated.
      rewrite (Znth_indep partial source_node (@inhabitant (list Z) _) nil) by lia.
      apply tree_cell_replace__floyd_cell; lia. }
    split_pures; dump_pre_spatial; try assumption; try lia.
    + eapply floyd_prefix_cell__floyd_cell; try eassumption; try lia.
      * rewrite Hdiff by lia.
        destruct (Z.eq_dec source_node source_node) as [_|Hno]; [|contradiction].
        destruct (Z.eq_dec target_node target_node) as [_|Hno]; [|contradiction].
        unfold TreeCell, candidate.
        rewrite <- (Znth_indep partial source_node (@inhabitant (list Z) _) nil) by lia.
        rewrite <- (Znth_indep partial via (@inhabitant (list Z) _) nil) by lia.
        symmetry. apply Z.min_r. lia.
      * intros u v Hu Hv Hne. rewrite Hdiff by lia.
        destruct Hne; repeat destruct Z.eq_dec; congruence.
    + intros r c Hr.
      rewrite (Znth_indep updated r (@inhabitant (list Z) _) nil) by lia.
      change (0 <= TreeCell updated r c <= 1000000).
      rewrite Hdiff by lia.
      destruct (Z.eq_dec r source_node) as [Hr_eq|Hr_ne].
      * destruct (Z.eq_dec c target_node) as [Hc_eq|Hc_ne].
        -- pose proof (PreH14 source_node via ltac:(lia)) as Hsv.
           pose proof (PreH14 via target_node ltac:(lia)) as Hvt.
           pose proof (PreH14 source_node target_node ltac:(lia)) as Hst.
           unfold candidate. lia.
        -- unfold TreeCell.
           rewrite <- (Znth_indep partial r (@inhabitant (list Z) _) nil) by lia.
           exact (PreH14 r c Hr).
      * unfold TreeCell.
        rewrite <- (Znth_indep partial r (@inhabitant (list Z) _) nil) by lia.
        exact (PreH14 r c Hr).
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_4_2 : compute_tree_distances_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists partial metric interior.
  split_pure_spatial.
  - cancel (IntArray2.full distances 300 300 partial).
  - prop_apply_p (IntArray2.full_Zlength distances 300 300 partial).
    Intros_p Hold.
    split_pures; dump_pre_spatial; try assumption; try lia.
    eapply floyd_prefix_cell__floyd_cell; try eassumption; try lia.
    + symmetry. apply Z.min_l. unfold TreeCell.
      rewrite <- (Znth_indep partial source_node (@inhabitant (list Z) _) nil) by lia.
      rewrite <- (Znth_indep partial via (@inhabitant (list Z) _) nil) by lia.
      lia.
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_5 : compute_tree_distances_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists partial metric interior.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try solve [assumption | lia].
  apply (floyd_next_row__floyd_control partial metric interior node_count via source_node target_node); [lia | assumption].
Qed.

Lemma proof_of_compute_tree_distances_entail_wit_6 : compute_tree_distances_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists partial metric interior.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try solve [assumption | lia].
  apply (floyd_next_layer__floyd_control partial metric interior node_count via source_node); [lia | assumption].
Qed.

Lemma proof_of_compute_tree_distances_return_wit_1 : compute_tree_distances_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists partial interior.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try solve [assumption | lia];
    destruct (floyd_finished__floyd_control partial edges metric interior
      node_count via ltac:(lia) PreH6 PreH7 PreH8); assumption.
Qed.

Lemma proof_of_find_tree_core_safety_wit_14_split_goal_1 : find_tree_core_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH8 diameter_start start ltac:(lia)) as Hcell1.
  pose proof (PreH8 start end_ ltac:(lia)) as Hcell2.
  pose proof (PreH8 end_ diameter_end ltac:(lia)) as Hcell3.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_14_split_goal_2 : find_tree_core_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH8 diameter_start start ltac:(lia)) as Hcell1.
  pose proof (PreH8 start end_ ltac:(lia)) as Hcell2.
  pose proof (PreH8 end_ diameter_end ltac:(lia)) as Hcell3.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_14 : find_tree_core_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_find_tree_core_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_find_tree_core_safety_wit_15_split_goal_1 : find_tree_core_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH8 diameter_start start ltac:(lia)) as Hcell1.
  pose proof (PreH8 start end_ ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_15_split_goal_2 : find_tree_core_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH8 diameter_start start ltac:(lia)) as Hcell1.
  pose proof (PreH8 start end_ ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_15 : find_tree_core_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_find_tree_core_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_find_tree_core_safety_wit_19_split_goal_1 : find_tree_core_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH7 node start ltac:(lia)) as Hcell1.
  pose proof (PreH7 node end_ ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_19_split_goal_2 : find_tree_core_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH7 node start ltac:(lia)) as Hcell1.
  pose proof (PreH7 node end_ ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_19 : find_tree_core_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_find_tree_core_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_find_tree_core_safety_wit_20_split_goal_1 : find_tree_core_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH7 node start ltac:(lia)) as Hcell1.
  pose proof (PreH7 node end_ ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_20_split_goal_2 : find_tree_core_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  pose proof (PreH7 node start ltac:(lia)) as Hcell1.
  pose proof (PreH7 node end_ ltac:(lia)) as Hcell2.
  lia.
Qed.

Lemma proof_of_find_tree_core_safety_wit_20 : find_tree_core_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_find_tree_core_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_find_tree_core_entail_wit_1_split_goal_1 : find_tree_core_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  split.
  - apply (proj1 (proj2 PreH5)). lia.
  - intros u v Hu Hv Hprefix. lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_1 : find_tree_core_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_find_tree_core_entail_wit_2 : find_tree_core_entail_wit_2.
Proof.
  aggressive_pre_process; apply dump_spatial_left; first [assumption | lia].
Qed.

Lemma proof_of_find_tree_core_entail_wit_3_1 : find_tree_core_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength distances 300 300 finished).
  Intros_p Hrows.
  assert (Hread : TreeCell finished source_node target_node =
      Znth target_node (Znth source_node finished (@inhabitant (list Z) _)) 0).
  {
    unfold TreeCell.
    rewrite (Znth_indep finished source_node nil (@inhabitant (list Z) _)) by lia.
    reflexivity.
  }
  pose proof (PreH8 source_node target_node ltac:(lia)) as Hrange.
  assert (Hprogress : TreeDiameterProgress (TreeCell finished) node_count
      source_node (target_node + 1) source_node target_node
      (Znth target_node (Znth source_node finished (@inhabitant (list Z) _)) 0)).
  {
    split; [exact Hread |].
    intros u v Hu Hv Hprefix.
    destruct PreH19 as [_ Hbound].
    destruct (Z.eq_dec u source_node) as [-> | Hrow];
      destruct (Z.eq_dec v target_node) as [-> | Hcolumn].
    - lia.
    - specialize (Hbound source_node v Hu Hv ltac:(lia)). lia.
    - specialize (Hbound u target_node Hu Hv ltac:(lia)). lia.
    - specialize (Hbound u v Hu Hv ltac:(lia)). lia.
  }
  split_pure_spatial.
  - cancel (IntArray2.full distances 300 300 finished).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_find_tree_core_entail_wit_3_2_split_goal_1 : find_tree_core_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct PreH19 as [Hattained Hbound].
  split; [exact Hattained |].
  intros u v Hu Hv Hprefix.
  destruct (Z.eq_dec u source_node) as [-> | Hrow];
    destruct (Z.eq_dec v target_node) as [-> | Hcolumn].
  - unfold TreeCell.
    destruct (Z_lt_ge_dec source_node (Zlength finished)) as [Hin | Hout].
    + rewrite (Znth_indep finished source_node nil (@inhabitant (list Z) _)) by lia.
      exact PreH1.
    + assert (Hempty : Znth source_node finished (@nil Z) = nil).
      { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hout. lia. }
      rewrite Hempty.
      assert (Hzero : Znth target_node (@nil Z) 0 = 0).
      { unfold Znth. destruct (Z.to_nat target_node); reflexivity. }
      rewrite Hzero. exact PreH17.
  - apply Hbound; lia.
  - apply Hbound; lia.
  - apply Hbound; lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_3_2 : find_tree_core_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_tree_core_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_find_tree_core_entail_wit_4_split_goal_1 : find_tree_core_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct PreH18 as [Hattained Hbound].
  split; [exact Hattained |].
  intros u v Hu Hv Hprefix. apply Hbound; lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_4 : find_tree_core_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_4_split_goal_1.

Qed.

Lemma proof_of_find_tree_core_entail_wit_5_split_goal_1 : find_tree_core_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold TreeCoreProgress, MaxMin.min_value_of_subset, MaxMin.min_object_of_subset.
  exists diameter_length.
  split; [split | reflexivity].
  - left. reflexivity.
  - intros ecc [Heq | (a & b & Ha & Hb & Hprefix & _)].
    + lia.
    + exfalso. lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_5_split_goal_2 : find_tree_core_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  unfold TreeDiameter, MaxMin.max_value_of_subset, MaxMin.max_object_of_subset.
  destruct PreH16 as [Hattained Hbound].
  exists (diameter_start, diameter_end).
  split; [split | exact Hattained].
  - change (0 <= diameter_start < node_count /\
        0 <= diameter_end < node_count).
    lia.
  - intros [u v] [Hu Hv].
    change (0 <= u < node_count) in Hu.
    change (0 <= v < node_count) in Hv.
    change (TreeCell finished u v <= TreeCell finished diameter_start diameter_end).
    rewrite Hattained. apply Hbound; lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_5_split_goal_3 : find_tree_core_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  symmetry. exact (proj1 PreH16).
Qed.

Lemma proof_of_find_tree_core_entail_wit_5 : find_tree_core_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_find_tree_core_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_find_tree_core_entail_wit_5_split_goal_3.

Qed.

Lemma proof_of_find_tree_core_entail_wit_6 : find_tree_core_entail_wit_6.
Proof.
  aggressive_pre_process; apply dump_spatial_left; first [assumption | lia].
Qed.

Lemma proof_of_find_tree_core_entail_wit_7_split_goal_1 : find_tree_core_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold TreeEccentricityProgress, MaxMin.max_value_of_subset, MaxMin.max_object_of_subset.
  exists 0; split; [split | reflexivity].
  - now left.
  - intros z [-> | (w & Hw & _)]; simpl; lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_7_split_goal_2 : find_tree_core_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hraw : forall r c, 0 <= r < node_count -> 0 <= c < node_count ->
      0 <= Znth c (Znth r finished (@inhabitant (list Z) _)) 0).
  { intros r c Hr Hc. apply (proj1 (PreH9 r c ltac:(lia))). }
  destruct (tree_chain_reads__eccentricity_scan finished node_count diameter_start
    start end_ diameter_end diameter_length (@inhabitant (list Z) _) PreH8
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hraw PreH20 PreH1) as [Hmiddle Hsum].
  unfold TreeSubpath. split; lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_7_split_goal_3 : find_tree_core_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (PreH9 start end_ ltac:(lia))).
Qed.

Lemma proof_of_find_tree_core_entail_wit_7_split_goal_4 : find_tree_core_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hraw : forall r c, 0 <= r < node_count -> 0 <= c < node_count ->
      0 <= Znth c (Znth r finished (@inhabitant (list Z) _)) 0).
  { intros r c Hr Hc. apply (proj1 (PreH9 r c ltac:(lia))). }
  destruct (tree_chain_reads__eccentricity_scan finished node_count diameter_start
    start end_ diameter_end diameter_length (@inhabitant (list Z) _) PreH8
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hraw PreH20 PreH1) as [Hmiddle Hsum].
  exact Hmiddle.
Qed.

Lemma proof_of_find_tree_core_entail_wit_7 : find_tree_core_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_find_tree_core_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_find_tree_core_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_find_tree_core_entail_wit_7_split_goal_4.

Qed.

Lemma proof_of_find_tree_core_entail_wit_8_1 : find_tree_core_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength distances 300 300 finished).
  Intros_p Hrows.
  assert (Hrow : Znth node finished (@inhabitant (list Z) _) = Znth node finished []).
  { apply Znth_indep. lia. }
  assert (Hab : TreeCell finished start end_ <= TreeCell finished start node + TreeCell finished node end_).
  { destruct PreH7 as (_ & _ & Htri & _). apply Htri; lia. }
  assert (Hsym : TreeCell finished start node = TreeCell finished node start).
  { destruct PreH7 as (Hmetric & _). exact (proj2 (Hmetric start node ltac:(lia) ltac:(lia))). }
  assert (Hnonneg : 0 <= TreeCell finished node start + TreeCell finished node end_ - length) by lia.
  assert (Hbound1 := PreH8 node start ltac:(lia)).
  assert (Hbound2 := PreH8 node end_ ltac:(lia)).
  assert (Hvalue :
      Z.quot (Znth start (Znth node finished (@inhabitant (list Z) _)) 0 +
        Znth end_ (Znth node finished (@inhabitant (list Z) _)) 0 - length) 2 =
      DistanceToTreePath (TreeCell finished) node start end_).
  { rewrite Hrow. rewrite Z.quot_div_nonneg.
    - unfold DistanceToTreePath, TreeCell in *. rewrite PreH26. reflexivity.
    - exact Hnonneg.
    - lia. }
  assert (Hlarger : eccentricity <= DistanceToTreePath (TreeCell finished) node start end_) by lia.
  pose proof (eccentricity_prefix_max__eccentricity_scan (TreeCell finished)
    start end_ node eccentricity ltac:(lia) PreH30) as Hmax.
  rewrite Z.max_r in Hmax by exact Hlarger.
  assert (Hupper :
      Z.quot (Znth start (Znth node finished (@inhabitant (list Z) _)) 0 +
        Znth end_ (Znth node finished (@inhabitant (list Z) _)) 0 - length) 2 <= 1000000).
  { rewrite Hrow. rewrite Z.quot_div_nonneg by (exact Hnonneg || lia).
    apply Z.div_le_upper_bound; [lia | rewrite Hrow in Hbound1, Hbound2; lia]. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Hvalue. exact Hmax.
Qed.

Lemma proof_of_find_tree_core_entail_wit_8_2_split_goal_1 : find_tree_core_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (tree_cell_le_symbolic_read__eccentricity_scan finished node start
    (@inhabitant (list Z) _) ltac:(lia) ltac:(lia) (proj1 (PreH8 node start ltac:(lia)))) as Hstart.
  pose proof (tree_cell_le_symbolic_read__eccentricity_scan finished node end_
    (@inhabitant (list Z) _) ltac:(lia) ltac:(lia) (proj1 (PreH8 node end_ ltac:(lia)))) as Hend.
  assert (Hab : TreeCell finished start end_ <= TreeCell finished start node + TreeCell finished node end_).
  { destruct PreH7 as (_ & _ & Htri & _). apply Htri; lia. }
  assert (Hsym : TreeCell finished start node = TreeCell finished node start).
  { destruct PreH7 as (Hmetric & _). exact (proj2 (Hmetric start node ltac:(lia) ltac:(lia))). }
  rewrite Z.quot_div_nonneg in PreH1 by lia.
  assert (Hsmall : DistanceToTreePath (TreeCell finished) node start end_ <= eccentricity).
  { unfold DistanceToTreePath. apply Z.le_trans with
      ((Znth start (Znth node finished (@inhabitant (list Z) _)) 0 +
        Znth end_ (Znth node finished (@inhabitant (list Z) _)) 0 - length) / 2).
    - apply Z.div_le_mono; lia.
    - exact PreH1. }
  pose proof (eccentricity_prefix_max__eccentricity_scan (TreeCell finished)
    start end_ node eccentricity ltac:(lia) PreH30) as Hmax.
  rewrite Z.max_l in Hmax by exact Hsmall. exact Hmax.
Qed.

Lemma proof_of_find_tree_core_entail_wit_8_2 : find_tree_core_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_tree_core_entail_wit_8_2_split_goal_1.
Qed.

Lemma proof_of_find_tree_core_entail_wit_9_1_split_goal_1 : find_tree_core_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  replace node with node_count in PreH30 by lia.
  eapply (core_prefix_min_step__candidate_minimum _ _ _ _ _ _ _ _ best eccentricity);
    try eassumption; try lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_9_1 : find_tree_core_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_9_1_split_goal_1.

Qed.

Lemma proof_of_find_tree_core_entail_wit_9_2_split_goal_1 : find_tree_core_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  replace node with node_count in PreH30 by lia.
  eapply (core_prefix_min_step__candidate_minimum _ _ _ _ _ _ _ _ best eccentricity);
    try eassumption; try lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_9_2 : find_tree_core_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_9_2_split_goal_1.

Qed.

Lemma proof_of_find_tree_core_entail_wit_9_3_split_goal_1 : find_tree_core_entail_wit_9_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  eapply core_prefix_skip_step__candidate_minimum; [exact PreH23 |].
  intros z Hp Hmax.
  destruct (Z_le_gt_dec node_count (Zlength finished)) as [Hshape | Hshort].
  - rewrite (Znth_indep finished start (@inhabitant (list Z) _) nil) in PreH1 by lia.
    unfold TreeSubpath, TreeCell in Hp.
    lia.
  - eapply (zero_metric_core_lower__candidate_minimum finished node_count diameter_start diameter_end diameter_length best start end_ z);
      eassumption || lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_9_3 : find_tree_core_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_tree_core_entail_wit_9_3_split_goal_1.
Qed.

Lemma proof_of_find_tree_core_entail_wit_9_4_split_goal_1 : find_tree_core_entail_wit_9_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  eapply core_prefix_skip_step__candidate_minimum; [exact PreH24 |].
  intros z Hp Hmax.
  destruct (Z_le_gt_dec node_count (Zlength finished)) as [Hshape | Hshort].
  - rewrite (Znth_indep finished diameter_start (@inhabitant (list Z) _) nil) in PreH1 by lia.
    rewrite (Znth_indep finished start (@inhabitant (list Z) _) nil) in PreH1 by lia.
    rewrite (Znth_indep finished end_ (@inhabitant (list Z) _) nil) in PreH1 by lia.
    unfold TreeSubpath, TreeCell in Hp.
    lia.
  - eapply (zero_metric_core_lower__candidate_minimum finished node_count diameter_start diameter_end diameter_length best start end_ z);
      eassumption || lia.
Qed.

Lemma proof_of_find_tree_core_entail_wit_9_4 : find_tree_core_entail_wit_9_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_tree_core_entail_wit_9_4_split_goal_1.
Qed.

Lemma proof_of_find_tree_core_entail_wit_10_split_goal_1 : find_tree_core_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  replace end_ with node_count in PreH22 by lia.
  apply core_prefix_row_step__candidate_minimum; exact PreH22.
Qed.

Lemma proof_of_find_tree_core_entail_wit_10 : find_tree_core_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_find_tree_core_entail_wit_10_split_goal_1.

Qed.

Lemma proof_of_find_tree_core_return_wit_1_split_goal_1 : find_tree_core_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst diameter_length.
  replace start with node_count in PreH20 by lia.
  apply (completed_tree_core__diameter_projection node_count (TreeCell finished)
    length_limit diameter_start diameter_end best).
  - lia.
  - lia.
  - exact PreH6.
  - lia.
  - lia.
  - exact PreH17.
  - exact PreH20.
Qed.

Lemma proof_of_find_tree_core_return_wit_1 : find_tree_core_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_tree_core_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_minimum_tree_core_eccentricity_return_wit_1_split_goal_1 : minimum_tree_core_eccentricity_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinimumTreeCoreEccentricity.
  exists (TreeCell finished), routes.
  split; [exact PreH2 | split; assumption].
Qed.

Lemma proof_of_minimum_tree_core_eccentricity_return_wit_1 : minimum_tree_core_eccentricity_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_minimum_tree_core_eccentricity_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_minimum_tree_core_eccentricity_partial_solve_wit_1_pure : minimum_tree_core_eccentricity_partial_solve_wit_1_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists metric interior.
  destruct PreH5 as (Hedge1 & Hedge2 & Hedge3 & Hedge4 & Hedge5).
  destruct PreH6 as (Hmetric1 & Hmetric2 & Hmetric3 & Hmetric4 & Hmetric5).
  repeat apply _derivable1_andp_intros.
  all: apply dump_spatial_left; assumption.
Qed.

