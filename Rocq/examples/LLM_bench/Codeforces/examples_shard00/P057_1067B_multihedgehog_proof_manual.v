From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P057_1067B_multihedgehog_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P057_1067B_multihedgehog_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P057_1067B_multihedgehog_lib.
Local Open Scope sac.

Lemma proof_of_bfs_safety_wit_18_split_goal_1 : bfs_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : BFSAdjState _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [Hqueue [Hprocessed [Hvertex Hrest]]] end.
  unfold BFSQueueState in Hqueue.
  destruct Hqueue as [Hparlen [Hdistlen [Hproc [Hqlen [Hnodup [Hsrc [Hsrcbounds [Hfar [Hpar [Hqueued [Hmember [Hmax [Hclosed Hdist]]]]]]]]]]]]].
  pose proof (Hqueued (l - 1) ltac:(lia)) as [Hv Hnonneg].
  rewrite <- Hvertex in Hnonneg.
  pose proof (Hdist v ltac:(lia) Hnonneg) as Hdistance.
  match goal with H : GraphPre _ _ |- _ =>
    pose proof (proj1 H) as Htree end.
  pose proof (graph_distance_bounds__bounds_safety nv edges
    (src + 1) (v + 1) (Znth v dist_data (-1)) Htree ltac:(lia) Hdistance) as Hbounds.
  rewrite (Znth_indep dist_data v 0 (-1)) by lia.
  lia.
Qed.

Lemma proof_of_bfs_safety_wit_18_split_goal_2 : bfs_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : BFSAdjState _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as [Hqueue [Hprocessed [Hvertex Hrest]]] end.
  unfold BFSQueueState in Hqueue.
  destruct Hqueue as [Hparlen [Hdistlen [Hproc [Hqlen [Hnodup [Hsrc [Hsrcbounds [Hfar [Hpar [Hqueued [Hmember [Hmax [Hclosed Hdist]]]]]]]]]]]]].
  pose proof (Hqueued (l - 1) ltac:(lia)) as [Hv Hnonneg].
  rewrite <- Hvertex in Hnonneg.
  pose proof (Hdist v ltac:(lia) Hnonneg) as Hdistance.
  match goal with H : GraphPre _ _ |- _ =>
    pose proof (proj1 H) as Htree end.
  pose proof (graph_distance_bounds__bounds_safety nv edges
    (src + 1) (v + 1) (Znth v dist_data (-1)) Htree ltac:(lia) Hdistance) as Hbounds.
  rewrite (Znth_indep dist_data v 0 (-1)) by lia.
  lia.
Qed.

Lemma proof_of_bfs_safety_wit_18 : bfs_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_bfs_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_bfs_entail_wit_1 : bfs_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall x lo hi,
    IntArray.seg_shape x lo hi |--
      EX data : list Z,
        “ Zlength data = hi - lo ” && IntArray.seg x lo hi data).
  {
    intros x lo hi.
    unfold IntArray.seg_shape, IntArray.seg.
    set (len := Z.to_nat (hi - lo)).
    assert (Hlen : len = Z.to_nat (hi - lo)) by reflexivity.
    clearbody len.
    revert lo hi Hlen.
    induction len as [|len IH]; intros lo hi Hlen; simpl.
    - Exists (@nil Z).
      Intros.
      subst hi.
      replace (lo - lo) with 0 by lia.
      rewrite Zlength_nil.
      andp_cancel.
      simpl store_array_rec.
      andp_cancel.
    - Intros a.
      assert (Htail : len = Z.to_nat (hi - (lo + 1))).
      {
        replace (Z.to_nat (hi - lo)) with
          (S (Z.to_nat (hi - (lo + 1)))) in Hlen by lia.
        inversion Hlen.
        reflexivity.
      }
      sep_apply (IH (lo + 1) hi Htail).
      Intros data.
      Exists (a :: data).
      simpl.
      LLM_pre_process ltac:(lia || int_auto).
      replace (Zlength (a :: data)) with (hi - lo) by
        (rewrite Zlength_cons; lia).
      andp_cancel.
  }
  sep_apply IntArray.full_shape_to_seg_shape.
  sep_apply Hshape.
  Intros parent_data.
  sep_apply IntArray.seg_to_full.
  sep_apply IntArray.full_shape_to_seg_shape.
  sep_apply Hshape.
  Intros dist_data.
  sep_apply IntArray.seg_to_full.
  sep_apply IntArray.seg_single.
  Exists parent_data dist_data.
  LLM_pre_process ltac:(lia || int_auto).
  replace (dist + 0 * sizeof (INT)) with dist by lia.
  replace (parent + 0 * sizeof (INT)) with parent by lia.
  replace (nv - 0) with nv in H, H0 |- * by lia.
  replace (0 + 1) with 1 by lia.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_bfs_entail_wit_2_split_goal_1 : bfs_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec j i) as [Heq | Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH15. lia.
Qed.

Lemma proof_of_bfs_entail_wit_2_split_goal_2 : bfs_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec j i) as [Heq | Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH14. lia.
Qed.

Lemma proof_of_bfs_entail_wit_2_split_goal_3 : bfs_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__bfs_neighbor_step.
  exact PreH13.
Qed.

Lemma proof_of_bfs_entail_wit_2_split_goal_4 : bfs_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__bfs_neighbor_step.
  exact PreH12.
Qed.



Lemma proof_of_bfs_entail_wit_2 : bfs_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_bfs_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_bfs_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_bfs_entail_wit_3_split_goal_1 : bfs_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = nv) as Hi by lia.
  subst i.
  unfold BFSQueueState.
  split; [exact PreH12 |].
  split.
  - rewrite Zlength_replace_Znth__bfs_neighbor_step. exact PreH13.
  - split; [rewrite Zlength_cons, Zlength_nil; lia |].
    split; [rewrite Zlength_cons, Zlength_nil; lia |].
    split.
    + constructor; [simpl; tauto | constructor].
    + split; [rewrite Znth0_cons; reflexivity |].
      split; [lia |].
      split; [lia |].
      split.
      * unfold BFSParentState.
        split.
        -- rewrite <- (Znth_indep parent_data src 0 (-1)) by
             (rewrite PreH12; lia).
           apply PreH14. lia.
        -- intros vertex Hvertex Hnot_source Hseen.
           rewrite Znth_replace_Znth_Diff in Hseen by
             (try rewrite PreH13; lia).
           rewrite <- (Znth_indep dist_data vertex 0 (-1)) in Hseen by
             (rewrite PreH13; lia).
           rewrite PreH15 in Hseen by lia.
           lia.
      * split.
        -- intros qindex Hqindex.
           assert (qindex = 0) by
             (rewrite Zlength_cons, Zlength_nil in Hqindex; lia).
           subst qindex. rewrite Znth0_cons. split; [lia |].
           rewrite Znth_replace_Znth_Same by
             (rewrite PreH13; lia).
           lia.
        -- split.
           ++ intros vertex Hvertex.
              split.
              ** intros Hin.
                 simpl in Hin.
                 destruct Hin as [Heq | Hfalse]; [subst vertex | contradiction].
                 rewrite Znth_replace_Znth_Same by
                   (rewrite PreH13; lia).
                 lia.
              ** intros Hseen.
                 destruct (Z.eq_dec vertex src) as [Heq | Hneq].
                 --- subst vertex. simpl. auto.
                 --- rewrite Znth_replace_Znth_Diff in Hseen by
                       (try rewrite PreH13; lia).
                     rewrite <- (Znth_indep dist_data vertex 0 (-1)) in Hseen by
                       (rewrite PreH13; lia).
                     rewrite PreH15 in Hseen by lia.
                     lia.
           ++ split.
              ** intros qindex Hqindex. lia.
              ** split.
                 --- intros qindex neighbor Hqindex. lia.
                 --- intros vertex Hvertex Hseen.
                     assert (vertex = src) as Heq.
                     {
                       destruct (Z.eq_dec vertex src) as [Heq | Hneq];
                         [exact Heq |].
                       rewrite Znth_replace_Znth_Diff in Hseen by
                         (try rewrite PreH13; lia).
                       rewrite <- (Znth_indep dist_data vertex 0 (-1)) in Hseen by
                         (rewrite PreH13; lia).
                       rewrite PreH15 in Hseen by lia.
                       lia.
                     }
                     subst vertex.
                     rewrite Znth_replace_Znth_Same by
                       (rewrite PreH13; lia).
                     apply graph_distance_zero_refl__bfs_initialization.
Qed.

Lemma proof_of_bfs_entail_wit_3_split_goal_2 : bfs_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (qindex = 0) by lia.
  subst qindex.
  rewrite Znth0_cons, PreH12.
  lia.
Qed.

Lemma proof_of_bfs_entail_wit_3_split_goal_3 : bfs_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_bfs_entail_wit_3 : bfs_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_bfs_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_bfs_entail_wit_4_1_split_goal_1 : bfs_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  eapply bfs_adj_entry__bfs_queue_entry with (old_farthest := far).
  - exact PreH5.
  - exact PreH6.
  - exact PreH14.
  - rewrite <- PreH9. exact PreH2.
  - apply PreH13. lia.
  - lia.
  - intros qindex Hqindex.
    unfold BFSQueueState in PreH14.
    destruct PreH14 as
      [_ [Hdistances [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hprior _]]]]]]]]]]]].
    specialize (Hprior qindex Hqindex).
    rewrite <- (Znth_indep dist_data (Znth l queue_data 0) (-1) 0)
      in PreH1 by (rewrite Hdistances; apply PreH13; lia).
    rewrite <- (Znth_indep dist_data far (-1) 0)
      in PreH1 by (rewrite Hdistances; lia).
    lia.
Qed.

Lemma proof_of_bfs_entail_wit_4_1_split_goal_2 : bfs_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  match goal with
  | H : _ /\ _ |- _ => destruct H as [Hhead Hnegative]
  end.
  pose proof (unseen_head_implies_queue_not_full__bfs_queue_entry
    nv edges src l far queue_data parent_data
    dist_data head_data to_data next_data
    PreH6 PreH14 ltac:(rewrite <- PreH9; exact PreH2)
    Hhead Hnegative) as Hnotfull.
  rewrite <- PreH9 in Hnotfull.
  exact Hnotfull.
Qed.

Lemma proof_of_bfs_entail_wit_4_1_split_goal_3 : bfs_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof (adjacency_head_facts__bfs_queue_entry
    nv edges head_data to_data
    next_data (Znth l queue_data 0) PreH6
    ltac:(apply PreH13; lia)) as [_ Hfacts].
  specialize (Hfacts H).
  destruct Hfacts as [Hto [Hnext_lo Hnext_hi]].
  exact (conj (conj Hto Hnext_lo) Hnext_hi).
Qed.

Lemma proof_of_bfs_entail_wit_4_1_split_goal_4 : bfs_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof (adjacency_head_facts__bfs_queue_entry
    nv edges head_data to_data
    next_data (Znth l queue_data 0) PreH6
    ltac:(apply PreH13; lia)) as [Hbounds _].
  lia.
Qed.

Lemma proof_of_bfs_entail_wit_4_1_split_goal_5 : bfs_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof (adjacency_head_facts__bfs_queue_entry
    nv edges head_data to_data
    next_data (Znth l queue_data 0) PreH6
    ltac:(apply PreH13; lia)) as [Hbounds _].
  lia.
Qed.

Lemma proof_of_bfs_entail_wit_4_1 : bfs_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_bfs_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_bfs_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_bfs_entail_wit_4_1_split_goal_5.
Qed.

Lemma proof_of_bfs_entail_wit_4_2_split_goal_1 : bfs_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof PreH14 as Hqueue_facts.
  unfold BFSQueueState in Hqueue_facts.
  destruct Hqueue_facts as [_ [Hdistances _]].
  rewrite <- (Znth_indep dist_data (Znth l queue_data 0) (-1) 0)
    in PreH1 by (rewrite Hdistances; apply PreH13; lia).
  rewrite <- (Znth_indep dist_data far (-1) 0)
    in PreH1 by (rewrite Hdistances; lia).
  eapply bfs_adj_entry__bfs_queue_entry with (old_farthest := far).
  - exact PreH5.
  - exact PreH6.
  - exact PreH14.
  - rewrite <- PreH9. exact PreH2.
  - exact (conj PreH11 PreH12).
  - exact PreH1.
  - unfold BFSQueueState in PreH14.
    destruct PreH14 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hprior _]]]]]]]]]]]].
    exact Hprior.
Qed.

Lemma proof_of_bfs_entail_wit_4_2_split_goal_2 : bfs_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  match goal with
  | H : _ /\ _ |- _ => destruct H as [Hhead Hnegative]
  end.
  pose proof (unseen_head_implies_queue_not_full__bfs_queue_entry
    nv edges src l far queue_data parent_data
    dist_data head_data to_data next_data
    PreH6 PreH14 ltac:(rewrite <- PreH9; exact PreH2)
    Hhead Hnegative) as Hnotfull.
  rewrite <- PreH9 in Hnotfull.
  exact Hnotfull.
Qed.

Lemma proof_of_bfs_entail_wit_4_2_split_goal_3 : bfs_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof (adjacency_head_facts__bfs_queue_entry
    nv edges head_data to_data
    next_data (Znth l queue_data 0) PreH6
    ltac:(apply PreH13; lia)) as [_ Hfacts].
  specialize (Hfacts H).
  destruct Hfacts as [Hto [Hnext_lo Hnext_hi]].
  exact (conj (conj Hto Hnext_lo) Hnext_hi).
Qed.

Lemma proof_of_bfs_entail_wit_4_2_split_goal_4 : bfs_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof (adjacency_head_facts__bfs_queue_entry
    nv edges head_data to_data
    next_data (Znth l queue_data 0) PreH6
    ltac:(apply PreH13; lia)) as [Hbounds _].
  lia.
Qed.

Lemma proof_of_bfs_entail_wit_4_2_split_goal_5 : bfs_entail_wit_4_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (l - 0) with l in * by lia.
  pose proof (adjacency_head_facts__bfs_queue_entry
    nv edges head_data to_data
    next_data (Znth l queue_data 0) PreH6
    ltac:(apply PreH13; lia)) as [Hbounds _].
  lia.
Qed.

Lemma proof_of_bfs_entail_wit_4_2 : bfs_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_bfs_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_bfs_entail_wit_4_2_split_goal_4.
  - Goal_apply proof_of_bfs_entail_wit_4_2_split_goal_5.
Qed.

Lemma proof_of_bfs_entail_wit_5_1_split_goal_1 : bfs_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  destruct PreH5 as [Htree _].
  eapply bfs_adj_undiscovered_advance__bfs_neighbor_step;
    [exact Htree | exact PreH6 | exact PreH19 | exact PreH2 |
     exact PreH1 | rewrite <- PreH9; apply PreH18; split; assumption].
Qed.

Lemma proof_of_bfs_entail_wit_5_1_split_goal_2 : bfs_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(intros).
  match goal with
  | Hcond : Znth e next_data 0 <> -1 /\ _ |- _ =>
      destruct Hcond as [Hnext_not_minus Hnext_negative]
  end.
  destruct PreH5 as [Htree _].
  assert (Hnew :
      BFSAdjState nv edges src l far
        (queue_data ++ (Znth e to_data 0 :: nil))
        (replace_Znth (Znth e to_data 0) v parent_data)
        (replace_Znth (Znth e to_data 0)
          (Znth v dist_data 0 + 1) dist_data)
        head_data to_data next_data v
        (Znth e next_data 0)).
  { eapply bfs_adj_undiscovered_advance__bfs_neighbor_step;
      [exact Htree | exact PreH6 | exact PreH19 | exact PreH2 |
       exact PreH1 | rewrite <- PreH9; apply PreH18; split; assumption]. }
  unfold BFSAdjState in Hnew.
  destruct Hnew as [Hqueue_new _].
  pose proof PreH6 as Hmodel.
  destruct Hmodel as
    [_ [_ [Hnextlen [_ [_ [Hslot_info _]]]]]].
  destruct (PreH17 PreH2) as [[Hcurrent_target Hnext_lower] Hnext_upper].
  pose proof (Hslot_info (Znth e next_data 0) ltac:(lia))
    as [Hnext_target _].
  pose proof (bfs_queue_missing_length__bfs_neighbor_step
    _ _ _ _ _ _ _ _ _ Hqueue_new Hnext_target Hnext_negative) as Hlen.
  rewrite Zlength_app, Zlength_cons, Zlength_nil, <- PreH9 in Hlen.
  exact Hlen.
Qed.

Lemma proof_of_bfs_entail_wit_5_1_split_goal_3 : bfs_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(intros).
  match goal with
  | Hcond : Znth e next_data 0 <> -1 |- _ =>
      rename Hcond into Hnext_not_minus
  end.
  pose proof PreH6 as Hmodel.
  destruct Hmodel as
    [_ [_ [Hnextlen [_ [_ [Hslot_info _]]]]]].
  destruct (PreH17 PreH2) as [[Hcurrent_target Hnext_lower] Hnext_upper].
  pose proof (Hslot_info (Znth e next_data 0) ltac:(lia))
    as [Hnext_target Hnext_cases].
  assert (Hdefault :
      Znth (Znth e next_data 0) next_data (-1) =
      Znth (Znth e next_data 0) next_data 0).
  { apply Znth_indep. rewrite Hnextlen. lia. }
  rewrite Hdefault in Hnext_cases.
  destruct Hnext_cases; repeat split; lia.
Qed.

Lemma proof_of_bfs_entail_wit_5_1_split_goal_4 : bfs_entail_wit_5_1_split_goal_4.
Proof. LLM_pre_process ltac:(intros; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia). Qed.

Lemma proof_of_bfs_entail_wit_5_1 : bfs_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_bfs_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_bfs_entail_wit_5_1_split_goal_4.
Qed.

Lemma proof_of_bfs_entail_wit_5_2_split_goal_1 : bfs_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  destruct PreH5 as [Htree _].
  eapply bfs_adj_existing_advance__bfs_neighbor_step;
    [exact Htree | exact PreH6 | exact PreH19 | exact PreH2 | lia].
Qed.

Lemma proof_of_bfs_entail_wit_5_2_split_goal_2 : bfs_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(intros).
  match goal with
  | Hcond : Znth e next_data 0 <> -1 /\ _ |- _ =>
      destruct Hcond as [Hnext_not_minus Hnext_negative]
  end.
  unfold BFSAdjState in PreH19.
  destruct PreH19 as [Hqueue _].
  pose proof PreH6 as Hmodel.
  destruct Hmodel as
    [_ [_ [Hnextlen [_ [_ [Hslot_info _]]]]]].
  destruct (PreH17 PreH2) as [[Hcurrent_target Hnext_lower] Hnext_upper].
  pose proof (Hslot_info (Znth e next_data 0) ltac:(lia))
    as [Hnext_target _].
  pose proof (bfs_queue_missing_length__bfs_neighbor_step
    _ _ _ _ _ _ _ _ _ Hqueue Hnext_target Hnext_negative) as Hlen.
  rewrite <- PreH9 in Hlen. exact Hlen.
Qed.

Lemma proof_of_bfs_entail_wit_5_2_split_goal_3 : bfs_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(intros).
  match goal with
  | Hcond : Znth e next_data 0 <> -1 |- _ =>
      rename Hcond into Hnext_not_minus
  end.
  pose proof PreH6 as Hmodel.
  destruct Hmodel as
    [_ [_ [Hnextlen [_ [_ [Hslot_info _]]]]]].
  destruct (PreH17 PreH2) as [[Hcurrent_target Hnext_lower] Hnext_upper].
  pose proof (Hslot_info (Znth e next_data 0) ltac:(lia))
    as [Hnext_target Hnext_cases].
  assert (Hdefault :
      Znth (Znth e next_data 0) next_data (-1) =
      Znth (Znth e next_data 0) next_data 0).
  { apply Znth_indep. rewrite Hnextlen. lia. }
  rewrite Hdefault in Hnext_cases.
  destruct Hnext_cases; repeat split; lia.
Qed.

Lemma proof_of_bfs_entail_wit_5_2 : bfs_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_bfs_entail_wit_5_2_split_goal_3.
Qed.

Lemma proof_of_bfs_entail_wit_6_split_goal_1 : bfs_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  subst e.
  eapply bfs_adj_close__bfs_neighbor_step; exact PreH18.
Qed.

Lemma proof_of_bfs_entail_wit_6_split_goal_2 : bfs_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(intros).
  subst e.
  unfold BFSAdjState in PreH18.
  destruct PreH18 as [Hq _].
  unfold BFSQueueState in Hq.
  destruct Hq as [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hentries _]]]]]]]]]].
  match goal with
  | Hidx : 0 <= qindex /\ qindex < r |- _ =>
      apply Hentries; rewrite <- PreH8; exact Hidx
  end.
Qed.

Lemma proof_of_bfs_entail_wit_6 : bfs_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bfs_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_bfs_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_bfs_entail_wit_7 : bfs_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (bfs_queue_complete_result__bfs_final_result nv edges
    src l far queue_data parent_data dist_data PreH4 PreH13
    ltac:(lia)) as [Hlen Hresult].
  assert (Hr : r = nv) by lia.
  assert (Hl : l = nv) by lia.
  rewrite Hr, Hl.
  Exists queue_data parent_data dist_data.
  split_pure_spatial.
  - rewrite (IntArray.undef_seg_empty q nv).
    sep_apply_l_atomic (IntArray.seg_to_full q 0 nv queue_data).
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_1 : solver_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : Pre _ _ _ |- _ =>
    pose proof (proj1 (proj2 H)) as Htree end.
  pose proof (proj1 (proj2 Htree)) as Hedgeslen.
  match goal with H : forall j : Z, 0 <= j /\ j < nv - 1 -> _ |- _ =>
    pose proof (H i ltac:(lia)) as Hend end.
  destruct Hend as [[[[Hu Hvl] Hvr] Hueq] Hveq].
  match goal with H : DegreePrefix _ _ _ _ |- _ =>
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i eu_data 0) H ltac:(lia) Hu) as Hub;
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i ev_data 0) H ltac:(lia) ltac:(lia)) as Hvb end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_2 : solver_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : Pre _ _ _ |- _ =>
    pose proof (proj1 (proj2 H)) as Htree end.
  pose proof (proj1 (proj2 Htree)) as Hedgeslen.
  match goal with H : forall j : Z, 0 <= j /\ j < nv - 1 -> _ |- _ =>
    pose proof (H i ltac:(lia)) as Hend end.
  destruct Hend as [[[[Hu Hvl] Hvr] Hueq] Hveq].
  match goal with H : DegreePrefix _ _ _ _ |- _ =>
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i eu_data 0) H ltac:(lia) Hu) as Hub;
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i ev_data 0) H ltac:(lia) ltac:(lia)) as Hvb end.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_1 : solver_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : Pre _ _ _ |- _ =>
    pose proof (proj1 (proj2 H)) as Htree end.
  pose proof (proj1 (proj2 Htree)) as Hedgeslen.
  match goal with H : forall j : Z, 0 <= j /\ j < nv - 1 -> _ |- _ =>
    pose proof (H i ltac:(lia)) as Hend end.
  destruct Hend as [[[[Hu Hvl] Hvr] Hueq] Hveq].
  match goal with H : DegreePrefix _ _ _ _ |- _ =>
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i eu_data 0) H ltac:(lia) Hu) as Hub;
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i ev_data 0) H ltac:(lia) ltac:(lia)) as Hvb end.
  destruct (Z.eq_dec (Znth i eu_data 0) (Znth i ev_data 0)) as [Heq | Hneq].
  - rewrite Heq. rewrite Znth_replace_Znth_Same by lia.
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    lia.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_2 : solver_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : Pre _ _ _ |- _ =>
    pose proof (proj1 (proj2 H)) as Htree end.
  pose proof (proj1 (proj2 Htree)) as Hedgeslen.
  match goal with H : forall j : Z, 0 <= j /\ j < nv - 1 -> _ |- _ =>
    pose proof (H i ltac:(lia)) as Hend end.
  destruct Hend as [[[[Hu Hvl] Hvr] Hueq] Hveq].
  match goal with H : DegreePrefix _ _ _ _ |- _ =>
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i eu_data 0) H ltac:(lia) Hu) as Hub;
    pose proof (degree_prefix_bounds__bounds_safety nv edges i degree_data
      (Znth i ev_data 0) H ltac:(lia) ltac:(lia)) as Hvb end.
  destruct (Z.eq_dec (Znth i eu_data 0) (Znth i ev_data 0)) as [Heq | Hneq].
  - rewrite Heq. rewrite Znth_replace_Znth_Same by lia.
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    lia.
Qed.

Lemma proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. intros j Hj.
  specialize (PreH10 j ltac:(lia)).
  specialize (PreH15 j ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_4 : solver_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. unfold Pre in *. tauto.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite PreH9; cancel.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z_lt_ge_dec q i).
  - rewrite app_Znth1 by lia. apply PreH11. lia.
  - assert (q = i) by lia. subst q.
    rewrite app_Znth2 by lia. rewrite PreH10, Z.sub_diag, Znth0_cons. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GraphPre in PreH7. destruct PreH7 as [Htree _].
  unfold TreeInput in Htree. destruct Htree as [_ [_ [_ [Hfresh _]]]].
  auto.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  unfold DegreePrefix, repeat_Z. split.
  - rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity.
  - intros vertex Hvertex. rewrite Znth_repeat. unfold Degree.
    unfold sublist. simpl. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AdjacencyBuildState.
  split; [pose proof (Zlength_nonneg edges); lia |].
  split; [lia |].
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - intros u Hu. left.
    rewrite (Znth_indep head_init u (-1) 0) by lia.
    apply PreH11. lia.
  - split.
    + intros slot Hslot. lia.
    + split.
      * intros u v Hu Hv. split.
        -- simpl. tauto.
        -- intros [slot [[Hvertex [Hslot Hreach]] Hvalue]].
           change (0 <= slot < 0) in Hslot. lia.
      * intros u slot1 slot2 [_ [Hslot _]].
        change (0 <= slot1 < 0) in Hslot. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_4 : solver_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  unfold repeat_Z. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_5 : solver_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_6 : solver_entail_wit_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.













Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH17 i ltac:(lia)).
  destruct PreH17 as [[[[[Hu0 Hun] Hv0] Hvn] Heu] Hev].
  pose proof PreH6 as Hpre.
  unfold Pre in Hpre. destruct Hpre as [_ Hgraph].
  unfold GraphPre in Hgraph. destruct Hgraph as [Htree _].
  unfold TreeInput in Htree. destruct Htree as [_ [Hedges _]].
  assert (Hindex : 0 <= i < Zlength edges) by lia.
  assert (Hedge_i : Znth i edges inhabitant =
      (Znth i eu_data 0 + 1, Znth i ev_data 0 + 1)).
  { destruct (Znth i edges inhabitant) as [a b] eqn:Hedge.
    simpl in Heu, Hev. f_equal; lia. }
  pose proof (PreH16 i) as Hfresh.
  unfold CurrentEdgeFresh in Hfresh. specialize (Hfresh Hindex).
  replace (Znth i edges (0, 0)) with
      (Znth i edges inhabitant) in Hfresh.
  2:{ apply Znth_indep. exact Hindex. }
  rewrite Hedge_i in Hfresh. simpl in Hfresh.
  destruct Hfresh as [Huv _].
  apply (degree_prefix_extend__solver_build_step
    nv edges i degree_data (Znth i eu_data 0) (Znth i ev_data 0)
    inhabitant); try assumption; lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH17 i ltac:(lia)).
  destruct PreH17 as [[[[[Hu0 Hun] Hv0] Hvn] Heu] Hev].
  pose proof PreH6 as Hpre.
  unfold Pre in Hpre. destruct Hpre as [_ Hgraph].
  unfold GraphPre in Hgraph. destruct Hgraph as [Htree _].
  unfold TreeInput in Htree. destruct Htree as [_ [Hedges _]].
  assert (Hindex : 0 <= i < Zlength edges) by lia.
  repeat rewrite <- app_assoc.
  change (AdjacencyBuildState nv edges (i + 1)
    (replace_Znth (Znth i ev_data 0) (2 * i + 1)
      (replace_Znth (Znth i eu_data 0) (2 * i) head_data))
    (to_done ++ Znth i ev_data 0 :: Znth i eu_data 0 :: nil)
    (next_done ++ Znth (Znth i eu_data 0) head_data 0 ::
      Znth (Znth i ev_data 0)
        (replace_Znth (Znth i eu_data 0) (2 * i) head_data) 0 :: nil)).
  rewrite (Znth_indep head_data (Znth i eu_data 0) 0 (-1)) by lia.
  rewrite (Znth_indep
    (replace_Znth (Znth i eu_data 0) (2 * i) head_data)
    (Znth i ev_data 0) 0 (-1)) by
    (rewrite Zlength_replace_Znth__solver_build_step; lia).
  assert (Hedge_i : Znth i edges inhabitant =
      (Znth i eu_data 0 + 1, Znth i ev_data 0 + 1)).
  { destruct (Znth i edges inhabitant) as [a b] eqn:Hedge.
    simpl in Heu, Hev. f_equal; lia. }
  apply (adjacency_build_extend__solver_build_step
    nv edges i head_data to_done next_done
    (Znth i eu_data 0) (Znth i ev_data 0) inhabitant);
    try assumption; try lia.
  exact (PreH16 i).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth__solver_build_step.
  exact PreH13.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_4 : solver_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_app. repeat rewrite Zlength_cons.
  rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_5 : solver_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_app. repeat rewrite Zlength_cons.
  rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_6 : solver_entail_wit_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth__solver_build_step.
  exact PreH10.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (nv - 1) with i by lia.
  exact PreH15.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply adjacency_build_complete__solver_build_finish.
  - unfold Pre, GraphPre, TreeInput in PreH6. tauto.
  - replace (nv - 1) with i by lia. exact PreH14.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_3 : solver_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj2 PreH6).
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists parent_data dist_data head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - sep_apply_l_atomic
      (IntArray.full_to_full_shape retval nv parent_data).
    sep_apply_l_atomic
      (IntArray.full_to_full_shape retval_2 nv dist_data).
    repeat cancel.
  - split_pures;
      dump_pre_spatial;
      try reflexivity;
      assumption.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BFSResult in PreH1.
  destruct PreH1 as [_ [Hbounds _]].
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_2 : solver_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BFSResult in PreH1.
  destruct PreH1 as [_ [Hbounds _]].
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_3 : solver_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BFSResult in PreH2.
  destruct PreH2 as [_ [Hbounds _]].
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_4 : solver_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BFSResult in PreH2.
  destruct PreH2 as [_ [Hbounds _]].
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_8_1_split_goal_1 : solver_entail_wit_8_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AncestorAfter.
  exists (b :: nil).
  simpl.
  repeat split; try reflexivity; try lia.
Qed.

Lemma proof_of_solver_entail_wit_8_1_split_goal_2 : solver_entail_wit_8_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DiameterDecision.
  left.
  split; [reflexivity | exact PreH1].
Qed.

Lemma proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_8_2_split_goal_1 : solver_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AncestorAfter.
  exists (b :: nil).
  simpl.
  repeat split; try reflexivity; try lia.
Qed.

Lemma proof_of_solver_entail_wit_8_2_split_goal_2 : solver_entail_wit_8_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DiameterDecision.
  right.
  split; [reflexivity | exact PreH1].
Qed.

Lemma proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH4 as Hresult.
  unfold BFSResult in Hresult.
  destruct Hresult as [Hdata Hrest].
  unfold BFSData in Hdata.
  destruct Hdata as [Hparents_len Hdata].
  apply ancestor_after_extend__solver_bfs_pipeline.
  - lia.
  - rewrite Hparents_len. lia.
  - exact PreH18.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_2 : solver_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ancestor_parent_bounds__solver_bfs_pipeline
    nv edges a second_parent second_dist b k i center ok
    PreH4 PreH13 PreH2 PreH11 (conj PreH14 PreH1)
    (conj PreH16 PreH17) PreH18) as Hbounds.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_3 : solver_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (ancestor_parent_bounds__solver_bfs_pipeline
    nv edges a second_parent second_dist b k i center ok
    PreH4 PreH13 PreH2 PreH11 (conj PreH14 PreH1)
    (conj PreH16 PreH17) PreH18) as Hbounds.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = k) by lia.
  assert (Hok : ok = 1).
  {
    unfold DiameterDecision in PreH13.
    destruct PreH13 as [[Hzero _] | [Hone _]]; lia.
  }
  assert (Hdiam : Znth b second_dist 0 = 2 * k).
  {
    unfold DiameterDecision in PreH13.
    destruct PreH13 as [[Hzero Hneq] | [Hone Heq]].
    - exfalso. apply PreH2. exact Hzero.
    - exact Heq.
  }
  assert (Hancestor : AncestorAfter second_parent b k center).
  { rewrite <- Hi. exact PreH18. }
  Exists first_parent first_dist second_parent second_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - sep_apply_l_atomic
      (IntArray.full_to_full_shape p nv second_parent).
    sep_apply_l_atomic
      (IntArray.full_to_full_shape d nv second_dist).
    repeat cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist parent_data dist_data head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  unfold SolverDecision. right.
  split; [assumption |].
  split; [assumption |].
  split.
  - unfold BFSResult in PreH1. tauto.
  - unfold DecisionPrefix. subst ok.
    split; [right; reflexivity |].
    split; [intros _ v Hv; lia | intros _; reflexivity].
Qed.

Lemma proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist second_parent second_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  unfold SolverDecision. left.
  unfold DiameterDecision in PreH12.
  destruct PreH12 as [[Hout Hdiam] | [Hout Hdiam]]; [tauto | lia].
Qed.

Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial; [cancel (IntArray.full deg_p nv degree_data); cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply solver_decision_advance_fail__solver_decision_accept; eauto; try lia.
  unfold HedgehogVertexOK. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial; [cancel (IntArray.full deg_p nv degree_data); cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply solver_decision_advance_fail__solver_decision_accept; eauto; try lia.
  unfold HedgehogVertexOK. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial; [cancel (IntArray.full deg_p nv degree_data); cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply solver_decision_advance_fail__solver_decision_accept; eauto; try lia.
  unfold HedgehogVertexOK. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial; [cancel (IntArray.full deg_p nv degree_data); cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply solver_decision_advance_fail__solver_decision_accept; eauto; try lia.
  unfold HedgehogVertexOK. intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply solver_decision_advance_pass__solver_decision_accept; [lia | eassumption | eassumption |].
    eapply hedgehog_internal_noncenter__solver_decision_accept; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply solver_decision_advance_pass__solver_decision_accept; [lia | eassumption | eassumption |].
    eapply hedgehog_internal_center__solver_decision_accept; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_7 : solver_entail_wit_14_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply solver_decision_advance_pass__solver_decision_accept; [lia | eassumption | eassumption |].
    eapply hedgehog_boundary_leaf__solver_decision_accept; lia.
Qed.

Lemma proof_of_solver_entail_wit_15_1 : solver_entail_wit_15_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdecision : SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data nv ok).
  { subst ok. eapply solver_rejection_complete__solver_result; eauto. }
  assert (Hcert : SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok).
  { unfold SolverCertificate. auto. }
  assert (Hspec : Spec nv k edges ok).
  { eapply solver_certificate_spec__solver_result; eauto; lia. }
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_solver_entail_wit_15_2 : solver_entail_wit_15_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdecision : SolverDecision nv k edges second_parent second_dist b center center_parent center_dist degree_data nv ok).
  { assert (v = nv) by lia. subst v. assumption. }
  assert (Hcert : SolverCertificate nv k edges first_parent first_dist a second_parent second_dist b center center_parent center_dist degree_data ok).
  { unfold SolverCertificate. auto. }
  assert (Hspec : Spec nv k edges ok).
  { eapply solver_certificate_spec__solver_result; eauto; lia. }
  Exists first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength edges = nv - 1).
  { unfold AdjacencyModel in PreH7. tauto. }
  rewrite Hlen. repeat progress cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_1 : solver_partial_solve_wit_23_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : BFSResult _ _ _ _ _ _ |- _ =>
    pose proof (proj1 (proj2 H)) as Hbounds end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_2 : solver_partial_solve_wit_23_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : BFSResult _ _ _ _ _ _ |- _ =>
    pose proof (proj1 (proj2 H)) as Hbounds end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_23_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a ok ec p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_23_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist head_p to_p next_p deg_p head_data to_data next_data degree_data a ok ec p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_34_pure_split_goal_1 : solver_partial_solve_wit_34_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : GraphPre _ _ |- _ =>
      unfold GraphPre, TreeInput in H;
      destruct H as [[[Hnv _] _] _]; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_34_pure_split_goal_2 : solver_partial_solve_wit_34_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength head_p nv head_data).
  Intros_p Hlength.
  dump_pre_spatial.
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_34_pure : solver_partial_solve_wit_34_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_34_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_34_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_35_pure_split_goal_1 : solver_partial_solve_wit_35_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : GraphPre _ _ |- _ =>
      unfold GraphPre, TreeInput in H;
      destruct H as [[[Hnv _] _] _]; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_35_pure_split_goal_2 : solver_partial_solve_wit_35_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength to_p (2 * nv - 2) to_data).
  Intros_p Hlength.
  dump_pre_spatial.
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_35_pure : solver_partial_solve_wit_35_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_35_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_35_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_36_pure_split_goal_1 : solver_partial_solve_wit_36_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : GraphPre _ _ |- _ =>
      unfold GraphPre, TreeInput in H;
      destruct H as [[[Hnv _] _] _]; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_36_pure_split_goal_2 : solver_partial_solve_wit_36_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength next_p (2 * nv - 2) next_data).
  Intros_p Hlength.
  dump_pre_spatial.
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_36_pure : solver_partial_solve_wit_36_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_36_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_36_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_37_pure_split_goal_1 : solver_partial_solve_wit_37_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : GraphPre _ _ |- _ =>
      unfold GraphPre, TreeInput in H;
      destruct H as [[[Hnv _] _] _]; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_37_pure_split_goal_2 : solver_partial_solve_wit_37_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength deg_p nv degree_data).
  Intros_p Hlength.
  dump_pre_spatial.
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_37_pure : solver_partial_solve_wit_37_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_37_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_37_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_38_pure_split_goal_1 : solver_partial_solve_wit_38_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : GraphPre _ _ |- _ =>
      unfold GraphPre, TreeInput in H;
      destruct H as [[[Hnv _] _] _]; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_38_pure_split_goal_2 : solver_partial_solve_wit_38_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength p nv center_parent).
  Intros_p Hlength.
  dump_pre_spatial.
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_38_pure : solver_partial_solve_wit_38_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_38_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_38_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_39_pure_split_goal_1 : solver_partial_solve_wit_39_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : GraphPre _ _ |- _ =>
      unfold GraphPre, TreeInput in H;
      destruct H as [[[Hnv _] _] _]; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_39_pure_split_goal_2 : solver_partial_solve_wit_39_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength d nv center_dist).
  Intros_p Hlength.
  dump_pre_spatial.
  exact Hlength.
Qed.

Lemma proof_of_solver_partial_solve_wit_39_pure : solver_partial_solve_wit_39_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_39_pure_split_goal_1 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_partial_solve_wit_39_pure_split_goal_2 nv edges eu_data ev_data k eu ev first_parent first_dist second_parent second_dist center_parent center_dist head_p to_p next_p deg_p head_data to_data next_data degree_data ec ok center b a p d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

