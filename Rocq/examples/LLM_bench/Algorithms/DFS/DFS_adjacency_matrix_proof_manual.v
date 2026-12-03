From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.DFS Require Import DFS_adjacency_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.DFS Require Import DFS_adjacency_matrix_proof_auto.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.DFS.DFS.
Require Import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib.
Import ZSimpleGraph.
Local Open Scope sac.

Lemma proof_of_dfs_adjacency_matrix_safety_wit_3_split_goal_1 : dfs_adjacency_matrix_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_dfs_adjacency_matrix_safety_wit_3_split_goal_2 : dfs_adjacency_matrix_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_dfs_adjacency_matrix_safety_wit_3 : dfs_adjacency_matrix_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs_adjacency_matrix_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_dfs_adjacency_matrix_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_dfs_adjacency_matrix_safety_wit_4_split_goal_1 : dfs_adjacency_matrix_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_dfs_adjacency_matrix_safety_wit_4_split_goal_2 : dfs_adjacency_matrix_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_dfs_adjacency_matrix_safety_wit_4 : dfs_adjacency_matrix_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs_adjacency_matrix_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_dfs_adjacency_matrix_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_1 : dfs_adjacency_matrix_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DFSAdjacencyMatrix.visited.
  Intros values.
  subst vertex_count_2.
  Exists values.
  unfold ZSimpleGraph.vertex_valid in PreH4.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; intuition lia.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_2 : dfs_adjacency_matrix_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (entered_set := fun v => visited_set v \/ v = vertex).
  assert (Hentered_values:
    ZSimpleGraph.visited_values g
      (replace_Znth vertex 1 values) entered_set).
  { unfold entered_set.
    apply visited_values_after_visit__dfs_core; assumption. }
  assert (Hprocessed:
    DFSAdjacencyMatrix.processed_neighbors
      g vertex 0 entered_set).
  { unfold DFSAdjacencyMatrix.processed_neighbors, entered_set.
    split.
    - right. reflexivity.
    - intros v Hv. lia. }
  assert (Hextension:
    DFSAdjacencyMatrix.visited_extension
      visited_set entered_set).
  { unfold DFSAdjacencyMatrix.visited_extension, entered_set.
    intros v Hv. left. exact Hv. }
  Exists entered_set (replace_Znth vertex 1 values).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold DFSAdjacencyMatrix.dfs_program in PreH7 at 1.
    prog_nf in PreH7.
    eapply safeExec_proequiv in PreH7.
    2: apply DFS_unfold.
    unfold DFS_f in PreH7 at 1.
    prog_nf in PreH7.
    unfold visit in PreH7 at 1.
    prog_nf in PreH7.
    apply safeExec_update'_bind in PreH7.
    assert (Hstep_eq:
      reachable_basic.step g =
      ZSimpleGraph.graph_step g).
    { apply functional_extensionality; intros x.
      apply functional_extensionality; intros y.
      apply propositional_extensionality.
      apply ZSimpleGraph.step_iff. }
    unfold DFSAdjacencyMatrix.dfs_loop, DFSAdjacencyMatrix.dfs_program.
    prog_nf.
    rewrite <- Hstep_eq.
    eapply safeExec_conseq; [exact PreH7 |].
    intros s (s0 & -> & <-).
    unfold entered_set.
    apply functional_extensionality; intros v.
    apply propositional_extensionality.
    sets_unfold. split; intros [Hv | Heq]; auto;
      right; symmetry; exact Heq.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_3 : dfs_adjacency_matrix_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_valid:
    ZSimpleGraph.vertex_valid g neighbor).
  { unfold ZSimpleGraph.vertex_valid. rewrite <- PreH5. lia. }
  assert (Hedge:
    ZSimpleGraph.graph_step g vertex neighbor).
  { eapply DFSAdjacencyMatrix.adjacency_matrix_model_nonzero_step
      with (d := inhabitant); eauto. }
  assert (Hnot_visited: ~ visited_set1 neighbor).
  { pose proof PreH16 as Hvalues.
    unfold ZSimpleGraph.visited_values in Hvalues.
    destruct Hvalues as [_ [_ Hvalue]].
    specialize (Hvalue neighbor Hneighbor_valid) as [_ Hiff].
    intros Hvisited. apply Hiff in Hvisited. lia. }
  Exists visited_set1.
  subst vertex_count_2.
  split_pure_spatial.
  - sep_apply (@matrix_split_merge__dfs_core
      matrix (ZSimpleGraph.vertex_count g)
      rows vertex neighbor inhabitant); try lia.
    sep_apply (@GraphMatrixFlat.store_graph_intro
      (ZSimpleGraph.vertex_count g)
      (DFSAdjacencyMatrix.adjacency_matrix_model g)
      matrix rows PreH3).
    unfold DFSAdjacencyMatrix.visited.
    Exists values1.
    split_pure_spatial.
    + repeat progress cancel.
    + dump_pre_spatial. exact PreH16.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold DFSAdjacencyMatrix.dfs_loop in PreH15 at 1.
    prog_nf in PreH15.
    unfold_loop in PreH15.
    prog_nf in PreH15.
    safe_choice_l PreH15.
    2:{ intros st Hst. subst st.
        exists neighbor. split; assumption. }
    prog_nf in PreH15.
    apply (safeExec_get_bind neighbor) in PreH15.
    2:{ intros st Hst. subst st. split; assumption. }
    exact PreH15.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_4_1 : dfs_adjacency_matrix_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hprocessed_next:
    DFSAdjacencyMatrix.processed_neighbors g vertex
      (neighbor + 1) bind_visited_set).
  { unfold DFSAdjacencyMatrix.processed_neighbors in *.
    destruct PreH15 as [Hsource Hprocessed].
    split.
    - apply PreH1. exact Hsource.
    - intros v Hv Hedge.
      destruct (Z.eq_dec v neighbor) as [-> | Hne].
      + exact PreH2.
      + apply PreH1. apply Hprocessed; [lia | exact Hedge]. }
  assert (Hextension:
    DFSAdjacencyMatrix.visited_extension
      visited_set bind_visited_set).
  { unfold DFSAdjacencyMatrix.visited_extension in *.
    intros v Hv. apply PreH1, PreH16, Hv. }
  unfold DFSAdjacencyMatrix.visited.
  Intros values2.
  Exists bind_visited_set values2.
  subst vertex_count_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_4_2 : dfs_adjacency_matrix_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_valid:
    ZSimpleGraph.vertex_valid g neighbor).
  { unfold ZSimpleGraph.vertex_valid. rewrite <- PreH4. lia. }
  assert (Hnot_edge:
    ~ ZSimpleGraph.graph_step g vertex neighbor).
  { eapply DFSAdjacencyMatrix.adjacency_matrix_model_zero_not_step; eauto. }
  assert (Hprocessed_next:
    DFSAdjacencyMatrix.processed_neighbors g vertex
      (neighbor + 1) visited_set1).
  { unfold DFSAdjacencyMatrix.processed_neighbors in *.
    destruct PreH12 as [Hsource Hprocessed].
    split; [exact Hsource |].
    intros v Hv Hedge.
    destruct (Z.eq_dec v neighbor) as [-> | Hne].
    - contradiction.
    - apply Hprocessed; [lia | exact Hedge]. }
  Exists visited_set1 values1.
  subst vertex_count_2.
  sep_apply (@matrix_split_merge__dfs_core
    matrix (ZSimpleGraph.vertex_count g)
    rows vertex neighbor inhabitant); try lia.
  sep_apply (@GraphMatrixFlat.store_graph_intro
    (ZSimpleGraph.vertex_count g)
    (DFSAdjacencyMatrix.adjacency_matrix_model g)
    matrix rows PreH2).
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; eauto; lia).
  repeat cancel.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_4_3 : dfs_adjacency_matrix_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_valid:
    ZSimpleGraph.vertex_valid g neighbor).
  { unfold ZSimpleGraph.vertex_valid. rewrite <- PreH5. lia. }
  assert (Hneighbor_visited: visited_set1 neighbor).
  { unfold ZSimpleGraph.visited_values in PreH16.
    destruct PreH16 as [_ [_ Hvalue]].
    specialize (Hvalue neighbor Hneighbor_valid) as [H01 Hiff].
    apply Hiff. destruct H01 as [Hzero | Hone]; [contradiction | exact Hone]. }
  assert (Hprocessed_next:
    DFSAdjacencyMatrix.processed_neighbors g vertex
      (neighbor + 1) visited_set1).
  { unfold DFSAdjacencyMatrix.processed_neighbors in *.
    destruct PreH13 as [Hsource Hprocessed].
    split; [exact Hsource |].
    intros v Hv Hedge.
    destruct (Z.eq_dec v neighbor) as [-> | Hne].
    - exact Hneighbor_visited.
    - apply Hprocessed; [lia | exact Hedge]. }
  Exists visited_set1 values1.
  subst vertex_count_2.
  sep_apply (@matrix_split_merge__dfs_core
    matrix (ZSimpleGraph.vertex_count g)
    rows vertex neighbor inhabitant); try lia.
  sep_apply (@GraphMatrixFlat.store_graph_intro
    (ZSimpleGraph.vertex_count g)
    (DFSAdjacencyMatrix.adjacency_matrix_model g)
    matrix rows PreH3).
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; eauto; lia).
  repeat cancel.
Qed.

Lemma proof_of_dfs_adjacency_matrix_entail_wit_5 : dfs_adjacency_matrix_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists visited_set2 values2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_dfs_adjacency_matrix_return_wit_1 : dfs_adjacency_matrix_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_eq: neighbor = vertex_count_2) by lia.
  destruct PreH10 as [Hsource Hprocessed].
  Exists visited_set1.
  split_pure_spatial.
  - unfold DFSAdjacencyMatrix.visited.
    Exists values1.
    rewrite PreH2.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. exact PreH13.
  - split_pures; dump_pre_spatial.
    + exact PreH11.
    + exact Hsource.
    + unfold DFSAdjacencyMatrix.dfs_loop in PreH12 at 1.
      prog_nf in PreH12.
      unfold_loop in PreH12.
      prog_nf in PreH12.
      safe_choice_r PreH12.
      * exact PreH12.
      * intros st Hst. subst st.
        intros (v & Hedge & Hnot).
        apply Hnot. apply Hprocessed.
        -- subst neighbor.
           unfold ZSimpleGraph.graph_step, ZSimpleGraph.vertex_valid in Hedge.
           lia.
        -- exact Hedge.
Qed.

Lemma proof_of_dfs_adjacency_matrix_low_level_spec_entail_bind_spec : dfs_adjacency_matrix_low_level_spec_entail_bind_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists g rows visited_set
    (fun a => weakestpre (c a) X).
  split_pure_spatial.
  - cancel (GraphMatrixFlat.store_graph vertex_count_2
      (DFSAdjacencyMatrix.adjacency_matrix_model g)
      matrix rows).
    cancel (DFSAdjacencyMatrix.visited visited_2
      g visited_set).
    apply derivable1_wand_sepcon_adjoint.
    Intros low_visited_set.
    Exists low_visited_set.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial.
      * assumption.
      * assumption.
      * unfold applyf.
        match goal with
        | Hr : safeExec _ (ret tt) _ |- _ =>
          apply safeExec_ret in Hr;
          destruct Hr as [st [Hst Hwp]];
          subst st;
          exists low_visited_set; split; [reflexivity | exact Hwp]
        end.
  - split_pures; dump_pre_spatial; try assumption.
    unfold safeExec, safe in H3.
    destruct H3 as [st [Hst Hwp]].
    rewrite wp_bind in Hwp.
    exists st. split; assumption.
Qed.

Lemma proof_of_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec : dfs_adjacency_matrix_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros rows_low_level_spec.
  assert (Hinitial_empty:
    initial_visited_set == Sets.empty).
  { sets_unfold. intros v. split.
    - intros Hv. exfalso.
      apply (H3 v). exact Hv.
    - tauto. }
  set (X_low_level_spec :=
    result_state (eq initial_visited_set)
      (DFSAdjacencyMatrix.dfs_program g vertex)).
  Exists g rows_low_level_spec
    initial_visited_set X_low_level_spec.
  split_pure_spatial.
  - cancel (GraphMatrixFlat.store_graph vertex_count_2
      (DFSAdjacencyMatrix.adjacency_matrix_model g)
      matrix rows_low_level_spec).
    cancel (DFSAdjacencyMatrix.visited visited_2
      g initial_visited_set).
    apply derivable1_wand_sepcon_adjoint.
    Intros low_visited_set.
    Exists low_visited_set rows_low_level_spec.
    repeat (split_pure_spatial || split_pures).
    + cancel (GraphMatrixFlat.store_graph vertex_count_2
        (DFSAdjacencyMatrix.adjacency_matrix_model g)
        matrix rows_low_level_spec).
      cancel (DFSAdjacencyMatrix.visited visited_2
        g low_visited_set).
    + dump_pre_spatial.
      apply safeExec_ret in H6 as (s & Hs & Hresult).
      subst s.
      unfold X_low_level_spec, result_state in Hresult.
      sets_unfold in Hresult.
      destruct Hresult as (s0 & Hs0 & Hrun).
      subst s0.
      intros v Hv.
      pose proof (DFS_visited_reachable
        g vertex v) as Hdfs.
      unfold Hoare in Hdfs.
      specialize (Hdfs initial_visited_set tt
        low_visited_set Hinitial_empty Hrun).
      unfold DFSAdjacencyMatrix.graph_reachable.
      apply Hdfs. exact Hv.
    + dump_pre_spatial.
      apply safeExec_ret in H6 as (s & Hs & Hresult).
      subst s.
      unfold X_low_level_spec, result_state in Hresult.
      sets_unfold in Hresult.
      destruct Hresult as (s0 & Hs0 & Hrun).
      subst s0.
      intros v Hv.
      pose proof (DFS_visited_reachable
        g vertex v) as Hdfs.
      unfold Hoare in Hdfs.
      specialize (Hdfs initial_visited_set tt
        low_visited_set Hinitial_empty Hrun).
      unfold DFSAdjacencyMatrix.graph_reachable in Hv.
      apply Hdfs. exact Hv.
  - repeat (split_pure_spatial || split_pures);
      dump_pre_spatial; try assumption.
    unfold X_low_level_spec.
    apply safeExec_result_state.
    exists initial_visited_set. reflexivity.
Qed.

