From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.DFS Require Import DFS_adjacency_matrix_2Darray_goal.
From SimpleC.EE.LLM_bench.Algorithms.DFS Require Import DFS_adjacency_matrix_2Darray_c_program.
#[local] Existing Instance DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.DFS Require Import DFS_adjacency_matrix_2Darray_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import Algorithms.DFS.DFS.
Require Import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib.
Import ZSimpleGraph.
Local Open Scope sac.

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_1 : dfs_adjacency_matrix_2Darray_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DFSAdjacencyMatrix2Darray.store_graph, DFSAdjacencyMatrix2Darray.visited.
  Intros values.
  subst vertex_count_2.
  Exists values.
  assert (Hrowlen:
    Zlength (Znth vertex rows nil) =
    ZSimpleGraph.vertex_count g).
  { apply adjacency_matrix_model_row_length__dfs_2darray_core; assumption. }
  unfold ZSimpleGraph.vertex_valid in PreH4.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia].
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_2 : dfs_adjacency_matrix_2Darray_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (entered_set := fun v => visited_set v \/ v = vertex).
  assert (Hentered_values:
    ZSimpleGraph.visited_values g
      (replace_Znth vertex 1 values) entered_set).
  { unfold entered_set.
    apply visited_values_after_visit__dfs_2darray; assumption. }
  assert (Hprocessed:
    DFSAdjacencyMatrix2Darray.processed_neighbors
      g vertex 0 entered_set).
  { unfold DFSAdjacencyMatrix2Darray.processed_neighbors, entered_set.
    split.
    - right. reflexivity.
    - intros v Hv. lia. }
  assert (Hextension:
    DFSAdjacencyMatrix2Darray.visited_extension
      visited_set entered_set).
  { unfold DFSAdjacencyMatrix2Darray.visited_extension, entered_set.
    intros v Hv. left. exact Hv. }
  Exists entered_set (replace_Znth vertex 1 values).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    pose proof PreH7 as Hsafe.
    unfold DFSAdjacencyMatrix2Darray.dfs_program in Hsafe.
    prog_nf in Hsafe.
    eapply safeExec_proequiv in Hsafe.
    2: apply DFS_unfold.
    unfold DFS_f, visit in Hsafe.
    prog_nf in Hsafe.
    apply safeExec_update'_bind in Hsafe.
    assert (Hstep_eq:
      reachable_basic.step g =
      ZSimpleGraph.graph_step g).
    { apply functional_extensionality; intros x.
      apply functional_extensionality; intros y.
      apply propositional_extensionality.
      apply ZSimpleGraph.step_iff. }
    unfold DFSAdjacencyMatrix2Darray.dfs_loop,
      DFSAdjacencyMatrix2Darray.dfs_program.
    rewrite <- Hstep_eq.
    eapply safeExec_conseq; [exact Hsafe |].
    intros s (s0 & -> & <-).
    unfold entered_set.
    apply functional_extensionality; intros v.
    apply propositional_extensionality.
    sets_unfold. split; intros [Hv | Heq]; auto;
      right; symmetry; exact Heq.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_3 : dfs_adjacency_matrix_2Darray_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i
    matrix vertex vertex_count_2 rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists visited_set1 values1 row_ptr.
    split_pure_spatial.
    + cancel (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows).
      cancel ((matrix + vertex * sizeof(PTR)) # Ptr |-> row_ptr).
      cancel (IntArray.full visited_2 vertex_count_2 values1).
      change (IntArray.full row_ptr (Zlength (Znth vertex rows nil))
        (Znth vertex rows nil) |--
        IntArray.full row_ptr (Zlength (Znth vertex rows nil))
        (Znth vertex rows nil)).
      cancel.
    + split_pures; dump_pre_spatial; first [assumption | reflexivity | lia].
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_4 : dfs_adjacency_matrix_2Darray_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists scan_visited_set scan_values.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    matrix vertex vertex_count_2 row_ptr rows
    (Znth vertex rows nil) ltac:(lia)) as Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth vertex rows nil))
      (Znth vertex rows nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth vertex rows nil))
      (Znth vertex rows nil)) in Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  split_pure_spatial.
  - sep_apply_r_atomic Hmerge.
    cancel (IntPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows).
    cancel (IntArray.full row_ptr (Zlength (Znth vertex rows nil))
      (Znth vertex rows nil)).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia].
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_5 : dfs_adjacency_matrix_2Darray_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_valid:
    ZSimpleGraph.vertex_valid g neighbor).
  { unfold ZSimpleGraph.vertex_valid. rewrite <- PreH3. lia. }
  assert (Hedge:
    ZSimpleGraph.graph_step g vertex neighbor).
  { unfold DFSAdjacencyMatrix2Darray.adjacency_matrix_model in PreH15.
    destruct PreH15 as [_ [_ [_ Hmodel]]].
    specialize (Hmodel vertex neighbor PreH11 Hneighbor_valid).
    simpl in Hmodel.
    destruct Hmodel as [[Hzero | Hone] Hiff].
    - exfalso. apply PreH2. rewrite PreH10. exact Hzero.
    - apply Hiff. exact Hone. }
  assert (Hnot_visited: ~ scan_visited_set2 neighbor).
  { unfold ZSimpleGraph.visited_values in PreH16.
    destruct PreH16 as [_ [_ Hvalue]].
    specialize (Hvalue neighbor Hneighbor_valid) as [_ Hiff].
    intros Hvisited. apply Hiff in Hvisited. lia. }
  Exists scan_visited_set2.
  unfold DFSAdjacencyMatrix2Darray.store_graph, DFSAdjacencyMatrix2Darray.visited.
  Exists scan_values2.
  subst vertex_count_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    pose proof PreH14 as Hsafe.
    unfold DFSAdjacencyMatrix2Darray.dfs_loop in Hsafe at 1.
    prog_nf in Hsafe.
    unfold_loop in Hsafe.
    prog_nf in Hsafe.
    safe_choice_l Hsafe.
    2:{ intros st Hst. subst st.
        exists neighbor. split; assumption. }
    prog_nf in Hsafe.
    apply (safeExec_get_bind neighbor) in Hsafe.
    2:{ intros st Hst. subst st. split; assumption. }
    exact Hsafe.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_1 : dfs_adjacency_matrix_2Darray_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hprocessed_next:
    DFSAdjacencyMatrix2Darray.processed_neighbors g vertex
      (neighbor + 1) bind_visited_set).
  { unfold DFSAdjacencyMatrix2Darray.processed_neighbors in *.
    destruct PreH18 as [Hsource Hprocessed].
    split.
    - apply PreH1. exact Hsource.
    - intros v Hv Hedge.
      destruct (Z.eq_dec v neighbor) as [-> | Hne].
      + exact PreH2.
      + apply PreH1. apply Hprocessed; [lia | exact Hedge]. }
  assert (Hextension:
    DFSAdjacencyMatrix2Darray.visited_extension
      visited_set bind_visited_set).
  { unfold DFSAdjacencyMatrix2Darray.visited_extension in *.
    intros v Hv. apply PreH1, PreH19, Hv. }
  unfold DFSAdjacencyMatrix2Darray.store_graph, DFSAdjacencyMatrix2Darray.visited.
  Intros values2.
  Exists bind_visited_set values2.
  subst vertex_count_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_2 : dfs_adjacency_matrix_2Darray_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_valid:
    ZSimpleGraph.vertex_valid g neighbor).
  { unfold ZSimpleGraph.vertex_valid. rewrite <- PreH2. lia. }
  assert (Hnot_edge:
    ~ ZSimpleGraph.graph_step g vertex neighbor).
  { intros Hedge.
    unfold DFSAdjacencyMatrix2Darray.adjacency_matrix_model in PreH14.
    destruct PreH14 as [_ [_ [_ Hmodel]]].
    specialize (Hmodel vertex neighbor PreH10 Hneighbor_valid).
    simpl in Hmodel. destruct Hmodel as [_ Hiff].
    apply Hiff in Hedge. lia. }
  assert (Hprocessed_next:
    DFSAdjacencyMatrix2Darray.processed_neighbors g vertex
      (neighbor + 1) scan_visited_set2).
  { unfold DFSAdjacencyMatrix2Darray.processed_neighbors in *.
    destruct PreH11 as [Hsource Hprocessed].
    split; [exact Hsource |].
    intros v Hv Hedge.
    destruct (Z.eq_dec v neighbor) as [-> | Hne].
    - contradiction.
    - apply Hprocessed; [lia | exact Hedge]. }
  Exists scan_visited_set2 scan_values2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_3 : dfs_adjacency_matrix_2Darray_entail_wit_6_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_valid:
    ZSimpleGraph.vertex_valid g neighbor).
  { unfold ZSimpleGraph.vertex_valid. rewrite <- PreH3. lia. }
  assert (Hneighbor_visited: scan_visited_set2 neighbor).
  { unfold ZSimpleGraph.visited_values in PreH16.
    destruct PreH16 as [_ [_ Hvalue]].
    specialize (Hvalue neighbor Hneighbor_valid) as [H01 Hiff].
    apply Hiff. destruct H01 as [Hzero | Hone]; [contradiction | exact Hone]. }
  assert (Hprocessed_next:
    DFSAdjacencyMatrix2Darray.processed_neighbors g vertex
      (neighbor + 1) scan_visited_set2).
  { unfold DFSAdjacencyMatrix2Darray.processed_neighbors in *.
    destruct PreH12 as [Hsource Hprocessed].
    split; [exact Hsource |].
    intros v Hv Hedge.
    destruct (Z.eq_dec v neighbor) as [-> | Hne].
    - exact Hneighbor_visited.
    - apply Hprocessed; [lia | exact Hedge]. }
  Exists scan_visited_set2 scan_values2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_entail_wit_7 : dfs_adjacency_matrix_2Darray_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists visited_set2 values2.
  split_pure_spatial.
  - cancel (IntPtrArray2.full matrix vertex_count_2 rows).
    cancel (IntArray.full visited_2 vertex_count_2 values2).
  - split_pures; dump_pre_spatial; auto; lia.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_return_wit_1 : dfs_adjacency_matrix_2Darray_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hneighbor_eq: neighbor = vertex_count_2) by lia.
  destruct PreH10 as [Hsource Hprocessed].
  Exists visited_set1.
  split_pure_spatial.
  - unfold DFSAdjacencyMatrix2Darray.store_graph, DFSAdjacencyMatrix2Darray.visited.
    Exists values1.
    subst vertex_count_2.
    split_pure_spatial.
    + cancel (IntPtrArray2.full matrix (vertex_count g) rows).
      cancel (IntArray.full visited_2 (vertex_count g) values1).
    + split_pures; dump_pre_spatial; assumption.
  - split_pures; dump_pre_spatial; try assumption.
    pose proof PreH12 as Hsafe.
    unfold DFSAdjacencyMatrix2Darray.dfs_loop in Hsafe at 1.
    prog_nf in Hsafe.
    unfold_loop in Hsafe.
    prog_nf in Hsafe.
    safe_choice_r Hsafe.
    + exact Hsafe.
    + intros st Hst. subst st.
      intros (v & Hedge & Hnot).
      apply Hnot.
      apply Hprocessed.
      * subst neighbor.
        unfold ZSimpleGraph.graph_step, ZSimpleGraph.vertex_valid in Hedge.
        lia.
      * exact Hedge.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec : dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hsafe: safeExec _ (bind _ _) _ |- _ =>
      apply safeExec_bind in Hsafe as
        (X_low_level_spec & Hsafe_first & Hsafe_cont)
  end.
  Exists g rows visited_set X_low_level_spec.
  split_pure_spatial.
  - cancel (DFSAdjacencyMatrix2Darray.store_graph matrix
      g rows).
    cancel (DFSAdjacencyMatrix2Darray.visited visited_2
      g visited_set).
    apply derivable1_wand_sepcon_adjoint.
    Intros low_visited_set.
    Exists low_visited_set.
    repeat (split_pure_spatial || split_pures).
    + cancel (DFSAdjacencyMatrix2Darray.store_graph matrix
        g rows).
      cancel (DFSAdjacencyMatrix2Darray.visited visited_2
        g low_visited_set).
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold applyf.
      apply (Hsafe_cont (eq low_visited_set) tt).
      exact H5.
  - repeat (split_pure_spatial || split_pures);
      dump_pre_spatial; assumption.
Qed. 

Lemma proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DFSAdjacencyMatrix2Darray.graph at 1.
  Intros rows_low_level_spec.
  assert (Hinitial_empty:
    initial_visited_set == Sets.empty).
  { sets_unfold. intros v. split.
    - intros Hv. exfalso.
      apply (H3 v). exact Hv.
    - tauto. }
  set (X_low_level_spec :=
    result_state (eq initial_visited_set)
      (DFSAdjacencyMatrix2Darray.dfs_program g vertex)).
  assert (Hsafe_first:
    safeExec (eq initial_visited_set)
      (DFSAdjacencyMatrix2Darray.dfs_program g vertex)
      X_low_level_spec).
  { unfold X_low_level_spec.
    apply safeExec_result_state.
    exists initial_visited_set. reflexivity. }
  Exists g rows_low_level_spec
    initial_visited_set X_low_level_spec.
  split_pure_spatial.
  - cancel (DFSAdjacencyMatrix2Darray.store_graph matrix
      g rows_low_level_spec).
    cancel (DFSAdjacencyMatrix2Darray.visited visited_2
      g initial_visited_set).
    apply derivable1_wand_sepcon_adjoint.
    Intros low_visited_set.
    Exists low_visited_set.
    repeat (split_pure_spatial || split_pures).
    + unfold DFSAdjacencyMatrix2Darray.graph.
      Exists rows_low_level_spec.
      cancel (DFSAdjacencyMatrix2Darray.store_graph matrix
        g rows_low_level_spec).
      cancel (DFSAdjacencyMatrix2Darray.visited visited_2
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
      unfold DFSAdjacencyMatrix2Darray.graph_reachable.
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
      unfold DFSAdjacencyMatrix2Darray.graph_reachable in Hv.
      apply Hdfs. exact Hv.
  - repeat (split_pure_spatial || split_pures);
      dump_pre_spatial; assumption.
Qed. 

