Require Export SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_lib.
From Coq Require Import ZArith List.
From MonadLib.MonadErr Require Import StateRelMonadErr.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.Kosaraju.
Import MonadNotation.
Local Open Scope Z_scope.
Local Open Scope monad.

(* Shared by the header's high-level derivation and the C proof clients. *)
Lemma dfs2_safeExec_from_Hoare :
  forall {A : Type} (P : KSt -> Prop) (c : program KSt A)
         (X : A -> KSt -> Prop) (st : KSt),
    P st ->
    Hoare (fun st' => st' = st) c X ->
    safeExec P c X.
Proof.
  intros A P c X st Hpre [Hnrm Herr].
  exists st.
  split; [exact Hpre |].
  unfold safe, weakestpre.
  split.
  - intro Hc_err. exact (Herr st eq_refl Hc_err).
  - intros a st' Hc_nrm.
    exact (Hnrm a st st' eq_refl Hc_nrm).
Qed.

Lemma dfs2_pre_state :
  forall (g : AdjGraph) (fadj_col_l fadj_row_l vis2_l sid_l : list Z)
         (root_v n : Z),
    adj_verts g = n ->
    pre_dfs2 g fadj_col_l fadj_row_l vis2_l sid_l root_v
      (dfs2_phase2_state nil vis2_l sid_l n).
Proof.
  intros g fadj_col_l fadj_row_l vis2_l sid_l root_v n Hverts.
  unfold pre_dfs2, dfs2_phase2_state.
  simpl.
  split.
  - intros u Hu.
    rewrite Hverts in Hu.
    tauto.
  - intros u Hu.
    reflexivity.
Qed.

Lemma dfs2_safeExec_true :
  forall (g : AdjGraph) (fadj_col_l fadj_row_l vis2_l sid_l : list Z)
         (root u root_v n : Z),
    csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ->
    adj_verts g = n ->
    0 <= u < n ->
    safeExec (pre_dfs2 g fadj_col_l fadj_row_l vis2_l sid_l root_v)
      (dfs_scc g root u) (fun _ _ => True).
Proof.
  intros g fadj_col_l fadj_row_l vis2_l sid_l root u root_v n Hwf Hverts Hu.
  pose (st0 := dfs2_phase2_state nil vis2_l sid_l n).
  eapply dfs2_safeExec_from_Hoare with (st := st0).
  - unfold st0. apply dfs2_pre_state. exact Hverts.
  - unfold dfs_scc.
    pose proof (@DFS_scc_neighbor_visited_strong AdjGraph Z (Z * Z) KG
      g (proj1 Hwf) st0 root u) as Hdfs.
    unfold Hoare in *.
    destruct Hdfs as [Hnrm Herr].
    split.
    + intros a st st' Hst Hstep. exact I.
    + intros st Hst Hstep. eapply Herr; eauto.
Qed.
