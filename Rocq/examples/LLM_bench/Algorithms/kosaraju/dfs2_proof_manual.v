From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs2_goal.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs2_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
From MonadLib.MonadErr Require Import MonadErrHoare.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.Kosaraju.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_lib.
Local Open Scope sac.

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

Ltac dfs2_destruct_known_csr_wf2 :=
  repeat match goal with
  | H : csr_wf2 _ _ _ _ _ |- _ =>
      unfold csr_wf2 in H;
      destruct H as
        [? [? [? [? [? [? [? [? [? ?]]]]]]]]]
  end.

Ltac dfs2_rewrite_same_replace :=
  repeat match goal with
  | |- context [Znth ?i (replace_Znth ?i ?v ?l) ?d] =>
      rewrite (Znth_replace_eq l i v d) by lia
  | H : context [Znth ?i (replace_Znth ?i ?v ?l) ?d] |- _ =>
      rewrite (Znth_replace_eq l i v d) in H by lia
  | |- context [Zlength (replace_Znth ?i ?v ?l)] =>
      rewrite Zlength_replace_Znth
  | H : context [Zlength (replace_Znth ?i ?v ?l)] |- _ =>
      rewrite Zlength_replace_Znth in H
  end.

Ltac dfs2_solve_replace_neq_once :=
  match goal with
  | |- context [Znth ?w (replace_Znth ?r ?v ?l) ?d] =>
      destruct (Z.eq_dec w r) as [-> | ?];
      [ rewrite (Znth_replace_eq l r v d) by lia
      | rewrite (Znth_replace_neq l w r v d) by lia ]
  | H : context [Znth ?w (replace_Znth ?r ?v ?l) ?d] |- _ =>
      destruct (Z.eq_dec w r) as [-> | ?];
      [ rewrite (Znth_replace_eq l r v d) in H by lia
      | rewrite (Znth_replace_neq l w r v d) in H by lia ]
  end.

Ltac dfs2_solve_split :=
  subst;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | |- forall _, _ => intro
  | |- _ -> _ => intro
  end;
  try solve
    [ eapply csr_wf2_vis_sid_replace_Znth; eauto; lia
    | match goal with
      | |- safeExec _ (dfs_scc_from ?g ?fc ?fr ?root ?u (Znth ?u ?fr 0)) _ =>
          change (Znth u fr 0) with (csr_lo u fr);
          eapply dfs2_entry_close; eauto; lia
      end ];
  dfs2_destruct_known_csr_wf2;
  try dfs2_rewrite_same_replace;
  try solve [eapply dfs2_entry_close; eauto; lia];
  try solve [assumption | reflexivity | lia | eauto];
  repeat (try dfs2_solve_replace_neq_once; try dfs2_rewrite_same_replace;
          try solve [eapply dfs2_entry_close; eauto; lia |
                     assumption | reflexivity | congruence | lia | eauto]).
Lemma proof_of_dfs2_entail_wit_1_1_split_goal_1 : dfs2_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_2 : dfs2_entail_wit_1_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_3 : dfs2_entail_wit_1_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_4 : dfs2_entail_wit_1_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_5 : dfs2_entail_wit_1_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_6 : dfs2_entail_wit_1_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_7 : dfs2_entail_wit_1_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_8 : dfs2_entail_wit_1_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_9 : dfs2_entail_wit_1_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_10 : dfs2_entail_wit_1_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_11 : dfs2_entail_wit_1_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_12 : dfs2_entail_wit_1_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_13 : dfs2_entail_wit_1_1_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1 : dfs2_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_2.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_3.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_4.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_5.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_6.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_7.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_8.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_9.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_10.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_11.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_12.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_13.
Qed. 

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_1 : dfs2_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_2 : dfs2_entail_wit_1_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_3 : dfs2_entail_wit_1_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_4 : dfs2_entail_wit_1_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_5 : dfs2_entail_wit_1_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_6 : dfs2_entail_wit_1_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_7 : dfs2_entail_wit_1_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_8 : dfs2_entail_wit_1_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_9 : dfs2_entail_wit_1_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_10 : dfs2_entail_wit_1_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_11 : dfs2_entail_wit_1_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_12 : dfs2_entail_wit_1_2_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_13 : dfs2_entail_wit_1_2_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2 : dfs2_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_2.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_3.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_4.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_5.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_6.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_7.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_8.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_9.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_10.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_11.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_12.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_13.
Qed. 

Lemma proof_of_dfs2_entail_wit_2_split_goal_1 : dfs2_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_2_split_goal_2 : dfs2_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.











Lemma proof_of_dfs2_entail_wit_2 : dfs2_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_2_split_goal_2.
Qed. 

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_1 : dfs2_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec (Znth w vis2_m 0) 0) as [Hmid_zero | Hmid_marked].
  - pose proof (PreH7 w H H0 Hmid_zero) as Hsid_out_midroot.
    assert (Hsid_midroot_oldroot :
      Znth root0 sid_m 0 =
      Znth root0 sid_l 0).
    { destruct (Z.eq_dec
        (Znth root0 vis2_l 0) 0)
        as [Hroot_old_zero | Hroot_old_marked].
      - apply PreH29; try assumption; lia.
      - apply PreH28; try assumption; lia. }
    congruence.
  - pose proof (PreH6 w H Hmid_marked) as Hsid_out_mid.
    pose proof (PreH29 w H Hmid_marked H1) as Hsid_mid_oldroot.
    congruence.
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_2 : dfs2_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 w H H0) as Hmid_marked.
  pose proof (PreH6 w H Hmid_marked) as Hout_mid.
  pose proof (PreH28 w H H0) as Hmid_old.
  congruence.
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_3 : dfs2_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_4 : dfs2_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_5 : dfs2_entail_wit_3_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec j i) as [Hlt | Hge].
  - apply PreH5.
    + unfold csr_wf2 in PreH9.
      destruct PreH9 as
        [_ [_ [_ [_ [_ [_ [_ [Hcol [_ _]]]]]]]]].
      rewrite <- PreH11.
      apply Hcol.
      lia.
    + apply PreH25; lia.
  - assert (j = i) by lia.
    subst j.
    rewrite <- PreH32.
    exact PreH4.
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_6 : dfs2_entail_wit_3_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_7 : dfs2_entail_wit_3_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1 : dfs2_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_4.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_5.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_6.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_7.
Qed. 

Lemma proof_of_dfs2_entail_wit_3_2_split_goal_1 : dfs2_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec j i) as [Hlt | Hge].
  - apply PreH19; lia.
  - assert (j = i) by lia.
    subst j.
    rewrite <- PreH26.
    exact PreH1.
Qed.

Lemma proof_of_dfs2_entail_wit_3_2_split_goal_2 : dfs2_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply dfs2_skip_close; eauto.
  - rewrite <- PreH7; exact PreH10.
  - rewrite <- PreH26, PreH4; lia.
  - rewrite <- PreH26; exact PreH1.
Qed.









Lemma proof_of_dfs2_entail_wit_3_2 : dfs2_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_3_2_split_goal_2.
Qed. 

Lemma proof_of_dfs2_return_wit_1_split_goal_1 : dfs2_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply dfs2_return_close; eauto.
  rewrite <- PreH7; lia.
Qed.







Lemma proof_of_dfs2_return_wit_1 : dfs2_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_return_wit_1_split_goal_1.
Qed. 

Lemma proof_of_dfs2_partial_solve_wit_13_pure_split_goal_1 : dfs2_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst v.
  assert (Hrecurse :
    safeExec
      (pre_dfs2 g fadj_col_l
         fadj_row_l vis2_m sid_m root_v)
      (bind (dfs_scc g root0
        (Znth i fadj_col_l 0))
        (dfs_scc_fromK g fadj_col_l
          fadj_row_l root0
          u0 (i + 1))) X).
  { eapply (dfs2_recurse_close g fadj_col_l
      fadj_row_l root0 u0 i
      vis2_m sid_m root_v X).
    - rewrite <- PreH21. exact PreH24.
    - rewrite PreH18. lia.
    - exact PreH15.
    - exact PreH19. }
  split_pures.
  all: dump_pre_spatial; try assumption.
Qed.

Lemma proof_of_dfs2_partial_solve_wit_13_pure : dfs2_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_partial_solve_wit_13_pure_split_goal_1.
Qed. 
Lemma proof_of_dfs2_low_level_spec_entail_bind_spec : dfs2_low_level_spec_entail_bind_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hsafe : safeExec _ (bind _ _) _ |- _ =>
      apply safeExec_bind in Hsafe as
        (X_low_level_spec & Hsafe_first & Hsafe_cont)
  end.
  Exists g fadj_col_l fadj_row_l
    vis2_l sid_l root_v X_low_level_spec
    root0 n u fadj_col fadj_row vis2 sid.
  Right.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia. }
  cancel (IntArray.full fadj_col
        (m_of fadj_row_l) fadj_col_l).
      cancel (IntArray.full fadj_row
        (n + 1) fadj_row_l).
      cancel (IntArray.full vis2 n vis2_l).
      cancel (IntArray.full sid n sid_l).
  apply derivable1_wand_sepcon_adjoint.
    Intros vis2_l_out sid_l_out.
    Exists vis2_l_out sid_l_out.
    split_pure_spatial.
    - cancel (IntArray.full fadj_col
        (m_of fadj_row_l) fadj_col_l).
      cancel (IntArray.full fadj_row
        (n + 1) fadj_row_l).
      cancel (IntArray.full vis2 n vis2_l_out).
      cancel (IntArray.full sid n sid_l_out).
    - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
      match goal with
      | Hret : safeExec _ (return tt) X_low_level_spec |- _ =>
          exact (Hsafe_cont _ tt Hret)
      end.
Qed. 

Lemma proof_of_dfs2_low_level_spec_entail_phase2_spec : dfs2_low_level_spec_entail_phase2_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists g fadj_col_l
    fadj_row_l vis2_l
    sid_l root
    (fun _ st' =>
       dfs2_phase2_state_post g fin_l
         vis2_l sid_l n root st')
    root n u fadj_col fadj_row vis2 sid.
  Left.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial;
        try solve [assumption | reflexivity | lia |
          eapply dfs2_phase2_safeExec_state_post; eauto; lia]. }
  cancel (IntArray.full fadj_col
        (m_of fadj_row_l) fadj_col_l).
      cancel (IntArray.full fadj_row
        (n + 1) fadj_row_l).
      cancel (IntArray.full vis2 n vis2_l).
      cancel (IntArray.full sid n sid_l).
  apply derivable1_wand_sepcon_adjoint.
    Intros vis2_l_out sid_l_out.
    assert (Hphase2_pair :
      dfs2_phase2_post g n vis2_l
        sid_l vis2_l_out sid_l_out root /\
      phase2_sequence_residual_refinement g
        fin_l order_l vis1_l
        vis2_l_out sid_l_out timer_v n
        (k + 1)).
    {
      match goal with
      | Hret : safeExec
          (pre_dfs2 g fadj_col_l
            fadj_row_l vis2_l_out sid_l_out _)
          (return tt)
          (fun _ st' =>
             dfs2_phase2_state_post g fin_l
               vis2_l sid_l n root st')
          |- _ =>
          eapply dfs2_phase2_post_and_residual_from_return; eauto; lia
      end.
    }
    assert (Hhigh :
      dfs2_high_level_post g fadj_col_l
        fadj_row_l vis2_l sid_l
        vis2_l_out sid_l_out root root n).
    {
      unfold dfs2_high_level_post.
      split; [assumption |].
      split; [assumption |].
      split; [assumption |].
      split; [lia |].
      split; [lia |].
      split.
      - destruct Hphase2_pair as [Hpost _].
        destruct Hpost as [_ [_ Hroot_complete]].
        apply Hroot_complete; [lia |].
        unfold mutually_reachable.
        split; reflexivity.
      - intros w Hw Hvis_old.
        destruct Hphase2_pair as [Hpost _].
        destruct Hpost as [Hold _].
        apply (proj1 (Hold w Hw Hvis_old)).
    }
    Exists vis2_l_out sid_l_out.
    split_pure_spatial.
    - cancel (IntArray.full fadj_col
        (m_of fadj_row_l) fadj_col_l).
      cancel (IntArray.full fadj_row
        (n + 1) fadj_row_l).
      cancel (IntArray.full vis2 n vis2_l_out).
      cancel (IntArray.full sid n sid_l_out).
    - split_pures; dump_pre_spatial;
        try solve [assumption | reflexivity | lia |
          exact Hhigh |
          exact (proj1 Hphase2_pair) |
          exact (proj2 Hphase2_pair)].
Qed. 

Lemma proof_of_dfs2_low_level_spec_entail_high_level_spec : dfs2_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists g fadj_col_l
    fadj_row_l vis2_l
    sid_l root (fun _ _ => True)
    root n u fadj_col fadj_row vis2 sid.
  apply derivable1_orp_elim.
  - LLM_pre_process ltac:(lia || int_auto).
  Left.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial;
          try solve [assumption | reflexivity | lia |
            eapply dfs2_safeExec_true; eauto; lia]. }
  cancel (IntArray.full fadj_col
          (m_of fadj_row_l) fadj_col_l).
        cancel (IntArray.full fadj_row
          (n + 1) fadj_row_l).
        cancel (IntArray.full vis2 n vis2_l).
        cancel (IntArray.full sid n sid_l).
  apply derivable1_wand_sepcon_adjoint.
      Intros vis2_l_out sid_l_out.
      Exists vis2_l_out sid_l_out.
      split_pure_spatial.
      + cancel (IntArray.full fadj_col
          (m_of fadj_row_l) fadj_col_l).
        cancel (IntArray.full fadj_row
          (n + 1) fadj_row_l).
        cancel (IntArray.full vis2 n vis2_l_out).
        cancel (IntArray.full sid n sid_l_out).
      + split_pures; dump_pre_spatial;
          try solve [assumption | reflexivity | lia |
            eapply dfs2_low_level_to_high_level; eauto; lia].
  - LLM_pre_process ltac:(lia || int_auto).
  Right.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial;
        try solve [assumption | reflexivity | lia |
          eapply dfs2_safeExec_true; eauto; lia]. }
  cancel (IntArray.full fadj_col
        (m_of fadj_row_l) fadj_col_l).
      cancel (IntArray.full fadj_row
        (n + 1) fadj_row_l).
      cancel (IntArray.full vis2 n vis2_l).
      cancel (IntArray.full sid n sid_l).
  apply derivable1_wand_sepcon_adjoint.
    Intros vis2_l_out sid_l_out.
    Exists vis2_l_out sid_l_out.
    split_pure_spatial.
      + cancel (IntArray.full fadj_col
        (m_of fadj_row_l) fadj_col_l).
      cancel (IntArray.full fadj_row
        (n + 1) fadj_row_l).
      cancel (IntArray.full vis2 n vis2_l_out).
      cancel (IntArray.full sid n sid_l_out).
      + split_pures; dump_pre_spatial;
        try solve [assumption | reflexivity | lia |
          eapply dfs2_low_level_to_high_level; eauto; lia].
Qed. 
