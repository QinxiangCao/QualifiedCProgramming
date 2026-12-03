From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import kosaraju_rel_goal.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import kosaraju_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
From MonadLib.MonadErr Require Import MonadErrHoare.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.Kosaraju.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_lib.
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


Lemma proof_of_transpose_safety_wit_5_split_goal_1 : transpose_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply derivable1s_coq_prop_r.
  specialize (PreH21 v ltac:(lia)).
  lia.
Qed.

Lemma proof_of_transpose_safety_wit_5_split_goal_2 : transpose_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply derivable1s_coq_prop_r.
  specialize (PreH21 v ltac:(lia)).
  lia.
Qed.

Lemma proof_of_transpose_safety_wit_5 : transpose_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_transpose_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_transpose_entail_wit_1_split_goal_1 : transpose_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_transpose_entail_wit_1 : transpose_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_transpose_entail_wit_2_split_goal_2 : transpose_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH16.
Qed.

Lemma proof_of_transpose_entail_wit_2_split_goal_1 : transpose_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct (Z.eq_dec k v) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH17. lia.
Qed.

Lemma proof_of_transpose_entail_wit_2 : transpose_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_transpose_entail_wit_3_split_goal_1 : transpose_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  specialize (PreH17 k ltac:(lia)).
  rewrite PreH17.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_3_split_goal_2 : transpose_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply transpose_count_values_zero.
  intros k0 Hk0. apply PreH17. lia.
Qed.

Lemma proof_of_transpose_entail_wit_3_split_goal_3 : transpose_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply transpose_count_ready_zero; [lia|].
  intros k0 Hk0. apply PreH17. lia.
Qed.

Lemma proof_of_transpose_entail_wit_3 : transpose_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_transpose_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_transpose_entail_wit_4_split_goal_1 : transpose_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH9 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [_ [_ [Hcol _]]]]]].
  specialize (Hcol j ltac:(rewrite <- PreH3; lia)).
  rewrite PreH13 in Hcol.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_4_split_goal_2 : transpose_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH9 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [_ [_ [Hcol _]]]]]].
  specialize (Hcol j ltac:(rewrite <- PreH3; lia)).
  rewrite PreH13 in Hcol.
  lia.
Qed.





Lemma proof_of_transpose_entail_wit_4 : transpose_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_transpose_entail_wit_5_split_goal_1 : transpose_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct (Znth_replace_old_or_new rr_m k v (Znth v rr_m 0 + 1) 0)
    as [Hnew | Hold].
  - rewrite Hnew.
    specialize (PreH21 v ltac:(lia)).
    lia.
  - rewrite Hold.
    specialize (PreH21 k H).
    lia.
Qed.

Lemma proof_of_transpose_entail_wit_5_split_goal_2 : transpose_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply transpose_count_values_step.
  - exact PreH20.
  - lia.
  - lia.
  - lia.
  - lia.
  - symmetry. exact PreH9.
Qed.

Lemma proof_of_transpose_entail_wit_5_split_goal_3 : transpose_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply transpose_count_ready_step.
  - lia.
  - lia.
  - lia.
  - exact PreH19.
Qed.

Lemma proof_of_transpose_entail_wit_5_split_goal_4 : transpose_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH18.
Qed.

Lemma proof_of_transpose_entail_wit_5 : transpose_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_transpose_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_transpose_entail_wit_5_split_goal_4.
Qed.

Lemma proof_of_transpose_entail_wit_6 : transpose_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength radj_row (n + 1) rr_m).
  Intros_p Hrr_len.
  prop_apply_p (IntArray.full_Zlength pos n pos_l).
  Intros_p Hpos_len.
  assert (j = m) as Hjm by lia.
  subst j.
  assert (Hpref : transpose_prefix_inv n m 0 0 rr_m rr_m).
  { apply transpose_count_ready_prefix_start; assumption || lia. }
  assert (Hoffs :
    transpose_prefix_offsets n 0 rr_m pos_l rr_m).
  { apply transpose_prefix_offsets_start; try lia. }
  pose proof (PreH19 0 ltac:(lia)) as Hzero_bound.
  Exists rr_m pos_l rr_m.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_transpose_entail_wit_7 : transpose_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrr_n : n <= Zlength rr_m) by lia.
  assert (Hrr_v : 0 <= v < Zlength rr_m) by lia.
  pose proof PreH16 as Hinv_parts.
  unfold transpose_prefix_inv in Hinv_parts.
  destruct Hinv_parts as [Htotal [Hsum [Hnonneg Htail]]].
  assert (Hpref' :
    transpose_prefix_inv n m (v + 1) (sum + Znth v rr_m 0)
      (replace_Znth v sum rr_m) cnt_m).
  { eapply transpose_prefix_inv_step.
    - lia.
    - exact Hrr_v.
    - exact Hrr_n.
    - exact PreH16. }
  assert (Hoffs' :
    transpose_prefix_offsets n (v + 1)
      (replace_Znth v sum rr_m) (replace_Znth v sum pos_m) cnt_m).
  { apply transpose_prefix_offsets_step with (deg := Znth v cnt_m 0).
    - exact PreH18.
    - lia.
    - exact Hsum.
    - reflexivity. }
  pose proof (transpose_prefix_inv_sum_bounds n m (v + 1)
    (sum + Znth v rr_m 0) (replace_Znth v sum rr_m) cnt_m
    ltac:(lia) Hpref') as Hsum_bounds.
  assert (Hnext_bound :
    v + 1 < n ->
    sum + Znth v rr_m 0 +
      Znth (v + 1) (replace_Znth v sum rr_m) 0 <= m).
  { intro Hvnext.
    apply (transpose_prefix_inv_next_bound n m (v + 1)
      (sum + Znth v rr_m 0) (replace_Znth v sum rr_m) cnt_m);
      [lia | exact Hpref']. }
  assert (Hlo0 : 0 < v + 1 ->
    csr_lo 0 (replace_Znth v sum rr_m) = 0).
  { intros _.
    unfold csr_lo.
    destruct (Z.eq_dec v 0) as [-> | Hne].
    - rewrite Znth_replace_Znth_Same by lia.
      eapply transpose_prefix_inv_zero_sum in PreH16.
      exact PreH16.
    - rewrite Znth_replace_Znth_Diff by lia.
      apply PreH20. lia. }
  assert (Hrow_bounds : forall k, 0 <= k < n ->
    0 <= Znth k (replace_Znth v sum rr_m) 0 <= m).
  { intros k0 Hk0.
    destruct (Z.eq_dec k0 v) as [-> | Hne].
    - rewrite Znth_replace_Znth_Same by lia. split; assumption.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH24. exact Hk0. }
  Exists (replace_Znth v sum rr_m) (replace_Znth v sum pos_m) cnt_m.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Zlength_replace_Znth. exact PreH15.
    rewrite Zlength_replace_Znth. exact PreH19.
Qed.

Lemma proof_of_transpose_entail_wit_8_split_goal_1 : transpose_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply transpose_scatter_contents_start.
Qed.

Lemma proof_of_transpose_entail_wit_8_split_goal_2 : transpose_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (v = n) as Hv by lia.
  subst v.
  pose proof PreH16 as Hinv_parts.
  unfold transpose_prefix_inv in Hinv_parts.
  destruct Hinv_parts as [Htotal [Hsum [Hnonneg Htail]]].
  assert (sum = m) as Hsum_m by lia.
  assert (Hrr_index : 0 <= n < Zlength rr_m) by lia.
  assert (Hrr_last : Znth n (replace_Znth n sum rr_m) 0 = m).
  { rewrite Znth_replace_Znth_Same by exact Hrr_index. exact Hsum_m. }
  assert (Hpref' :
    transpose_prefix_inv n m n m
      (replace_Znth n sum rr_m) cnt_m).
  { unfold transpose_prefix_inv.
    split; [exact Htotal|].
    split; [lia|].
    split; [exact Hnonneg|].
    intros k0 Hk0. lia. }
  assert (Hoffs' :
    transpose_prefix_offsets n n
      (replace_Znth n sum rr_m) pos_m cnt_m).
  { unfold transpose_prefix_offsets in PreH18 |- *.
    destruct PreH18 as [Hrr_n [Hpos_n [Hdone Htail_off]]].
    split.
    - rewrite Zlength_replace_Znth. exact Hrr_n.
    - split; [exact Hpos_n|].
      split.
      + intros k0 Hk0. specialize (Hdone k0 Hk0) as [Hrr Hpos].
        split; [|exact Hpos].
        rewrite Znth_replace_Znth_Diff by lia. exact Hrr.
      + intros k0 Hk0. lia. }
  eapply (transpose_scatter_rows_from_prefix n m fadj_col_l
    (replace_Znth n sum rr_m) pos_m cnt_m).
  - lia.
  - lia.
  - rewrite Zlength_replace_Znth. exact PreH19.
  - exact Hrr_last.
  - exact Hpref'.
  - exact PreH17.
  - exact Hoffs'.
Qed.

Lemma proof_of_transpose_entail_wit_8_split_goal_3 : transpose_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (v = n) as Hv by lia.
  subst v.
  pose proof PreH16 as Hinv_parts.
  unfold transpose_prefix_inv in Hinv_parts.
  destruct Hinv_parts as [Htotal [Hsum [Hnonneg Htail]]].
  assert (sum = m) as Hsum_m by lia.
  assert (Hrr_index : 0 <= n < Zlength rr_m) by lia.
  assert (Hrr_last : Znth n (replace_Znth n sum rr_m) 0 = m).
  { rewrite Znth_replace_Znth_Same by exact Hrr_index. exact Hsum_m. }
  assert (Hpref' :
    transpose_prefix_inv n m n m
      (replace_Znth n sum rr_m) cnt_m).
  { unfold transpose_prefix_inv.
    split; [exact Htotal|].
    split; [lia|].
    split; [exact Hnonneg|].
    intros k0 Hk0. lia. }
  assert (Hoffs' :
    transpose_prefix_offsets n n
      (replace_Znth n sum rr_m) pos_m cnt_m).
  { unfold transpose_prefix_offsets in PreH18 |- *.
    destruct PreH18 as [Hrr_n [Hpos_n [Hdone Htail_off]]].
    split.
    - rewrite Zlength_replace_Znth. exact Hrr_n.
    - split; [exact Hpos_n|].
      split.
      + intros k0 Hk0. specialize (Hdone k0 Hk0) as [Hrr Hpos].
        split; [|exact Hpos].
        rewrite Znth_replace_Znth_Diff by lia. exact Hrr.
      + intros k0 Hk0. lia. }
  eapply (transpose_scatter_inv_from_prefix n m fadj_col_l
    (replace_Znth n sum rr_m) pos_m cnt_m).
  - lia.
  - exact Hpref'.
  - exact PreH17.
  - exact Hoffs'.
Qed.

Lemma proof_of_transpose_entail_wit_8_split_goal_4 : transpose_entail_wit_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (v = n) as Hv by lia.
  subst v.
  unfold csr_lo.
  rewrite Znth_replace_Znth_Diff by lia.
  apply PreH20.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_8_split_goal_5 : transpose_entail_wit_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH19.
Qed.

Lemma proof_of_transpose_entail_wit_8_split_goal_6 : transpose_entail_wit_8_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (v = n) as Hv by lia.
  subst v.
  pose proof PreH16 as Hinv_parts.
  unfold transpose_prefix_inv in Hinv_parts.
  destruct Hinv_parts as [Htotal [Hsum _]].
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_8 : transpose_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_transpose_entail_wit_8_split_goal_3.
  - Goal_apply proof_of_transpose_entail_wit_8_split_goal_4.
  - Goal_apply proof_of_transpose_entail_wit_8_split_goal_5.
  - Goal_apply proof_of_transpose_entail_wit_8_split_goal_6.
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_1 : transpose_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_2 : transpose_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_3 : transpose_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH15 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [_ [Hhi _]]]]].
  pose proof (Hhi u ltac:(rewrite PreH19; lia)) as Huhi.
  unfold csr_hi in Huhi.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_4 : transpose_entail_wit_9_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH15 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [_ [_ [_ [Horder _]]]]]]].
  pose proof (Horder u ltac:(rewrite PreH19; lia)) as Huorder.
  unfold csr_lo, csr_hi in Huorder.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_5 : transpose_entail_wit_9_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH15 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [Hlo _]]]].
  pose proof (Hlo u ltac:(rewrite PreH19; lia)) as Hulo.
  unfold csr_lo in Hulo.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_6 : transpose_entail_wit_9_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_transpose_entail_wit_9_split_goal_7 : transpose_entail_wit_9_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_transpose_entail_wit_9 : transpose_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_3.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_4.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_5.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_6.
  - Goal_apply proof_of_transpose_entail_wit_9_split_goal_7.
Qed.

Lemma proof_of_transpose_entail_wit_10_split_goal_1 : transpose_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH14 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [_ [_ [Hcol _]]]]]].
  pose proof (Hcol j ltac:(lia)) as Hjcol.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_10_split_goal_2 : transpose_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH14 as Hcore.
  unfold csr_wf2_core in Hcore.
  destruct Hcore as [_ [_ [_ [_ [_ [Hcol _]]]]]].
  pose proof (Hcol j ltac:(lia)) as Hjcol.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_10 : transpose_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_10_split_goal_2.
Qed.

Lemma proof_of_transpose_entail_wit_11_split_goal_1 : transpose_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (transpose_scatter_inv_current_bound n m j
    fadj_col_l rr_m pos_m v PreH29 ltac:(lia)
    ltac:(lia) ltac:(symmetry; exact PreH5)) as Hbound.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_11_split_goal_2 : transpose_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (transpose_scatter_inv_current_bound n m j
    fadj_col_l rr_m pos_m v PreH29 ltac:(lia)
    ltac:(lia) ltac:(symmetry; exact PreH5)) as Hbound.
  lia.
Qed.

Lemma proof_of_transpose_entail_wit_11 : transpose_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_11_split_goal_2.
Qed.

Lemma proof_of_transpose_entail_wit_12_split_goal_1 : transpose_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst p.
  eapply transpose_scatter_contents_step; try eassumption; try lia.
  intros src1 src2 t Hsrc1 Hsrc2 Hrow1 Hrow2.
  eapply csr_wf2_core_row_owner; eassumption.
Qed.

Lemma proof_of_transpose_entail_wit_12_split_goal_2 : transpose_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst p.
  eapply transpose_scatter_inv_step; try eassumption; lia.
Qed.

Lemma proof_of_transpose_entail_wit_12_split_goal_3 : transpose_entail_wit_12_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH19.
Qed.

Lemma proof_of_transpose_entail_wit_12_split_goal_4 : transpose_entail_wit_12_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH19.
Qed.

Lemma proof_of_transpose_entail_wit_12_split_goal_5 : transpose_entail_wit_12_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  rewrite PreH14.
  exact PreH17.
Qed.

Lemma proof_of_transpose_entail_wit_12 : transpose_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_12_split_goal_2.
  - Goal_apply proof_of_transpose_entail_wit_12_split_goal_3.
  - Goal_apply proof_of_transpose_entail_wit_12_split_goal_4.
  - Goal_apply proof_of_transpose_entail_wit_12_split_goal_5.
Qed.

Lemma proof_of_transpose_entail_wit_13_split_goal_1 : transpose_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hcursor : csr_lo (u + 1) fadj_row_l = j).
  { unfold csr_lo, csr_hi in *. lia. }
  rewrite Hcursor.
  exact PreH29.
Qed.

Lemma proof_of_transpose_entail_wit_13_split_goal_2 : transpose_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hcursor : csr_lo (u + 1) fadj_row_l = j).
  { unfold csr_lo, csr_hi in *. lia. }
  rewrite Hcursor.
  exact PreH27.
Qed.

Lemma proof_of_transpose_entail_wit_13_split_goal_3 : transpose_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold transpose_scatter_rows in PreH28.
  tauto.
Qed.

Lemma proof_of_transpose_entail_wit_13 : transpose_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_transpose_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_transpose_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_transpose_entail_wit_13_split_goal_3.
Qed.



Lemma proof_of_transpose_return_wit_1 : transpose_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (u = n) by lia. subst u.
  assert (Hspec : transpose_spec g fadj_col_l
    fadj_row_l rc_m rr_m n).
  { eapply (transpose_spec_from_completed_scatter__transpose_exit
      g n m fadj_col_l
      fadj_row_l rc_m rr_m pos_m); eassumption. }
  Exists rc_m rr_m pos_m.
  split_pure_spatial.
  - cancel (IntArray.full fadj_col (m_of fadj_row_l)
      fadj_col_l).
    cancel (IntArray.full fadj_row (n + 1) fadj_row_l).
    cancel (IntArray.full radj_col (m_of fadj_row_l) rc_m).
    cancel (IntArray.full radj_row (n + 1) rr_m).
    cancel (IntArray.full pos n pos_m).
  - split_pures; dump_pre_spatial; exact Hspec.
Qed.
