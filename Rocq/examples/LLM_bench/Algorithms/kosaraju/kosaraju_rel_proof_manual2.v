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

Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual1.

Lemma proof_of_kosaraju_entail_wit_1 : kosaraju_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength sid n sid_l).
  Intros_p Hsid_len.
  assert (Hm : Znth n fadj_row_l 0 =
               m_of fadj_row_l).
  { unfold csr_wf2_core in PreH11.
    destruct PreH11 as [_ [Hrow _]].
    unfold m_of.
    rewrite Hrow, PreH13.
    replace (n + 1 - 1) with n by lia.
    reflexivity. }
  Exists l l_2 l_3 l_4 l_5 l_6.
  split_pure_spatial.
  - rewrite <- Hm.
    repeat cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_kosaraju_entail_wit_2_split_goal_1 : kosaraju_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_kosaraju_entail_wit_2_split_goal_2 : kosaraju_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_kosaraju_entail_wit_2 : kosaraju_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_kosaraju_entail_wit_3_split_goal_1 : kosaraju_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct (Z.eq_dec i u) as [Heq | Hneq].
  - subst i. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    match goal with H : forall k : Z, 0 <= k < u -> _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_kosaraju_entail_wit_3_split_goal_2 : kosaraju_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct (Z.eq_dec i u) as [Heq | Hneq].
  - subst i. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    match goal with H : forall k : Z, 0 <= k < u -> _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_kosaraju_entail_wit_3_split_goal_3 : kosaraju_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH11.
Qed.

Lemma proof_of_kosaraju_entail_wit_3_split_goal_4 : kosaraju_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH10.
Qed.

Lemma proof_of_kosaraju_entail_wit_3 : kosaraju_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_kosaraju_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_kosaraju_entail_wit_3_split_goal_4.
Qed.

Lemma proof_of_kosaraju_entail_wit_4_split_goal_1 : kosaraju_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply derivable1s_coq_prop_r.
  assert (u = n) as Hu by lia.
  subst u.
  apply PreH13.
Qed.

Lemma proof_of_kosaraju_entail_wit_4_split_goal_2 : kosaraju_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply derivable1s_coq_prop_r.
  assert (u = n) as Hu by lia.
  subst u.
  apply PreH12.
Qed.

Lemma proof_of_kosaraju_entail_wit_4_split_goal_spatial : kosaraju_entail_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite <- PreH2.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_kosaraju_entail_wit_4 : kosaraju_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_4_split_goal_spatial.
  - Goal_apply proof_of_kosaraju_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_kosaraju_entail_wit_5 : kosaraju_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength fin n fin_l0).
  Intros_p Hfin_len.
  pose proof (transpose_spec_m_of g
    fadj_col_l fadj_row_l
    radj_col_l_ radj_row_l_ n PreH1) as Hmof.
  assert (Hphase1 :
    phase1_sequence_refinement g radj_col_l_ radj_row_l_
      vis1_zero fin_l0 vis1_zero fin_l0 timer n 0).
  {
    rewrite PreH5.
    eapply phase1_sequence_refinement_init; eauto; lia.
  }
  assert (Hprefix0 :
    dfs1_finish_prefix_marked fin_l0 vis1_zero timer n).
  {
    rewrite PreH5.
    unfold dfs1_finish_prefix_marked.
    intros t Ht.
    lia.
  }
  Exists vis1_zero fin_l0 radj_col_l_ radj_row_l_ pos_l_.
  split_pure_spatial.
  - rewrite <- Hmof.
    repeat cancel.
  - split_pures; dump_pre_spatial;
      try solve [assumption | reflexivity | lia | exact Hphase1 | exact Hprefix0].
Qed.

Lemma proof_of_kosaraju_entail_wit_6_split_goal_1 : kosaraju_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct PreH13 as [_ [Htimer_count _]].
  exact Htimer_count.
Qed.

Lemma proof_of_kosaraju_entail_wit_6_split_goal_2 : kosaraju_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct PreH13 as [Hready _].
  destruct Hready as [_ [_ Htimer]].
  lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_6_split_goal_3 : kosaraju_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct PreH13 as [_ [_ Hsafe]].
  eapply dfs_finish_schedule_unvisited_step_safeExec_sequence; eauto; lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_6_split_goal_4 : kosaraju_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  exact (proj1 PreH13).
Qed.

Lemma proof_of_kosaraju_entail_wit_6_split_goal_5 : kosaraju_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct PreH13 as [Hready _].
  exact (proj1 (proj2 Hready)).
Qed.

Lemma proof_of_kosaraju_entail_wit_6_split_goal_6 : kosaraju_entail_wit_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct PreH13 as [Hready _].
  exact (proj1 Hready).
Qed.













Lemma proof_of_kosaraju_entail_wit_6 : kosaraju_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_kosaraju_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_kosaraju_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_kosaraju_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_kosaraju_entail_wit_6_split_goal_6.
Qed.

Lemma proof_of_kosaraju_entail_wit_7_split_goal_1 : kosaraju_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold phase1_sequence_refinement.
  split; [exact PreH3 |].
  split; [exact PreH8 |].
  unfold applyf, dfs_finish_scheduleK in PreH6.
  replace (n - (u + 1)) with (n - u - 1) by lia.
  exact PreH6.
Qed.

Lemma proof_of_kosaraju_entail_wit_7_split_goal_2 : kosaraju_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.





Lemma proof_of_kosaraju_entail_wit_7 : kosaraju_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_7_split_goal_2.
Qed.





Lemma proof_of_kosaraju_entail_wit_8_1 : kosaraju_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists vis1_m_ fin_m_ radj_col_l radj_row_l pos_l.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try solve [assumption | reflexivity | lia].
    match goal with
    | Hready : dfs1_sequence_state_ready _ _ _ vis1_m_ _ _ |- _ =>
        unfold dfs1_sequence_state_ready in Hready;
        destruct Hready as [Hwf _];
        unfold csr_wf1 in Hwf;
        destruct Hwf as [_ [_ [Hlen _]]];
        lia
    end.
Qed.

Lemma proof_of_kosaraju_entail_wit_8_2_split_goal_1 : kosaraju_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold phase1_sequence_refinement in PreH13.
  destruct PreH13 as [Hready [Htimer_bound Hsafe]].
  unfold phase1_sequence_refinement.
  split; [exact Hready |].
  split; [exact Htimer_bound |].
  eapply dfs_finish_schedule_skip_safeExec_sequence; eauto; lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_8_2 : kosaraju_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_8_2_split_goal_1.
Qed.













Lemma proof_of_kosaraju_entail_wit_9 : kosaraju_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (u = n) by lia. subst u.
  pose proof PreH12 as Hphase1.
  unfold phase1_sequence_refinement in Hphase1.
  destruct Hphase1 as [Hready _].
  unfold dfs1_sequence_state_ready in Hready.
  destruct Hready as [Hwf _].
  unfold csr_wf1 in Hwf.
  destruct Hwf as [_ [_ [Hvis1_len [Hfin_len _]]]].
  rewrite PreH19 in Hvis1_len, Hfin_len.
  prop_apply (IntArray.full_Zlength pos n pos_l).
  Intros_p Hpos_len.
  Exists fin_m pos_l vis1_m vis2_zero sid_l radj_col_l radj_row_l.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try solve [assumption | reflexivity | lia |
        intros u Hu; lia |
        eapply csr_wf2_of_core; eauto; lia].
Qed.

Lemma proof_of_kosaraju_entail_wit_10_split_goal_1 : kosaraju_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct (Z.eq_dec u i) as [Heq | Hneq].
  - subst u. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    match goal with H : forall k : Z, 0 <= k < i -> _ |- _ => apply H; lia end.
Qed.

Lemma proof_of_kosaraju_entail_wit_10_split_goal_2 : kosaraju_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH9.
Qed.

Lemma proof_of_kosaraju_entail_wit_10 : kosaraju_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_10_split_goal_2.
Qed.

Lemma proof_of_kosaraju_entail_wit_11_split_goal_1 : kosaraju_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (i = n) by lia.
  subst i.
  unfold phase2_sequence_residual_refinement.
  split; [exact PreH8 |].
  split; [exact PreH9 |].
  split; [exact PreH10 |].
  split; [exact PreH11 |].
  split; [exact PreH12 |].
  split.
  - unfold phase1_sequence_refinement in PreH15.
    destruct PreH15 as [Hready _].
    unfold dfs1_sequence_state_ready in Hready.
    destruct Hready as [_ [_ Htimer_bound]].
    rewrite PreH18 in Htimer_bound.
    exact Htimer_bound.
  - split; [exact PreH14 |].
    split.
    + eapply phase2_order_entries_from_reverse; [| exact PreH14].
      eapply phase1_sequence_refinement_done_fin_range; eauto; lia.
    + split.
      * eapply phase1_sequence_refinement_done_all_vis1; eauto; lia.
      * split; [lia |].
        split.
        -- eapply phase1_sequence_refinement_done_order_graph; eauto; lia.
        -- split.
           ++ eapply (phase2_order_spec_from_phase1_done
                g radj_col_l radj_row_l vis1_m
                fin_m vis1_zero fin_l0 timer_m order_l n);
                try exact PreH17; try exact PreH18; try exact PreH15;
                try exact PreH14; lia.
           ++ split.
              ** apply all_order_prefix_marked_zero.
              ** split.
                 --- apply phase2_prefix_complete_zero.
                 --- split.
                     +++ eapply sid_correct_on_marked_empty; eauto.
                     +++ split.
                         *** eapply sid_labels_in_order_prefix_empty; eauto.
                         *** intros Hzero.
                             lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_11 : kosaraju_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_11_split_goal_1.
Qed.

Lemma proof_of_kosaraju_entail_wit_12_split_goal_1 : kosaraju_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold phase2_sequence_residual_refinement in PreH8.
  destruct PreH8 as [_ [_ [_ [_ [_ [_ [_ [Hrange _]]]]]]]].
  specialize (Hrange k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_12_split_goal_2 : kosaraju_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold phase2_sequence_residual_refinement in PreH8.
  destruct PreH8 as [_ [_ [_ [_ [_ [_ [_ [Hrange _]]]]]]]].
  specialize (Hrange k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_12 : kosaraju_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_12_split_goal_2.
Qed.

Lemma proof_of_kosaraju_entail_wit_13_split_goal_1 : kosaraju_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof PreH17 as Hwf.
  unfold csr_wf2 in Hwf.
  destruct Hwf as [_ [_ [_ [Hsid_len _]]]].
  rewrite Znth_replace_Znth_Same by (rewrite Hsid_len, PreH14; lia).
  reflexivity.
Qed.

Lemma proof_of_kosaraju_entail_wit_13_split_goal_2 : kosaraju_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply csr_wf2_sid_replace_Znth; eauto; lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_13 : kosaraju_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_13_split_goal_2.
Qed.

Lemma proof_of_kosaraju_entail_wit_15_1_split_goal_1 : kosaraju_entail_wit_15_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  unfold phase2_sequence_residual_refinement in PreH20.
  repeat (destruct PreH20 as [_ PreH20]).
  eapply PreH20; eauto.
Qed.

Lemma proof_of_kosaraju_entail_wit_15_1 : kosaraju_entail_wit_15_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_15_1_split_goal_1.
Qed.

Lemma proof_of_kosaraju_entail_wit_15_2_split_goal_1 : kosaraju_entail_wit_15_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hstep :
    phase2_sequence_residual_refinement g fin_m
      order_l vis1_m vis2_m sid_m timer_m n (k + 1)).
  {
    eapply phase2_sequence_residual_step_from_marked; eauto; lia.
  }
  unfold phase2_sequence_residual_refinement in Hstep.
  repeat (destruct Hstep as [_ Hstep]).
  eapply Hstep; eauto.
Qed.

Lemma proof_of_kosaraju_entail_wit_15_2_split_goal_2 : kosaraju_entail_wit_15_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply phase2_sequence_residual_step_from_marked; eauto; lia.
Qed.

Lemma proof_of_kosaraju_entail_wit_15_2 : kosaraju_entail_wit_15_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_entail_wit_15_2_split_goal_1.
  - Goal_apply proof_of_kosaraju_entail_wit_15_2_split_goal_2.
Qed.

Lemma proof_of_kosaraju_entail_wit_16 : kosaraju_entail_wit_16.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (k = n) by lia.
  subst k.
  Exists sid_m vis2_m fin_m order_l vis1_m radj_col_l radj_row_l.
  split_pure_spatial.
  - rewrite PreH3.
    repeat cancel.
  - split_pures; dump_pre_spatial;
      try solve [assumption | reflexivity | lia | apply PreH15; reflexivity].
Qed.



Lemma proof_of_kosaraju_partial_solve_wit_2_pure_split_goal_1 : kosaraju_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply derivable1s_coq_prop_r.
  rewrite <- (csr_wf2_core_m_of_last g
    fadj_col_l fadj_row_l n PreH9 PreH11).
  exact PreH12.
Qed.

Lemma proof_of_kosaraju_partial_solve_wit_2_pure : kosaraju_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kosaraju_partial_solve_wit_2_pure_split_goal_1.
Qed.











Lemma proof_of_kosaraju_partial_solve_wit_10_pure : kosaraju_partial_solve_wit_10_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength radj_col
    (m_of fadj_row_l) radj_col_l0).
  Intros_p Hradj_col_len.
  prop_apply (IntArray.full_Zlength radj_row
    (n + 1) radj_row_l0).
  Intros_p Hradj_row_len.
  prop_apply (IntArray.full_Zlength pos n pos_l0).
  Intros_p Hpos_len.
  match goal with
  | Hcore : csr_wf2_core ?g ?fc ?fr,
    Hm : ?m = m_of ?fr |- _ =>
      pose proof (csr_wf2_core_m_of_bounds g fc fr Hcore)
  end.
  split_pures; dump_pre_spatial; try solve [assumption | reflexivity | lia].
Qed.

Lemma proof_of_kosaraju_partial_solve_wit_12_pure_split_goal_1 : kosaraju_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply derivable1s_coq_prop_r.
  assert (Zlength vis1_m = n).
  {
    match goal with
    | Hwf : csr_wf1 _ _ _ vis1_m _ |- _ =>
        unfold csr_wf1 in Hwf;
        destruct Hwf as [_ [_ [Hvis_len _]]];
        lia
    end.
  }
  assert (count_nonzero vis1_m < n).
  {
    match goal with
    | Hz : Znth u vis1_m 0 = 0 |- _ =>
        pose proof (count_nonzero_lt_Zlength_with_zero vis1_m u ltac:(lia) Hz);
        lia
    end.
  }
  lia.
Qed.

Lemma proof_of_kosaraju_partial_solve_wit_12_pure : kosaraju_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_kosaraju_partial_solve_wit_12_pure_split_goal_1.
Qed.
