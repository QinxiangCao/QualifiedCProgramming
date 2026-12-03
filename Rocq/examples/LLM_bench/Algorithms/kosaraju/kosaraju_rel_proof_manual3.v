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
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_proof_manual2.

Lemma proof_of_transpose_low_level_spec_entail_high_level_spec : transpose_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists g fadj_col_l fadj_row_l
    radj_col_l radj_row_l pos_l.
    split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia. }
  cancel (IntArray.full fadj_col (m_of fadj_row_l) fadj_col_l).
  cancel (IntArray.full fadj_row (n+1) fadj_row_l).
  cancel (IntArray.full radj_col (m_of fadj_row_l) radj_col_l).
  cancel (IntArray.full radj_row (n+1) radj_row_l).
  cancel (IntArray.full pos n pos_l).
  apply derivable1_wand_sepcon_adjoint.
    Intros radj_col_l_ radj_row_l_ pos_l_.
    Exists radj_col_l_ radj_row_l_ pos_l_.
    split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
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

Lemma proof_of_dfs1_low_level_spec_entail_bind_spec : dfs1_low_level_spec_entail_bind_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hsafe : safeExec _ (bind _ _) _ |- _ =>
      apply safeExec_bind in Hsafe as
        (X_low_level_spec & Hsafe_first & Hsafe_cont)
  end.
  Exists g radj_col_l radj_row_l
    vis1_l fin_l timer_v X_low_level_spec.
  split_pure_spatial.
  - cancel (IntArray.full radj_col
      (m_of radj_row_l) radj_col_l).
    cancel (IntArray.full radj_row
      (n + 1) radj_row_l).
    cancel (IntArray.full vis1 n vis1_l).
    cancel (IntArray.full fin n fin_l).
    cancel ((timer_p) # Int |-> timer_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros vis1_l_out fin_l_out timer_v_out.
    Exists vis1_l_out fin_l_out timer_v_out.
    split_pure_spatial.
    + cancel (IntArray.full radj_col
        (m_of radj_row_l) radj_col_l).
      cancel (IntArray.full radj_row
        (n + 1) radj_row_l).
      cancel (IntArray.full vis1 n vis1_l_out).
      cancel (IntArray.full fin n fin_l_out).
      cancel ((timer_p) # Int |-> timer_v_out).
    + split_pures; dump_pre_spatial; try assumption.
      match goal with
      | Hret : safeExec _ (return tt) X_low_level_spec |- _ =>
          exact (Hsafe_cont _ tt Hret)
      end.
  - split_pures; dump_pre_spatial; try assumption.
Qed.

Lemma proof_of_dfs1_low_level_spec_entail_high_level_spec : dfs1_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists g radj_col_l
    radj_row_l vis1_l
    fin_l timer_v X.
  split_pure_spatial.
  - cancel (IntArray.full radj_col
      (m_of radj_row_l) radj_col_l).
    cancel (IntArray.full radj_row
      (n + 1) radj_row_l).
    cancel (IntArray.full vis1 n vis1_l).
    cancel (IntArray.full fin n fin_l).
    cancel ((timer_p) # Int |-> timer_v).
    apply derivable1_wand_sepcon_adjoint.
    Intros vis1_l_out fin_l_out timer_v_out.
    Exists vis1_l_out fin_l_out timer_v_out.
    split_pure_spatial.
    + cancel (IntArray.full radj_col
        (m_of radj_row_l) radj_col_l).
      cancel (IntArray.full radj_row
        (n + 1) radj_row_l).
      cancel (IntArray.full vis1 n vis1_l_out).
      cancel (IntArray.full fin n fin_l_out).
      cancel ((timer_p) # Int |-> timer_v_out).
    + split_pures; dump_pre_spatial; assumption.
  - split_pures; dump_pre_spatial; assumption.
Qed.
