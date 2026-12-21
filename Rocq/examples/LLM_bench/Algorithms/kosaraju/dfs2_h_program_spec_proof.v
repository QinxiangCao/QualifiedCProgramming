From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs2_h_program_spec.
Import naive_C_Rules.
From MonadLib Require Import MonadLib.
From MonadLib.MonadErr Require Import StateRelMonadErr.
Import MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_lib.
Local Open Scope sac_scope.

Module SpecProof <: dfs2_h_program_spec.Specs.Spec_Correct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.

Lemma proof_of_dfs2_low_level_spec_entail_bind_spec :
    @dfs2_h_program_spec.Specs.dfs2.dfs2_low_level_spec_entail_bind_spec CEnv.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros until sid. Intros.
  Exists g fadj_col_l fadj_row_l
    vis2_l sid_l root_v (fun r => weakestpre (f r) X)
    root0 n u fadj_col fadj_row vis2 sid.
  Right.
  split_pure_spatial.
  2: {
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]];
      unfold safe in Hwp; rewrite wp_bind in Hwp;
      exists st; split; assumption
    end.
  }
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
      | Hret : safeExec _ (return tt) _ |- _ =>
          destruct Hret as [st [Hpre Hwp]];
          unfold safe in Hwp; rewrite wp_ret in Hwp;
          exists st; split; assumption
      end.
Qed.

Lemma proof_of_dfs2_low_level_spec_entail_high_level_spec :
    @dfs2_h_program_spec.Specs.dfs2.dfs2_low_level_spec_entail_high_level_spec CEnv.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros until sid. Intros.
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

Lemma proof_of_dfs2_low_level_spec_entail_phase2_spec :
    @dfs2_h_program_spec.Specs.dfs2.dfs2_low_level_spec_entail_phase2_spec CEnv.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros until sid. Intros.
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

End WithCEnv.
End SpecProof.
