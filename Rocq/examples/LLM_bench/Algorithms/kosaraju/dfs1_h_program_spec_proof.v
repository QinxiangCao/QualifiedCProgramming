From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs1_h_program_spec.
Import naive_C_Rules.
From MonadLib Require Import MonadLib.
From MonadLib.MonadErr Require Import StateRelMonadErr.
Import MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_lib.
Local Open Scope sac_scope.

Module SpecProof <: dfs1_h_program_spec.Specs.Spec_Correct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.

Lemma proof_of_dfs1_low_level_spec_entail_bind_spec :
    @dfs1_h_program_spec.Specs.dfs1.dfs1_low_level_spec_entail_bind_spec CEnv.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros until timer_p. Intros.
  Exists g radj_col_l radj_row_l
    vis1_l fin_l timer_v (fun r => weakestpre (f r) X).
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
      | Hret : safeExec _ (return tt) _ |- _ =>
          destruct Hret as [st [Hpre Hwp]];
          unfold safe in Hwp; rewrite wp_ret in Hwp;
          exists st; split; assumption
      end.
  - split_pures; dump_pre_spatial; try assumption.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]];
      unfold safe in Hwp; rewrite wp_bind in Hwp;
      exists st; split; assumption
    end.
Qed.

Lemma proof_of_dfs1_low_level_spec_entail_high_level_spec :
    @dfs1_h_program_spec.Specs.dfs1.dfs1_low_level_spec_entail_high_level_spec CEnv.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros until timer_p. Intros.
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

End WithCEnv.
End SpecProof.
