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
