From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_multi_merge_rel_c_program.
#[local] Existing Instance glibc_slist_multi_merge_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_multi_merge_rel_goal.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_multi_merge_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_multi_merge_rel_lib.
Local Open Scope sac.

Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_1_1 : glibc_slist_clean_multi_merge_entail_wit_1_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_left (sll_zero x l1 PreH2).
  subst_eqs.
  sep_apply_left (sll_not_zero y l2 PreH1).
  Intros local_y local_x l0.
  subst_eqs.
  Exists nil. Exists (local_x :: l0). Exists nil. Exists l3.
  split_pure_spatial.
  - unfold sllseg, sll.
    Exists local_y.
    split_pure_spatial.
    + cancel (&( y # "list" ->ₛ"data") # Int |-> local_x).
      cancel (&( y # "list" ->ₛ"next") # Ptr |-> local_y).
      cancel.
    + split_pures; dump_pre_spatial; try unfold NULL in *; auto.
  - split_pures.
    + dump_pre_spatial.
      unfold glibc_slist_clean_multi_merge_M in PreH3 at 1.
      prog_nf in PreH3.
      unfold glibc_slist_clean_multi_merge_M_loop_before in PreH3 at 1.
      prog_nf in PreH3.
      unfold glibc_slist_clean_multi_merge_M_loop.
      prog_nf.
      exact PreH3.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_entail_wit_1_2 : glibc_slist_clean_multi_merge_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  sep_apply_left (sll_not_zero x l1 PreH1).
  Intros local_y local_x l0.
  subst_eqs.
  Exists nil. Exists (local_x :: l0). Exists l2. Exists l3.
  split_pure_spatial.
  - cancel.
    unfold sllseg, sll.
    Exists local_y.
    split_pure_spatial.
    + cancel (&( x # "list" ->ₛ"data") # Int |-> local_x).
      cancel (&( x # "list" ->ₛ"next") # Ptr |-> local_y).
      cancel.
    + split_pures; dump_pre_spatial; try unfold NULL in *; auto.
  - split_pures.
    + dump_pre_spatial.
      unfold glibc_slist_clean_multi_merge_M in PreH3 at 1.
      prog_nf in PreH3.
      unfold glibc_slist_clean_multi_merge_M_loop_before in PreH3 at 1.
      prog_nf in PreH3.
      unfold glibc_slist_clean_multi_merge_M_loop.
      prog_nf.
      exact PreH3.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
Qed.
