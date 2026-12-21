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

Lemma proof_of_glibc_slist_clean_multi_merge_return_wit_1 : glibc_slist_clean_multi_merge_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1_2 ++ l2).
  split_pure_spatial.
  - sep_apply_left (sll_zero 0 l3 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l4 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l1 eq_refl). Intros.
    subst l3. subst l4. subst l1.
    sep_apply_left (sllseg_sll x_2 cursor l1_2 l2).
    cancel.
  - sep_apply_left (sll_zero 0 l3 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l4 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l1 eq_refl). Intros.
    subst l3. subst l4. subst l1.
    split_pure_and_solve.
    unfold glibc_slist_clean_multi_merge_M_loop in PreH3 at 1. prog_nf in PreH3.
    unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH3 at 1. prog_nf in PreH3.
    unfold_loop in PreH3. prog_nf in PreH3.
    unfold glibc_slist_clean_multi_merge_M_loop_body in PreH3 at 1. prog_nf in PreH3.
    safe_choice_l PreH3.
    + unfold glibc_slist_clean_multi_merge_M_loop_M1 in PreH3 at 1. prog_nf in PreH3.
      unfold break in PreH3 at 1. prog_nf in PreH3.
      dump_pre_spatial. exact PreH3.
    + unfold glibc_slist_clean_multi_merge_guardP. simpl.
      tauto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_return_wit_2 : glibc_slist_clean_multi_merge_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1 ++ l2).
  split_pure_spatial.
  - sep_apply_left (sll_zero 0 l3 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l4 eq_refl). Intros.
    subst l3. subst l4.
    sep_apply_left (sllseg_sll x_2 cursor l1 l2).
    cancel.
  - sep_apply_left (sll_zero 0 l3 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l4 eq_refl). Intros.
    subst l3. subst l4.
    split_pure_and_solve.
    unfold glibc_slist_clean_multi_merge_M_loop in PreH3 at 1. prog_nf in PreH3.
    unfold glibc_slist_clean_multi_merge_M_loop_aux in PreH3 at 1. prog_nf in PreH3.
    unfold_loop in PreH3. prog_nf in PreH3.
    unfold glibc_slist_clean_multi_merge_M_loop_body in PreH3 at 1. prog_nf in PreH3.
    safe_choice_l PreH3.
    + unfold glibc_slist_clean_multi_merge_M_loop_M1 in PreH3 at 1. prog_nf in PreH3.
      unfold break in PreH3 at 1. prog_nf in PreH3.
      dump_pre_spatial. exact PreH3.
    + unfold glibc_slist_clean_multi_merge_guardP. simpl.
      tauto.
Qed.
Lemma proof_of_glibc_slist_clean_multi_merge_return_wit_3 : glibc_slist_clean_multi_merge_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists l3.
  split_pure_spatial.
  - sep_apply_left (sll_zero 0 l1 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l2 eq_refl). Intros.
    subst l1. subst l2.
    cancel.
  - sep_apply_left (sll_zero 0 l1 eq_refl). Intros.
    sep_apply_left (sll_zero 0 l2 eq_refl). Intros.
    subst l1. subst l2.
    split_pure_and_solve.
    unfold glibc_slist_clean_multi_merge_M in PreH3 at 1. prog_nf in PreH3.
    unfold glibc_slist_clean_multi_merge_M_loop_before in PreH3 at 1. prog_nf in PreH3.
    dump_pre_spatial. exact PreH3.
Qed.

Lemma proof_of_glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (MonadErr.nrm
    (glibc_slist_clean_multi_merge_M
      l1 l2 l3) tt).
  Exists l1.
  Exists l2.
  Exists l3.
  split_pure_spatial.
  - cancel (sll x l1).
    cancel (sll y l2).
    cancel (sll z l3).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l4.
    Intros.
    Exists l4.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
    destruct (@Hoare_safeexec_compose unit (list Z)
                ATrue
                (glibc_slist_clean_multi_merge_M
                  l1 l2 l3)
                (fun r _ =>
                  Permutation r
                    (app (app l1 l2)
                      l3))
                (glibc_slist_clean_multi_merge_M_Hoare
                  l1 l2
                  l3)
                ATrue l4 tt H I) as [sigma' [Hperm _]].
    exact Hperm.
  - dump_pre_spatial.
    apply safeExec_monad_Atrue_finnal.
    destruct (glibc_slist_clean_multi_merge_M_Hoare
      l1 l2 l3) as [_ Herr].
    intro Herr0.
    eapply Herr; [exact I | exact Herr0].
Qed.
