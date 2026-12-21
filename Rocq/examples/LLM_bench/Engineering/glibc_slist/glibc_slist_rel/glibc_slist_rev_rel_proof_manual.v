From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_rev_rel_c_program.
#[local] Existing Instance glibc_slist_rev_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_rev_rel_goal.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_rev_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_rev_rel_lib.
Local Open Scope sac.


Lemma proof_of_glibc_slist_clean_rev_entail_wit_1 : glibc_slist_clean_rev_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists nil.
  Exists l1.
  split_pure_spatial.
  - simpl sll.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pure_and_solve.
    unfold glibc_slist_clean_rev_M in PreH1 at 1.
    prog_nf in PreH1.
    unfold glibc_slist_clean_rev_M_loop_before in PreH1 at 1.
    prog_nf in PreH1.
    dump_pre_spatial.
    unfold glibc_slist_clean_rev_M_loop.
    unfold glibc_slist_clean_rev_M_loop_end.
    prog_nf.
    exact PreH1.
Qed.


Lemma proof_of_glibc_slist_clean_rev_entail_wit_2 : glibc_slist_clean_rev_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (x_2 :: l1).
  Exists l0.
  split_pure_spatial.
  - simpl sll.
    Exists w.
    split_pure_spatial.
    + sep_apply (store_ptr_undef_store_ptr &("t") y).
      simpl eval_addr_expr. cancel.
    + dump_pre_spatial. exact PreH2.
  - split_pure_and_solve.
    unfold glibc_slist_clean_rev_M_loop in PreH3 at 1.
    prog_nf in PreH3.
    unfold glibc_slist_clean_rev_M_loop_aux in PreH3 at 1.
    prog_nf in PreH3.
    unfold_loop in PreH3.
    prog_nf in PreH3.
    unfold glibc_slist_clean_rev_M_loop_body in PreH3 at 1.
    prog_nf in PreH3.
    unfold glibc_slist_clean_rev_guardP in PreH3 at 1.
    prog_nf in PreH3.
    safe_choice_r PreH3.
    + dump_pre_spatial.
      unfold glibc_slist_clean_rev_M_loop_M2 in PreH3 at 1.
      prog_nf in PreH3.
      unfold continue in PreH3 at 1.
      prog_nf in PreH3.
      unfold glibc_slist_clean_rev_M_loop.
      unfold glibc_slist_clean_rev_M_loop_end.
      prog_nf.
      exact PreH3.
    + unfold glibc_slist_clean_rev_guardP.
      simpl.
      congruence.
Qed.

Lemma proof_of_glibc_slist_clean_rev_return_wit_1 : glibc_slist_clean_rev_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists l1.
  split_pure_spatial.
  - sep_apply_left (sll_zero 0 l2 eq_refl).
    Intros.
    cancel.
  - split_pure_and_solve.
    sep_apply_left (sll_zero 0 l2 eq_refl).
    Intros.
    subst_eqs.
    unfold glibc_slist_clean_rev_M_loop in PreH2 at 1.
    prog_nf in PreH2.
    unfold glibc_slist_clean_rev_M_loop_aux in PreH2 at 1.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold glibc_slist_clean_rev_M_loop_body in PreH2 at 1.
    prog_nf in PreH2.
    unfold glibc_slist_clean_rev_guardP in PreH2 at 1.
    prog_nf in PreH2.
    safe_choice_l PreH2.
    dump_pre_spatial.
    unfold glibc_slist_clean_rev_M_loop_M1 in PreH2 at 1.
    prog_nf in PreH2.
    unfold break in PreH2 at 1.
    prog_nf in PreH2.
    exact PreH2.
Qed.

Lemma proof_of_glibc_slist_clean_rev_low_level_spec_entail_high_level_spec : glibc_slist_clean_rev_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (MonadErr.nrm (glibc_slist_clean_rev_M l1) tt).
  Exists l1.
  apply sepcon_cancel_end.
  - split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      apply safeExec_monad_Atrue_finnal.
      destruct (glibc_slist_clean_rev_M_Hoare l1) as [_ Herr].
      intro Herr0.
      eapply Herr; [exact I | exact Herr0].
  - Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    cancel.
    Intros l2.
    Intros.
    destruct (@Hoare_safeexec_compose unit (list Z)
                ATrue
                (glibc_slist_clean_rev_M l1)
                (fun r _ => r = rev l1)
                (glibc_slist_clean_rev_M_Hoare l1)
                ATrue l2 tt H I) as [sigma' [Hret _]].
    subst l2.
    cancel.
Qed.
