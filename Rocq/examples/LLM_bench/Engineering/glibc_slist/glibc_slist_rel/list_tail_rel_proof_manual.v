From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import list_tail_rel_c_program.
#[local] Existing Instance list_tail_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import list_tail_rel_goal.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import list_tail_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import list_tail_rel_lib.
Local Open Scope sac.

Lemma proof_of_list_tail_entail_wit_1 : list_tail_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists nil.
  Exists l1.
  split_pure_spatial.
  - simpl (sllseg x x nil).
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pure_and_solve.
    prop_apply (sll_not_zero' x l1 PreH1).
    Intros.
    unfold list_tail_M in PreH2 at 1.
    prog_nf in PreH2.
    unfold list_tail_M_loop_before in PreH2 at 1.
    prog_nf in PreH2.
    safe_step PreH2.
    unfold list_tail_M_loop, list_tail_M_loop_end.
    unfold list_tail_M_loop_end in PreH2.
    dump_pre_spatial.
    prog_nf in PreH2.
    prog_nf.
    exact PreH2.
Qed. 
Lemma proof_of_list_tail_entail_wit_2 : list_tail_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1 ++ x_3 :: nil).
  Exists l0.
  split_pure_spatial.
  - sep_apply_right (sllseg_sllseg x x_2 y l1 (x_3 :: nil)).
    cancel.
    sep_apply_right (sllseg_len1 x_2 x_3 y PreH4).
    cancel.
  - split_pure_and_solve.
    prop_apply (sll_not_zero' y l0 PreH1).
    Intros.
    unfold list_tail_M_loop in PreH3 at 1.
    prog_nf in PreH3.
    unfold list_tail_M_loop_aux in PreH3 at 1.
    prog_nf in PreH3.
    unfold_loop in PreH3.
    prog_nf in PreH3.
    unfold list_tail_M_loop_body in PreH3 at 1.
    prog_nf in PreH3.
    unfold list_tail_guardP in PreH3 at 1.
    prog_nf in PreH3.
    safe_choice_r PreH3.
    + unfold list_tail_M_loop_M2 in PreH3 at 1.
      prog_nf in PreH3.
      unfold continue in PreH3 at 1.
      prog_nf in PreH3.
      unfold list_tail_M_loop, list_tail_M_loop_end.
      dump_pre_spatial.
      prog_nf.
      exact PreH3.
Qed. 
Lemma proof_of_list_tail_return_wit_1 : list_tail_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists l1.
  Exists x_3.
  split_pure_spatial.
  - sep_apply_left (sll_zero 0 l0 eq_refl).
    Intros.
    cancel.
  - split_pure_and_solve.
    sep_apply_left (sll_zero 0 l0 eq_refl).
    Intros.
    unfold list_tail_M_loop in PreH3 at 1.
    prog_nf in PreH3.
    unfold list_tail_M_loop_aux in PreH3 at 1.
    prog_nf in PreH3.
    unfold_loop in PreH3.
    prog_nf in PreH3.
    unfold list_tail_M_loop_body in PreH3 at 1.
    prog_nf in PreH3.
    unfold list_tail_guardP in PreH3 at 1.
    prog_nf in PreH3.
    safe_choice_l PreH3.
    + unfold list_tail_M_loop_M1 in PreH3 at 1.
      prog_nf in PreH3.
      unfold break in PreH3 at 1.
      prog_nf in PreH3.
      unfold list_tail_M_loop_end.
      dump_pre_spatial.
      prog_nf.
      exact PreH3.
Qed. 

Lemma proof_of_list_tail_low_level_spec_entail_high_level_spec : list_tail_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (sll_not_zero' x l1 H).
  Intros.
  rename H0 into Hnonempty.
  Exists (MonadErr.nrm (list_tail_M l1) tt).
  Exists l1.
  apply sepcon_cancel_end.
  - repeat (split_pure_spatial || split_pures).
    + cancel.
    + dump_pre_spatial.
      apply safeExec_monad_Atrue_finnal.
      destruct (list_tail_M_Hoare l1 Hnonempty) as [_ Herr].
      intro Herr0.
      eapply Herr; [exact I | exact Herr0].
    + dump_pre_spatial. exact H.
  - Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    cancel.
    Intros l2_2.
    Intros v_2.
    Intros.
    Exists l2_2.
    Exists v_2.
    destruct (@Hoare_safeexec_compose unit (list Z * Z)
                ATrue
                (list_tail_M l1)
                (fun r _ => let '(prefix, last) := r in
                            l1 = prefix ++ (last :: nil))
                (list_tail_M_Hoare l1 Hnonempty)
                ATrue (maketuple l2_2 v_2) tt H0 I) as [sigma' [Hret _]].
    simpl in Hret.
    split_pure_spatial.
    + cancel.
      reflexivity.
    + split_pures; dump_pre_spatial; auto.
Qed.
