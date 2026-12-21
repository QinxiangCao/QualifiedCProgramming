From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_copy_rel_c_program.
#[local] Existing Instance glibc_slist_copy_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_copy_rel_goal.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_copy_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_copy_rel_lib.
Local Open Scope sac.

Lemma proof_of_glibc_slist_clean_copy_entail_wit_1 : glibc_slist_clean_copy_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists nil.
  Exists l1.
  Exists nil.
  split_pure_spatial.
  - simpl.
    cancel.
    repeat (split_pure_spatial || split_pures).
    + cancel.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
  - split_pure_and_solve.
    unfold glibc_slist_clean_copy_M in PreH1.
    unfold glibc_slist_clean_copy_M_loop_before in PreH1.
    prog_nf in PreH1.
    unfold glibc_slist_clean_copy_M_loop.
    dump_pre_spatial.
    exact PreH1.
Qed.
Lemma proof_of_glibc_slist_clean_copy_entail_wit_2 : glibc_slist_clean_copy_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists l1 l0 l3 x.
  split_pure_spatial.
  - simpl.
    Exists 0.
    cancel.
    repeat (split_pure_spatial || split_pures).
    + cancel (sllseg src node l1).
      cancel (&( node # "list" ->ₛ "data") # Int |-> x).
      cancel (&( node # "list" ->ₛ "next") # Ptr |-> y).
      cancel (&( retval # "list" ->ₛ "data") # Int |-> x).
      cancel (&( retval # "list" ->ₛ "next") # Ptr |-> 0).
      cancel.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. reflexivity.
  - split_pure_and_solve.
    unfold glibc_slist_clean_copy_M_loop in PreH6.
    prog_nf in PreH6.
    unfold glibc_slist_clean_copy_M_loop_aux in PreH6.
    prog_nf in PreH6.
    unfold_loop in PreH6.
    prog_nf in PreH6.
    unfold glibc_slist_clean_copy_M_loop_body in PreH6.
    prog_nf in PreH6.
    safe_choice_r PreH6.
    + prog_nf in PreH6.
      unfold glibc_slist_clean_copy_M_loop_M2 in PreH6 at 1.
      prog_nf in PreH6.
      safe_choice_r PreH6.
      { dump_pre_spatial.
        exact PreH6. }
    + simpl; congruence.
Qed. 
Lemma proof_of_glibc_slist_clean_copy_entail_wit_3 : glibc_slist_clean_copy_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (lprefix +:: v).
  Exists lrest.
  Exists l3.
  split_pure_spatial.
  - sep_apply_left (sllseg_len1 node v y PreH2).
    sep_apply_left (sllseg_sllseg src node y lprefix (v :: nil)).
    cancel.
    apply store_ptr_undef_store_ptr.
  - split_pure_and_solve.
    unfold residual_prog_in_glibc_slist_clean_copy_M_call_1 in PreH1 at 1.
    prog_nf in PreH1.
    unfold continue in PreH1 at 1.
    prog_nf in PreH1.
    unfold glibc_slist_clean_copy_M_loop.
    dump_pre_spatial.
    exact PreH1.
Qed. 
Lemma proof_of_glibc_slist_clean_copy_return_wit_1 : glibc_slist_clean_copy_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1 ++ l2).
  Exists l3.
  split_pure_spatial.
  - sep_apply_left (sllseg_sll src 0 l1 l2).
    cancel.
  - split_pure_and_solve.
    sep_apply_left (sll_zero 0 l2 eq_refl).
    Intros.
    subst_eqs.
    unfold glibc_slist_clean_copy_M_loop in PreH2 at 1.
    prog_nf in PreH2.
    unfold glibc_slist_clean_copy_M_loop_aux in PreH2 at 1.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold glibc_slist_clean_copy_M_loop_body in PreH2.
    prog_nf in PreH2.
    safe_choice_l PreH2.
	    + prog_nf in PreH2.
	      unfold glibc_slist_clean_copy_M_loop_M1 in PreH2 at 1.
	      prog_nf in PreH2.
	      unfold break in PreH2 at 1.
	      prog_nf in PreH2.
	      unfold glibc_slist_clean_copy_M_after_loop in PreH2 at 1.
	      prog_nf in PreH2.
	      unfold glibc_slist_clean_copy_M_loop_end in PreH2 at 1.
	      prog_nf in PreH2.
	      unfold maketuple.
	      dump_pre_spatial.
	      exact PreH2.
Qed. 
Lemma proof_of_glibc_slist_clean_copy_low_level_spec_entail_high_level_spec : glibc_slist_clean_copy_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (MonadErr.nrm
    (glibc_slist_clean_copy_M l1) tt).
  Exists l1.
  apply sepcon_cancel_end.
  - split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      apply safeExec_monad_Atrue_finnal.
      destruct (glibc_slist_clean_copy_M_Hoare
        l1) as [_ Herr].
      intro Herr0.
      eapply Herr; [exact I | exact Herr0].
  - Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    cancel.
    Intros l2_2.
    Intros l3.
    Intros.
    Exists l3.
    destruct (@Hoare_safeexec_compose unit (list Z * list Z)
                ATrue
                (glibc_slist_clean_copy_M l1)
                (fun r _ =>
                  let '(src_ret, copied_ret) := r in
                  src_ret = l1 /\
                  glibc_slist_clean_copy_result
                    l1 copied_ret)
                (glibc_slist_clean_copy_M_Hoare
                  l1)
                ATrue (maketuple l2_2 l3) tt H I)
      as [sigma' [Hret _]].
    unfold maketuple in Hret.
    destruct Hret as [Hsrc Hcopy].
    subst l2_2.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; exact Hcopy.
Qed.
