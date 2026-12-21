From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_merge_rel_c_program.
#[local] Existing Instance glibc_slist_merge_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_merge_rel_goal.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_merge_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_merge_rel_lib.
Local Open Scope sac.

Lemma proof_of_glibc_slist_clean_merge_entail_wit_1 : glibc_slist_clean_merge_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (@nil Z : list Z).
  Exists l1.
  Exists l2.
  split_pure_spatial.
  - simpl.
    repeat (split_pure_spatial || split_pures).
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pure_and_solve.
    prop_apply (sll_not_zero' x l1 PreH1).
    Intros.
    destruct l1 as [| a l1_tail]; [contradiction|].
    unfold glibc_slist_clean_merge_M in PreH2. simpl in PreH2.
    unfold glibc_slist_clean_merge_M_loop.
    rewrite bind_ret_l in PreH2.
    dump_pre_spatial.
    exact PreH2.
Qed.
Lemma proof_of_glibc_slist_clean_merge_entail_wit_2 : glibc_slist_clean_merge_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1 ++ x_3 :: x_2 :: nil).
  Exists l0_2.
  Exists l0.
  split_pure_spatial.
  - sep_apply (sllseg_len1 cursor x_3 y PreH6).
    sep_apply (sllseg_len1 y x_2 y_3 PreH4).
    sep_apply (sllseg_sllseg cursor y y_3 (x_3 :: nil) (x_2 :: nil)).
    sep_apply (sllseg_sllseg head cursor y_3 l1 (x_3 :: x_2 :: nil)).
    sep_apply (store_ptr_undef_store_ptr (&( "node")) y).
    cancel.
  - split_pure_and_solve.
    prop_apply (sll_not_zero' y_3 l0_2 PreH1).
    Intros.
    destruct l0_2 as [| l0_head l0_tail]; [contradiction|].
    unfold glibc_slist_clean_merge_M_loop in PreH5.
    unfold glibc_slist_clean_merge_M_loop.
    prog_nf in PreH5.
    unfold glibc_slist_clean_merge_M_loop_aux in PreH5.
    prog_nf in PreH5.
    unfold_loop in PreH5.
    prog_nf in PreH5.
    unfold glibc_slist_clean_merge_M_loop_body in PreH5.
    prog_nf in PreH5.
    unfold glibc_slist_clean_merge_guardP in PreH5.
    prog_nf in PreH5.
    safe_choice_r PreH5.
    unfold glibc_slist_clean_merge_M_loop_M2 in PreH5.
    unfold continue in PreH5.
    simpl in PreH5.
    prog_nf in PreH5.
    dump_pre_spatial.
    exact PreH5.
    discriminate.
Qed.
Lemma proof_of_glibc_slist_clean_merge_return_wit_1 : glibc_slist_clean_merge_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1 ++ l2).
  split_pure_spatial.
  - sep_apply (sll_zero 0 l3 ltac:(auto)).
    Intros.
    subst l3.
    sep_apply (sllseg_sll head cursor l1 l2).
    cancel.
  - split_pure_and_solve.
    sep_apply_left (sll_zero 0 l3 ltac:(auto)).
    Intros.
    subst l3.
    unfold glibc_slist_clean_merge_M_loop in PreH2.
    prog_nf in PreH2.
    unfold glibc_slist_clean_merge_M_loop_aux in PreH2.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold glibc_slist_clean_merge_M_loop_body in PreH2.
    prog_nf in PreH2.
    unfold glibc_slist_clean_merge_guardP in PreH2.
    prog_nf in PreH2.
    safe_choice_l PreH2.
    unfold glibc_slist_clean_merge_M_loop_M1 in PreH2.
    unfold break in PreH2.
    unfold glibc_slist_clean_merge_M_after_loop in PreH2.
    unfold glibc_slist_clean_merge_M_loop_end in PreH2.
    prog_nf in PreH2. 
    dump_pre_spatial.
    exact PreH2.
Qed.
Lemma proof_of_glibc_slist_clean_merge_return_wit_2 : glibc_slist_clean_merge_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists (l1 ++ (x_3 :: x_2 :: nil) ++ l0).
  split_pure_spatial.
  - sep_apply (sll_zero 0 l0_2 ltac:(auto)).
    Intros.
    sep_apply (sllseg_len1 y x_2 y_2 PreH4).
    sep_apply (sllseg_len1 cursor x_3 y PreH6).
    sep_apply (sllseg_sllseg cursor y y_2 (x_3 :: nil) (x_2 :: nil)).
    sep_apply (sllseg_sllseg head cursor y_2 l1 (x_3 :: x_2 :: nil)).
    sep_apply (sllseg_sll head y_2 (l1 ++ x_3 :: x_2 :: nil) l0).
    replace ((l1 ++ x_3 :: x_2 :: nil) ++ l0) with
      (l1 ++ (x_3 :: x_2 :: nil) ++ l0).
    2: { rewrite app_assoc. reflexivity. }
    cancel.
  - split_pure_and_solve.
    sep_apply_left (sll_zero 0 l0_2 ltac:(auto)).
    Intros.
    subst l0_2.
    unfold glibc_slist_clean_merge_M_loop in PreH5.
    unfold glibc_slist_clean_merge_M_loop.
    prog_nf in PreH5.
    unfold glibc_slist_clean_merge_M_loop_aux in PreH5.
    prog_nf in PreH5.
    unfold_loop in PreH5.
    prog_nf in PreH5.
    unfold glibc_slist_clean_merge_M_loop_body in PreH5.
    prog_nf in PreH5.
    unfold glibc_slist_clean_merge_guardP in PreH5.
    prog_nf in PreH5.
    safe_choice_r PreH5.
    unfold glibc_slist_clean_merge_M_loop_M2 in PreH5.
    unfold break in PreH5.
    unfold glibc_slist_clean_merge_M_after_loop in PreH5.
    unfold glibc_slist_clean_merge_M_loop_end in PreH5.
    prog_nf in PreH5.
    dump_pre_spatial.
    exact PreH5.
    discriminate.
Qed.
Lemma proof_of_glibc_slist_clean_merge_return_wit_3 : glibc_slist_clean_merge_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst_eqs.
  Exists l2.
  split_pure_spatial.
  - sep_apply (sll_zero 0 l1 ltac:(auto)).
    Intros_p Hnil.
    subst l1.
    cancel.
  - split_pure_and_solve.
    sep_apply_left (sll_zero 0 l1 ltac:(auto)).
    Intros.
    subst l1.
    unfold glibc_slist_clean_merge_M in PreH2.
    simpl in PreH2.
    rewrite bind_ret_l in PreH2.
    dump_pre_spatial.
    exact PreH2.
Qed.

Lemma proof_of_glibc_slist_clean_merge_low_level_spec_entail_high_level_spec : glibc_slist_clean_merge_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (MonadErr.nrm
    (glibc_slist_clean_merge_M
      l1 l2) tt).
  Exists l1.
  Exists l2.
  apply sepcon_cancel_end.
  - split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      apply safeExec_monad_Atrue_finnal.
      destruct (glibc_slist_clean_merge_M_Hoare
        l1 l2) as [_ Herr].
      intro Herr0.
      eapply Herr; [exact I | exact Herr0].
  - Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    cancel.
    Intros l3_2.
    Intros.
    Exists l3_2.
    destruct (@Hoare_safeexec_compose unit (list Z)
                ATrue
                (glibc_slist_clean_merge_M
                  l1 l2)
                (fun r _ =>
                  Permutation r
                    (app l1 l2))
                (glibc_slist_clean_merge_M_Hoare
                  l1 l2)
                ATrue l3_2 tt H I) as [sigma' [Hperm _]].
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. exact Hperm.
Qed.
