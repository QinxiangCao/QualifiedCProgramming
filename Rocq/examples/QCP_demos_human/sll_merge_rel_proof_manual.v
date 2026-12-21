From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_merge_rel_c_program.
#[local] Existing Instance sll_merge_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import sll_merge_rel_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_merge_rel_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_human.sll_merge_rel_lib.
Local Open Scope sac.

Lemma proof_of_merge_entail_wit_1_split_goal_1 : merge_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_entail_wit_1 : merge_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_merge_entail_wit_2_1 : merge_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l1 l2.
  Exists l1_new (y_data :: l2_new) (l3 ++ x_data :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic (sllbseg_len1 t x x_data PreH5).
    sep_apply_l_atomic (sllbseg_sllbseg (&("ret")) t (&(x # struct "list" ->ₛ "next")) l3 (x_data :: nil)).
    sep_apply_l_atomic (store_ptr_undef_store_ptr (&(x # struct "list" ->ₛ "next")) x_next).
    simpl sll. Exists y_next.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; exact PreH4].
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH6 at 1.
    prog_nf in PreH6.
    unfold_loop in PreH6.
    prog_nf in PreH6.
    unfold merge_body in PreH6 at 1.
    prog_nf in PreH6.
    safe_choice_l PreH6.
    + exact PreH6.
    + lia.
Qed.

Lemma proof_of_merge_entail_wit_2_2 : merge_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l1 l2.
  Exists (x_data :: l1_new) l2_new (l3 ++ y_data :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic (sllbseg_len1 t y y_data PreH4).
    sep_apply_l_atomic (sllbseg_sllbseg (&("ret")) t (&(y # struct "list" ->ₛ "next")) l3 (y_data :: nil)).
    sep_apply_l_atomic (store_ptr_undef_store_ptr (&(y # struct "list" ->ₛ "next")) y_next).
    simpl sll. Exists x_next.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; exact PreH5].
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH6 at 1.
    prog_nf in PreH6.
    unfold_loop in PreH6.
    prog_nf in PreH6.
    unfold merge_body in PreH6 at 1.
    prog_nf in PreH6.
    safe_choice_r PreH6.
    + exact PreH6.
    + lia.
Qed.

Lemma proof_of_merge_return_wit_1 : merge_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x l1 PreH1).
  Intros_p Hnil. subst l1.
  Exists (l3 ++ l2).
  split_pure_spatial.
  - sep_apply (sllseg_sll ret y l3 l2). cancel.
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH2 at 1.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold merge_body in PreH2 at 1.
    prog_nf in PreH2.
    exact PreH2.
Qed.

Lemma proof_of_merge_return_wit_2 : merge_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero y l2 PreH1).
  Intros_p Hnil. subst l2.
  Exists (l3 ++ l1).
  split_pure_spatial.
  - sep_apply (sllseg_sll ret x l3 l1). cancel.
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH3 at 1.
    prog_nf in PreH3.
    unfold_loop in PreH3.
    prog_nf in PreH3.
    unfold merge_body in PreH3 at 1.
    prog_nf in PreH3.
    destruct l1; prog_nf in PreH3; exact PreH3.
Qed.

Lemma proof_of_merge_which_implies_wit_3 : merge_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sllbseg_2_sllseg (&("ret")) t u l3).
  Intros retv. Exists retv. cancel.
Qed.

Lemma proof_of_split_rec_return_wit_1_split_goal_1 : split_rec_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x l PreH1).
  Intros_p Hl. subst l.
  dump_pre_spatial.
  unfold split_rec_rel in PreH2.
  erewrite (program_para_equiv split_rec_rel_unfold) in PreH2.
  cbn [split_rec_rel_f] in PreH2.
  prog_nf in PreH2.
  exact PreH2.
Qed.

Lemma proof_of_split_rec_return_wit_1_split_goal_spatial : split_rec_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x l PreH1).
  Intros_p Hl.
  cancel.
Qed.

Lemma proof_of_split_rec_return_wit_1 : split_rec_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_split_rec_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_split_rec_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_split_rec_return_wit_2_split_goal_1 : split_rec_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_split_rec_return_wit_2 : split_rec_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_split_rec_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_split_rec_which_implies_wit_2_split_goal_1 : split_rec_which_implies_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  unfold split_rec_rel in PreH1.
  erewrite (program_para_equiv split_rec_rel_unfold) in PreH1.
  cbn [split_rec_rel_f] in PreH1.
  prog_nf in PreH1.
  exact PreH1.
Qed.

Lemma proof_of_split_rec_which_implies_wit_2 : split_rec_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_split_rec_which_implies_wit_2_split_goal_1.
Qed.

Lemma proof_of_merge_sort_entail_wit_1_split_goal_1 : merge_sort_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (mergesortrec_unfold l) in PreH1.
  unfold mergesortrec_f in PreH1.
  prog_nf in PreH1.
  exact PreH1.
Qed.

Lemma proof_of_merge_sort_entail_wit_1 : merge_sort_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_merge_sort_entail_wit_2_split_goal_1 : merge_sort_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_merge_sort_entail_wit_2 : merge_sort_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (sll_not_zero' q_v s2 PreH1).
  Intros_p Hnonempty.
  Exists s1 s2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold applyf, maketuple, mergesortrec_loc0 in PreH2.
      prog_nf in PreH2.
      destruct s2; [contradiction | exact PreH2].
    + dump_pre_spatial. exact PreH1.
Qed.

Lemma proof_of_merge_sort_entail_wit_3_split_goal_1 : merge_sort_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort_entail_wit_3 : merge_sort_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_merge_sort_entail_wit_4_split_goal_1 : merge_sort_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort_entail_wit_4 : merge_sort_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_merge_sort_return_wit_2_split_goal_1 : merge_sort_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero q_v s2).
  - dump_pre_spatial. exact PreH1.
  - Intros_p Hnil.
    dump_pre_spatial.
    subst s2.
    unfold applyf, maketuple, mergesortrec_loc0 in PreH2.
    prog_nf in PreH2.
    exact PreH2.
Qed.

Lemma proof_of_merge_sort_return_wit_2_split_goal_spatial : merge_sort_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero q_v s2).
  - dump_pre_spatial. exact PreH1.
  - Intros_p Hnil.
    cancel.
Qed.

Lemma proof_of_merge_sort_return_wit_2 : merge_sort_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_sort_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_merge_sort_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_merge_sort_partial_solve_wit_3_pure_split_goal_1 : merge_sort_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort_partial_solve_wit_3_pure : merge_sort_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_entail_wit_1_split_goal_1 : merge_sort3_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (gmergesortrec_unfold l) in PreH4.
  unfold gmergesortrec_f in PreH4.
  prog_nf in PreH4.
  rewrite (split_rel_refine_ext_split l).
  safe_choice_r PreH4.
  - exact PreH4.
  - lia.
Qed.

Lemma proof_of_merge_sort3_entail_wit_1 : merge_sort3_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_entail_wit_2_split_goal_1 : merge_sort3_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_entail_wit_2 : merge_sort3_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_entail_wit_3_split_goal_1 : merge_sort3_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_entail_wit_3 : merge_sort3_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_entail_wit_4_split_goal_1 : merge_sort3_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_entail_wit_4 : merge_sort3_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_return_wit_2_split_goal_1 : merge_sort3_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply generalized_small_return__generalized_results; eauto; lia.
Qed.

Lemma proof_of_merge_sort3_return_wit_2 : merge_sort3_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_partial_solve_wit_5_pure_split_goal_1 : merge_sort3_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_partial_solve_wit_5_pure : merge_sort3_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : merge_sort3_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r => weakestpre (c r) X).
  split_pure_spatial.
  - cancel.
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros out.
    Exists out.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      unfold applyf.
      match goal with
      | Hr : safeExec _ (ret _) _ |- _ =>
          apply safeExec_ret in Hr; destruct Hr as [st [Hp Hw]];
          exists st; split; [exact Hp | exact Hw]
      end.
  - split_pures; dump_pre_spatial; try assumption.
    destruct H0 as [st [Hp Hw]].
    unfold safe in Hw.
    rewrite wp_bind in Hw.
    exists st; split; [exact Hp | exact Hw].
Qed.

Lemma proof_of_merge_sort3_low_level_spec_entail_high_level_spec : merge_sort3_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l.
  Exists (fun r (_ : unit) => Permutation l r /\ incr r).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l0_2. Intros.
    match goal with Hret : safeExec _ (ret _) _ |- _ =>
      apply safeExec_ret in Hret as (s & _ & Hresult)
    end.
    sets_unfold in Hresult.
    Exists l0_2.
    split_pure_spatial.
    + cancel (sll retval l0_2).
    + split_pures; dump_pre_spatial; tauto.
  - split_pures; dump_pre_spatial; try assumption.
    apply generalized_correct_safe__generalized_results.
Qed.

Lemma proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : merge_sort2_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r => weakestpre (c r) X).
  split_pure_spatial.
  - cancel.
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros out.
    Exists out.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      unfold applyf.
      match goal with
      | Hr : safeExec _ (ret _) _ |- _ =>
          apply safeExec_ret in Hr; destruct Hr as [st [Hp Hw]];
          exists st; split; [exact Hp | exact Hw]
      end.
  - split_pures; dump_pre_spatial; try assumption.
    destruct H as [st [Hp Hw]].
    unfold safe in Hw.
    rewrite wp_bind in Hw.
    exists st; split; [exact Hp | exact Hw].
Qed.

Lemma proof_of_merge_sort2_low_level_spec_entail_high_level_spec : merge_sort2_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l.
  Exists (fun r (_ : unit) => Permutation l r /\ incr r).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l0_2. Intros.
    match goal with Hret : safeExec _ (ret _) _ |- _ =>
      apply safeExec_ret in Hret as (s & _ & Hresult)
    end.
    sets_unfold in Hresult.
    Exists l0_2.
    split_pure_spatial.
    + cancel (sll retval l0_2).
    + split_pures; dump_pre_spatial; tauto.
  - split_pures; dump_pre_spatial; try assumption.
    apply generalized_correct_safe__generalized_results.
Qed.

Lemma proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : merge_sort_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r => weakestpre (c r) X).
  split_pure_spatial.
  - cancel.
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros out.
    Exists out.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      unfold applyf.
      match goal with
      | Hr : safeExec _ (ret _) _ |- _ =>
          apply safeExec_ret in Hr; destruct Hr as [st [Hp Hw]];
          exists st; split; [exact Hp | exact Hw]
      end.
  - split_pures; dump_pre_spatial; try assumption.
    destruct H as [st [Hp Hw]].
    unfold safe in Hw.
    rewrite wp_bind in Hw.
    exists st; split; [exact Hp | exact Hw].
Qed.

Lemma proof_of_merge_sort_low_level_spec_entail_high_level_spec : merge_sort_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r (_ : unit) => Permutation l r /\ incr r).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l0_2.
    match goal with H : safeExec _ _ _ |- _ => rename H into Hret end.
    apply safeExec_ret in Hret.
    destruct Hret as [s [_ [Hperm Hincr]]].
    Exists l0_2.
    split_pure_spatial.
    + cancel (sll retval l0_2).
    + split_pures; dump_pre_spatial; assumption.
  - dump_pre_spatial. apply ordinary_correct_safe__ordinary_result.
Qed.

Lemma proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : split_rec_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros pv qv.
  Exists l l1 l2 (fun r => weakestpre (c r) X).
  Exists pv qv.
  split_pure_spatial.
  - cancel (sll x l).
    cancel (store_ptr p pv).
    cancel (sll pv l1).
    cancel (store_ptr q qv).
    cancel (sll qv l2).
    apply derivable1_wand_sepcon_adjoint.
    Intros s1 s2 pv2 qv2.
    Exists s1 s2 pv2 qv2.
    split_pure_spatial.
    + cancel (sll pv2 s1).
      cancel (sll qv2 s2).
      cancel.
    + dump_pre_spatial.
      unfold applyf.
      match goal with
      | Hr : safeExec _ (ret _) _ |- _ =>
          apply safeExec_ret in Hr; destruct Hr as [st [Hp Hw]];
          exists st; split; [exact Hp | exact Hw]
      end.
  - dump_pre_spatial.
    destruct H as [st [Hp Hw]].
    unfold safe in Hw.
    rewrite wp_bind in Hw.
    exists st; split; [exact Hp | exact Hw].
Qed.

Lemma proof_of_split_rec_low_level_spec_entail_high_level_spec : split_rec_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros p_v q_v.
  Exists l (@nil Z) (@nil Z) X.
  Exists p_v q_v.
  split_pure_spatial.
  - cancel (sll x l).
    cancel (p # Ptr |-> p_v).
    cancel (sll p_v nil).
    cancel (q # Ptr |-> q_v).
    cancel (sll q_v nil).
    apply derivable1_wand_sepcon_adjoint.
    normalize.
    Intros s1 s2 pv qv.
    Exists s1 s2 pv qv.
    split_pure_spatial.
    + cancel (p # Ptr |-> pv).
      cancel (sll pv s1).
      cancel (q # Ptr |-> qv).
      cancel (sll qv s2).
    + dump_pre_spatial. assumption.
  - dump_pre_spatial. exact H.
Qed.
