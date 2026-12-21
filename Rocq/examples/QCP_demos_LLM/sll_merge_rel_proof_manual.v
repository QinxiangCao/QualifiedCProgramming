From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_merge_rel_c_program.
#[local] Existing Instance sll_merge_rel_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import sll_merge_rel_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_merge_rel_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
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

Lemma proof_of_merge_entail_wit_3_1 : merge_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l1_new. Exists (ydata :: l2_new). Exists (l3 ++ (xdata :: nil))%list.
  simpl sll. Exists ynext.
  repeat (split_pure_spatial || split_pures).
  + cancel (sll xnext l1_new).
    cancel (sll ynext l2_new).
    sep_apply_l_atomic (sllbseg_len1 t x xdata).
    * dump_pre_spatial. exact PreH3.
    * sep_apply_l_atomic (store_ptr_undef_store_ptr (&((x) # struct "list" ->ₛ"next")) xnext).
      sep_apply_l_atomic (sllbseg_sllbseg (&( "ret")) t (&((x) # struct "list" ->ₛ"next")) l3 (xdata :: nil)).
      simpl eval_addr_expr. repeat progress cancel.
  + dump_pre_spatial.
    rewrite PreH5 in PreH2.
    rewrite PreH6 in PreH2.
    unfold merge_from_mid_rel in PreH2 at 1.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold merge_body in PreH2 at 1.
    prog_nf in PreH2.
    safe_choice_l PreH2; try lia.
    exact PreH2.
  + dump_pre_spatial. exact PreH4.
Qed.

Lemma proof_of_merge_entail_wit_3_2 : merge_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (xdata :: l1_new). Exists l2_new. Exists (l3 ++ (ydata :: nil))%list.
  simpl sll. Exists xnext.
  repeat (split_pure_spatial || split_pures).
  + cancel (sll xnext l1_new).
    cancel (sll ynext l2_new).
    sep_apply_l_atomic (sllbseg_len1 t y ydata).
    * dump_pre_spatial. exact PreH4.
    * sep_apply_l_atomic (store_ptr_undef_store_ptr (&((y) # struct "list" ->ₛ"next")) ynext).
      sep_apply_l_atomic (sllbseg_sllbseg (&( "ret")) t (&((y) # struct "list" ->ₛ"next")) l3 (ydata :: nil)).
      simpl eval_addr_expr. repeat progress cancel.
  + dump_pre_spatial.
    rewrite PreH5 in PreH2.
    rewrite PreH6 in PreH2.
    unfold merge_from_mid_rel in PreH2 at 1.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold merge_body in PreH2 at 1.
    prog_nf in PreH2.
    safe_choice_r PreH2; try lia.
    exact PreH2.
  + dump_pre_spatial. exact PreH3.
Qed.

Lemma proof_of_merge_entail_wit_4_1 : merge_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero x l1 ltac:(assumption)).
  Intros_p Hnil. subst l1.
  sep_apply (sllbseg_2_sllseg (&("ret")) t y l3).
  Intros r.
  Exists (l3 ++ l2) r.
  split_pure_spatial.
  - sep_apply (sllseg_sll r y l3 l2). cancel.
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH2 at 1.
    prog_nf in PreH2.
    unfold_loop in PreH2.
    prog_nf in PreH2.
    unfold merge_body in PreH2 at 1.
    prog_nf in PreH2.
    exact PreH2.
Qed.

Lemma proof_of_merge_entail_wit_4_2 : merge_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (sll_zero y l2 ltac:(assumption)).
  Intros_p Hnil. subst l2.
  sep_apply (sllbseg_2_sllseg (&("ret")) t x l3).
  Intros r.
  Exists (l3 ++ l1) r.
  split_pure_spatial.
  - sep_apply (sllseg_sll r x l3 l1). cancel.
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH3 at 1.
    prog_nf in PreH3.
    unfold_loop in PreH3.
    prog_nf in PreH3.
    destruct l1; unfold merge_body in PreH3 at 1; prog_nf in PreH3; exact PreH3.
Qed.

Lemma proof_of_split_rec_entail_wit_2_split_goal_1 : split_rec_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l.
  apply split_rel_eval_xnotnil.
  exact PreH2.
Qed.

Lemma proof_of_split_rec_entail_wit_2 : split_rec_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_split_rec_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_split_rec_return_wit_1_split_goal_1 : split_rec_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero x l PreH1).
  Intros_p Hnil.
  subst l.
  dump_pre_spatial.
  unfold split_rec_rel in PreH2.
  prog_nf in PreH2.
  erewrite (program_para_equiv split_rec_rel_unfold) in PreH2.
  unfold split_rec_rel_f in PreH2.
  prog_nf in PreH2.
  exact PreH2.
Qed.

Lemma proof_of_split_rec_return_wit_1_split_goal_spatial : split_rec_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (sll_zero x l PreH1).
  Intros_p Hnil.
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

Lemma proof_of_merge_sort_entail_wit_3_split_goal_1 : merge_sort_entail_wit_3_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
rewrite (mergesortrec_unfold l) in PreH5.
exact PreH5.
Qed.

Lemma proof_of_merge_sort_entail_wit_3 : merge_sort_entail_wit_3.
Proof.
aggressive_pre_process.
Goal_apply proof_of_merge_sort_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_merge_sort_entail_wit_4_split_goal_1 : merge_sort_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_merge_sort_entail_wit_4 : merge_sort_entail_wit_4.
Proof.
LLM_pre_process ltac:(lia || int_auto).
prop_apply_p (sll_not_zero' qv' s2 PreH1).
Intros_p Hnonempty.
Exists s1 s2.
split_pure_spatial.
- cancel.
- split_pures; dump_pre_spatial.
  + exact PreH1.
  + unfold applyf, maketuple, mergesortrec_loc0 in PreH2.
    prog_nf in PreH2.
    destruct s2; [contradiction | exact PreH2].
Qed.

Lemma proof_of_merge_sort_entail_wit_5_split_goal_1 : merge_sort_entail_wit_5_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_merge_sort_entail_wit_5 : merge_sort_entail_wit_5.
Proof.
aggressive_pre_process.
Goal_apply proof_of_merge_sort_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_merge_sort_entail_wit_6_split_goal_1 : merge_sort_entail_wit_6_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_merge_sort_entail_wit_6 : merge_sort_entail_wit_6.
Proof.
aggressive_pre_process.
Goal_apply proof_of_merge_sort_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_merge_sort_return_wit_2_split_goal_1 : merge_sort_return_wit_2_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
sep_apply_l_atomic (sll_zero qv' s2 PreH1).
Intros_p Hnil.
subst s2.
dump_pre_spatial.
unfold applyf, maketuple, mergesortrec_loc0 in PreH2.
prog_nf in PreH2.
exact PreH2.
Qed.

Lemma proof_of_merge_sort_return_wit_2_split_goal_spatial : merge_sort_return_wit_2_split_goal_spatial.
Proof.
LLM_pre_process ltac:(lia || int_auto).
sep_apply_l_atomic (sll_zero qv' s2 PreH1).
Intros_p Hnil.
cancel.
Qed.

Lemma proof_of_merge_sort_return_wit_2 : merge_sort_return_wit_2.
Proof.
aggressive_pre_process.
- Goal_apply proof_of_merge_sort_return_wit_2_split_goal_spatial.
- Goal_apply proof_of_merge_sort_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_merge_sort_partial_solve_wit_1_pure_split_goal_1 : merge_sort_partial_solve_wit_1_pure_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_merge_sort_partial_solve_wit_1_pure : merge_sort_partial_solve_wit_1_pure.
Proof.
aggressive_pre_process.
Goal_apply proof_of_merge_sort_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_entail_wit_3_split_goal_1 : merge_sort3_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (gmergesortrec_unfold l) in PreH7.
  unfold gmergesortrec_f in PreH7.
  prog_nf in PreH7.
  safe_choice_r PreH7.
  - change (safeExec ATrue (bind (ext_split l) gmergesortrec_loc0) X) in PreH7.
    setoid_rewrite <- (split_rel_refine_ext_split l) in PreH7.
    exact PreH7.
  - lia.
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

Lemma proof_of_merge_sort3_entail_wit_5_split_goal_1 : merge_sort3_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_entail_wit_5 : merge_sort3_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_entail_wit_6_split_goal_1 : merge_sort3_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_entail_wit_6 : merge_sort3_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_return_wit_2_split_goal_1 : merge_sort3_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (gmergesortrec_unfold l) in PreH6.
  unfold gmergesortrec_f in PreH6.
  prog_nf in PreH6.
  safe_choice_l PreH6.
  eapply (safeExec_prorefine (ext_sort l) (return l0)).
  - unfold StateRelMonad.ret, ext_sort.
    sets_unfold.
    intros s a s' [Ha Hs].
    subst.
    split; assumption.
  - exact PreH6.
Qed.

Lemma proof_of_merge_sort3_return_wit_2 : merge_sort3_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_partial_solve_wit_3_pure_split_goal_1 : merge_sort3_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_sort3_partial_solve_wit_3_pure : merge_sort3_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_sort3_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_merge_sort3_low_level_spec_entail_low_level_spec_aux : merge_sort3_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r => weakestpre (c r) X).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros lout. match goal with H : safeExec _ (ret _) _ |- _ => rename H into Hret end.
    Exists lout.
    split_pure_spatial.
    + cancel (sll retval lout).
    + dump_pre_spatial. unfold applyf.
      apply safeExec_ret in Hret as [st [Hpre Hwp]].
      exists st. split; assumption.
  - repeat split_pures; dump_pre_spatial; try assumption.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]];
      unfold safe in Hwp; rewrite wp_bind in Hwp;
      exists st; split; assumption
    end.
Qed.

Lemma proof_of_merge_sort3_low_level_spec_entail_high_level_spec : merge_sort3_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r (_ : unit) => Permutation l r /\ incr r).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l0_2.
    match goal with Hret : safeExec _ (ret _) _ |- _ =>
      apply safeExec_ret in Hret as (s & _ & Hresult)
    end.
    sets_unfold in Hresult.
    Exists l0_2.
    split_pure_spatial.
    + cancel (sll retval l0_2).
    + split_pures; dump_pre_spatial; tauto.
  - split_pures; dump_pre_spatial; try assumption.
    exists tt. split; [exact I |].
    intros r st Hr.
    exact (functional_correctness_gmergesort l tt r st I Hr).
Qed.

Lemma proof_of_merge_sort2_low_level_spec_entail_low_level_spec_aux : merge_sort2_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r => weakestpre (c r) X).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros lout. match goal with H : safeExec _ (ret _) _ |- _ => rename H into Hret end.
    Exists lout.
    split_pure_spatial.
    + cancel (sll retval lout).
    + dump_pre_spatial. unfold applyf.
      apply safeExec_ret in Hret as [st [Hpre Hwp]].
      exists st. split; assumption.
  - repeat split_pures; dump_pre_spatial; try assumption.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]];
      unfold safe in Hwp; rewrite wp_bind in Hwp;
      exists st; split; assumption
    end.
Qed.

Lemma proof_of_merge_sort2_low_level_spec_entail_high_level_spec : merge_sort2_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r (_ : unit) => Permutation l r /\ incr r).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros l0_2.
    match goal with Hret : safeExec _ (ret _) _ |- _ =>
      apply safeExec_ret in Hret as (s & _ & Hresult)
    end.
    sets_unfold in Hresult.
    Exists l0_2.
    split_pure_spatial.
    + cancel (sll retval l0_2).
    + split_pures; dump_pre_spatial; tauto.
  - split_pures; dump_pre_spatial; try assumption.
    exists tt. split; [exact I |].
    intros r st Hr.
    exact (functional_correctness_gmergesort l tt r st I Hr).
Qed.

Lemma proof_of_merge_sort_low_level_spec_entail_low_level_spec_aux : merge_sort_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (fun r => weakestpre (c r) X).
  split_pure_spatial.
  - cancel (sll x l).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros lout. match goal with H : safeExec _ (ret _) _ |- _ => rename H into Hret end.
    Exists lout.
    split_pure_spatial.
    + cancel (sll retval lout).
    + dump_pre_spatial. unfold applyf.
      apply safeExec_ret in Hret as [st [Hpre Hwp]].
      exists st. split; assumption.
  - repeat split_pures; dump_pre_spatial; try assumption.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]];
      unfold safe in Hwp; rewrite wp_bind in Hwp;
      exists st; split; assumption
    end.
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
    match goal with Hret : safeExec _ (ret _) _ |- _ =>
      apply safeExec_ret in Hret as (s & _ & Hresult)
    end.
    sets_unfold in Hresult.
    Exists l0_2.
    split_pure_spatial.
    + cancel (sll retval l0_2).
    + split_pures; dump_pre_spatial; tauto.
  - split_pures; dump_pre_spatial; try assumption.
    exists tt. split; [exact I |].
    intros r st Hr.
    exact (functional_correctness_mergesort l tt r st I Hr).
Qed.

Lemma proof_of_split_rec_low_level_spec_entail_low_level_spec_aux : split_rec_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l l1 l2 (fun r => weakestpre (c r) X) pv qv.
  split_pure_spatial.
  - cancel (sll x l).
    cancel (p # Ptr |-> pv).
    cancel (q # Ptr |-> qv).
    cancel (sll pv l1).
    cancel (sll qv l2).
    apply derivable1_wand_sepcon_adjoint.
    Intros s1out s2out pvout qvout. match goal with H : safeExec _ (ret _) _ |- _ => rename H into Hret end.
    Exists s1out s2out pvout qvout.
    split_pure_spatial.
    + cancel (p # Ptr |-> pvout).
      cancel (q # Ptr |-> qvout).
      cancel (sll pvout s1out).
      cancel (sll qvout s2out).
    + dump_pre_spatial. unfold applyf.
      apply safeExec_ret in Hret as [st [Hpre Hwp]].
      exists st. split; assumption.
  - dump_pre_spatial.
    match goal with Hbind : safeExec _ (bind _ _) _ |- _ =>
      destruct Hbind as [st [Hpre Hwp]];
      unfold safe in Hwp; rewrite wp_bind in Hwp;
      exists st; split; assumption
    end.
Qed.

Lemma proof_of_split_rec_low_level_spec_entail_high_level_spec : split_rec_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (@nil Z) (@nil Z) X pv qv.
  apply derivable1s_emp_sepcon_unfold.
  - split_pure_spatial.
    + cancel (sll x l).
      cancel (p # Ptr |-> pv).
      cancel (q # Ptr |-> qv).
      cancel.
    + dump_pre_spatial. exact H.
  - apply wand_identity__split_rec.
Qed.

