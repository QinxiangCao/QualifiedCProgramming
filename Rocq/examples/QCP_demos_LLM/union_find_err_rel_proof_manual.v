From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import union_find_err_rel_goal.
From SimpleC.EE.QCP_demos_LLM Require Import union_find_err_rel_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.
Local Open Scope monad.
Local Open Scope sac.

Lemma proof_of_uf_find_c_entail_wit_1_split_goal_1 : uf_find_c_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (uf_state_of_parent_read n ps rs x ltac:(lia)).
  exact (find_read_safe__find_steps _ _ _ PreH5).
Qed.

Lemma proof_of_uf_find_c_entail_wit_1 : uf_find_c_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_find_c_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_uf_find_c_entail_wit_2_split_goal_1 : uf_find_c_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold uf_find_after_read in PreH7 at 1.
  prog_nf in PreH7.
  safe_choice_r PreH7.
  exact PreH7.
Qed.

Lemma proof_of_uf_find_c_entail_wit_2_split_goal_2 : uf_find_c_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold uf_find_after_read in PreH7 at 1.
  prog_nf in PreH7.
  safe_choice_r PreH7.
  pose proof (find_bind_valid__find_steps _ _ _ _ _ PreH7) as Hv.
  exact (proj2 Hv).
Qed.

Lemma proof_of_uf_find_c_entail_wit_2_split_goal_3 : uf_find_c_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold uf_find_after_read in PreH7 at 1.
  prog_nf in PreH7.
  safe_choice_r PreH7.
  pose proof (find_bind_valid__find_steps _ _ _ _ _ PreH7) as Hv.
  exact (proj1 Hv).
Qed.

Lemma proof_of_uf_find_c_entail_wit_2 : uf_find_c_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_uf_find_c_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_uf_find_c_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_uf_find_c_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_uf_find_c_entail_wit_4 : uf_find_c_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent n (replace_Znth x r ps1)).
  Intros_p Hlen.
  rewrite replace_Znth_Zlength in Hlen.
  Exists ps1.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    pose proof (find_write_safe__find_steps _ _ _ _ PreH8) as Hw.
    rewrite (uf_state_of_set_parent_replace n ps1 rs x r ltac:(lia) Hlen) in Hw.
    exact Hw.
Qed.

Lemma proof_of_uf_find_c_return_wit_2_split_goal_1 : uf_find_c_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold uf_find_after_read in PreH7 at 1.
  prog_nf in PreH7.
  safe_choice_l PreH7.
  exact PreH7.
Qed.

Lemma proof_of_uf_find_c_return_wit_2 : uf_find_c_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_find_c_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_uf_union_c_entail_wit_1_split_goal_1 : uf_union_c_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_uf_union_c_entail_wit_1 : uf_union_c_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_union_c_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_uf_union_c_entail_wit_4_split_goal_1 : uf_union_c_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold applyf, uf_union_after_find_y in PreH8.
  prog_nf in PreH8.
  safe_choice_l PreH8.
  exact PreH8.
Qed.

Lemma proof_of_uf_union_c_entail_wit_4 : uf_union_c_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_union_c_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_uf_union_c_entail_wit_5_split_goal_1 : uf_union_c_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold applyf, uf_union_after_find_y in PreH8.
  prog_nf in PreH8.
  safe_choice_r PreH8.
  unfold read_rank in PreH8 at 1.
  prog_nf in PreH8.
  apply safeExec_assertS_seq in PreH8.
  eapply safeExec_conseq in PreH8; [|intros s [_ Hs]; exact Hs].
  eapply safeExec_get'_bind with (a := Znth rx rs2 0) in PreH8.
  - exact PreH8.
  - intros s Hs. change (uf_state_of n ps2 rs2 = s) in Hs.
    subst s. symmetry. apply uf_state_of_rank_read. lia.
Qed.

Lemma proof_of_uf_union_c_entail_wit_5 : uf_union_c_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_union_c_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_uf_union_c_entail_wit_6_split_goal_1 : uf_union_c_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold uf_union_after_rank_rx in PreH9 at 1.
  prog_nf in PreH9.
  unfold read_rank in PreH9 at 1.
  prog_nf in PreH9.
  apply safeExec_assertS_seq in PreH9.
  eapply safeExec_conseq in PreH9; [|intros s [_ Hs]; exact Hs].
  eapply safeExec_get'_bind with (a := Znth ry rs2 0) in PreH9.
  - exact PreH9.
  - intros s Hs. change (uf_state_of n ps2 rs2 = s) in Hs.
    subst s. symmetry. apply uf_state_of_rank_read. lia.
Qed.

Lemma proof_of_uf_union_c_entail_wit_6 : uf_union_c_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_union_c_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_uf_union_c_entail_wit_7 : uf_union_c_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent n (replace_Znth ry rx ps2)).
  Intros_p Hlen.
  rewrite replace_Znth_Zlength in Hlen.
  Exists ps2 rs2.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try lia; try assumption.
  unfold uf_union_after_rank_ry in PreH11 at 1; prog_nf in PreH11.
  safe_choice_l PreH11.
  unfold write_parent in PreH11 at 1; prog_nf in PreH11.
  apply safeExec_assertS_seq in PreH11.
  apply safeExec_update' in PreH11.
  eapply safeExec_conseq; [exact PreH11 |].
  intros s [s0 [Hs [Hsafe Heq]]].
  cbv [equiv uf_state_equiv] in Heq |- *.
  subst s0; subst s.
  symmetry. apply uf_state_of_set_parent_replace; lia.
Qed.

Lemma proof_of_uf_union_c_entail_wit_8 : uf_union_c_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent n (replace_Znth rx ry ps2)).
  Intros_p Hlen.
  rewrite replace_Znth_Zlength in Hlen.
  Exists ps2 rs2.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try lia; try assumption.
  unfold uf_union_after_rank_ry in PreH12 at 1; prog_nf in PreH12.
  safe_choice_r PreH12.
  safe_choice_l PreH12.
  unfold write_parent in PreH12 at 1; prog_nf in PreH12.
  apply safeExec_assertS_seq in PreH12.
  apply safeExec_update' in PreH12.
  eapply safeExec_conseq; [exact PreH12 |].
  intros s [s0 [Hs [Hsafe Heq]]].
  cbv [equiv uf_state_equiv] in Heq |- *.
  subst s0; subst s.
  symmetry. apply uf_state_of_set_parent_replace; lia.
Qed.

Lemma proof_of_uf_union_c_entail_wit_9 : uf_union_c_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength parent n (replace_Znth rx ry ps2)).
  Intros_p Hlen.
  rewrite replace_Znth_Zlength in Hlen.
  Exists ps2 rs2.
  split_pure_spatial; [cancel |].
  unfold uf_union_after_rank_ry in PreH12 at 1; prog_nf in PreH12.
  safe_choice_r PreH12.
  safe_choice_r PreH12; [|lia].
  unfold write_parent in PreH12 at 1; prog_nf in PreH12.
  apply safeExec_assertS_seq in PreH12.
  apply safeExec_update'_bind in PreH12.
  eapply safeExec_conseq in PreH12; [| intros s [s0 [Hs [Hsafe Heq]]];
    cbv [equiv uf_state_equiv] in Heq; subst s0; subst s;
    exact (eq_sym (uf_state_of_set_parent_replace n ps2 rs2 rx ry ltac:(lia) Hlen))].
  split_pures; dump_pre_spatial; try lia; try assumption.
  pose proof (bump_rank_bound__union_updates n (replace_Znth rx ry ps2) rs2 ry X ltac:(lia) PreH12).
  lia.
Qed.

Lemma proof_of_uf_union_c_entail_wit_10 : uf_union_c_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength rank n (replace_Znth ry (ry_rank + 1) rs2)).
  Intros_p Hlen.
  rewrite replace_Znth_Zlength in Hlen.
  Exists ps2 rs2.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try lia; try assumption.
  unfold bump_rank in PreH9 at 1; prog_nf in PreH9.
  apply safeExec_assertS_seq in PreH9.
  apply safeExec_update' in PreH9.
  eapply safeExec_conseq; [exact PreH9 |].
  intros s [s0 [Hs [Hsafe Heq]]].
  cbv [equiv uf_state_equiv] in Heq |- *.
  subst s0; subst s.
  rewrite uf_state_of_inc_rank_replace by lia.
  rewrite <- PreH7. reflexivity.
Qed.

Lemma proof_of_uf_union_c_partial_solve_wit_2_pure_split_goal_1 : uf_union_c_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_uf_union_c_partial_solve_wit_2_pure : uf_union_c_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_uf_union_c_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_uf_union_c_low_level_spec_entail_high_level_spec : uf_union_c_low_level_spec_entail_high_level_spec.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  Exists ps rs (fun (_ : unit) s => exists repr_of1,
    uf_abstract s repr_of1 /\ merge (valid s) repr_of x y repr_of1).
  split_pure_spatial.
  - cancel (IntArray.full parent n ps).
    cancel (IntArray.full rank n rs).
    apply derivable1_wand_sepcon_adjoint.
    Intros ps1 rs1.
    rename H6 into Hpost.
    apply uf_return_post__abstract_specs in Hpost.
    destruct Hpost as [repr_of1 [Habs Hmerge]].
    Exists ps1 rs1 repr_of1.
    split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; assumption.
  - split_pures; dump_pre_spatial; try lia.
    eapply uf_hoare_safe__abstract_specs.
    + apply uf_union_correct.
    + split; [assumption |]. unfold valid; simpl; lia.
Qed.

Lemma proof_of_uf_find_c_low_level_spec_entail_low_level_spec_aux : uf_find_c_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists ps rs (fun retval s => safeExec (equiv s) (c retval) X).
  split_pure_spatial.
  - cancel (IntArray.full parent n ps).
    cancel (IntArray.full rank n rs).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros ps1.
    Exists ps1.
    unfold applyf.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; try lia.
      match goal with H : safeExec _ (return _) _ |- _ =>
        unfold safeExec, safe in H;
        destruct H as [s [Heq Hpost]];
        rewrite wp_ret in Hpost;
        cbv [equiv uf_state_equiv] in Heq;
        subst s;
        exact Hpost
      end.
  - split_pures; dump_pre_spatial; try lia.
    match goal with H : safeExec _ (bind _ _) _ |- _ =>
      unfold safeExec, safe in H;
      destruct H as [s [Heq Hpost]];
      rewrite wp_bind in Hpost;
      exists s; split; [exact Heq | ];
      unfold safe;
      eapply wp_conseq; [ | exact Hpost ]
    end.
    intros retval st Hwp.
    exists st; split; [reflexivity | exact Hwp].
Qed.

Lemma proof_of_uf_find_c_low_level_spec_entail_high_level_spec : uf_find_c_low_level_spec_entail_high_level_spec.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  Exists ps rs (fun retval s => retval = repr_of x /\ uf_abstract s repr_of).
  split_pure_spatial.
  - cancel (IntArray.full parent n ps).
    cancel (IntArray.full rank n rs).
    Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
    Intros ps1.
    rename H6 into Hpost.
    apply uf_return_post__abstract_specs in Hpost.
    destruct Hpost as [Heq Habs].
    Exists ps1.
    split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; assumption.
  - split_pures; dump_pre_spatial; try lia.
    eapply uf_hoare_safe__abstract_specs.
    + apply uf_find_correct.
    + split; [assumption |]. unfold valid; simpl; lia.
Qed.

