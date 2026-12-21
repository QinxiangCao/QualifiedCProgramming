From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_cdcl_solver_entail_wit_7_1 : cdcl_solver_entail_wit_7_1.
Proof.
  (* Same hand-off as wit_2_1, one iteration later: the loop has re-entered
     [bcp] after installing the learned row and backjumping, so the live count
     is [current_live + 1] and the level is [v].  The block-6 fold
     replaced the longhand size/level ghosts [s_cl_size] and [max2] by those
     two expressions, but the math is unchanged: the size bound comes from
     [current_live < cap] and the level bound from
     [v < conflict_dl <= n]. *)
  LLM_pre_process ltac:(int_auto).
  unfold propagation_result.
  Intros bpre_snap bpre_ranks blast.
  Exists (current_live + 1) snap1 ranks1 back_dl.
  unfold solver_after_bcp_state.
  Exists bpre_snap bpre_ranks blast.
  cdcl_entailer.
  unfold bcp_outcome.
  right.
  repeat split; assumption.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_7_2 : cdcl_solver_entail_wit_7_2.
Proof.
  (* Quiescent [bcp] exit one iteration later: the loop has re-entered [bcp]
     after the backjump, so the live count is [current_live + 1] and the
     level is [v].  The RHS spatial atom is [solver_after_bcp_state] at
     exactly the snapshot the LHS [solver_state] already holds, so the whole
     entailment is a re-packaging: pick the pre-batch view to be the post-batch
     view and take [bcp_outcome]'s quiescent arm. *)
  LLM_pre_process ltac:(int_auto).
  Exists (current_live + 1) snap1 ranks1 back_dl.
  unfold solver_after_bcp_state.
  Exists snap1 ranks1 0.
  cdcl_entailer.
  unfold bcp_outcome.
  left.
  split; assumption.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_8 : cdcl_solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold solver_after_bcp_state.
  Intros pre_snap pre_ranks last.
  Exists current_snap bcp_ranks logical_dl current_live.
  cdcl_entailer.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & Houtcome).
  unfold bcp_outcome in Houtcome.
  destruct Houtcome as [[_ Hquiet] | [Hlow _]].
  - exact Hquiet.
  - lia.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_9 : cdcl_solver_entail_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists current_live final_snap final_ranks (logical_dl + 1).
  unfold solver_loop_state.
  cdcl_entailer.
  eapply stable_search_level_bound__solver_analysis_and_returns
    with (F := F) (live := current_live)
      (original_count := original_count) (snap := final_snap)
      (ranks := final_ranks).
  - assumption.
  - assumption.
Qed.



Lemma proof_of_cdcl_solver_return_wit_1 : cdcl_solver_return_wit_1.
Proof.
  unfold cdcl_solver_return_wit_1. right. intros.
  Exists snap.
  split_pure_spatial; [cancel |].
  repeat split_pures; dump_pre_spatial; try reflexivity; try lia.


  match goal with
  | H : model_ready _ _ |- _ =>
      destruct H as [[Hconflict Hunit] Htotal]
  end.
  eapply model_ready_models_original__solver_analysis_and_returns;
    eassumption.
Qed.



Lemma proof_of_cdcl_solver_return_wit_2 : cdcl_solver_return_wit_2.
Proof.
  unfold cdcl_solver_return_wit_2. right. intros.
  Exists snap.
  split_pure_spatial; [cancel |].
  repeat split_pures; dump_pre_spatial; try reflexivity; try lia.


  match goal with
  | H : unsat_terminal _ _ |- _ => destruct H as [[Hlevel _] | Hentails]
  end.
  - cbn in Hlevel. lia.
  - eapply entails_empty_cnf_unsat; [ | exact Hentails ].
    eapply coherent_snapshot_cnf_wf__decide_exit_solver_setup; eassumption.
Qed.

Lemma proof_of_cdcl_solver_return_wit_3 : cdcl_solver_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst current_live.
  unfold solver_capacity_exhausted_arm_core, store_cnf,
    unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep,
    sat_header_rep, var_header_rep, clause_header_rep.
  Exists current_snap logical_dl new_cl learned_row v_data cl_data.
  cdcl_entailer.
Qed.



Lemma proof_of_cdcl_solver_return_wit_4 : cdcl_solver_return_wit_4.
Proof.
  unfold cdcl_solver_return_wit_4. right. intros.
  Exists current_snap.
  split_pure_spatial.
  - cancel.
  - split_pures.
  all: dump_pre_spatial.
  all: try reflexivity.
  match goal with
  | H : bcp_outcome _ _ _ _ _ |- _ =>
      destruct H as [[Heq _] | [_ [_ [_ [c [Hnth Hfalse]]]]]]
  end.
  + congruence.
  + subst logical_dl.
    eapply root_conflict_implies_cnf_unsat__solver_analysis_and_returns;
      [eassumption | eassumption | ].
    exists c.
    split.
    * now apply nth_error_In in Hnth.
    * exact Hfalse.
Qed.

Lemma proof_of_cdcl_solver_partial_solve_wit_4_pure_split_goal_1 : cdcl_solver_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with H : bcp_outcome _ _ _ _ _ |- _ =>
    destruct H as [[Heq _] | [_ [Hlt _]]]; [congruence | exact Hlt] end.
Qed.

Lemma proof_of_cdcl_solver_partial_solve_wit_4_pure_split_goal_2 : cdcl_solver_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  match goal with H : bcp_outcome _ _ _ _ _ |- _ =>
    destruct H as [[Heq _] | [_ [_ [_ Hready]]]]; [congruence | exact Hready] end.
Qed.

Lemma proof_of_cdcl_solver_partial_solve_wit_4_pure : cdcl_solver_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cdcl_solver_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_cdcl_solver_partial_solve_wit_4_pure_split_goal_2.
Qed.

Lemma proof_of_cdcl_solver_partial_solve_wit_7_pure : cdcl_solver_partial_solve_wit_7_pure.
Proof.
  unfold cdcl_solver_partial_solve_wit_7_pure.
  right.
  intros.
  Exists pre_snap installed_snap pre_ranks.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: dump_pre_spatial.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + match goal with H : installing_clause _ _ _ _ _ _ _ _ |- _ =>
        destruct H as [_ [_ [Hrow _]]]; exact Hrow
      end.
    + assumption.
Qed.

(* Already exported by the generated auto proof.
Lemma proof_of_decide_entail_wit_5_split_goal_1 : decide_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec x i) as [Heq | Hne].
  - subst x. assumption.
  - apply PreH5. lia.
Qed.

Lemma proof_of_decide_entail_wit_5 : decide_entail_wit_5.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_decide_entail_wit_5_split_goal_1 F original_count snap ranks logical_dl n live cap i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
Qed.
*)

Lemma verified_decide_entail_wit_5 : decide_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  split_pure_spatial.
  - unfold solver_state, sat_header_rep, var_header_rep, clause_header_rep,
      unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep.
    Exists v_data cl_data.
    pre_process_default.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros x Hx.
    destruct (Z.eq_dec x i) as [Heq | Hne].
    + subst x. assumption.
    + apply PreH5. lia.
Qed.
