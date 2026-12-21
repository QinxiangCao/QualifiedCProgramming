From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_cdcl_solver_safety_wit_15 : cdcl_solver_safety_wit_15.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (store_int_range (&(s # struct "sat_data" ->ₛ "cl_size")) slot).
  Intros_p Hslot.
  change Int.max_signed with INT_MAX in Hslot.
  unfold slot_at in PreH14.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_17 : cdcl_solver_safety_wit_17.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (store_int_range (&(s # struct "sat_data" ->ₛ "cl_size")) slot).
  Intros_p Hslot.
  change Int.max_signed with INT_MAX in Hslot.
  unfold slot_at in PreH14.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_20 : cdcl_solver_safety_wit_20.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (store_int_range (&(s # struct "sat_data" ->ₛ "cl_size")) slot).
  Intros_p Hslot.
  change Int.max_signed with INT_MAX in Hslot.
  unfold slot_at in PreH14.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_23 : cdcl_solver_safety_wit_23.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (store_int_range (&(s # struct "sat_data" ->ₛ "cl_size")) slot).
  Intros_p Hslot.
  change Int.max_signed with INT_MAX in Hslot.
  unfold slot_at in PreH14.
  split_pures; dump_pre_spatial; lia.
Qed.

(* Already exported by the generated auto proof.
Lemma proof_of_cdcl_solver_safety_wit_14_split_goal_1 : cdcl_solver_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_int_range (&((s) # "sat_data" ->ₛ "cl_size")) slot).
  Intros. dump_pre_spatial.
  change Int.max_signed with INT_MAX in *.
  lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_14_split_goal_2 : cdcl_solver_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold slot_at in *; lia);
    dump_pre_spatial; unfold slot_at in *; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_14 : cdcl_solver_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cdcl_solver_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_cdcl_solver_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_16_split_goal_1 : cdcl_solver_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_int_range (&((s) # "sat_data" ->ₛ "cl_size")) slot).
  Intros. dump_pre_spatial.
  change Int.max_signed with INT_MAX in *.
  lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_16_split_goal_2 : cdcl_solver_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold slot_at in *; lia);
    dump_pre_spatial; unfold slot_at in *; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_16 : cdcl_solver_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cdcl_solver_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_cdcl_solver_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_19_split_goal_1 : cdcl_solver_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_int_range (&((s) # "sat_data" ->ₛ "cl_size")) slot).
  Intros. dump_pre_spatial.
  change Int.max_signed with INT_MAX in *.
  lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_19_split_goal_2 : cdcl_solver_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold slot_at in *; lia);
    dump_pre_spatial; unfold slot_at in *; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_19 : cdcl_solver_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cdcl_solver_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_cdcl_solver_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_22_split_goal_1 : cdcl_solver_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_int_range (&((s) # "sat_data" ->ₛ "cl_size")) slot).
  Intros. dump_pre_spatial.
  change Int.max_signed with INT_MAX in *.
  lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_22_split_goal_2 : cdcl_solver_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold slot_at in *; lia);
    dump_pre_spatial; unfold slot_at in *; lia.
Qed.

Lemma proof_of_cdcl_solver_safety_wit_22 : cdcl_solver_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_cdcl_solver_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_cdcl_solver_safety_wit_22_split_goal_2.
Qed.
*)


Lemma proof_of_cdcl_solver_entail_wit_1 : cdcl_solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : fresh_formula _ _ _ _ |- _ => pose proof H as Hfresh end.
  Exists live snap ranks 0.
  unfold solver_loop_state.
  unfold solver_state, sat_header_rep, var_header_rep, clause_header_rep,
    unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep.
  Exists v_data cl_data.
  cdcl_entailer.
  unfold bcp_ready.
  destruct Hfresh as [Hwf [Hinstalled [_ [_ [Hnone Hnonempty]]]]].
  unfold no_conflict.
  intros c Hc Hfalse.
  rewrite Hinstalled in Hc.
  apply Forall_forall with (x := c) in Hnonempty; [|exact Hc].
  destruct c as [|l c']; [contradiction|].
  destruct Hwf as [_ Hwf].
  apply Forall_forall with (x := l :: c') in Hwf; [|exact Hc].
  inversion Hwf as [|? ? Hl _]; subst.
  unfold literal_wf in Hl.
  destruct (Hnone (literal_var l) Hl) as [Hnone_assignment _].
  specialize (Hfalse l (or_introl eq_refl)).
  unfold eval_partial_literal in Hfalse.
  rewrite Hnone_assignment in Hfalse.
  discriminate.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_2_1 : cdcl_solver_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold propagation_result.
  Intros pre_snap pre_ranks last.
  Exists current_live snap1 ranks1 logical_dl.
  unfold solver_after_bcp_state.
  Exists pre_snap pre_ranks last.
  cdcl_entailer.
  unfold bcp_outcome.
  right.
  repeat split; assumption.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_2_2 : cdcl_solver_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists current_live snap1 ranks1 logical_dl.
  unfold solver_after_bcp_state.
  Exists snap1 ranks1 0.
  cdcl_entailer.
  unfold bcp_outcome.
  left.
  split; assumption.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_3 : cdcl_solver_entail_wit_3.
Proof.
  (* clause_learning's return, folded into [solver_learning_state].  The left
     side is [learning_state] (headers + reasons/levels + row table) plus the
     caller's frame; the right side's [solver_state] is headers + all three
     variable arrays + all the clause-summary segments, so both bundles and
     their components have to come apart (trap a).
     [conflict_cl < live], the conflict batch and [learning_ready_conflict] are
     not hypotheses here: they are recovered from [bcp_outcome]'s conflict arm,
     which is the only arm left once [conflict_cl <> -1] (trap e). *)
  LLM_pre_process ltac:(int_auto).
  assert (Hne : conflict_cl <> (-1)).
  { assumption. }
  assert (Houtcome : bcp_outcome
    (cdcl_view_of_snapshot n current_snap bcp_ranks logical_dl)
    (cdcl_view_of_snapshot n pre_snap pre_ranks logical_dl)
    current_live conflict_cl last).
  { assumption. }
  unfold bcp_outcome in Houtcome.
  destruct Houtcome as [[Hquiet _] | (Hlo & Hhi & Hbatch & Hready)].
  - contradiction.
  - Exists current_live learned_row current_snap bcp_ranks logical_dl.
    unfold solver_learning_state.
    Exists pre_snap pre_ranks last.
    unfold learning_state, solver_state, unconstrained_Assignment,
      variable_arrays_rep, solver_arrays_rep.
    Intros v_data cl_data.
    Exists v_data cl_data.
    cdcl_entailer.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_4 : cdcl_solver_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  (* Expose the three freshly-writable cells at index [current_live] and the
     spare row-table slot; the RHS wrapper stores them at [slot - 1]. *)
  rewrite (IntArray.seg_shape_unfold states current_live cap) by lia.
  Intros old_state.
  rewrite (IntArray.seg_shape_unfold true_counts current_live cap) by lia.
  Intros old_true_count.
  rewrite (IntArray.seg_shape_unfold unassigned current_live cap) by lia.
  Intros old_unassigned.
  sep_apply (installed_rows_capacity_expose row_table current_live cap
    (snap_rows current_snap)).
  2: { lia. }
  Exists current_snap bcp_ranks_2 logical_dl current_live
    (current_live + 1) learned_row.
  unfold solver_install_slot_state.
  Exists pre_snap pre_ranks last old_state old_true_count old_unassigned
    v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    variable_arrays_rep, slot_at,
    StoreIntAsElement.storeA, StorePtrAsElement.undefstoreA.
  unfold learning_ready_conflict, installing_clause.
  cdcl_entailer.
  replace (current_live + 1 - 1) with current_live by lia.
  cdcl_entailer.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_5 : cdcl_solver_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hexit_cert : current_learning_exit_cert F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    (dense_decode learned_row)).
  { assumption. }
  assert (Hinstall : installing_clause F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    n cap learned_row (dense_decode learned_row)
    current_live (current_live + 1)).
  { assumption. }
  (* [solver_installed_row_state] fixes the header's clause count at
     [current_live + 1], so the loose [slot] the code carries has to be
     identified with it before the header cells will cancel.  [slot_at] is
     opaque to the strategy engine but is a plain equation in Coq. *)
  unfold slot_at in *.
  subst slot.
  (* Five existentials on the outside ([current_live], the learned row and the
     three ghosts, which are parameters of the wrapper), six on the inside. *)
  Exists current_live learned_row current_snap bcp_ranks_2 logical_dl.
  unfold solver_installed_row_state.
  (* The installed snapshot is not existential in any useful sense: it is the
     current one with one entry appended to each clause-indexed list, which is
     exactly what [snapshot_installs] demands. *)
  Exists pre_snap
    (Build_dense_snapshot
       (snap_values current_snap)
       (snap_reasons current_snap)
       (snap_levels current_snap)
       (app (snap_rows current_snap) (cons learned_row nil))
       (app (snap_states current_snap) (cons 1 nil))
       (app (snap_true_counts current_snap) (cons 0 nil))
       (app (snap_unassigned current_snap) (cons 0 nil)))
    pre_ranks last v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_summaries_explicit_rep, StorePtrAsElement.storeA,
    snapshot_installs.
  cbn [snap_values snap_reasons snap_levels snap_rows snap_states
       snap_true_counts snap_unassigned].
  assert (Hassigned :
    clause_vars_assigned
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      (dense_decode learned_row)).
  {
    eapply stable_false_clause_vars_assigned__decide_exit_solver_setup.
    - assumption.
    - exact (proj2 (proj1 Hexit_cert)).
  }
  cdcl_entailer.
  replace (current_live + 1 - 1) with current_live by lia.
  sep_apply (IntArray.seg_single states current_live 1).
  sep_apply
    (IntArray.seg_merge_to_full states 0 current_live
      (current_live + 1)).
  2: { lia. }
  replace (states + 0 * sizeof(INT)) with states by lia.
  replace (current_live + 1 - 0) with (current_live + 1) by lia.
  sep_apply (IntArray.seg_single true_counts current_live 0).
  sep_apply
    (IntArray.seg_merge_to_full true_counts 0 current_live
      (current_live + 1)).
  2: { lia. }
  replace (true_counts + 0 * sizeof(INT)) with true_counts by lia.
  replace (current_live + 1 - 0) with (current_live + 1) by lia.
  sep_apply (IntArray.seg_single unassigned current_live 0).
  sep_apply
    (IntArray.seg_merge_to_full unassigned 0 current_live
      (current_live + 1)).
  2: { lia. }
  replace (unassigned + 0 * sizeof(INT)) with unassigned by lia.
  replace (current_live + 1 - 0) with (current_live + 1) by lia.
  sep_apply
    (int_ptr_array_full_to_tail_missing__decide_exit_solver_setup
      row_table current_live (snap_rows current_snap)
      new_cl learned_row).
  2: { lia. }
  cancel.
  unfold variable_arrays_rep.
  cdcl_entailer.
Qed.
