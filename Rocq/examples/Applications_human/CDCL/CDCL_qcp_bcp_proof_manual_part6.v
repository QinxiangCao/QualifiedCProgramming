From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_bcp_entail_wit_11_1 : bcp_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (conflict <> (-1)) |- _ => rename H into Hconflict_ne end.
  match goal with H : (bcp_conflict_prefix conflict live cur_states) |- _ => rename H into Hprefix end.
  match goal with H : (0 <= unitcl) |- _ => rename H into Hunitcl_lo end.
  match goal with H : (unitcl < live) |- _ => rename H into Hunitcl_hi end.
  match goal with H : (0 <= bcpvar) |- _ => rename H into Hbcpvar_lo end.
  match goal with H : (bcpvar < n) |- _ => rename H into Hbcpvar_hi end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (stable_search_facts n new_snap ranks1 logical_dl) |- _ => rename H into Hstable_new end.
  match goal with H : (bcp_assignment_delta n snap new_snap ranks ranks1 bcpvar value_cell unitcl logical_dl b) |- _ => rename H into Hdelta end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  unfold bcp_conflict_prefix in Hprefix.
  destruct Hprefix as [Hconflict_hit _].
  unfold bcp_assignment_delta in Hdelta.
  destruct Hdelta as [Hrows_eq [Hpol [Hvalues_eq [Hreasons_eq [Hlevels_eq Hassign]]]]].
  assert (Hvc01 : value_cell = 0 \/ value_cell = 1)
    by (destruct Hpol as [[_ Hv]|[_ Hv]]; [right|left]; exact Hv).
  unfold bcp_clause_scan, bcp_ready.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [_ [_ Hmixed]]
  end.
  pose proof (bcp_exit_snapshot_ready__bcp_exit_results
    F n live original_count cap snap new_snap ranks1 logical_dl
    bcpvar unitcl value_cell cur_states cur_true cur_unassigned live
    (conj Hbcpvar_lo Hbcpvar_hi) (conj Hunitcl_lo Hunitcl_hi) Hvc01
    Hcoh Hstable_new Hrows_eq Hvalues_eq Hreasons_eq Hlevels_eq Hmixed ltac:(lia))
    as [Hcoherent_final Hstable_final].
  pose proof (Hconflict_hit Hconflict_ne) as [Hconflict_lo [Hconflict_hi Hconflict_state]].
  assert (Hconflict_bounds : 0 <= conflict < live) by lia.
  assert (Hdense_new :
    dense_conflict_batch
      (cdcl_view_of_snapshot n snap ranks logical_dl)
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar).
  {
    eapply assigns_one_dense_conflict__bcp_exit_results.
    - exact Hready.
    - exact Hassign.
    - reflexivity.
  }
  assert (Hdense_final :
    dense_conflict_batch
      (cdcl_view_of_snapshot n snap ranks logical_dl)
      (cdcl_view_of_snapshot n
        ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
        ranks1 logical_dl)
      bcpvar).
  {
    rewrite (bcp_exit_view_eq__bcp_exit_results
      n snap new_snap ranks1 logical_dl
      cur_states cur_true cur_unassigned Hrows_eq).
    exact Hdense_new.
  }
  assert (Hlearning_final :
    exists c,
      nth_error
        (installed_clauses
          (cdcl_view_of_snapshot n
            ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
            ranks1 logical_dl))
        (Z.to_nat conflict) = Some c /\
      clause_false
        (assignment
          (cdcl_view_of_snapshot n
            ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
            ranks1 logical_dl)) c).
  {
    eapply coherent_state_one_conflict__bcp_exit_results.
    - exact Hcoherent_final.
    - exact Hconflict_bounds.
    - cbn.
      exact Hconflict_state.
  }
  Exists ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |}) ranks1.
  unfold learning_ready_conflict, bcp_ready.
  split_pure_spatial.
  2: cdcl_entailer.
  unfold solver_state. Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep, unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep.
  cbn [snap_rows snap_values snap_levels snap_reasons snap_states snap_true_counts snap_unassigned].
  sep_apply (IntArray.full_to_seg states live cur_states).
  sep_apply (IntArray.full_to_seg true_counts live cur_true).
  sep_apply (IntArray.full_to_seg unassigned live cur_unassigned).
  unfold IntArray.seg.
  change (sizeof (INT)) with 4.
  cdcl_entailer.
Qed.

Lemma proof_of_bcp_entail_wit_11_2 : bcp_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (conflict <> (-1)) |- _ => rename H into Hconflict_ne end.
  match goal with H : (bcp_conflict_prefix conflict i cur_states) |- _ => rename H into Hprefix end.
  match goal with H : (0 <= unitcl) |- _ => rename H into Hunitcl_lo end.
  match goal with H : (unitcl < live) |- _ => rename H into Hunitcl_hi end.
  match goal with H : (0 <= bcpvar) |- _ => rename H into Hbcpvar_lo end.
  match goal with H : (bcpvar < n) |- _ => rename H into Hbcpvar_hi end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (stable_search_facts n new_snap ranks1 logical_dl) |- _ => rename H into Hstable_new end.
  match goal with H : (bcp_assignment_delta n snap new_snap ranks ranks1 bcpvar value_cell unitcl logical_dl b) |- _ => rename H into Hdelta end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  unfold bcp_conflict_prefix in Hprefix.
  destruct Hprefix as [Hconflict_hit _].
  unfold bcp_assignment_delta in Hdelta.
  destruct Hdelta as [Hrows_eq [Hpol [Hvalues_eq [Hreasons_eq [Hlevels_eq Hassign]]]]].
  assert (Hvc01 : value_cell = 0 \/ value_cell = 1)
    by (destruct Hpol as [[_ Hv]|[_ Hv]]; [right|left]; exact Hv).
  unfold bcp_clause_scan, bcp_ready.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [_ [_ Hmixed]]
  end.
  pose proof (bcp_exit_snapshot_ready__bcp_exit_results
    F n live original_count cap snap new_snap ranks1 logical_dl
    bcpvar unitcl value_cell cur_states cur_true cur_unassigned i
    (conj Hbcpvar_lo Hbcpvar_hi) (conj Hunitcl_lo Hunitcl_hi) Hvc01
    Hcoh Hstable_new Hrows_eq Hvalues_eq Hreasons_eq Hlevels_eq Hmixed ltac:(lia))
    as [Hcoherent_final Hstable_final].
  pose proof (Hconflict_hit Hconflict_ne) as [Hconflict_lo [Hconflict_hi Hconflict_state]].
  assert (Hconflict_bounds : 0 <= conflict < live) by lia.
  assert (Hdense_new :
    dense_conflict_batch
      (cdcl_view_of_snapshot n snap ranks logical_dl)
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar).
  {
    eapply assigns_one_dense_conflict__bcp_exit_results.
    - exact Hready.
    - exact Hassign.
    - reflexivity.
  }
  assert (Hdense_final :
    dense_conflict_batch
      (cdcl_view_of_snapshot n snap ranks logical_dl)
      (cdcl_view_of_snapshot n
        ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
        ranks1 logical_dl)
      bcpvar).
  {
    rewrite (bcp_exit_view_eq__bcp_exit_results
      n snap new_snap ranks1 logical_dl
      cur_states cur_true cur_unassigned Hrows_eq).
    exact Hdense_new.
  }
  assert (Hlearning_final :
    exists c,
      nth_error
        (installed_clauses
          (cdcl_view_of_snapshot n
            ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
            ranks1 logical_dl))
        (Z.to_nat conflict) = Some c /\
      clause_false
        (assignment
          (cdcl_view_of_snapshot n
            ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
            ranks1 logical_dl)) c).
  {
    eapply coherent_state_one_conflict__bcp_exit_results.
    - exact Hcoherent_final.
    - exact Hconflict_bounds.
    - cbn.
      exact Hconflict_state.
  }
  Exists ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |}) ranks1.
  unfold learning_ready_conflict, bcp_ready.
  split_pure_spatial.
  2: cdcl_entailer.
  unfold solver_state. Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep, unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep.
  cbn [snap_rows snap_values snap_levels snap_reasons snap_states snap_true_counts snap_unassigned].
  sep_apply (IntArray.full_to_seg states live cur_states).
  sep_apply (IntArray.full_to_seg true_counts live cur_true).
  sep_apply (IntArray.full_to_seg unassigned live cur_unassigned).
  unfold IntArray.seg.
  change (sizeof (INT)) with 4.
  cdcl_entailer.
Qed.

Lemma proof_of_bcp_entail_wit_12_1 : bcp_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (conflict = (-1)) |- _ => rename H into Hconflict_eq end.
  match goal with H : (bcp_conflict_prefix conflict live cur_states) |- _ => rename H into Hprefix end.
  match goal with H : (0 <= unitcl) |- _ => rename H into Hunitcl_lo end.
  match goal with H : (unitcl < live) |- _ => rename H into Hunitcl_hi end.
  match goal with H : (0 <= bcpvar) |- _ => rename H into Hbcpvar_lo end.
  match goal with H : (bcpvar < n) |- _ => rename H into Hbcpvar_hi end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (stable_search_facts n new_snap ranks1 logical_dl) |- _ => rename H into Hstable_new end.
  match goal with H : (bcp_assignment_delta n snap new_snap ranks ranks1 bcpvar value_cell unitcl logical_dl b) |- _ => rename H into Hdelta end.
  unfold bcp_conflict_prefix in Hprefix.
  destruct Hprefix as [_ Hconflict_miss].
  unfold bcp_assignment_delta in Hdelta.
  destruct Hdelta as [Hrows_eq [Hpol [Hvalues_eq [Hreasons_eq [Hlevels_eq Hassign]]]]].
  assert (Hvc01 : value_cell = 0 \/ value_cell = 1)
    by (destruct Hpol as [[_ Hv]|[_ Hv]]; [right|left]; exact Hv).
  unfold bcp_clause_scan, bcp_ready.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [_ [_ Hmixed]]
  end.
  pose proof (bcp_exit_snapshot_ready__bcp_exit_results
    F n live original_count cap snap new_snap ranks1 logical_dl
    bcpvar unitcl value_cell cur_states cur_true cur_unassigned live
    (conj Hbcpvar_lo Hbcpvar_hi) (conj Hunitcl_lo Hunitcl_hi) Hvc01
    Hcoh Hstable_new Hrows_eq Hvalues_eq Hreasons_eq Hlevels_eq Hmixed ltac:(lia))
    as [Hcoherent_final Hstable_final].
  assert (Hno_conflict_final :
    no_conflict
      (cdcl_view_of_snapshot n
        ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
        ranks1 logical_dl)).
  {
    eapply coherent_states_no_conflict__bcp_exit_results.
    - exact Hcoherent_final.
    - intros k Hk.
      cbn.
      apply (Hconflict_miss Hconflict_eq k).
      lia.
  }
  Exists ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |}) ranks1.
  split_pure_spatial.
  2: cdcl_entailer.
  unfold solver_state. Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep, unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep.
  cbn [snap_rows snap_values snap_levels snap_reasons snap_states snap_true_counts snap_unassigned].
  sep_apply (IntArray.full_to_seg states live cur_states).
  sep_apply (IntArray.full_to_seg true_counts live cur_true).
  sep_apply (IntArray.full_to_seg unassigned live cur_unassigned).
  unfold IntArray.seg.
  change (sizeof (INT)) with 4.
  cdcl_entailer.
Qed.

Lemma proof_of_bcp_entail_wit_12_2 : bcp_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (conflict = (-1)) |- _ => rename H into Hconflict_eq end.
  match goal with H : (bcp_conflict_prefix conflict i cur_states) |- _ => rename H into Hprefix end.
  match goal with H : (0 <= unitcl) |- _ => rename H into Hunitcl_lo end.
  match goal with H : (unitcl < live) |- _ => rename H into Hunitcl_hi end.
  match goal with H : (0 <= bcpvar) |- _ => rename H into Hbcpvar_lo end.
  match goal with H : (bcpvar < n) |- _ => rename H into Hbcpvar_hi end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (stable_search_facts n new_snap ranks1 logical_dl) |- _ => rename H into Hstable_new end.
  match goal with H : (bcp_assignment_delta n snap new_snap ranks ranks1 bcpvar value_cell unitcl logical_dl b) |- _ => rename H into Hdelta end.
  unfold bcp_conflict_prefix in Hprefix.
  destruct Hprefix as [_ Hconflict_miss].
  unfold bcp_assignment_delta in Hdelta.
  destruct Hdelta as [Hrows_eq [Hpol [Hvalues_eq [Hreasons_eq [Hlevels_eq Hassign]]]]].
  assert (Hvc01 : value_cell = 0 \/ value_cell = 1)
    by (destruct Hpol as [[_ Hv]|[_ Hv]]; [right|left]; exact Hv).
  unfold bcp_clause_scan, bcp_ready.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [_ [_ Hmixed]]
  end.
  pose proof (bcp_exit_snapshot_ready__bcp_exit_results
    F n live original_count cap snap new_snap ranks1 logical_dl
    bcpvar unitcl value_cell cur_states cur_true cur_unassigned i
    (conj Hbcpvar_lo Hbcpvar_hi) (conj Hunitcl_lo Hunitcl_hi) Hvc01
    Hcoh Hstable_new Hrows_eq Hvalues_eq Hreasons_eq Hlevels_eq Hmixed ltac:(lia))
    as [Hcoherent_final Hstable_final].
  assert (Hno_conflict_final :
    no_conflict
      (cdcl_view_of_snapshot n
        ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |})
        ranks1 logical_dl)).
  {
    eapply coherent_states_no_conflict__bcp_exit_results.
    - exact Hcoherent_final.
    - intros k Hk.
      cbn.
      apply (Hconflict_miss Hconflict_eq k).
      lia.
  }
  Exists ({| snap_values := snap_values new_snap;
         snap_reasons := snap_reasons new_snap; snap_levels := snap_levels new_snap;
         snap_rows := snap_rows snap; snap_states := cur_states;
         snap_true_counts := cur_true; snap_unassigned := cur_unassigned |}) ranks1.
  split_pure_spatial.
  2: cdcl_entailer.
  unfold solver_state. Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep, unconstrained_Assignment, solver_arrays_rep, variable_arrays_rep.
  cbn [snap_rows snap_values snap_levels snap_reasons snap_states snap_true_counts snap_unassigned].
  sep_apply (IntArray.full_to_seg states live cur_states).
  sep_apply (IntArray.full_to_seg true_counts live cur_true).
  sep_apply (IntArray.full_to_seg unassigned live cur_unassigned).
  unfold IntArray.seg.
  change (sizeof (INT)) with 4.
  cdcl_entailer.
Qed.

Lemma proof_of_bcp_return_wit_1 : bcp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists snap1 ranks1.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_bcp_return_wit_2 : bcp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists snap1 ranks1.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_bcp_return_wit_3 : bcp_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists final_snap final_ranks.
  split_pure_spatial.
  - unfold propagation_result.
    Exists snap ranks bcpvar.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; assumption.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_bcp_return_wit_4 : bcp_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hquiet : propagation_quiescent (cdcl_view_of_snapshot n snap ranks logical_dl)).
  { split.
    - exact PreH15.
    - eapply (complete_unit_scan_no_unit__bcp_exit_results F n live original_count snap ranks logical_dl i).
      + exact PreH12.
      + lia.
      + exact (proj2 PreH14). }
  Exists snap ranks.
  split_pure_spatial.
  - unfold solver_state. Exists v_data cl_data.
    unfold sat_header_rep, var_header_rep, clause_header_rep,
      unconstrained_Assignment, variable_arrays_rep, solver_arrays_rep.
    cbn [poly_store poly_undef_store]. cdcl_entailer.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity].
Qed.
