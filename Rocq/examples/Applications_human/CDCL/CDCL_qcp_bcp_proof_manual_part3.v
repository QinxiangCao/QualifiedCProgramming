From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_bcp_entail_wit_10_7 : bcp_entail_wit_10_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmixed
  end;
  try match goal with
  | Hread : Znth ?i (replace_Znth ?i current_state ?l) 0 = current_state,
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 = 0) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = (-1)) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  match goal with
  | Hd : bcp_assignment_delta _ _ _ _ _ _ _ _ _ _ |- _ => rename Hd into Hdelta
  end.
  pose proof Hdelta as
    (Hrows_eq & Hpol & Hvalues_upd & Hreasons_upd & Hlevels_upd & Hassigns_one).
  match goal with
  | Hp : bcp_conflict_prefix _ _ _ |- _ => rename Hp into Hprefix
  end.
  pose proof Hprefix as (Hconf_found & Hconf_clear).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hunit_cell Hvc] | [Hunit_cell Hvc]];
    [ exfalso; lia | ].
  assert (Hb : b = false).
  {
    eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvc in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [Hassign [Hexempt Hmix]]
  end.
  assert (Hmix_next :
    mixed_clause_summaries
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (assignment (cdcl_view_of_snapshot n new_snap ranks1 logical_dl))
      (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
      (replace_Znth i 0 cur_states)
      (replace_Znth i (Znth i cur_true 0 + 1) cur_true)
      (replace_Znth i (Znth i cur_unassigned 0 - 1)
        cur_unassigned)
      live cap (i + 1) (Some unitcl)).
  {
    eapply bcp_summary_assign_satisfied_step__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix.
    - lia.
    - lia.
    - lia.
    - eapply coherent_snapshot_dense_satisfying_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + lia.
      + lia.
      + exact Hrow_cell.
  }
  assert (Hnext :
    Znth (i + 1) (replace_Znth i 0 cur_states) 0 <> 1).
  {
    eapply bcp_next_state_not_conflict__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix_next.
    - exact Hready.
    - lia.
    - exact Hexempt.
    - eapply coherent_snapshot_dense_satisfying_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + exact Hexempt.
      + lia.
      + exact Hunit_cell.
  }
  assert (Hcollapse : forall (l : list Z) (i local_v w : Z),
      replace_Znth i local_v (replace_Znth i w l) = replace_Znth i local_v l).
  { intros l0 k local_v w. unfold replace_Znth. set (m := Z.to_nat k); clearbody m; clear k.
    revert m; induction l0 as [|a l0 IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  Right.
  set (next_true :=
    replace_Znth i (Znth i cur_true 0 + 1) cur_true).
  set (next_unassigned :=
    replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned).
  set (next_states := replace_Znth i 0 cur_states).
  Exists false value_cell new_snap ranks1 next_states next_true next_unassigned (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ].
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof Hmixed as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    subst next_states.
    split.
    + intro Hconflict.
      pose proof (Hconf_found Hconflict) as [Hc0 [Hci Hcell]].
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
      exact Hcell.
    + intros Hconflict k Hk.
      destruct (Z.eq_dec k i) as [->|Hki].
      * rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
        apply (Hconf_clear Hconflict k); lia.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.

Lemma proof_of_bcp_entail_wit_10_8 : bcp_entail_wit_10_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmixed
  end;
  try match goal with
  | Hread : Znth ?i (replace_Znth ?i current_state ?l) 0 = current_state,
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 <> 0) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = (-1)) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  match goal with
  | Hd : bcp_assignment_delta _ _ _ _ _ _ _ _ _ _ |- _ => rename Hd into Hdelta
  end.
  pose proof Hdelta as
    (Hrows_eq & Hpol & Hvalues_upd & Hreasons_upd & Hlevels_upd & Hassigns_one).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hunit_cell Hvc] | [Hunit_cell Hvc]];
    [ | exfalso; lia ].
  assert (Hb : b = true).
  {
    eapply assigns_one_replaced_one_true__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvc in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [Hassign [Hexempt Hmix]]
  end.
  assert (Hmix_next :
    mixed_clause_summaries
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (assignment (cdcl_view_of_snapshot n new_snap ranks1 logical_dl))
      (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
      (replace_Znth i 1 cur_states) cur_true
      (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned)
      live cap (i + 1) (Some unitcl)).
  {
    eapply bcp_summary_assign_falsified_step__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix.
    - lia.
    - lia.
    - lia.
    - eapply coherent_snapshot_dense_falsified_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + lia.
      + lia.
      + exact Hrow_cell.
  }
  assert (Hnext :
    Znth (i + 1) (replace_Znth i 1 cur_states) 0 <> 1).
  {
    eapply bcp_next_state_not_conflict__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix_next.
    - exact Hready.
    - lia.
    - exact Hexempt.
    - eapply coherent_snapshot_dense_satisfying_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + exact Hexempt.
      + lia.
      + exact Hunit_cell.
  }
  assert (Hcollapse : forall (l : list Z) (j local_v w : Z),
    replace_Znth j local_v (replace_Znth j w l) = replace_Znth j local_v l).
  { clear. intros l j local_v w. unfold replace_Znth.
    set (m := Z.to_nat j); clearbody m; clear j.
    revert m; induction l as [|a l IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  Right.
  Exists true value_cell new_snap ranks1 (replace_Znth i 1 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ].
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof Hmix as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    split.
    + intro Hne_minus.
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia).
      reflexivity.
    + intro Hminus.
      lia.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.

Lemma proof_of_bcp_entail_wit_10_9 : bcp_entail_wit_10_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hcoh : coherent_snapshot _ _ _ _ snap |- _ =>
      pose proof (coherent_snapshot_row_cell_domain__bcp_assignment_summary_b
        F n live original_count snap i bcpvar Hcoh ltac:(lia) ltac:(lia)) as Hdomain
  end;
  lia.
Qed.

Lemma proof_of_bcp_entail_wit_10_10 : bcp_entail_wit_10_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmixed
  end;
  try match goal with
  | Hread : Znth ?i (replace_Znth ?i current_state ?l) 0 = current_state,
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 <> 1) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = 1) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  match goal with
  | Hd : bcp_assignment_delta _ _ _ _ _ _ _ _ _ _ |- _ => rename Hd into Hdelta
  end.
  pose proof Hdelta as
    (Hrows_eq & Hpol & Hvalues_upd & Hreasons_upd & Hlevels_upd & Hassigns_one).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hunit_cell Hvc] | [Hunit_cell Hvc]];
    [ exfalso; lia | ].
  assert (Hb : b = false).
  {
    eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvc in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [Hassign [Hexempt Hmix]]
  end.
  assert (Hmix_next :
    mixed_clause_summaries
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (assignment (cdcl_view_of_snapshot n new_snap ranks1 logical_dl))
      (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
      (replace_Znth i 1 cur_states) cur_true
      (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned)
      live cap (i + 1) (Some unitcl)).
  {
    eapply bcp_summary_assign_falsified_step__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix.
    - lia.
    - lia.
    - lia.
    - eapply coherent_snapshot_dense_falsified_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + lia.
      + lia.
      + exact Hrow_cell.
  }
  assert (Hnext :
    Znth (i + 1) (replace_Znth i 1 cur_states) 0 <> 1).
  {
    eapply bcp_next_state_not_conflict__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix_next.
    - exact Hready.
    - lia.
    - exact Hexempt.
    - eapply coherent_snapshot_dense_satisfying_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + exact Hexempt.
      + lia.
      + exact Hunit_cell.
  }
  assert (Hcollapse : forall (l : list Z) (j local_v w : Z),
    replace_Znth j local_v (replace_Znth j w l) = replace_Znth j local_v l).
  { clear. intros l j local_v w. unfold replace_Znth.
    set (m := Z.to_nat j); clearbody m; clear j.
    revert m; induction l as [|a l IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  Right.
  set (next_unassigned :=
    replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned).
  set (next_states := replace_Znth i 1 cur_states).
  Exists false value_cell new_snap ranks1 next_states cur_true next_unassigned (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ].
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof Hmix as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    subst next_states.
    split.
    + intro Hne_minus.
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia).
      reflexivity.
    + intro Hminus.
      lia.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.

Lemma proof_of_bcp_entail_wit_10_11 : bcp_entail_wit_10_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmixed
  end;
  try match goal with
  | Hread : Znth ?i (replace_Znth ?i current_state ?l) 0 = current_state,
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 <> 0) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = (-1)) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (conflict <> (-1)) |- _ => rename H into Hconf_ne end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  match goal with
  | Hd : bcp_assignment_delta _ _ _ _ _ _ _ _ _ _ |- _ => rename Hd into Hdelta
  end.
  match goal with
  | Hp : bcp_conflict_prefix _ _ _ |- _ => rename Hp into Hprefix
  end.
  pose proof Hprefix as (Hconf_found & Hconf_clear).
  pose proof Hdelta as
    (Hrows_eq & Hpol & Hvalues_upd & Hreasons_upd & Hlevels_upd & Hassigns_one).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hunit_cell Hvc] | [Hunit_cell Hvc]];
    [ | exfalso; lia ].
  assert (Hb : b = true).
  {
    eapply assigns_one_replaced_one_true__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvc in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [Hassign [Hexempt Hmix]]
  end.
  assert (Hmix_next :
    mixed_clause_summaries
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (assignment (cdcl_view_of_snapshot n new_snap ranks1 logical_dl))
      (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
      (replace_Znth i 1 cur_states) cur_true
      (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned)
      live cap (i + 1) (Some unitcl)).
  {
    eapply bcp_summary_assign_falsified_step__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix.
    - lia.
    - lia.
    - lia.
    - eapply coherent_snapshot_dense_falsified_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + lia.
      + lia.
      + exact Hrow_cell.
  }
  assert (Hnext :
    Znth (i + 1) (replace_Znth i 1 cur_states) 0 <> 1).
  {
    eapply bcp_next_state_not_conflict__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix_next.
    - exact Hready.
    - lia.
    - exact Hexempt.
    - eapply coherent_snapshot_dense_satisfying_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + exact Hexempt.
      + lia.
      + exact Hunit_cell.
  }
  assert (Hcollapse : forall (xs : list Z) (idx local_v w : Z),
    replace_Znth idx local_v (replace_Znth idx w xs) = replace_Znth idx local_v xs).
  { intros xs idx local_v w. unfold replace_Znth.
    set (k := Z.to_nat idx); clearbody k; clear idx.
    revert k; induction xs as [|a xs IH]; intros k; destruct k; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  Right.
  Exists true value_cell new_snap ranks1 (replace_Znth i 1 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ].
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof Hmix as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    split.
    + intro Hconflict.
      pose proof (Hconf_found Hconflict) as [Hc0 [Hci Hcell]].
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
      exact Hcell.
    + intro Habs.
      contradiction.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.

Lemma proof_of_bcp_entail_wit_10_12 : bcp_entail_wit_10_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  exfalso.

  match goal with
  | Hcoh : coherent_snapshot _ _ _ _ snap |- _ =>
      pose proof (coherent_snapshot_row_cell_domain__bcp_assignment_summary_b
        F n live original_count snap i bcpvar Hcoh ltac:(lia) ltac:(lia)) as Hdomain
  end;
  lia.
Qed.

Lemma proof_of_bcp_entail_wit_10_13 : bcp_entail_wit_10_13.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmixed
  end;
  try match goal with
  | Hread : Znth ?i (replace_Znth ?i current_state ?l) 0 = current_state,
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 <> 1) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = 1) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (conflict <> (-1)) |- _ => rename H into Hconf_ne end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl))) |- _ => rename H into Hready end.
  match goal with
  | Hd : bcp_assignment_delta _ _ _ _ _ _ _ _ _ _ |- _ => rename Hd into Hdelta
  end.
  match goal with
  | Hp : bcp_conflict_prefix _ _ _ |- _ => rename Hp into Hprefix
  end.
  pose proof Hprefix as (Hconf_found & Hconf_clear).
  pose proof Hdelta as
    (Hrows_eq & Hpol & Hvalues_upd & Hreasons_upd & Hlevels_upd & Hassigns_one).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hunit_cell Hvc] | [Hunit_cell Hvc]];
    [ exfalso; lia | ].
  assert (Hb : b = false).
  {
    eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvc in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hs as [Hassign [Hexempt Hmix]]
  end.
  assert (Hmix_next :
    mixed_clause_summaries
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (assignment (cdcl_view_of_snapshot n new_snap ranks1 logical_dl))
      (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
      (replace_Znth i 1 cur_states) cur_true
      (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned)
      live cap (i + 1) (Some unitcl)).
  {
    eapply bcp_summary_assign_falsified_step__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix.
    - lia.
    - lia.
    - lia.
    - eapply coherent_snapshot_dense_falsified_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + lia.
      + lia.
      + exact Hrow_cell.
  }
  assert (Hnext :
    Znth (i + 1) (replace_Znth i 1 cur_states) 0 <> 1).
  {
    eapply bcp_next_state_not_conflict__bcp_assignment_summary_b.
    - exact Hassign.
    - exact Hmix_next.
    - exact Hready.
    - lia.
    - exact Hexempt.
    - eapply coherent_snapshot_dense_satisfying_at__bcp_assignment_summary_b.
      + exact Hcoh.
      + exact Hexempt.
      + lia.
      + exact Hunit_cell.
  }
  assert (Hcollapse : forall (xs : list Z) (idx local_v w : Z),
    replace_Znth idx local_v (replace_Znth idx w xs) = replace_Znth idx local_v xs).
  { intros xs idx local_v w. unfold replace_Znth.
    set (k := Z.to_nat idx); clearbody k; clear idx.
    revert k; induction xs as [|a xs IH]; intros k; destruct k; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  Right.
  Exists false value_cell new_snap ranks1 (replace_Znth i 1 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ].
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof Hmix as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    split.
    + intro Hconflict.
      pose proof (Hconf_found Hconflict) as [Hc0 [Hci Hcell]].
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
      exact Hcell.
    + intro Habs.
      contradiction.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.
