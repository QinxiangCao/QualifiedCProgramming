From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_bcp_entail_wit_10_1 : bcp_entail_wit_10_1.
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
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?v ?l) 0 = ?v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 = 1) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = 1) |- _ => rename H into Hcell_i2 end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_i2 end.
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
  pose proof Hprefix as (Hconflict_wit & Hno_conflict).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hcell_unit Hvalue_cell] | [Hcell_unit Hvalue_cell]];
    [ | exfalso; lia ].
  assert (Hb : b = true).
  {
    eapply assigns_one_replaced_one_true__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvalue_cell in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
    F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (dense_decode_counts_pos__bcp_assignment_summary_a
    n (Znth i (snap_rows snap) (@nil Z)) bcpvar true Hrow_wf
    ltac:(split; lia) Hcell_i2) as [Hvar_d Htrue_d].
  simpl in Htrue_d.
  rewrite Hcs.
  Right.
  set (next_true :=
    replace_Znth i (Znth i cur_true 0 + 1) cur_true).
  set (next_unassigned :=
    replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned).
  set (next_states := replace_Znth i 0 cur_states).
  Exists true value_cell new_snap ranks1 next_states next_true next_unassigned (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  andp_cancel; try simpl_entail.
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar true logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 1
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_i2
      Hcell_unit Hvar_d Htrue_d ltac:(left; reflexivity))
      as [Hadvance _].
    exact Hadvance.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar true logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 1
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_i2
      Hcell_unit Hvar_d Htrue_d ltac:(left; reflexivity))
      as [_ Hnext].
    exact Hnext.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar true logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 1
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_i2
      Hcell_unit Hvar_d Htrue_d ltac:(left; reflexivity))
      as [Hadvance _].
    pose proof Hmixed as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    subst next_states.
    split.
    + intro Hconflict.
      pose proof (Hconflict_wit Hconflict) as [Hc0 [Hci Hcell]].
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
      exact Hcell.
    + intros Hconflict k Hk.
      destruct (Z.eq_dec k i) as [->|Hki].
      * rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
        apply (Hno_conflict Hconflict k); lia.
Qed.

Lemma proof_of_bcp_entail_wit_10_2 : bcp_entail_wit_10_2.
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
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?v ?l) 0 = ?v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 = 0) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = (-1)) |- _ => rename H into Hcell_i2 end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_i2 end.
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
  pose proof Hprefix as (Hconflict_wit & Hno_conflict).
  pose proof Hcoh as Hcoh_len.
  unfold coherent_snapshot in Hcoh_len.
  destruct Hcoh_len as (_ & _ & Hlengths & _ & _ & _).
  destruct Hlengths as (Hvalues_length & _).
  rewrite Hvalues_upd in Hval_read.
  rewrite Znth_replace_Znth_Same in Hval_read
    by (rewrite Hvalues_length; lia).
  destruct Hpol as [[Hcell_unit Hvalue_cell] | [Hcell_unit Hvalue_cell]];
    [ exfalso; lia | ].
  assert (Hb : b = false).
  {
    eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvalue_cell in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
    F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (dense_decode_counts_neg__bcp_assignment_summary_a
    n (Znth i (snap_rows snap) (@nil Z)) bcpvar false Hrow_wf
    ltac:(split; lia) Hcell_i2) as [Hvar_d Htrue_d].
  simpl in Htrue_d.
  rewrite Hcs.
  Right.
  set (next_true :=
    replace_Znth i (Znth i cur_true 0 + 1) cur_true).
  set (next_unassigned :=
    replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned).
  set (next_states := replace_Znth i 0 cur_states).
  Exists false value_cell new_snap ranks1 next_states next_true next_unassigned (i + 1).
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  andp_cancel; try simpl_entail.
  - unfold solver_explicit_state.
    Exists v_data cl_data.
    unfold sat_header_rep, var_header_rep, clause_header_rep,
      clause_arrays_explicit_rep, clause_summaries_explicit_rep,
      installed_rows_capacity_rep.
    try cbn [poly_store poly_undef_store].
    pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar false logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 1
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_i2
      Hcell_unit Hvar_d Htrue_d ltac:(left; reflexivity))
      as [Hadvance _].
    exact Hadvance.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar false logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 1
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_i2
      Hcell_unit Hvar_d Htrue_d ltac:(left; reflexivity))
      as [_ Hnext].
    exact Hnext.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar false logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 1
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_i2
      Hcell_unit Hvar_d Htrue_d ltac:(left; reflexivity))
      as [Hadvance _].
    pose proof Hmixed as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [Hstates _]].
    subst next_states.
    split.
    + intro Hconflict.
      pose proof (Hconflict_wit Hconflict) as [Hc0 [Hci Hcell]].
      split; [lia | split; [lia |]].
      rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
      exact Hcell.
    + intros Hconflict k Hk.
      destruct (Z.eq_dec k i) as [->|Hki].
      * rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
        apply (Hno_conflict Hconflict k); lia.
Qed.

Lemma proof_of_bcp_entail_wit_10_3 : bcp_entail_wit_10_3.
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
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?v ?l) 0 = ?v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 <> 0) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = (-1)) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (current_state = (Znth (i) (cur_states) (0))) |- _ => rename H into Hstate_old end.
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
    [ | exfalso; lia ].
  assert (Hb : b = true).
  {
    eapply assigns_one_replaced_one_true__bcp_assignment_summary_d;
      try eassumption; try (split; lia).
    rewrite Hvc in Hvalues_upd; exact Hvalues_upd.
  }
  subst b.
  pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
    F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (dense_decode_counts_neg__bcp_assignment_summary_a
    n (Znth i (snap_rows snap) (@nil Z)) bcpvar true Hrow_wf
    ltac:(split; lia) Hrow_cell) as [Hvar_d Htrue_d].
  simpl in Htrue_d.
  rewrite Hcs.
  Right.
  Exists true value_cell new_snap ranks1 (replace_Znth i 0 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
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
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar true logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 0
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_unit
      Hunit_cell Hvar_d Htrue_d
      ltac:(right; split; [reflexivity | rewrite <- Hstate_old; exact Hcs]))
      as [_ Hnext].
    exact Hnext.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar true logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 0
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_unit
      Hunit_cell Hvar_d Htrue_d
      ltac:(right; split; [reflexivity | rewrite <- Hstate_old; exact Hcs]))
      as [Hadvance _].
    pose proof Hmixed as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [_ [Htrue0 _]]].
    replace (Znth i cur_true 0 + 0) with (Znth i cur_true 0)
      in Hadvance by lia.
    rewrite replace_Znth_Znth in Hadvance by (rewrite Htrue0; lia).
    split; [exact Hassigns_one | split; [lia | exact Hadvance]].
Qed.

Lemma proof_of_bcp_entail_wit_10_4 : bcp_entail_wit_10_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  exfalso.

  match goal with
  | Hcoh : coherent_snapshot _ _ _ _ snap |- _ =>
      pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
        F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf
  end;
  pose proof (row_wf_cell_domain n
    (Znth i (snap_rows snap) (@nil Z)) bcpvar Hrow_wf ltac:(split; lia)) as Hcell;
  destruct Hcell as [Hcell|[Hcell|Hcell]]; contradiction.
Qed.

Lemma proof_of_bcp_entail_wit_10_5 : bcp_entail_wit_10_5.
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
    Hval : Znth ?i (replace_Znth ?i current_state ?l) 0 = ?v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs : current_state = v) by (rewrite <- Hread; exact Hval)
  end;
  (* normalize hypotheses and goal through the published read identities so
     the guard facts regain their pre-W2b current_state form; identities are
     consumed (cleared) once folded in *)
  repeat match goal with
  | Hread : Znth ?i (replace_Znth ?i ?v ?l) 0 = ?v |- _ =>
      repeat match goal with
      | Hx : context [ Znth i (replace_Znth i v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 <> 1) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = 1) |- _ => rename H into Hrow_cell end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hne_unit end.
  match goal with H : (current_state = (Znth (i) (cur_states) (0))) |- _ => rename H into Hstate_old end.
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
  pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
    F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (dense_decode_counts_pos__bcp_assignment_summary_a
    n (Znth i (snap_rows snap) (@nil Z)) bcpvar false Hrow_wf
    ltac:(split; lia) Hrow_cell) as [Hvar_d Htrue_d].
  simpl in Htrue_d.
  rewrite Hcs.
  Right.
  Exists false value_cell new_snap ranks1 (replace_Znth i 0 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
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
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar false logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 0
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_unit
      Hunit_cell Hvar_d Htrue_d
      ltac:(right; split; [reflexivity | rewrite <- Hstate_old; exact Hcs]))
      as [_ Hnext].
    exact Hnext.
  - pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
      F n live original_count snap ranks logical_dl
      (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
      bcpvar false logical_dl unitcl cur_states cur_true cur_unassigned
      cap i unitcl 0
      Hcoh Hassigns_one Hready Hmixed
      ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hne_unit
      Hunit_cell Hvar_d Htrue_d
      ltac:(right; split; [reflexivity | rewrite <- Hstate_old; exact Hcs]))
      as [Hadvance _].
    pose proof Hmixed as Hlens.
    unfold mixed_clause_summaries in Hlens.
    destruct Hlens as [_ [_ [Htrue0 _]]].
    replace (Znth i cur_true 0 + 0) with (Znth i cur_true 0)
      in Hadvance by lia.
    rewrite replace_Znth_Znth in Hadvance by (rewrite Htrue0; lia).
    split; [exact Hassigns_one | split; [lia | exact Hadvance]].
Qed.

Lemma proof_of_bcp_entail_wit_10_6 : bcp_entail_wit_10_6.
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
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 = 1) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth (i) ((snap_rows (snap))) ((@nil Z))) 0 = 1) |- _ => rename H into Hrow_cell end.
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
  Exists true value_cell new_snap ranks1 next_states next_true next_unassigned (i + 1).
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
