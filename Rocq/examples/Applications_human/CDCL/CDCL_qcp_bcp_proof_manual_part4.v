From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_bcp_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_bcp_entail_wit_10_14 : bcp_entail_wit_10_14.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 = 1) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth i (snap_rows snap) (@nil Z)) 0 = 1) |- _ => rename H into Hrow_cell end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot n snap ranks logical_dl)) |- _ => rename H into Hready end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hi_ne_unit end.
  match goal with H : (current_state = Znth i cur_states 0) |- _ => rename H into Hcur_state end.
  match goal with H : (Znth i (replace_Znth i current_state cur_states) 0 <> 0) |- _ => rename H into Hstate_nz end.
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
  assert (Hold_true_zero : Znth i cur_true 0 = 0).
  { pose proof (mixed_clause_summaries_old_at_processed__bcp_assignment_summary_a
      _ _ _ _ _ _ _ _ _ _ Hmix ltac:(lia) Hi_ne_unit) as Hold_summary.
    unfold summary_at, clause_summary_ok in Hold_summary.
    destruct Hold_summary as [Htrue0 [_ Hstate0]].
    rewrite <- Hcur_state in Hstate0.
    unfold expected_clause_state in Hstate0.
    pose proof (clause_true_count_nonnegative_base
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (Znth i
        (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
        (@nil literal))) as Hnn0.
    rewrite Htrue0.
    destruct ((0 <? clause_true_count
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (Znth i
        (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
        (@nil literal)))%Z) eqn:Hpos0.
    - exfalso; apply Hstate_nz; exact Hstate0.
    - apply Z.ltb_ge in Hpos0; lia. }
  pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
    F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (dense_decode_counts_pos__bcp_assignment_summary_a
    n (Znth i (snap_rows snap) (@nil Z)) bcpvar true Hrow_wf
    ltac:(split; lia) Hrow_cell) as [Hvar_d Htrue_d].
  pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
    F n live original_count snap ranks logical_dl
    (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
    bcpvar true logical_dl unitcl cur_states cur_true cur_unassigned
    cap i unitcl 1
    Hcoh Hassign Hready Hmix
    ltac:(split; lia) Hexempt ltac:(split; lia) Hi_ne_unit
    Hunit_cell Hvar_d Htrue_d ltac:(left; reflexivity)) as [Hmix_next Hnext].
  assert (Hcollapse : forall (l : list Z) (i local_v w : Z),
      replace_Znth i local_v (replace_Znth i w l) = replace_Znth i local_v l).
  { intros l0 k local_v w. unfold replace_Znth. set (m := Z.to_nat k); clearbody m; clear k.
    revert m; induction l0 as [|a l0 IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  replace (replace_Znth i 1 cur_true)
    with (replace_Znth i (Znth i cur_true 0 + 1) cur_true)
    by (rewrite Hold_true_zero; reflexivity).
  Right.
  Exists true value_cell new_snap ranks1 (replace_Znth i 0 cur_states) (replace_Znth i (Znth i cur_true 0 + 1) cur_true) (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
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
    + intros Hconflict k Hk.
      destruct (Z.eq_dec k i) as [->|Hki].
      * rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
        apply (Hconf_clear Hconflict k); lia.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.

Lemma proof_of_bcp_entail_wit_10_15 : bcp_entail_wit_10_15.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (Znth bcpvar (snap_values (new_snap)) 0 = 0) |- _ => rename H into Hval_read end.
  match goal with H : (Znth bcpvar (Znth i (snap_rows snap) (@nil Z)) 0 = (-1)) |- _ => rename H into Hrow_cell end.
  match goal with H : (coherent_snapshot F n live original_count snap) |- _ => rename H into Hcoh end.
  match goal with H : (bcp_ready (cdcl_view_of_snapshot n snap ranks logical_dl)) |- _ => rename H into Hready end.
  match goal with H : (i <> unitcl) |- _ => rename H into Hi_ne_unit end.
  match goal with H : (current_state = Znth i cur_states 0) |- _ => rename H into Hcur_state end.
  match goal with H : (Znth i (replace_Znth i current_state cur_states) 0 <> 0) |- _ => rename H into Hstate_nz end.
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
  assert (Hold_true_zero : Znth i cur_true 0 = 0).
  { pose proof (mixed_clause_summaries_old_at_processed__bcp_assignment_summary_a
      _ _ _ _ _ _ _ _ _ _ Hmix ltac:(lia) Hi_ne_unit) as Hold_summary.
    unfold summary_at, clause_summary_ok in Hold_summary.
    destruct Hold_summary as [Htrue0 [_ Hstate0]].
    rewrite <- Hcur_state in Hstate0.
    unfold expected_clause_state in Hstate0.
    pose proof (clause_true_count_nonnegative_base
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (Znth i
        (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
        (@nil literal))) as Hnn0.
    rewrite Htrue0.
    destruct ((0 <? clause_true_count
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (Znth i
        (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
        (@nil literal)))%Z) eqn:Hpos0.
    - exfalso; apply Hstate_nz; exact Hstate0.
    - apply Z.ltb_ge in Hpos0; lia. }
  pose proof (coherent_snapshot_row_wf__bcp_assignment_summary_a
    F n live original_count snap i Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (dense_decode_counts_neg__bcp_assignment_summary_a
    n (Znth i (snap_rows snap) (@nil Z)) bcpvar false Hrow_wf
    ltac:(split; lia) Hrow_cell) as [Hvar_d Htrue_d].
  pose proof (bcp_advance_satisfied_dense__bcp_scan_invariant
    F n live original_count snap ranks logical_dl
    (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
    bcpvar false logical_dl unitcl cur_states cur_true cur_unassigned
    cap i unitcl 1
    Hcoh Hassign Hready Hmix
    ltac:(split; lia) Hexempt ltac:(split; lia) Hi_ne_unit
    Hunit_cell Hvar_d Htrue_d ltac:(left; reflexivity)) as [Hmix_next Hnext].
  assert (Hcollapse : forall (l : list Z) (i local_v w : Z),
      replace_Znth i local_v (replace_Znth i w l) = replace_Znth i local_v l).
  { intros l0 k local_v w. unfold replace_Znth. set (m := Z.to_nat k); clearbody m; clear k.
    revert m; induction l0 as [|a l0 IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite Hcollapse.
  replace (replace_Znth i 1 cur_true)
    with (replace_Znth i (Znth i cur_true 0 + 1) cur_true)
    by (rewrite Hold_true_zero; reflexivity).
  Right.
  Exists false value_cell new_snap ranks1 (replace_Znth i 0 cur_states) (replace_Znth i (Znth i cur_true 0 + 1) cur_true) (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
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
    + intros Hconflict k Hk.
      destruct (Z.eq_dec k i) as [->|Hki].
      * rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia).
        apply (Hconf_clear Hconflict k); lia.
  - split; [exact Hassign | split; [exact Hexempt | exact Hmix_next]].
Qed.

Lemma proof_of_bcp_entail_wit_10_16 : bcp_entail_wit_10_16.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmix_pre
  end;
  try match goal with
  | Hread : Znth ?local_i (replace_Znth ?local_i current_state ?l) 0 = current_state,
    Hval : Znth ?local_i (replace_Znth ?local_i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs_pre : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;

  repeat match goal with
  | Hread : Znth ?local_i (replace_Znth ?local_i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth local_i (replace_Znth local_i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : Znth bcpvar (snap_values (new_snap)) 0 <> 0 |- _ => rename H into Hval_read end.
  match goal with H : coherent_snapshot F n live original_count snap |- _ => rename H into Hcoh end.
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
  assert (Hcollapse : forall (l : list Z) (local_i local_v w : Z),
    replace_Znth local_i local_v (replace_Znth local_i w l) = replace_Znth local_i local_v l).
  { clear. intros l local_i local_v w. unfold replace_Znth.
    set (m := Z.to_nat local_i); clearbody m; clear local_i.
    revert m; induction l as [|a l IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite ?Hcollapse.
  Right.
  Exists b value_cell new_snap ranks1 (replace_Znth i 2 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  (split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ]).
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - (match goal with
  | Hprefix : bcp_conflict_prefix ?conflict ?local_i ?states,
    Hmixed : mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |-
      bcp_conflict_prefix ?conflict (?local_i + 1)
        (replace_Znth ?local_i ?new_state ?states) =>
      let Hconflict_wit := fresh "Hconflict_wit" in
      let Hno_conflict := fresh "Hno_conflict" in
      let Hlens := fresh "Hlens" in
      let Hnz := fresh "Hconflict_nz" in
      let Heq := fresh "Hconflict_eq" in
      let Hk := fresh "Hk" in
      pose proof Hprefix as (Hconflict_wit & Hno_conflict);
      pose proof Hmixed as Hlens;
      unfold mixed_clause_summaries in Hlens;
      destruct Hlens as [_ [Hstates _]];
      split;
      [ intro Hnz;
        pose proof (Hconflict_wit Hnz) as [Hc0 [Hci Hcell]];
        split; [lia | split; [lia |]];
        rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia);
        exact Hcell
      | intros Heq k Hk;
        destruct (Z.eq_dec k local_i) as [->|Hki];
        [ rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia
        | rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia);
          apply (Hno_conflict Heq k); lia ] ]
  end).
  - assert (Hb : b = true) by
    (first [ eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d
           | eapply assigns_one_replaced_one_true__bcp_assignment_summary_d ];
     try eassumption; try (split; lia);
     match goal with
     | Hvc : value_cell = _, Hve : snap_values new_snap = _ |- _ =>
         rewrite Hvc in Hve; exact Hve
     end);
  match goal with
  | Hmix_conj : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _,
    Hcoh : coherent_snapshot _ _ _ _ snap,
    Hassign : assigns_one_idx _ _ bcpvar b logical_dl unitcl,
    Hready : bcp_ready _,
    Hneq : i <> unitcl,
    Hunit : Znth bcpvar (Znth unitcl (snap_rows snap) (@nil Z)) 0 = _,
    Hrow : Znth bcpvar (Znth i (snap_rows snap) (@nil Z)) 0 = _,
    Hold : current_state = Znth i cur_states 0,
    Hs0 : current_state <> 0,
    Hs1 : current_state <> 1,
    Hs2 : current_state <> 2 |- _ =>
      pose proof (bcp_advance_false_dense__bcp_assignment_summary_d
        F n live original_count snap ranks logical_dl
        (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
        bcpvar b logical_dl unitcl cur_states cur_true cur_unassigned
        cap i unitcl current_state 2 Hcoh Hassign Hready (proj2 (proj2 Hmix_conj))
        ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hneq
        ltac:(rewrite Hb; exact Hunit)
        ltac:(rewrite Hb; exact Hrow) Hold Hs0 Hs1 Hs2
        ltac:(first [ left; split; lia | right; split; [lia|reflexivity] ]))
        as [Hadvance Hnext]
  end.
    exact Hnext.
  - assert (Hb : b = true) by
    (first [ eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d
           | eapply assigns_one_replaced_one_true__bcp_assignment_summary_d ];
     try eassumption; try (split; lia);
     match goal with
     | Hvc : value_cell = _, Hve : snap_values new_snap = _ |- _ =>
         rewrite Hvc in Hve; exact Hve
     end);
  match goal with
  | Hmix_conj : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _,
    Hcoh : coherent_snapshot _ _ _ _ snap,
    Hassign : assigns_one_idx _ _ bcpvar b logical_dl unitcl,
    Hready : bcp_ready _,
    Hneq : i <> unitcl,
    Hunit : Znth bcpvar (Znth unitcl (snap_rows snap) (@nil Z)) 0 = _,
    Hrow : Znth bcpvar (Znth i (snap_rows snap) (@nil Z)) 0 = _,
    Hold : current_state = Znth i cur_states 0,
    Hs0 : current_state <> 0,
    Hs1 : current_state <> 1,
    Hs2 : current_state <> 2 |- _ =>
      pose proof (bcp_advance_false_dense__bcp_assignment_summary_d
        F n live original_count snap ranks logical_dl
        (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
        bcpvar b logical_dl unitcl cur_states cur_true cur_unassigned
        cap i unitcl current_state 2 Hcoh Hassign Hready (proj2 (proj2 Hmix_conj))
        ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hneq
        ltac:(rewrite Hb; exact Hunit)
        ltac:(rewrite Hb; exact Hrow) Hold Hs0 Hs1 Hs2
        ltac:(first [ left; split; lia | right; split; [lia|reflexivity] ]))
        as [Hadvance Hnext]
  end.
    (match goal with
  | Hmix_conj : ?Hassign /\ ?Hrange /\ _, Hadvance : ?Hmix_next |-
      ?Hassign /\ ?Hrange /\ ?Hmix_next =>
      split; [ exact (proj1 Hmix_conj) | split; [ exact (proj1 (proj2 Hmix_conj)) | exact Hadvance ] ]
  | Hassign : ?A, Hrange : ?R, Hadvance : ?M |- ?A /\ ?R /\ ?M =>
      split; [ exact Hassign | split; [ exact Hrange | exact Hadvance ] ]
  end).
Qed.

Lemma proof_of_bcp_entail_wit_10_17 : bcp_entail_wit_10_17.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | Hcoh : coherent_snapshot _ _ _ _ snap |- _ =>
      pose proof (coherent_snapshot_row_cell_domain__bcp_assignment_summary_b
        F n live original_count snap i bcpvar Hcoh ltac:(lia) ltac:(lia)) as Hdomain
  end.
  lia.
Qed.

Lemma proof_of_bcp_entail_wit_10_18 : bcp_entail_wit_10_18.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold variable_arrays_rep.
  repeat match goal with
  | Hs : bcp_clause_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold bcp_clause_scan in Hs
  end;
  match goal with
  | Hs : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 Hs)) as Hmix_pre
  end;
  try match goal with
  | Hread : Znth ?local_i (replace_Znth ?local_i current_state ?l) 0 = current_state,
    Hval : Znth ?local_i (replace_Znth ?local_i current_state ?l) 0 = ?local_v |- _ =>
      first [ constr_eq Hread Hval; fail 1 | idtac ];
      assert (Hcs_pre : current_state = local_v) by (rewrite <- Hread; exact Hval)
  end;

  repeat match goal with
  | Hread : Znth ?local_i (replace_Znth ?local_i ?local_v ?l) 0 = ?local_v |- _ =>
      repeat match goal with
      | Hx : context [ Znth local_i (replace_Znth local_i local_v l) 0 ] |- _ =>
          first [ constr_eq Hx Hread; fail 1 | rewrite Hread in Hx ]
      end;
      try rewrite Hread;
      clear Hread
  end.
  match goal with H : Znth bcpvar (snap_values (new_snap)) 0 <> 1 |- _ => rename H into Hval_read end.
  match goal with H : coherent_snapshot F n live original_count snap |- _ => rename H into Hcoh end.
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
  assert (Hcollapse : forall (l : list Z) (local_i local_v w : Z),
    replace_Znth local_i local_v (replace_Znth local_i w l) = replace_Znth local_i local_v l).
  { clear. intros l local_i local_v w. unfold replace_Znth.
    set (m := Z.to_nat local_i); clearbody m; clear local_i.
    revert m; induction l as [|a l IH]; intros m; destruct m; simpl; auto.
    rewrite IH; reflexivity. }
  rewrite ?Hcollapse.
  Right.
  Exists b value_cell new_snap ranks1 (replace_Znth i 2 cur_states) cur_true (replace_Znth i (Znth i cur_unassigned 0 - 1) cur_unassigned) (i + 1).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  unfold bcp_clause_scan, bcp_ready.
  try cbn [poly_store poly_undef_store].
  asrt_simpl_pure.
  sepcon_assoc_change.
  (split_pure_spatial;
  [ idtac
  | split_pures;
    dump_pre_spatial;
    try assumption;
    try reflexivity;
    try lia ]).
  - pose proof (installed_row_focus_merge
      row_table live i row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
    unfold installed_row_focus_rep in Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    sep_apply Hmerge.
    cancel.
  - (match goal with
  | Hprefix : bcp_conflict_prefix ?conflict ?local_i ?states,
    Hmixed : mixed_clause_summaries _ _ _ _ _ _ _ _ _ _ |-
      bcp_conflict_prefix ?conflict (?local_i + 1)
        (replace_Znth ?local_i ?new_state ?states) =>
      let Hconflict_wit := fresh "Hconflict_wit" in
      let Hno_conflict := fresh "Hno_conflict" in
      let Hlens := fresh "Hlens" in
      let Hnz := fresh "Hconflict_nz" in
      let Heq := fresh "Hconflict_eq" in
      let Hk := fresh "Hk" in
      pose proof Hprefix as (Hconflict_wit & Hno_conflict);
      pose proof Hmixed as Hlens;
      unfold mixed_clause_summaries in Hlens;
      destruct Hlens as [_ [Hstates _]];
      split;
      [ intro Hnz;
        pose proof (Hconflict_wit Hnz) as [Hc0 [Hci Hcell]];
        split; [lia | split; [lia |]];
        rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia);
        exact Hcell
      | intros Heq k Hk;
        destruct (Z.eq_dec k local_i) as [->|Hki];
        [ rewrite Znth_replace_Znth_Same by (rewrite Hstates; lia); lia
        | rewrite Znth_replace_Znth_Diff by (try rewrite Hstates; lia);
          apply (Hno_conflict Heq k); lia ] ]
  end).
  - assert (Hb : b = false) by
    (first [ eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d
           | eapply assigns_one_replaced_one_true__bcp_assignment_summary_d ];
     try eassumption; try (split; lia);
     match goal with
     | Hvc : value_cell = _, Hve : snap_values new_snap = _ |- _ =>
         rewrite Hvc in Hve; exact Hve
     end);
  match goal with
  | Hmix_conj : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _,
    Hcoh : coherent_snapshot _ _ _ _ snap,
    Hassign : assigns_one_idx _ _ bcpvar b logical_dl unitcl,
    Hready : bcp_ready _,
    Hneq : i <> unitcl,
    Hunit : Znth bcpvar (Znth unitcl (snap_rows snap) (@nil Z)) 0 = _,
    Hrow : Znth bcpvar (Znth i (snap_rows snap) (@nil Z)) 0 = _,
    Hold : current_state = Znth i cur_states 0,
    Hs0 : current_state <> 0,
    Hs1 : current_state <> 1,
    Hs2 : current_state <> 2 |- _ =>
      pose proof (bcp_advance_false_dense__bcp_assignment_summary_d
        F n live original_count snap ranks logical_dl
        (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
        bcpvar b logical_dl unitcl cur_states cur_true cur_unassigned
        cap i unitcl current_state 2 Hcoh Hassign Hready (proj2 (proj2 Hmix_conj))
        ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hneq
        ltac:(rewrite Hb; exact Hunit)
        ltac:(rewrite Hb; exact Hrow) Hold Hs0 Hs1 Hs2
        ltac:(first [ left; split; lia | right; split; [lia|reflexivity] ]))
        as [Hadvance Hnext]
  end.
    exact Hnext.
  - assert (Hb : b = false) by
    (first [ eapply assigns_one_replaced_zero_false__bcp_assignment_summary_d
           | eapply assigns_one_replaced_one_true__bcp_assignment_summary_d ];
     try eassumption; try (split; lia);
     match goal with
     | Hvc : value_cell = _, Hve : snap_values new_snap = _ |- _ =>
         rewrite Hvc in Hve; exact Hve
     end);
  match goal with
  | Hmix_conj : _ /\ _ /\ mixed_clause_summaries _ _ _ _ _ _ _ _ _ _,
    Hcoh : coherent_snapshot _ _ _ _ snap,
    Hassign : assigns_one_idx _ _ bcpvar b logical_dl unitcl,
    Hready : bcp_ready _,
    Hneq : i <> unitcl,
    Hunit : Znth bcpvar (Znth unitcl (snap_rows snap) (@nil Z)) 0 = _,
    Hrow : Znth bcpvar (Znth i (snap_rows snap) (@nil Z)) 0 = _,
    Hold : current_state = Znth i cur_states 0,
    Hs0 : current_state <> 0,
    Hs1 : current_state <> 1,
    Hs2 : current_state <> 2 |- _ =>
      pose proof (bcp_advance_false_dense__bcp_assignment_summary_d
        F n live original_count snap ranks logical_dl
        (cdcl_view_of_snapshot n new_snap ranks1 logical_dl)
        bcpvar b logical_dl unitcl cur_states cur_true cur_unassigned
        cap i unitcl current_state 2 Hcoh Hassign Hready (proj2 (proj2 Hmix_conj))
        ltac:(split; lia) ltac:(split; lia) ltac:(split; lia) Hneq
        ltac:(rewrite Hb; exact Hunit)
        ltac:(rewrite Hb; exact Hrow) Hold Hs0 Hs1 Hs2
        ltac:(first [ left; split; lia | right; split; [lia|reflexivity] ]))
        as [Hadvance Hnext]
  end.
    (match goal with
  | Hmix_conj : ?Hassign /\ ?Hrange /\ _, Hadvance : ?Hmix_next |-
      ?Hassign /\ ?Hrange /\ ?Hmix_next =>
      split; [ exact (proj1 Hmix_conj) | split; [ exact (proj1 (proj2 Hmix_conj)) | exact Hadvance ] ]
  | Hassign : ?A, Hrange : ?R, Hadvance : ?M |- ?A /\ ?R /\ ?M =>
      split; [ exact Hassign | split; [ exact Hrange | exact Hadvance ] ]
  end).
Qed.
