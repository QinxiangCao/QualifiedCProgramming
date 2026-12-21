From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_backtrack_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_backtrack_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_backtrack_proof_auto.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_lib.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_proof_common.
From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_tactics.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_backtrack_entail_wit_1 : backtrack_entail_wit_1.
Proof.
  unfold backtrack_entail_wit_1.
  left.
  intros.
  LLM_pre_process ltac:(int_auto).
  bind_fact (coherent_snapshot F n live original_count snap) as Hcoh.
  (* [backtrack]'s precondition is folded into [backjump_state] and its exit
     into [solver_state]; the two differ only by the promise and by the
     [variable_arrays_rep]/[unconstrained_Assignment] spelling, so the whole
     entailment is one head cancellation at [current_snap := snap]. *)
  Exists snap ranks.
  unfold backtrack_outer.
  cdcl_entailer.
  - unfold backjump_state, solver_state, unconstrained_Assignment.
    Intros s_pre_v_data s_pre_cl_data.
    Exists s_pre_v_data s_pre_cl_data.
    cdcl_entailer.
  - apply prefix_restriction_zero_same_snapshot__backtrack_entry_clear_a.
    lia.
  - cbn [cdcl_view_of_snapshot].
    apply coherent_snapshot_mixed_same__backtrack_entry_clear_a with
      (F := F) (original_count := original_count); assumption.
  - unfold coherent_snapshot in Hcoh.
    tauto.
  - unfold coherent_snapshot in Hcoh.
    tauto.
Qed.

Lemma proof_of_backtrack_entail_wit_2 : backtrack_entail_wit_2.
Proof.
  unfold backtrack_entail_wit_2.
  left.
  intros.
  LLM_pre_process ltac:(int_auto).
  bind_fact (Znth i (snap_levels current_snap) 0 > back_dl) as Hlevel_pre.
  bind_fact (Znth i (snap_values current_snap) 0 <> (-1)) as Hvalue_pre.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_cur.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_cur.
  bind_fact (backtrack_outer
      (cdcl_view_of_snapshot n snap ranks conflict_dl)
      (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
      n back_dl i live cap
      (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
      (snap_states current_snap) (snap_true_counts current_snap)
      (snap_unassigned current_snap)) as Houter.
  assert (Hvalues_length : Zlength (snap_values current_snap) = n).
  { unfold snapshot_lengths in Hlen_cur. tauto. }
  assert (Hlevels_length : Zlength (snap_levels current_snap) = n).
  { unfold snapshot_lengths in Hlen_cur. tauto. }
  assert (Hvalue_default :
      Znth i (snap_values current_snap) (-1) =
      Znth i (snap_values current_snap) 0).
  { apply Znth_indep. lia. }
  assert (Hlevel_default :
      Znth i (snap_levels current_snap) (-1) =
      Znth i (snap_levels current_snap) 0).
  { apply Znth_indep. lia. }
  assert (Hvalue_assigned :
      Znth i (snap_values current_snap) (-1) <> -1).
  { rewrite Hvalue_default. exact Hvalue_pre. }
  assert (Hlevel_above :
      Znth i (snap_levels current_snap) (-1) > back_dl).
  { rewrite Hlevel_default. exact Hlevel_pre. }
  set (after_snap :=
    {| snap_values := replace_Znth i (-1) (snap_values current_snap);
       snap_reasons := replace_Znth i (-1) (snap_reasons current_snap);
       snap_levels := replace_Znth i (-1) (snap_levels current_snap);
       snap_rows := snap_rows current_snap;
       snap_states := snap_states current_snap;
       snap_true_counts := snap_true_counts current_snap;
       snap_unassigned := snap_unassigned current_snap |}).
  set (after_ranks := fun y =>
    if Z.eq_dec y i then None else current_ranks y).
  pose proof Houter as H.
  unfold backtrack_outer in H.
  Exists current_snap current_ranks after_snap after_ranks (snap_states current_snap) (snap_true_counts current_snap) (snap_unassigned current_snap).
  unfold backtrack_inner_state, solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep.
  unfold backtrack_inner.
  cdcl_entailer.
  (* The precondition spells the clause summaries `seg p 0 live`, the shared
     head spells the same assertion `full p live`; equal by definition, not by
     syntax. *)
  - sep_apply_l_atomic (IntArray.seg_to_full unassigned 0 live (snap_unassigned current_snap)).
    sep_apply_l_atomic (IntArray.seg_to_full true_counts 0 live (snap_true_counts current_snap)).
    sep_apply_l_atomic (IntArray.seg_to_full states 0 live (snap_states current_snap)).
    rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r. cancel.
  - subst after_snap.
    pose proof (cleared_snapshot_lengths_cells__backtrack_entry_clear_a
      n live current_snap i Hlen_cur Hcells_cur ltac:(split; lia)) as Hafter.
    exact (proj1 Hafter).
  - subst after_snap.
    pose proof (cleared_snapshot_lengths_cells__backtrack_entry_clear_a
      n live current_snap i Hlen_cur Hcells_cur ltac:(split; lia)) as Hafter.
    exact (proj2 Hafter).
  - subst after_snap. subst after_ranks.
    eapply cleared_snapshot_clears_one__backtrack_entry_clear_a
      with (live := live); eauto.
    split; lia.
  - destruct H as [_ [_ Hmix]].
    eapply mixed_clause_summaries_reset_zero__backtrack_entry_clear_a.
    exact Hmix.
Qed.

Lemma proof_of_backtrack_entail_wit_3 : backtrack_entail_wit_3.
Proof.
  unfold backtrack_entail_wit_3.
  left.
  intros.
  LLM_pre_process ltac:(int_auto).
  unfold installed_rows_capacity_rep.
  sep_apply (installed_row_focus_split row_table live j
    (snap_rows current_snap) ltac:(lia)).
  Intros row_ptr.
  Exists current_snap current_ranks after_snap after_ranks cur_states cur_true cur_unassigned row_ptr.
  unfold backtrack_row_focus_state, solver_row_focus_state.
  Exists v_data cl_data.
  unfold installed_row_focus_rep, sat_header_rep, var_header_rep,
    clause_header_rep, clause_summaries_explicit_rep.
  split_pure_spatial.
  - msat_cancel_sound; cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + apply snapshot_row_length__backtrack_entry_clear_a
        with (live := live); try assumption; lia.
    + tauto.
Qed.


Lemma proof_of_backtrack_entail_wit_4_1 : backtrack_entail_wit_4_1.
Proof.
  unfold backtrack_entail_wit_4_1. right. intros. LLM_pre_process ltac:(int_auto).
  bind_fact (Znth i (snap_values current_snap) 0 = 1) as Hvalue_cell.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hrow_cell.
  bind_fact (Znth j cur_states 0 = 0) as Hstate_zero.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  assert (Hassign :
      assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some true).
  { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
      n current_snap i true ltac:(get_values_len current_snap) ltac:(lia) Hvalue_cell). }
  assert (Hmap :
      Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (@nil literal)
      = dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
  { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_map; reflexivity. }
  pose proof (dense_decode_pos_counts__backtrack_entry_clear_a
    (Znth j (snap_rows current_snap) (@nil Z)) i ltac:(rewrite Hrow_len; lia) Hrow_cell) as [Hvar Hsat].
  rewrite <- Hmap in Hvar, Hsat.
  pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
    (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
    (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
    (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
    cur_states cur_true cur_unassigned live cap j i true 1 0
    Hclear Hmix ltac:(lia) Hassign Hvar Hsat
    ltac:(left; repeat split; lia)) as Hmix_new.
  assert (Hstates_same : replace_Znth j 0 cur_states = cur_states).
  { rewrite <- Hstate_zero. apply replace_Znth_Znth. }
  rewrite Hstates_same in Hmix_new.
  backtrack_advance_epilogue current_ranks after_ranks after_snap current_snap row_ptr j row_table live.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
Qed.


Lemma proof_of_backtrack_entail_wit_4_2 : backtrack_entail_wit_4_2.
Proof.
  unfold backtrack_entail_wit_4_2. right. intros. LLM_pre_process ltac:(int_auto).
  bind_fact (Znth i (snap_values current_snap) 0 = 0) as Hvalue_cell.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = (-1)) as Hrow_cell.
  bind_fact (Znth j cur_states 0 = 0) as Hstate_zero.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  assert (Hassign :
      assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some false).
  { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
      n current_snap i false ltac:(get_values_len current_snap) ltac:(lia) Hvalue_cell). }
  assert (Hmap :
      Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (@nil literal)
      = dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
  { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_map; reflexivity. }
  pose proof (dense_decode_neg_counts__backtrack_entry_clear_a
    (Znth j (snap_rows current_snap) (@nil Z)) i ltac:(rewrite Hrow_len; lia) Hrow_cell) as [Hvar Hsat].
  rewrite <- Hmap in Hvar, Hsat.
  pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
    (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
    (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
    (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
    cur_states cur_true cur_unassigned live cap j i false 1 0
    Hclear Hmix ltac:(lia) Hassign Hvar Hsat
    ltac:(left; repeat split; lia)) as Hmix_new.
  assert (Hstates_same : replace_Znth j 0 cur_states = cur_states).
  { rewrite <- Hstate_zero. apply replace_Znth_Znth. }
  rewrite Hstates_same in Hmix_new.
  backtrack_advance_epilogue current_ranks after_ranks after_snap current_snap row_ptr j row_table live.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
Qed.


Lemma proof_of_backtrack_entail_wit_4_3 : backtrack_entail_wit_4_3.
Proof.
  unfold backtrack_entail_wit_4_3. right. intros. LLM_pre_process ltac:(int_auto).
  bind_fact (Znth i (snap_values current_snap) 0 = 1) as Hvalue_cell.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hrow_cell.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  assert (Hassign :
      assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some true).
  { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
      n current_snap i true ltac:(get_values_len current_snap) ltac:(lia) Hvalue_cell). }
  assert (Hmap :
      Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (@nil literal)
      = dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
  { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_map; reflexivity. }
  pose proof (dense_decode_pos_counts__backtrack_entry_clear_a
    (Znth j (snap_rows current_snap) (@nil Z)) i ltac:(rewrite Hrow_len; lia) Hrow_cell) as [Hvar Hsat].
  rewrite <- Hmap in Hvar, Hsat.
  pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
    (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
    (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
    (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
    cur_states cur_true cur_unassigned live cap j i true 1 (- Znth j cur_unassigned 0 - 1)
    Hclear Hmix ltac:(lia) Hassign Hvar Hsat
    ltac:(right; left; repeat split; lia)) as Hmix_new.
  backtrack_advance_epilogue current_ranks after_ranks after_snap current_snap row_ptr j row_table live.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
Qed.


Lemma proof_of_backtrack_entail_wit_4_4 : backtrack_entail_wit_4_4.
Proof.
  unfold backtrack_entail_wit_4_4. right. intros. LLM_pre_process ltac:(int_auto).
  bind_fact (Znth i (snap_values current_snap) 0 = 0) as Hvalue_cell.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = (-1)) as Hrow_cell.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  assert (Hassign :
      assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some false).
  { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
      n current_snap i false ltac:(get_values_len current_snap) ltac:(lia) Hvalue_cell). }
  assert (Hmap :
      Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (@nil literal)
      = dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
  { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_map; reflexivity. }
  pose proof (dense_decode_neg_counts__backtrack_entry_clear_a
    (Znth j (snap_rows current_snap) (@nil Z)) i ltac:(rewrite Hrow_len; lia) Hrow_cell) as [Hvar Hsat].
  rewrite <- Hmap in Hvar, Hsat.
  pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
    (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
    (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
    (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
    cur_states cur_true cur_unassigned live cap j i false 1 (- Znth j cur_unassigned 0 - 1)
    Hclear Hmix ltac:(lia) Hassign Hvar Hsat
    ltac:(right; left; repeat split; lia)) as Hmix_new.
  backtrack_advance_epilogue current_ranks after_ranks after_snap current_snap row_ptr j row_table live.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
Qed.


Lemma proof_of_backtrack_entail_wit_4_5 : backtrack_entail_wit_4_5.
Proof.
  unfold backtrack_entail_wit_4_5. right. intros. LLM_pre_process ltac:(int_auto).
  bind_fact (Znth i (snap_values current_snap) 0 = 1) as Hvalue_cell.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hrow_cell.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  assert (Hassign :
      assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some true).
  { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
      n current_snap i true ltac:(get_values_len current_snap) ltac:(lia) Hvalue_cell). }
  assert (Hmap :
      Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (@nil literal)
      = dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
  { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_map; reflexivity. }
  pose proof (dense_decode_pos_counts__backtrack_entry_clear_a
    (Znth j (snap_rows current_snap) (@nil Z)) i ltac:(rewrite Hrow_len; lia) Hrow_cell) as [Hvar Hsat].
  rewrite <- Hmap in Hvar, Hsat.
  pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
    (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
    (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
    (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
    cur_states cur_true cur_unassigned live cap j i true 1 2
    Hclear Hmix ltac:(lia) Hassign Hvar Hsat
    ltac:(right; right; left; repeat split; lia)) as Hmix_new.
  backtrack_advance_epilogue current_ranks after_ranks after_snap current_snap row_ptr j row_table live.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
Qed.


Lemma proof_of_backtrack_entail_wit_4_6 : backtrack_entail_wit_4_6.
Proof.
  aggressive_pre_process.
  bind_fact (Znth i (snap_values current_snap) 0 = 0) as Hvalue_cell.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = (-1)) as Hrow_cell.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - assert (Hassign :
        assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some false).
    { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
        n current_snap i false ltac:(get_values_len current_snap) ltac:(lia) Hvalue_cell). }
    assert (Hclause :
        Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (nil : clause)
        = dense_decode (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_map; reflexivity. }
    pose proof (literal_counts_dense_decode_true__backtrack_clear_b
      (Znth j (snap_rows current_snap) (nil : list Z)) i false
      ltac:(rewrite Hrow_len; lia) (or_intror (conj Hrow_cell eq_refl))) as [Hvar_d Htrue_d].
    rewrite <- Hclause in Hvar_d, Htrue_d.
    exact (backtrack_clear_step_delta__backtrack_entry_clear_a
      (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
      (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
      (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
      cur_states cur_true cur_unassigned live cap j i false 1 2
      Hclear Hmix ltac:(lia) Hassign Hvar_d Htrue_d
      ltac:(right; right; left; repeat split; lia)).
Qed.


Lemma proof_of_backtrack_entail_wit_4_7 : backtrack_entail_wit_4_7.
Proof.
  aggressive_pre_process.
  bind_fact (Znth i (snap_values current_snap) 0 <> 0) as Hvalue_nonzero.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = (-1)) as Hrow_cell.
  bind_fact (Znth j cur_states 0 = 0) as Hstate_zero.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_cur.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_cur.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - pose proof Hlen_cur as Hlengths.
    destruct Hlengths as
      [Hvalues [Hreasons [Hlevels [Hrows_current Hlengths_tail]]]].
    pose proof Hcells_cur as Hcellswf.
    destruct Hcellswf as [Hcellswf Hcellswf_rows].
    assert (Hvalue_cell : Znth i (snap_values current_snap) (-1) = 1).
    { assert (Hne_v : Znth i (snap_values current_snap) (-1) <> 0).
      { rewrite (Znth_indep (snap_values current_snap) i (-1) 0) by lia.
        exact Hvalue_nonzero. }
      pose proof (proj1 (Hcellswf i ltac:(unfold var_in_range; lia))) as Hdom.
      lia. }
    assert (Hassign :
      assignment
        (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
        i = Some true).
    { change (snapshot_assignment n current_snap i = Some true).
      unfold snapshot_assignment.
      assert (Hguard : andb (Z.leb 0 i) (Z.ltb i n) = true).
      { apply andb_true_iff; split;
          [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      rewrite Hguard.
      unfold decode_value_cell.
      rewrite Hvalue_cell.
      reflexivity. }
    assert (Hclause :
      Znth j
        (installed_clauses
          (cdcl_view_of_snapshot n snap ranks conflict_dl))
        (nil : clause) =
      dense_decode
        (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b.
      rewrite <- Hrows_map.
      reflexivity. }
    pose proof
      (literal_counts_dense_decode_false__backtrack_clear_b
        (Znth j (snap_rows current_snap) (nil : list Z))
        i true ltac:(rewrite Hrow_len; lia)
        (or_intror (conj Hrow_cell eq_refl))) as [Hvar_dense Htrue_dense].
    eapply backtrack_summary_clear_step_false_unchanged__backtrack_clear_b.
    + exact Hclear.
    + exact Hmix.
    + lia.
    + exact Hassign.
    + rewrite Hclause; exact Hvar_dense.
    + rewrite Hclause; exact Htrue_dense.
    + exact Hstate_zero.
Qed.

Lemma proof_of_backtrack_entail_wit_4_8 : backtrack_entail_wit_4_8.
Proof.
  aggressive_pre_process.
  unfold variable_arrays_rep.
  backtrack_row_domain_absurd n j current_snap i.
Qed.


Lemma proof_of_backtrack_entail_wit_4_9 : backtrack_entail_wit_4_9.
Proof.
  aggressive_pre_process.
  bind_fact (snapshot_lengths n live current_snap) as Hlengths.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcellswf.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hcell_pos.
  bind_fact (Znth j cur_states 0 = 0) as Hstate_zero.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_eq.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - destruct Hlengths as
      [Hvalues [Hreasons [Hlevels [Hrows_current Hlengths_tail]]]].
    destruct Hcellswf as [Hcellswf Hcellswf_rows].
    assert (Hvalue_cell : Znth i (snap_values current_snap) (-1) = 0).
    { assert (Hne_v : Znth i (snap_values current_snap) (-1) <> 1).
      { rewrite (Znth_indep (snap_values current_snap) i (-1) 0) by lia.
        assumption. }
      pose proof (proj1 (Hcellswf i ltac:(unfold var_in_range; lia))) as Hdom.
      lia. }
    assert (Hassign :
      assignment
        (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
        i = Some false).
    { change (snapshot_assignment n current_snap i = Some false).
      unfold snapshot_assignment.
      assert (Hguard : andb (Z.leb 0 i) (Z.ltb i n) = true).
      { apply andb_true_iff; split;
          [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      rewrite Hguard.
      unfold decode_value_cell.
      rewrite Hvalue_cell.
      reflexivity. }
    assert (Hclause :
      Znth j
        (installed_clauses
          (cdcl_view_of_snapshot n snap ranks conflict_dl))
        (nil : clause) =
      dense_decode
        (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b.
      rewrite <- Hrows_eq.
      reflexivity. }
    pose proof
      (literal_counts_dense_decode_false__backtrack_clear_b
        (Znth j (snap_rows current_snap) (nil : list Z))
        i false ltac:(rewrite Hrow_len; lia)
        (or_introl (conj Hcell_pos eq_refl))) as [Hvar_dense Htrue_dense].
    eapply backtrack_summary_clear_step_false_unchanged__backtrack_clear_b.
    + exact Hclear.
    + exact Hmix.
    + lia.
    + exact Hassign.
    + rewrite Hclause; exact Hvar_dense.
    + rewrite Hclause; exact Htrue_dense.
    + exact Hstate_zero.
Qed.

Lemma proof_of_backtrack_entail_wit_4_10 : backtrack_entail_wit_4_10.
Proof.
  aggressive_pre_process.
  bind_fact (Znth i (snap_values current_snap) 0 = 0) as Hval_false.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hcell_pos.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_eq.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - assert (Hassign :
        assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some false).
    { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
        n current_snap i false ltac:(get_values_len current_snap) ltac:(lia) Hval_false). }
    assert (Hclause :
        Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (nil : clause)
        = dense_decode (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_eq; reflexivity. }
    pose proof (literal_counts_dense_decode_false__backtrack_clear_b
      (Znth j (snap_rows current_snap) (nil : list Z)) i false
      ltac:(rewrite Hrow_len; lia) (or_introl (conj Hcell_pos eq_refl))) as [Hvar_d Htrue_d].
    rewrite <- Hclause in Hvar_d, Htrue_d.
    pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
      (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
      (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
      (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
      cur_states cur_true cur_unassigned live cap j i false 0 2
      Hclear Hmix ltac:(lia) Hassign Hvar_d Htrue_d
      ltac:(right; right; right; right; left; repeat split; lia)) as Hmix_new.
    replace (Znth j cur_true 0 - 0) with (Znth j cur_true 0) in Hmix_new by lia.
    rewrite replace_Znth_Znth in Hmix_new.
    exact Hmix_new.
Qed.


Lemma proof_of_backtrack_entail_wit_4_11 : backtrack_entail_wit_4_11.
Proof.
  aggressive_pre_process.
  bind_fact (Znth i (snap_values current_snap) 0 = 1) as Hval_true.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = (-1)) as Hcell_neg.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_eq.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - assert (Hassign :
        assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some true).
    { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
        n current_snap i true ltac:(get_values_len current_snap) ltac:(lia) Hval_true). }
    assert (Hclause :
        Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (nil : clause)
        = dense_decode (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_eq; reflexivity. }
    pose proof (literal_counts_dense_decode_false__backtrack_clear_b
      (Znth j (snap_rows current_snap) (nil : list Z)) i true
      ltac:(rewrite Hrow_len; lia) (or_intror (conj Hcell_neg eq_refl))) as [Hvar_d Htrue_d].
    rewrite <- Hclause in Hvar_d, Htrue_d.
    pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
      (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
      (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
      (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
      cur_states cur_true cur_unassigned live cap j i true 0 2
      Hclear Hmix ltac:(lia) Hassign Hvar_d Htrue_d
      ltac:(right; right; right; right; left; repeat split; lia)) as Hmix_new.
    replace (Znth j cur_true 0 - 0) with (Znth j cur_true 0) in Hmix_new by lia.
    rewrite replace_Znth_Znth in Hmix_new.
    exact Hmix_new.
Qed.


Lemma proof_of_backtrack_entail_wit_4_12 : backtrack_entail_wit_4_12.
Proof.
  aggressive_pre_process.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  exfalso.
  backtrack_state_zero_absurd false snapshot_nonzero_assignment_false__backtrack_finish_decide_bounds or_intror Hmix n current_snap current_ranks back_dl i live j snap ranks conflict_dl cur_states cur_true cur_unassigned Hold_summary.
Qed.


Lemma proof_of_backtrack_entail_wit_4_13 : backtrack_entail_wit_4_13.
Proof.
  aggressive_pre_process.
  unfold variable_arrays_rep.
  backtrack_row_domain_absurd n j current_snap i.
Qed.


Lemma proof_of_backtrack_entail_wit_4_14 : backtrack_entail_wit_4_14.
Proof.
  aggressive_pre_process.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  exfalso.
  backtrack_state_zero_absurd true snapshot_nonzero_assignment_true__backtrack_finish_decide_bounds or_introl Hmix n current_snap current_ranks back_dl i live j snap ranks conflict_dl cur_states cur_true cur_unassigned Hold_summary.
Qed.


Lemma proof_of_backtrack_entail_wit_4_15 : backtrack_entail_wit_4_15.
Proof.
  aggressive_pre_process.
  bind_fact (Znth i (snap_values current_snap) 0 = 0) as Hval_false.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hcell_pos.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_eq.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - assert (Hassign :
        assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some false).
    { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
        n current_snap i false ltac:(get_values_len current_snap) ltac:(lia) Hval_false). }
    assert (Hclause :
        Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (nil : clause)
        = dense_decode (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_eq; reflexivity. }
    pose proof (literal_counts_dense_decode_false__backtrack_clear_b
      (Znth j (snap_rows current_snap) (nil : list Z)) i false
      ltac:(rewrite Hrow_len; lia) (or_introl (conj Hcell_pos eq_refl))) as [Hvar_d Htrue_d].
    rewrite <- Hclause in Hvar_d, Htrue_d.
    pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
      (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
      (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
      (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
      cur_states cur_true cur_unassigned live cap j i false 0 (-2)
      Hclear Hmix ltac:(lia) Hassign Hvar_d Htrue_d
      ltac:(right; right; right; right; right; repeat split; lia)) as Hmix_new.
    replace (Znth j cur_true 0 - 0) with (Znth j cur_true 0) in Hmix_new by lia.
    rewrite replace_Znth_Znth in Hmix_new.
    exact Hmix_new.
Qed.


Lemma proof_of_backtrack_entail_wit_4_16 : backtrack_entail_wit_4_16.
Proof.
  aggressive_pre_process.
  bind_fact (Znth i (snap_values current_snap) 0 = 1) as Hval_true.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = (-1)) as Hcell_neg.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_eq.
  bind_fact (Zlength (Znth j (snap_rows current_snap) (@nil Z)) = n) as Hrow_len.
  unfold variable_arrays_rep.
  Exists current_snap current_ranks after_snap after_ranks.
  unfold backtrack_inner.
  backtrack_destruct_inner Hinner_copy.
  cdcl_entailer.
  - backtrack_row_merge row_table j live row_ptr current_snap.
  - assert (Hassign :
        assignment (cdcl_view_of_snapshot n current_snap current_ranks back_dl) i = Some true).
    { exact (snapshot_value_cell_assignment__backtrack_entry_clear_a
        n current_snap i true ltac:(get_values_len current_snap) ltac:(lia) Hval_true). }
    assert (Hclause :
        Znth j (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl)) (nil : clause)
        = dense_decode (Znth j (snap_rows current_snap) (nil : list Z))).
    { rewrite installed_clause_Znth_dense_decode__backtrack_clear_b; rewrite <- Hrows_eq; reflexivity. }
    pose proof (literal_counts_dense_decode_false__backtrack_clear_b
      (Znth j (snap_rows current_snap) (nil : list Z)) i true
      ltac:(rewrite Hrow_len; lia) (or_intror (conj Hcell_neg eq_refl))) as [Hvar_d Htrue_d].
    rewrite <- Hclause in Hvar_d, Htrue_d.
    pose proof (backtrack_clear_step_delta__backtrack_entry_clear_a
      (cdcl_view_of_snapshot n current_snap current_ranks back_dl)
      (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
      (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
      cur_states cur_true cur_unassigned live cap j i true 0 (-2)
      Hclear Hmix ltac:(lia) Hassign Hvar_d Htrue_d
      ltac:(right; right; right; right; right; repeat split; lia)) as Hmix_new.
    replace (Znth j cur_true 0 - 0) with (Znth j cur_true 0) in Hmix_new by lia.
    rewrite replace_Znth_Znth in Hmix_new.
    exact Hmix_new.
Qed.


Lemma proof_of_backtrack_entail_wit_4_17 : backtrack_entail_wit_4_17.
Proof.
  aggressive_pre_process.
  unfold variable_arrays_rep.
  backtrack_destruct_inner Hinner_copy.
  exfalso.
  backtrack_state_zero_absurd false snapshot_nonzero_assignment_false__backtrack_finish_decide_bounds or_intror Hmix n current_snap current_ranks back_dl i live j snap ranks conflict_dl cur_states cur_true cur_unassigned Hold_summary.
Qed.


Lemma proof_of_backtrack_entail_wit_4_18 : backtrack_entail_wit_4_18.
Proof.
  unfold backtrack_entail_wit_4_18.
  unfold variable_arrays_rep.
  left; intros.
  bind_fact (snapshot_lengths n live current_snap) as Hlengths.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcellswf.
  exfalso.
  unfold snapshot_lengths in Hlengths.
  destruct Hlengths as (_ & _ & _ & Hrowslen & _).
  unfold snapshot_cells_wf in Hcellswf.
  destruct Hcellswf as [_ Hrows].
  apply Forall_forall with
    (x := Znth j (snap_rows current_snap) (@nil Z)) in Hrows.
  2: { unfold Znth; apply nth_In; rewrite Zlength_correct in Hrowslen; lia. }
  unfold row_wf in Hrows.
  destruct Hrows as [_ Hcells].
  assert (Hirow : 0 <= i <
    Zlength (Znth j (snap_rows current_snap) (@nil Z))) by lia.
  apply Forall_forall with
    (x := Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0) in Hcells.
  2: {
    change (In (nth (Z.to_nat i)
      (Znth j (snap_rows current_snap) (@nil Z)) 0)
      (Znth j (snap_rows current_snap) (@nil Z))).
    apply nth_In.
    rewrite Zlength_correct in Hirow; lia.
  }
  destruct Hcells as [Hminus | [Hzero | Hone]]; contradiction.
Qed.


