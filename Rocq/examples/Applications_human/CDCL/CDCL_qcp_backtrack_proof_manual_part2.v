From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_backtrack_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_backtrack_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_backtrack_proof_auto.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_lib.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_proof_common.
From SimpleC.EE.Applications_human.minisat Require Import solver_qcp_tactics.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_backtrack_entail_wit_4_19 : backtrack_entail_wit_4_19.
Proof.
  unfold backtrack_entail_wit_4_19.
  unfold variable_arrays_rep.
  backtrack_old_clause_state j.
  bind_fact (Znth j cur_states 0 = 2) as Hstate_two.
  bind_fact (Znth i (snap_values current_snap) 0 <> 0) as Hvalue_nz.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 1) as Hcell_pos.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_current.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_current.
  bind_fact (Znth i (snap_values current_snap) (-1) <> (-1)) as Hvalue_nz_default.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  change (Znth j cur_states 0 =
    expected_clause_state (snapshot_assignment n current_snap)
      (Znth j (List.map dense_decode (snap_rows snap)) (@nil literal)))
    in Hstate.
  rewrite Znth_map_dense_decode__backtrack_finish_decide_bounds in Hstate.
  rewrite Hstate_two in Hstate; symmetry in Hstate.
  pose proof
    (expected_clause_state_two_true_zero__backtrack_finish_decide_bounds
      _ _ Hstate) as Hzero.
  pose proof Hlen_current as Hlen_copy.
  pose proof Hcells_current as Hcells_copy.
  unfold snapshot_lengths in Hlen_copy.
  destruct Hlen_copy as (_ & _ & _ & Hrowslen & _).
  unfold snapshot_cells_wf in Hcells_copy.
  destruct Hcells_copy as [_ Hrows].
  apply Forall_forall with
    (x := Znth j (snap_rows current_snap) (@nil Z)) in Hrows.
  2: { unfold Znth; apply nth_In; rewrite Zlength_correct in Hrowslen; lia. }
  assert (Hin : In (Pos i)
    (dense_decode (Znth j (snap_rows current_snap) (@nil Z)))).
  { apply (proj1 (dense_decode_pos n _ i Hrows
      ltac:(unfold var_in_range; lia))). exact Hcell_pos. }
  pose proof
    (snapshot_nonzero_assignment_true__backtrack_finish_decide_bounds
      n live current_snap i Hlen_current Hcells_current
      ltac:(lia) Hvalue_nz Hvalue_nz_default) as Hassign.
  assert (Heval : eval_partial_literal (snapshot_assignment n current_snap)
      (Pos i) = Some true).
  { unfold eval_partial_literal; cbn [literal_var]; rewrite Hassign; reflexivity. }
  rewrite <- Hrows_map in Hstate, Hzero.
  pose proof (clause_true_count_positive
    _ _ _ Hin Heval) as Hpositive.
  lia.
Qed.

Lemma proof_of_backtrack_entail_wit_4_20 : backtrack_entail_wit_4_20.
Proof.
  unfold backtrack_entail_wit_4_20.
  unfold variable_arrays_rep.
  right; intros.
  match goal with
  | H : backtrack_inner _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hinner
  end.
  bind_fact (Znth j cur_states 0 < 0) as Hstate_neg.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 <> 0) as Hcell_nz.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_current.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_current.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  unfold backtrack_inner in *.
  cdcl_entailer.
  Exists current_snap current_ranks after_snap after_ranks.
  backtrack_finish_spatial row_table live cap j row_ptr current_snap.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
  destruct Hinner as [Htarget [Hirange [Hprefix [Hclear Hmixed]]]].
  rewrite <- (replace_Znth_Znth j cur_true 0).
  eapply
    mixed_clause_summaries_advance_replace__backtrack_finish_decide_bounds.
  - exact Hmixed.
  - lia.
  - backtrack_finish_old_summary j Hmixed.
    rewrite !Znth_replace_Znth_Same by lia.
    assert (Hclause :
      Znth j
        (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
        (@nil literal) =
      dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
    { change (Znth j (List.map dense_decode (snap_rows snap)) (@nil literal) =
        dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
      rewrite Znth_map_dense_decode__backtrack_finish_decide_bounds.
      rewrite Hrows_map; reflexivity. }
    rewrite Hclause in Hold |- *.
    pose proof Hlen_current as Hlengths.
    unfold snapshot_lengths in Hlengths.
    destruct Hlengths as (_ & _ & _ & Hrows_length & _).
    pose proof Hcells_current as Hcells.
    unfold snapshot_cells_wf in Hcells.
    destruct Hcells as [_ Hrows].
    apply Forall_forall with
      (x := Znth j (snap_rows current_snap) (@nil Z)) in Hrows.
    2: { unfold Znth; apply nth_In.
         rewrite Zlength_correct in Hrows_length; lia. }
    pose proof Hclear as Hclear_copy.
    destruct Hclear_copy as [[b [d [Hassign Hlevel]]] _].
    cbn [cdcl_view_of_snapshot] in Hassign.
    pose proof
      (clears_one_assignment_eq_clear_partial__backtrack_entry_clear_a
        _ _ _ Hclear) as Hclear_assignment.
    cbn [cdcl_view_of_snapshot] in Hclear_assignment.
    eapply
      clause_summary_clear_negative_dense_nonzero__backtrack_finish_decide_bounds
      with (b := b) (x := i).
    + exact Hrows.
    + unfold var_in_range; lia.
    + exact Hcell_nz.
    + exact Hassign.
    + exact Hclear_assignment.
    + exact Hold.
    + exact Hstate_neg.
Qed.

Lemma proof_of_backtrack_entail_wit_4_21 : backtrack_entail_wit_4_21.
Proof.
  unfold backtrack_entail_wit_4_21.
  unfold variable_arrays_rep.
  backtrack_old_clause_state j.
  pose proof (expected_clause_state_domain__backtrack_finish_decide_bounds
    (assignment (cdcl_view_of_snapshot n current_snap current_ranks
      back_dl))
    (Znth j (installed_clauses
      (cdcl_view_of_snapshot n snap ranks conflict_dl)) (@nil literal))) as Hdomain.
  destruct Hdomain as [H0 | [H1 | [H2 | Hneg]]]; lia.
Qed.

Lemma proof_of_backtrack_entail_wit_4_22 : backtrack_entail_wit_4_22.
Proof.
  unfold backtrack_entail_wit_4_22.
  unfold variable_arrays_rep.
  right; intros.
  match goal with
  | H : backtrack_inner _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hinner
  end.
  bind_fact (Znth i (Znth j (snap_rows current_snap) (@nil Z)) 0 = 0) as Hcell_zero.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_current.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_current.
  bind_fact (snap_rows current_snap = snap_rows snap) as Hrows_map.
  unfold backtrack_inner in *.
  cdcl_entailer.
  Exists current_snap current_ranks after_snap after_ranks.
  backtrack_finish_spatial row_table live cap j row_ptr current_snap.
  { cancel (pending_backjump_rep F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl) back_dl back_dl last learned).
    cancel (PtrArray.undef_seg row_table live cap).
    apply (installed_row_focus_merge_full_first
      row_table live j row_ptr (snap_rows current_snap) ltac:(lia)). }
  destruct Hinner as [Htarget [Hirange [Hprefix [Hclear Hmixed]]]].
  eapply mixed_clause_summaries_advance_same__backtrack_finish_decide_bounds.
  - exact Hmixed.
  - lia.
  - backtrack_finish_old_summary j Hmixed.
    assert (Hclause :
      Znth j
        (installed_clauses (cdcl_view_of_snapshot n snap ranks conflict_dl))
        (@nil literal) =
      dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
    { change (Znth j (List.map dense_decode (snap_rows snap)) (@nil literal) =
        dense_decode (Znth j (snap_rows current_snap) (@nil Z))).
      rewrite Znth_map_dense_decode__backtrack_finish_decide_bounds.
      rewrite Hrows_map; reflexivity. }
    rewrite Hclause in Hold |- *.
    pose proof Hlen_current as Hlengths.
    unfold snapshot_lengths in Hlengths.
    destruct Hlengths as (_ & _ & _ & Hrows_length & _).
    pose proof Hcells_current as Hcells.
    unfold snapshot_cells_wf in Hcells.
    destruct Hcells as [_ Hrows].
    apply Forall_forall with
      (x := Znth j (snap_rows current_snap) (@nil Z)) in Hrows.
    2: { unfold Znth; apply nth_In.
         rewrite Zlength_correct in Hrows_length; lia. }
    pose proof Hclear as Hclear_copy.
    destruct Hclear_copy as [[b [d [Hassign Hlevel]]] _].
    pose proof
      (clears_one_assignment_eq_clear_partial__backtrack_entry_clear_a
        _ _ _ Hclear) as Hclear_assignment.
    eapply clause_summary_clear_dense_zero__backtrack_finish_decide_bounds
      with (b := b) (x := i).
    + exact Hrows.
    + unfold var_in_range; lia.
    + exact Hcell_zero.
    + exact Hassign.
    + exact Hclear_assignment.
    + exact Hold.
Qed.

Lemma proof_of_backtrack_entail_wit_5 : backtrack_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | H : backtrack_inner _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      rename H into Hinner
  end.
  assert (Hj : j = live) by lia.
  subst j.
  Exists current_snap current_ranks after_snap after_ranks
    cur_states cur_true cur_unassigned.
  unfold backtrack_inner_state.
  split_pure_spatial.
  - unfold solver_explicit_state, sat_header_rep, var_header_rep,
      clause_header_rep, clause_arrays_explicit_rep,
      clause_summaries_explicit_rep.
    Exists v_data cl_data.
    cdcl_entailer.
  - split_pures.
    all: dump_pre_spatial; try assumption; try reflexivity; try lia.
    + unfold backtrack_inner in Hinner.
      destruct Hinner as
        (Htarget & Hvarrange & Hprefix & Hclear & Hsummary).
      unfold clearing_variable.
      split; [exact Htarget |].
      split; [exact Hvarrange |].
      split; [exact Hprefix |].
      split; [exact Hclear |].
      destruct Hsummary as
        (Hrows & Hstates & Htrue & Hunassigned & Hcap &
         Hprocessed & Hsummary).
      unfold mixed_clause_summaries.
      split; [exact Hrows |].
      split; [exact Hstates |].
      split; [exact Htrue |].
      split; [exact Hunassigned |].
      split; [exact Hcap |].
      split; [lia |].
      intros idx Hidxrange.
      specialize (Hsummary idx Hidxrange).
      destruct Hsummary as [Hnew Hold].
      split.
      * intros _. exact (Hnew (or_introl (proj2 Hidxrange))).
      * intros [Hge _]. lia.
    + repeat first [assumption | reflexivity | split | lia].
Qed.

Lemma proof_of_backtrack_entail_wit_6_1 : backtrack_entail_wit_6_1.
Proof.
  unfold backtrack_entail_wit_6_1.
  right; intros.
  match goal with
  | H : clearing_variable _ _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hclearing
  end.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_current.
  bind_fact (snapshot_lengths n live after_snap) as Hlen_after.
  bind_fact (snapshot_cells_wf n live after_snap) as Hcells_after.
  bind_fact (Znth i (snap_values current_snap) (-1) <> (-1)) as Hvalue_nz.
  bind_fact (snap_rows after_snap = snap_rows current_snap) as Hrows_after.
  unfold clearing_variable, backtrack_outer in *.
  change (sizeof (INT)) with 4.
  unfold solver_arrays_rep, variable_arrays_rep.
  cdcl_entailer.
  Exists ({| snap_values := snap_values after_snap;
        snap_reasons := snap_reasons after_snap;
        snap_levels := snap_levels after_snap;
        snap_rows := snap_rows after_snap;
        snap_states := cur_states;
        snap_true_counts := cur_true;
        snap_unassigned := cur_unassigned |} : dense_snapshot) after_ranks.
  cbn.
  sep_apply (IntArray.full_to_seg states live cur_states).
  sep_apply (IntArray.full_to_seg true_counts live cur_true).
  sep_apply (IntArray.full_to_seg unassigned live cur_unassigned).
  rewrite Hrows_after.
  unfold IntArray.seg.
  change (sizeof (INT)) with 4.
  cdcl_entailer.
  - rewrite <- Hrows_after.
    change (prefix_restriction
      (cdcl_view_of_snapshot n snap ranks conflict_dl)
      (cdcl_view_of_snapshot n after_snap after_ranks back_dl)
      n back_dl (i + 1)).
    destruct Hclearing as (_ & _ & Hprefix & Hclear & _).
    pose proof Hprefix as Hprefix_copy.
    destruct Hprefix_copy as [_ [_ Hcells]].
    specialize (Hcells i ltac:(unfold var_in_range; lia)).
    destruct Hcells as [_ Hsame].
    specialize (Hsame ltac:(lia)).
    destruct Hsame as [_ [Hlevel _]].
    pose proof
      (snapshot_level_assigned__backtrack_finish_decide_bounds
        n live current_snap i Hcells_current ltac:(lia) Hvalue_nz)
      as Hcurrent_level.
    change (snapshot_level n current_snap i = snapshot_level n snap i)
      in Hlevel.
    eapply prefix_restriction_advance_clear__backtrack_finish_decide_bounds
      with (current := cdcl_view_of_snapshot n current_snap
        current_ranks back_dl)
           (d := Znth i (snap_levels current_snap) (-1)).
    + exact Hprefix.
    + exact Hclear.
    + lia.
    + change (snapshot_level n snap i =
        Some (Znth i (snap_levels current_snap) (-1))).
      rewrite <- Hlevel. exact Hcurrent_level.
    + lia.
  - rewrite <- Hrows_after.
    unfold snapshot_cells_wf in *; cbn in *.
    exact Hcells_after.
  - rewrite <- Hrows_after.
    unfold snapshot_lengths; cbn.
    pose proof Hlen_after as Hafter_lengths.
    unfold snapshot_lengths in Hafter_lengths.
    destruct Hafter_lengths as
      [Hvalues [Hreasons [Hlevels [Hrows _]]]].
    destruct Hclearing as (_ & _ & _ & _ & Hmixed).
    unfold mixed_clause_summaries in Hmixed.
    destruct Hmixed as [_ [Hstates [Htrue [Hunassigned _]]]].
    repeat split; assumption.
Qed.

Lemma proof_of_backtrack_entail_wit_6_2 : backtrack_entail_wit_6_2.
Proof.
  unfold backtrack_entail_wit_6_2.
  right; intros.
  match goal with
  | H : backtrack_outer _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Houter
  end.
  bind_fact (Znth i (snap_values current_snap) 0 = (-1)) as Hvalue_unassigned.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_current.
  unfold backtrack_outer in *.
  unfold solver_arrays_rep, variable_arrays_rep.
  cdcl_entailer.
  Exists current_snap current_ranks.
  cdcl_entailer.
  destruct Houter as (_ & Hprefix & _).
  eapply prefix_restriction_advance_unchanged__backtrack_finish_decide_bounds.
  - exact Hprefix.
  - lia.
  - intros d Hold.
    pose proof Hprefix as Hprefix_copy.
    destruct Hprefix_copy as [_ [_ Hcells]].
    specialize (Hcells i ltac:(unfold var_in_range; lia)).
    destruct Hcells as [_ Hsame].
    specialize (Hsame ltac:(lia)).
    destruct Hsame as [_ [Hlevel _]].
    pose proof Hlen_current as Hlengths.
    unfold snapshot_lengths in Hlengths.
    destruct Hlengths as [Hvalues_len _].
    assert (Hvalue_minus :
      Znth i (snap_values current_snap) (-1) = -1).
    { rewrite (Znth_indep (snap_values current_snap) i (-1) 0) by lia.
      exact Hvalue_unassigned. }
    pose proof
      (snapshot_level_unassigned__backtrack_finish_decide_bounds
        n current_snap i ltac:(lia) Hvalue_minus) as Hnone.
    change (snapshot_level n current_snap i = snapshot_level n snap i)
      in Hlevel.
    change (snapshot_level n snap i = Some d) in Hold.
    congruence.
Qed.

Lemma proof_of_backtrack_entail_wit_6_3 : backtrack_entail_wit_6_3.
Proof.
  unfold backtrack_entail_wit_6_3.
  right; intros.
  match goal with
  | H : backtrack_outer _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Houter
  end.
  bind_fact (Znth i (snap_levels current_snap) 0 <= back_dl) as Hlevel_le.
  bind_fact (Znth i (snap_values current_snap) 0 <> (-1)) as Hvalue_nz.
  bind_fact (snapshot_lengths n live current_snap) as Hlen_current.
  bind_fact (snapshot_cells_wf n live current_snap) as Hcells_current.
  unfold backtrack_outer in *.
  unfold solver_arrays_rep, variable_arrays_rep.
  cdcl_entailer.
  Exists current_snap current_ranks.
  cdcl_entailer.
  destruct Houter as (_ & Hprefix & _).
  eapply prefix_restriction_advance_unchanged__backtrack_finish_decide_bounds.
  - exact Hprefix.
  - lia.
  - intros d Hold.
    pose proof Hprefix as Hprefix_copy.
    destruct Hprefix_copy as [_ [_ Hcells]].
    specialize (Hcells i ltac:(unfold var_in_range; lia)).
    destruct Hcells as [_ Hsame].
    specialize (Hsame ltac:(lia)).
    destruct Hsame as [_ [Hlevel _]].
    pose proof Hlen_current as Hlengths.
    unfold snapshot_lengths in Hlengths.
    destruct Hlengths as [Hvalues_len [_ [Hlevels_len _]]].
    assert (Hvalue_assigned :
      Znth i (snap_values current_snap) (-1) <> -1).
    { rewrite (Znth_indep (snap_values current_snap) i (-1) 0) by lia.
      exact Hvalue_nz. }
    assert (Hlevel_bound :
      Znth i (snap_levels current_snap) (-1) <= back_dl).
    { rewrite (Znth_indep (snap_levels current_snap) i (-1) 0) by lia.
      exact Hlevel_le. }
    pose proof
      (snapshot_level_assigned__backtrack_finish_decide_bounds
        n live current_snap i Hcells_current ltac:(lia) Hvalue_assigned)
      as Hcurrent_level.
    change (snapshot_level n current_snap i = snapshot_level n snap i)
      in Hlevel.
    change (snapshot_level n snap i = Some d) in Hold.
    rewrite Hcurrent_level, Hold in Hlevel.
    inversion Hlevel; subst d; exact Hlevel_bound.
Qed.

Lemma proof_of_backtrack_return_wit_1 : backtrack_return_wit_1.
Proof.
  unfold backtrack_return_wit_1.
  left; intros.
  match goal with
  | H : backtrack_outer _ _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Houter
  end.
  bind_fact (stable_search_facts n conflict_snap conflict_ranks conflict_dl)
    as Hstable_conflict.
  assert (i = n) by lia; subst i.
  unfold backtrack_outer, pending_backjump_rep, bcp_ready in *.
  unfold solver_arrays_rep, variable_arrays_rep.
  cdcl_entailer.
  destruct Houter as [Htarget [Hprefix Hmixed]].
  match goal with
  | |- context [ emp && (“ ?B ”) ] =>
      prop_apply (derivable1_andp_elim2 emp (“ B ”))
  end.
  Intros_p H0.
  Intros_p Hjunk.
  destruct H0 as
    [Hphysical [Hcurrent [Hassignment [Hlevel [Hreason [Hrank
      [Hclauses [Hbatch [Hprofile Hcert]]]]]]]]].
  pose (final_ranks :=
    fun x : Z =>
      match snapshot_level n snap x with
      | Some d => if Z.leb d back_dl then ranks x else None
      | None => None
      end).
  assert (Hfinal_ranks : forall x,
    final_ranks x =
      match snapshot_level n snap x with
      | Some d => if Z.leb d back_dl then ranks x else None
      | None => None
      end).
  { intro x; reflexivity. }
  pose proof
    (prefix_snapshot_restrict__backtrack_finish_decide_bounds n back_dl snap ranks conflict_dl
      current_snap current_ranks final_ranks Hfinal_ranks Hprefix) as Hrestrict.
  pose proof
    (backjump_no_conflict__backtrack_finish_decide_bounds F
      (cdcl_view_of_snapshot n start_snap start_ranks conflict_dl)
      (cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (cdcl_view_of_snapshot n snap ranks conflict_dl)
      (cdcl_view_of_snapshot n current_snap final_ranks back_dl)
      back_dl last learned Hassignment Hlevel Hclauses Hbatch Hcert
      Hrestrict) as [Hnot_after Hno_conflict].
  assert (Hbackjump :
    backjump_clears
      (cdcl_view_of_snapshot n snap ranks conflict_dl)
      (cdcl_view_of_snapshot n current_snap final_ranks back_dl)
      back_dl).
  { split; [exact Hrestrict|].
    split; assumption. }
  assert (Hdense :
    dense_summaries_restored n live back_dl snap current_snap).
  { eapply dense_summaries_from_complete__backtrack_finish_decide_bounds with (cap := cap); eauto. }
  assert (Hcoherent : coherent_snapshot F n live original_count current_snap).
  { eapply coherent_snapshot_from_complete__backtrack_finish_decide_bounds with (cap := cap)
      (old_snap := snap); eauto. }
  unfold stable_search_facts in Hstable_conflict.
  assert (Hstable :
    stable_search_facts n current_snap final_ranks back_dl).
  { unfold stable_search_facts.
    eapply stable_after_backjump__backtrack_finish_decide_bounds with
      (F := F)
      (conflict :=
        cdcl_view_of_snapshot n conflict_snap conflict_ranks conflict_dl)
      (old := cdcl_view_of_snapshot n snap ranks conflict_dl)
      (target := back_dl) (learned := learned); eauto. }
  (* The exit is the cut-free seam into [bcp]'s [Require]: the three pure facts
     stay visible and the memory is handed over as [solver_state] at
     [back_dl].  Only the two struct pointers moved inside it, so the
     witness list drops from four to two and reopens the fold to meet the
     cell-level left side. *)
  Exists current_snap final_ranks.
  unfold solver_state, sat_header_rep, var_header_rep, clause_header_rep,
    unconstrained_Assignment, variable_arrays_rep, solver_arrays_rep.
  Exists v_data cl_data.
  cdcl_entailer.
Qed.
