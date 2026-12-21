From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_conflict_analysis_entail_wit_1_split_goal_1 : conflict_analysis_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold top_two_levels_prefix.
  split; [assumption |]. split; [assumption |]. split; [lia |].
  left. split; [|auto].
  intros d [x [[Hx0 Hxlt] _]]. lia.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_1 : conflict_analysis_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_conflict_analysis_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_1_split_goal_1 : conflict_analysis_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ =>
    destruct H as [Hrow [Hassigned [Hrange Hexact]]]
  end.
  assert (Hlit : exists l, In l (dense_decode row) /\ literal_var l = i).
  {
    destruct (row_wf_cell_domain n row i Hrow ltac:(unfold var_in_range; lia)) as [Hv | [Hv | Hv]].
    - exists (Neg i). split; [apply (proj1 (dense_decode_neg n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
    - contradiction.
    - exists (Pos i). split; [apply (proj1 (dense_decode_pos n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
  }
  destruct Hlit as [l [Hin Hvar]].
  destruct (Hassigned l Hin) as [b [d [_ [Hlevel Hd]]]].
  rewrite Hvar in Hlevel.
  change (snapshot_level n snap i = Some d) in Hlevel.
  unfold snapshot_level in Hlevel.
  destruct (snapshot_assignment n snap i) eqn:Ha; try discriminate.
  injection Hlevel as Hread.
  assert (Hi : i < Zlength (snap_levels snap)).
  {
    destruct (Z_lt_ge_dec i (Zlength (snap_levels snap))) as [Hlt | Hge]; [exact Hlt |].
    unfold Znth in Hread.
    rewrite nth_overflow in Hread by (rewrite Zlength_correct in Hge; lia).
    lia.
  }
  rewrite (Znth_indep (snap_levels snap) i (-1) 0 ltac:(lia)) in Hread.
  assert (Hcurrent : level_of (cdcl_view_of_snapshot n snap ranks logical_dl) i =
                     Some (Znth i (snap_levels snap) 0)).
  {
    change (snapshot_level n snap i = Some (Znth i (snap_levels snap) 0)).
    unfold snapshot_level. rewrite Ha. f_equal.
    apply Znth_indep; lia.
  }
  unfold top_two_levels_prefix.
  split; [exact Hrow |]. split; [exact Hassigned |]. split; [lia |].
  eapply top_two_levels_exact_step_new_max__learning_to_conflict_levels; eauto; lia.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_1 : conflict_analysis_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_conflict_analysis_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_2_split_goal_1 : conflict_analysis_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ =>
    destruct H as [Hrow [Hassigned [Hrange Hexact]]]
  end.
  assert (Hlit : exists l, In l (dense_decode row) /\ literal_var l = i).
  {
    destruct (row_wf_cell_domain n row i Hrow ltac:(unfold var_in_range; lia)) as [Hv | [Hv | Hv]].
    - exists (Neg i). split; [apply (proj1 (dense_decode_neg n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
    - contradiction.
    - exists (Pos i). split; [apply (proj1 (dense_decode_pos n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
  }
  destruct Hlit as [l [Hin Hvar]].
  destruct (Hassigned l Hin) as [b [d [_ [Hlevel Hd]]]].
  rewrite Hvar in Hlevel.
  change (snapshot_level n snap i = Some d) in Hlevel.
  unfold snapshot_level in Hlevel.
  destruct (snapshot_assignment n snap i) eqn:Ha; try discriminate.
  injection Hlevel as Hread.
  assert (Hi : i < Zlength (snap_levels snap)).
  {
    destruct (Z_lt_ge_dec i (Zlength (snap_levels snap))) as [Hlt | Hge]; [exact Hlt |].
    unfold Znth in Hread.
    rewrite nth_overflow in Hread by (rewrite Zlength_correct in Hge; lia).
    lia.
  }
  rewrite (Znth_indep (snap_levels snap) i (-1) 0 ltac:(lia)) in Hread.
  assert (Hcurrent : level_of (cdcl_view_of_snapshot n snap ranks logical_dl) i =
                     Some (Znth i (snap_levels snap) 0)).
  {
    change (snapshot_level n snap i = Some (Znth i (snap_levels snap) 0)).
    unfold snapshot_level. rewrite Ha. f_equal.
    apply Znth_indep; lia.
  }
  unfold top_two_levels_prefix.
  split; [exact Hrow |]. split; [exact Hassigned |]. split; [lia |].
  eapply top_two_levels_exact_step_new_second__learning_to_conflict_levels; eauto; lia.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_2 : conflict_analysis_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_conflict_analysis_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_3_split_goal_1 : conflict_analysis_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ =>
    destruct H as [Hrow [Hassigned [Hrange Hexact]]]
  end.
  assert (Hlit : exists l, In l (dense_decode row) /\ literal_var l = i).
  {
    destruct (row_wf_cell_domain n row i Hrow ltac:(unfold var_in_range; lia)) as [Hv | [Hv | Hv]].
    - exists (Neg i). split; [apply (proj1 (dense_decode_neg n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
    - contradiction.
    - exists (Pos i). split; [apply (proj1 (dense_decode_pos n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
  }
  destruct Hlit as [l [Hin Hvar]].
  destruct (Hassigned l Hin) as [b [d [_ [Hlevel Hd]]]].
  rewrite Hvar in Hlevel.
  change (snapshot_level n snap i = Some d) in Hlevel.
  unfold snapshot_level in Hlevel.
  destruct (snapshot_assignment n snap i) eqn:Ha; try discriminate.
  injection Hlevel as Hread.
  assert (Hi : i < Zlength (snap_levels snap)).
  {
    destruct (Z_lt_ge_dec i (Zlength (snap_levels snap))) as [Hlt | Hge]; [exact Hlt |].
    unfold Znth in Hread.
    rewrite nth_overflow in Hread by (rewrite Zlength_correct in Hge; lia).
    lia.
  }
  rewrite (Znth_indep (snap_levels snap) i (-1) 0 ltac:(lia)) in Hread.
  assert (Hcurrent : level_of (cdcl_view_of_snapshot n snap ranks logical_dl) i =
                     Some (Znth i (snap_levels snap) 0)).
  {
    change (snapshot_level n snap i = Some (Znth i (snap_levels snap) 0)).
    unfold snapshot_level. rewrite Ha. f_equal.
    apply Znth_indep; lia.
  }
  unfold top_two_levels_prefix.
  split; [exact Hrow |]. split; [exact Hassigned |]. split; [lia |].
  eapply top_two_levels_exact_step_below_second__learning_to_conflict_levels; eauto; lia.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_3 : conflict_analysis_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_conflict_analysis_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_4_split_goal_1 : conflict_analysis_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ =>
    destruct H as [Hrow [Hassigned [Hrange Hexact]]]
  end.
  assert (Hlit : exists l, In l (dense_decode row) /\ literal_var l = i).
  {
    destruct (row_wf_cell_domain n row i Hrow ltac:(unfold var_in_range; lia)) as [Hv | [Hv | Hv]].
    - exists (Neg i). split; [apply (proj1 (dense_decode_neg n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
    - contradiction.
    - exists (Pos i). split; [apply (proj1 (dense_decode_pos n row i Hrow ltac:(unfold var_in_range; lia))); exact Hv | reflexivity].
  }
  destruct Hlit as [l [Hin Hvar]].
  destruct (Hassigned l Hin) as [b [d [_ [Hlevel Hd]]]].
  rewrite Hvar in Hlevel.
  change (snapshot_level n snap i = Some d) in Hlevel.
  unfold snapshot_level in Hlevel.
  destruct (snapshot_assignment n snap i) eqn:Ha; try discriminate.
  injection Hlevel as Hread.
  assert (Hi : i < Zlength (snap_levels snap)).
  {
    destruct (Z_lt_ge_dec i (Zlength (snap_levels snap))) as [Hlt | Hge]; [exact Hlt |].
    unfold Znth in Hread.
    rewrite nth_overflow in Hread by (rewrite Zlength_correct in Hge; lia).
    lia.
  }
  rewrite (Znth_indep (snap_levels snap) i (-1) 0 ltac:(lia)) in Hread.
  assert (Hcurrent : level_of (cdcl_view_of_snapshot n snap ranks logical_dl) i =
                     Some (Znth i (snap_levels snap) 0)).
  {
    change (snapshot_level n snap i = Some (Znth i (snap_levels snap) 0)).
    unfold snapshot_level. rewrite Ha. f_equal.
    apply Znth_indep; lia.
  }
  unfold top_two_levels_prefix.
  split; [exact Hrow |]. split; [exact Hassigned |]. split; [lia |].
  eapply top_two_levels_exact_step_equal_max__learning_to_conflict_levels; eauto; lia.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_4 : conflict_analysis_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_conflict_analysis_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_5_split_goal_1 : conflict_analysis_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ =>
    destruct H as [Hrow [Hassigned [Hrange Hexact]]]
  end.
  unfold top_two_levels_prefix.
  split; [exact Hrow |]. split; [exact Hassigned |]. split; [lia |].
  eapply top_two_levels_exact_step_zero__learning_to_conflict_levels; eauto; lia.
Qed.

Lemma proof_of_conflict_analysis_entail_wit_2_5 : conflict_analysis_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_conflict_analysis_entail_wit_2_5_split_goal_1.
Qed.

Lemma proof_of_conflict_analysis_return_wit_1 : conflict_analysis_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ => pose proof H as Hprefix end.
  unfold top_two_levels_prefix in Hprefix.
  destruct Hprefix as [Hrow [Hassigned [Hrange Hexact]]].
  assert (Hi : i = n) by lia.
  subst i.
  Right.
  Exists max1 max2.
  cdcl_entailer.
  unfold conflict_levels_rep.
  cdcl_entailer.
Qed.

Lemma proof_of_conflict_analysis_return_wit_2 : conflict_analysis_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ => pose proof H as Hprefix end.
  unfold top_two_levels_prefix in Hprefix.
  destruct Hprefix as [Hrow [Hassigned [Hrange Hexact]]].
  assert (Hi : i = n) by lia.
  subst i.
  Left.
  Exists max1 max2.
  cdcl_entailer.
  unfold conflict_levels_rep.
  cdcl_entailer.
Qed.

Lemma proof_of_conflict_analysis_return_wit_3 : conflict_analysis_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : top_two_levels_prefix _ _ _ _ _ _ |- _ => pose proof H as Hprefix end.
  unfold top_two_levels_prefix in Hprefix.
  destruct Hprefix as [Hrow [Hassigned [Hrange Hexact]]].
  assert (Hi : i = n) by lia.
  subst i.
  Exists max1 max2.
  cdcl_entailer.
  unfold conflict_levels_rep.
  cdcl_entailer.
Qed.

Lemma proof_of_decide_entail_wit_1_split_goal_1 : decide_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_decide_entail_wit_1 : decide_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_decide_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_decide_entail_wit_2 : decide_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  match goal with H : (stable_search_facts n snap ranks logical_dl ) |- _ => rename H into Hstable end.
  match goal with H : ((Znth i (snap_values (snap)) 0) = (-1)) |- _ => rename H into Hval_unassigned end.
  pose proof Hcoh as Hcoherent.
  unfold coherent_snapshot in Hcoherent.
  destruct Hcoherent as [_ [_ [Hlengths [_ [Hsummaries _]]]]].
  assert (Hi_none : snapshot_assignment n snap i = None).
  {
    unfold snapshot_assignment.
    assert (Hguard : andb ((0 <=? i)%Z) ((i <? n)%Z) = true).
    { apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
    rewrite Hguard.
    destruct Hlengths as [Hvalues _].
    rewrite (Znth_indep (snap_values snap) i (-1) 0) by
      (rewrite Hvalues; lia).
    rewrite Hval_unassigned. reflexivity.
  }
  pose proof (stable_unassigned_level_lt__decide_commit
    n snap ranks logical_dl i Hstable ltac:(split; lia) Hi_none) as Hdl_lt.
  assert (Hupdate :
    assignment_update_only
      (cdcl_view_of_snapshot n snap ranks logical_dl)
      (cdcl_view_of_snapshot n (snapshot_set_value snap i 1) ranks
        (logical_dl + 1)) i true /\
    mixed_clause_summaries
      (assignment (cdcl_view_of_snapshot n snap ranks logical_dl))
      (assignment (cdcl_view_of_snapshot n (snapshot_set_value snap i 1)
        ranks (logical_dl + 1)))
      (installed_clauses (cdcl_view_of_snapshot n snap ranks logical_dl))
      (snap_states snap) (snap_true_counts snap) (snap_unassigned snap)
      live cap 0 None).
  {
    apply conj.
    - apply (snapshot_assignment_set_true_update__decide_commit
        n live snap ranks logical_dl (logical_dl + 1) i).
      + exact Hlengths.
      + split; lia.
      + exact Hi_none.
    - apply mixed_clause_summaries_initial__decide_commit
        with (n := n).
      + exact Hlengths.
      + exact Hsummaries.
      + lia.
  }
  Exists (snapshot_set_value snap i 1) ranks (snap_states snap) (snap_true_counts snap) (snap_unassigned snap).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep.
  cdcl_entailer.
  unfold decision_update.
  cdcl_entailer.
  all: try (change (IntArray.full states live (snap_states snap))
      with (IntArray.seg states 0 live (snap_states snap));
    change (IntArray.full true_counts live (snap_true_counts snap))
      with (IntArray.seg true_counts 0 live (snap_true_counts snap));
    change (IntArray.full unassigned live (snap_unassigned snap))
      with (IntArray.seg unassigned 0 live (snap_unassigned snap)); cancel).
  all: (try (intros m Hemp; change True; exact I));
    (cdcl_entailer).
Qed.

Lemma proof_of_decide_entail_wit_3 : decide_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  unfold installed_rows_capacity_rep.
  prop_apply (IntPtrArray2.full_Zlength row_table live (snap_rows snap)).
  Intros.
  sep_apply_l_atomic
    (IntPtrArray2.full_split_to_missing_i row_table j live (snap_rows snap)).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists final_snap final_ranks cur_states cur_true cur_unassigned row_ptr.
    unfold solver_row_focus_state.
    Exists v_data cl_data.
    unfold sat_header_rep, var_header_rep, clause_header_rep,
      clause_summaries_explicit_rep, installed_row_focus_rep.
    change (IntPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) with
      (IntArray.full row_ptr
        (Zlength (Znth j (snap_rows snap) nil))
        (Znth j (snap_rows snap) nil)).
    split_pure_spatial.
    1: { cancel ((row_table + j * sizeof(PTR)) # Ptr |-> row_ptr). cancel. }
    split_pures; dump_pre_spatial; try assumption; try lia.
    unfold coherent_snapshot, snapshot_cells_wf in Hcoh.
    destruct Hcoh as [_ [_ [_ [Hcells _]]]].
    destruct Hcells as [_ Hrows].
    apply Forall_forall with
      (x := Znth j (snap_rows snap) nil) in Hrows.
    2: {
      unfold Znth.
      apply nth_In.
      replace (List.length (snap_rows snap)) with
        (Z.to_nat (Zlength (snap_rows snap))).
      - apply Z2Nat.inj_lt; lia.
      - rewrite Zlength_correct, Nat2Z.id; reflexivity.
    }
    unfold row_wf in Hrows.
    tauto.
Qed.

Lemma proof_of_decide_entail_wit_4_1 : decide_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : ((Znth i (Znth (j) ((snap_rows (snap))) ((@nil Z))) 0) = 1) |- _ => rename H into Hcell_pos end.
  match goal with H : ((Znth j cur_states 0) = 0) |- _ => rename H into Hstate_zero end.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    row_table j live row_ptr (snap_rows snap)
    (Znth j (snap_rows snap) nil)) as Hmerge;
  unfold StorePtrAsElement.storeA in Hmerge;
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth j (snap_rows snap) nil))
    (Znth j (snap_rows snap) nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) in Hmerge;
  sep_apply Hmerge; try lia;
  rewrite replace_Znth_Znth by lia;
  unfold installed_rows_capacity_rep.
  Exists final_snap final_ranks cur_states (replace_Znth j (Znth j cur_true 0 + 1) cur_true) (replace_Znth j (Znth j cur_unassigned 0 - 1) cur_unassigned).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  split_pure_spatial.
  - cancel (IntPtrArray2.full row_table live (snap_rows snap)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
  unfold decision_update in *.
  destruct Hdec_update as [Hassign Hmix].
  pose proof (coherent_snapshot_row_wf__decide_commit
    F n live original_count snap j Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (decision_mixed_dense_positive_step__decide_commit
    (cdcl_view_of_snapshot n snap ranks logical_dl)
    (cdcl_view_of_snapshot n final_snap final_ranks (logical_dl + 1))
    (snap_rows snap) cur_states cur_true cur_unassigned
    live cap j i n Hassign Hmix ltac:(lia) Hrow_wf
    ltac:(split; lia) Hcell_pos) as Hadvance.
  assert (Hstates_same : replace_Znth j 0 cur_states = cur_states).
  { rewrite <- Hstate_zero. apply replace_Znth_Znth. }
  rewrite Hstates_same in Hadvance.
  split; [exact Hassign|].
  cbn [installed_clauses cdcl_view_of_snapshot].
  exact Hadvance.
Qed.

Lemma proof_of_decide_entail_wit_4_2 : decide_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : ((Znth i (Znth (j) ((snap_rows (snap))) ((@nil Z))) 0) = 1) |- _ => rename H into Hcell_pos end.
  match goal with H : ((Znth j cur_states 0) < 0) |- _ => rename H into Hstate_neg end.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    row_table j live row_ptr (snap_rows snap)
    (Znth j (snap_rows snap) nil)) as Hmerge;
  unfold StorePtrAsElement.storeA in Hmerge;
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth j (snap_rows snap) nil))
    (Znth j (snap_rows snap) nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) in Hmerge;
  sep_apply Hmerge; try lia;
  rewrite replace_Znth_Znth by lia;
  unfold installed_rows_capacity_rep.
  Exists final_snap final_ranks (replace_Znth j 0 cur_states) (replace_Znth j 1 cur_true) (replace_Znth j (Znth j cur_unassigned 0 - 1) cur_unassigned).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  split_pure_spatial.
  - cancel (IntPtrArray2.full row_table live (snap_rows snap)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
  unfold decision_update in *.
  destruct Hdec_update as [Hassign Hmix].
  pose proof (coherent_snapshot_row_wf__decide_commit
    F n live original_count snap j Hcoh ltac:(lia)) as Hrow_wf.
  pose proof (decision_mixed_dense_positive_step__decide_commit
    (cdcl_view_of_snapshot n snap ranks logical_dl)
    (cdcl_view_of_snapshot n final_snap final_ranks (logical_dl + 1))
    (snap_rows snap) cur_states cur_true cur_unassigned
    live cap j i n Hassign Hmix ltac:(lia) Hrow_wf
    ltac:(split; lia) Hcell_pos) as Hadvance.
  pose proof (mixed_clause_summaries_old_at__decide_commit
    _ _ _ _ _ _ _ _ _ Hmix ltac:(lia)) as Hold.
  unfold summary_at in Hold.
  pose proof (clause_summary_negative_true_zero__decide_commit
    _ _ _ _ _ Hold Hstate_neg) as Htrue_zero.
  rewrite Htrue_zero in Hadvance.
  replace (0 + 1) with 1 in Hadvance by lia.
  split; [exact Hassign|].
  cbn [installed_clauses cdcl_view_of_snapshot].
  exact Hadvance.
Qed.

Lemma proof_of_decide_entail_wit_4_3 : decide_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : ((Znth j (replace_Znth (j) (((Znth j cur_states 0) + 1 ))
    (cur_states)) 0) = (-1)) |- _ => rename H into Hnext_state end.
  match goal with H : ((Znth j cur_states 0) < 0) |- _ => rename H into Hstate_neg end.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    row_table j live row_ptr (snap_rows snap)
    (Znth j (snap_rows snap) nil)) as Hmerge;
  unfold StorePtrAsElement.storeA in Hmerge;
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth j (snap_rows snap) nil))
    (Znth j (snap_rows snap) nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) in Hmerge;
  sep_apply Hmerge; try lia;
  rewrite replace_Znth_Znth by lia;
  unfold installed_rows_capacity_rep.
  Exists final_snap final_ranks (replace_Znth j 2
      (replace_Znth j (Znth j cur_states 0 + 1) cur_states)) cur_true (replace_Znth j (Znth j cur_unassigned 0 - 1) cur_unassigned).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  cdcl_entailer.
  unfold decision_update in *.
  cdcl_entailer.
  destruct Hdec_update as [Hassign Hmix].
  pose proof (coherent_snapshot_row_wf__decide_commit
    F n live original_count snap j Hcoh ltac:(lia)) as Hrow_wf.
  assert (Hcell : Znth i (Znth j (snap_rows snap) nil) 0 = -1).
  { pose proof (row_wf_cell_domain n
      (Znth j (snap_rows snap) nil) i Hrow_wf ltac:(split; lia)) as Hcells.
    destruct Hcells as [Hneg | [Hzero | Hpos]]; lia. }
  pose proof (decision_mixed_dense_negative_step__decide_commit
    (cdcl_view_of_snapshot n snap ranks logical_dl)
    (cdcl_view_of_snapshot n final_snap final_ranks (logical_dl + 1))
    (snap_rows snap) cur_states cur_true cur_unassigned
    live cap j i n Hassign Hmix ltac:(lia) Hrow_wf
    ltac:(split; lia) Hcell Hstate_neg) as Hadvance.
  pose proof Hmix as Hlengths.
  unfold mixed_clause_summaries in Hlengths.
  destruct Hlengths as [_ [Hstates _]].
  assert (Hnext_minus_one : Znth j cur_states 0 + 1 = -1).
  { rewrite Znth_replace_Znth_Same in Hnext_state by lia. exact Hnext_state. }
  rewrite Hnext_minus_one in Hadvance.
  cbn in Hadvance.
  rewrite replace_Znth_replace_Znth_Same by lia.
  exact Hadvance.
Qed.

Lemma proof_of_decide_entail_wit_4_4 : decide_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : ((Znth j (replace_Znth (j) (((Znth j cur_states 0) + 1 ))
    (cur_states)) 0) <> (-1)) |- _ => rename H into Hnext_state end.
  match goal with H : ((Znth j cur_states 0) < 0) |- _ => rename H into Hstate_neg end.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    row_table j live row_ptr (snap_rows snap)
    (Znth j (snap_rows snap) nil)) as Hmerge;
  unfold StorePtrAsElement.storeA in Hmerge;
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth j (snap_rows snap) nil))
    (Znth j (snap_rows snap) nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) in Hmerge;
  sep_apply Hmerge; try lia;
  rewrite replace_Znth_Znth by lia;
  unfold installed_rows_capacity_rep.
  Exists final_snap final_ranks (replace_Znth j (Znth j cur_states 0 + 1) cur_states) cur_true (replace_Znth j (Znth j cur_unassigned 0 - 1) cur_unassigned).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  cdcl_entailer.
  unfold decision_update in *.
  cdcl_entailer.
  destruct Hdec_update as [Hassign Hmix].
  pose proof (coherent_snapshot_row_wf__decide_commit
    F n live original_count snap j Hcoh ltac:(lia)) as Hrow_wf.
  assert (Hcell : Znth i (Znth j (snap_rows snap) nil) 0 = -1).
  { pose proof (row_wf_cell_domain n
      (Znth j (snap_rows snap) nil) i Hrow_wf ltac:(split; lia)) as Hcells.
    destruct Hcells as [Hneg | [Hzero | Hpos]]; lia. }
  pose proof (decision_mixed_dense_negative_step__decide_commit
    (cdcl_view_of_snapshot n snap ranks logical_dl)
    (cdcl_view_of_snapshot n final_snap final_ranks (logical_dl + 1))
    (snap_rows snap) cur_states cur_true cur_unassigned
    live cap j i n Hassign Hmix ltac:(lia) Hrow_wf
    ltac:(split; lia) Hcell Hstate_neg) as Hadvance.
  pose proof Hmix as Hlengths.
  unfold mixed_clause_summaries in Hlengths.
  destruct Hlengths as [_ [Hstates _]].
  assert (Hnext_not_minus_one : Znth j cur_states 0 + 1 <> -1).
  { intro Heq. apply Hnext_state.
    rewrite Znth_replace_Znth_Same by lia. exact Heq. }
  assert (Hbranch : Z.eqb (Znth j cur_states 0 + 1) (-1) = false).
  { apply Z.eqb_neq. exact Hnext_not_minus_one. }
  rewrite Hbranch in Hadvance.
  exact Hadvance.
Qed.

Lemma proof_of_decide_entail_wit_4_5 : decide_entail_wit_4_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : (decision_ready (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) ) |- _ => rename H into Hdec_ready end.
  match goal with H : ((Znth j cur_states 0) = 1) |- _ => rename H into Hstate_one end.
  unfold decision_update, decision_ready,
    propagation_quiescent in *.
  cdcl_entailer.
  destruct Hdec_update as [Hassign Hmix].
  destruct Hdec_ready as [Hno_conflict Hno_unit].
  pose proof (mixed_clause_summaries_old_at__decide_commit
    _ _ _ _ _ _ _ _ _ Hmix ltac:(lia)) as Hold.
  unfold summary_at in Hold.
  rewrite Hstate_one in Hold.
  pose proof (clause_summary_one_false__bcp_assignment_summary_d
    _ _ _ _ Hold) as Hfalse.
  pose proof Hmix as Hlengths.
  unfold mixed_clause_summaries in Hlengths.
  destruct Hlengths as [Hrows _].
  specialize (Hno_conflict
    (Znth j
      (installed_clauses
        (cdcl_view_of_snapshot n snap ranks logical_dl)) nil)).
  assert (Hin : In
    (Znth j
      (installed_clauses
        (cdcl_view_of_snapshot n snap ranks logical_dl)) nil)
    (installed_clauses
      (cdcl_view_of_snapshot n snap ranks logical_dl))).
  { apply Znth_In__decide_commit. lia. }
  specialize (Hno_conflict Hin).
  contradiction.
Qed.

Lemma proof_of_decide_entail_wit_4_6 : decide_entail_wit_4_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : (decision_ready (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) ) |- _ => rename H into Hdec_ready end.
  match goal with H : ((Znth j cur_states 0) = 2) |- _ => rename H into Hstate_two end.
  unfold decision_update, decision_ready,
    propagation_quiescent in *.
  cdcl_entailer.
  destruct Hdec_update as [Hassign Hmix].
  destruct Hdec_ready as [Hno_conflict Hno_unit].
  pose proof (mixed_clause_summaries_old_at__decide_commit
    _ _ _ _ _ _ _ _ _ Hmix ltac:(lia)) as Hold.
  unfold summary_at in Hold.
  rewrite Hstate_two in Hold.
  pose proof (clause_summary_state_two_unit__decide_commit
    _ _ _ _ Hold) as Hunit.
  pose proof Hmix as Hlengths.
  unfold mixed_clause_summaries in Hlengths.
  destruct Hlengths as [Hrows _].
  specialize (Hno_unit
    (Znth j
      (installed_clauses
        (cdcl_view_of_snapshot n snap ranks logical_dl)) nil)).
  assert (Hin : In
    (Znth j
      (installed_clauses
        (cdcl_view_of_snapshot n snap ranks logical_dl)) nil)
    (installed_clauses
      (cdcl_view_of_snapshot n snap ranks logical_dl))).
  { apply Znth_In__decide_commit. lia. }
  specialize (Hno_unit Hin).
  contradiction.
Qed.

Lemma proof_of_decide_entail_wit_4_7 : decide_entail_wit_4_7.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_decide_entail_wit_4_8 : decide_entail_wit_4_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (coherent_snapshot F n live original_count snap ) |- _ => rename H into Hcoh end.
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  match goal with H : ((Znth j cur_states 0) = 0) |- _ => rename H into Hstate_zero end.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    row_table j live row_ptr (snap_rows snap)
    (Znth j (snap_rows snap) nil)) as Hmerge;
  unfold StorePtrAsElement.storeA in Hmerge;
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth j (snap_rows snap) nil))
    (Znth j (snap_rows snap) nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) in Hmerge;
  sep_apply Hmerge; try lia;
  rewrite replace_Znth_Znth by lia;
  unfold installed_rows_capacity_rep.
  Exists final_snap final_ranks cur_states cur_true (replace_Znth j (Znth j cur_unassigned 0 - 1) cur_unassigned).
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  cdcl_entailer.
  unfold decision_update in *.
  cdcl_entailer.
  destruct Hdec_update as [Hassign Hmix].
  pose proof (coherent_snapshot_row_wf__decide_commit
    F n live original_count snap j Hcoh ltac:(lia)) as Hrow_wf.
  assert (Hcell : Znth i (Znth j (snap_rows snap) nil) 0 = -1).
  { pose proof (row_wf_cell_domain n
      (Znth j (snap_rows snap) nil) i Hrow_wf ltac:(split; lia)) as Hcells.
    destruct Hcells as [Hneg | [Hzero | Hpos]]; lia. }
  exact (decision_mixed_dense_negative_zero_step__decide_commit
    (cdcl_view_of_snapshot n snap ranks logical_dl)
    (cdcl_view_of_snapshot n final_snap final_ranks (logical_dl + 1))
    (snap_rows snap) cur_states cur_true cur_unassigned
    live cap j i n Hassign Hmix ltac:(lia) Hrow_wf
    ltac:(split; lia) Hcell Hstate_zero).
Qed.

Lemma proof_of_decide_entail_wit_4_9 : decide_entail_wit_4_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : (decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned ) |- _ => rename H into Hdec_update end.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    row_table j live row_ptr (snap_rows snap)
    (Znth j (snap_rows snap) nil)) as Hmerge;
  unfold StorePtrAsElement.storeA in Hmerge;
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth j (snap_rows snap) nil))
    (Znth j (snap_rows snap) nil)) with
    (IntArray.full row_ptr
      (Zlength (Znth j (snap_rows snap) nil))
      (Znth j (snap_rows snap) nil)) in Hmerge;
  sep_apply Hmerge; try lia;
  rewrite replace_Znth_Znth by lia;
  unfold installed_rows_capacity_rep.
  Exists final_snap final_ranks cur_states cur_true cur_unassigned.
  unfold solver_explicit_state.
  Exists v_data cl_data.
  unfold sat_header_rep, var_header_rep, clause_header_rep,
    clause_arrays_explicit_rep, clause_summaries_explicit_rep,
    installed_rows_capacity_rep.
  cdcl_entailer.
  unfold decision_update in *.
  cdcl_entailer.
  destruct Hdec_update as [Hassign Hmix].
  eapply decision_mixed_dense_absent_step__decide_commit;
    try eassumption; try lia.
  - eapply coherent_snapshot_row_wf__decide_commit; eauto; lia.
  - split; lia.
Qed.

Lemma proof_of_decide_return_wit_1_split_goal_1 : decide_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : coherent_snapshot F n live original_count snap  |- _ => rename H into Hcoh end.
  match goal with H : forall (x: Z) , (((0 <= x) /\ (x < i)) ->
    ((Znth (x) ((snap_values (snap))) (0)) <> (-1))) |- _ => rename H into Hprefix_assigned end.
  unfold model_ready.
  split; [assumption |].
  unfold total_assignment_on, cdcl_view_of_snapshot.
  cbn.
  intros x Hx.
  unfold snapshot_assignment.
  assert (Hguard : andb (Z.leb 0 x) (Z.ltb x n) = true).
  {
    apply andb_true_iff.
    split; [apply Z.leb_le | apply Z.ltb_lt].
    all: unfold var_in_range in Hx; lia.
  }
  rewrite Hguard.
  destruct Hcoh as [_ [_ [Hlengths [Hcells _]]]].
  destruct Hlengths as [Hvalues_length _].
  assert (Hx_length : 0 <= x < Zlength (snap_values snap)) by
    (unfold var_in_range in Hx; lia).
  pose proof (Znth_indep (snap_values snap) x (-1) 0 Hx_length) as Hdefaults.
  assert (Hassigned0 : Znth x (snap_values snap) 0 <> -1).
  {
    apply Hprefix_assigned.
    unfold var_in_range in Hx.
    lia.
  }
  rewrite <- Hdefaults in Hassigned0.
  unfold snapshot_cells_wf in Hcells.
  destruct Hcells as [Hcells _].
  specialize (Hcells x Hx).
  cbn in Hcells.
  destruct Hcells as [Hvalue _].
  destruct Hvalue as [Hminus | [Hzero | Hone]].
  + contradiction.
  + exists false. unfold decode_value_cell. rewrite Hzero. reflexivity.
  + exists true. unfold decode_value_cell. rewrite Hone. reflexivity.
Qed.

Lemma proof_of_decide_return_wit_1 : decide_return_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_decide_return_wit_1_split_goal_1 F original_count snap ranks logical_dl n live cap i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_decide_return_wit_2 : decide_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with H : decision_ready (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl))  |- _ => rename H into Hdec_ready end.
  match goal with H : decision_update (cdcl_view_of_snapshot (n) (snap) (ranks)
    (logical_dl)) (cdcl_view_of_snapshot (n) (final_snap) (final_ranks)
    ((logical_dl + 1 ))) i j live cap (installed_clauses
    ((cdcl_view_of_snapshot (n) (snap) (ranks) (logical_dl)))) cur_states
    cur_true cur_unassigned  |- _ => rename H into Hdec_update end.
  match goal with H : (snap_values (final_snap)) = (replace_Znth (i) (1)
    ((snap_values (snap)))) |- _ => rename H into Hvalues_eq end.
  (* The invariant block is now the folded whole-table head, so its two ghost
     struct pointers arrive as ordinary binders named [v_data] / [cl_data]
     instead of the old [s_v_data] / [s_cl_data]. *)
  - pose proof
      (decision_update_ready_facts__decide_exit_solver_setup
        (cdcl_view_of_snapshot n snap ranks logical_dl)
        (cdcl_view_of_snapshot n final_snap final_ranks
          (logical_dl + 1))
        i j live cap
        (installed_clauses
          (cdcl_view_of_snapshot n snap ranks logical_dl))
        cur_states cur_true cur_unassigned Hdec_ready Hdec_update) as H.
    destruct H as
      [Hno_conflict_old [Hno_unit_old [Hupdate_old Hmixed_old]]].
    assert (Hj : j = live) by lia.
    subst j.
    destruct
      (decision_commit_bcp_ready__decide_exit_solver_setup
        F n live original_count cap snap ranks logical_dl i
        final_snap final_ranks cur_states cur_true cur_unassigned)
      as [committed_snap [committed_ranks
        [Hvalues [Hlevels [Hreasons [Hrows
          [Hstates [Htrue [Hunassigned
            [Hcoherent [Hstable [Hno_conflict_final
              [Hupdate_final Hmixed_final]]]]]]]]]]]]].
    + lia.
    + lia.
    + assumption.
    + assumption.
    + exact Hno_conflict_old.
    + exact Hno_unit_old.
    + exact Hvalues_eq.
    + assumption.
    + exact Hupdate_old.
    + exact Hmixed_old.
    + Exists committed_snap committed_ranks.
      unfold solver_state, sat_header_rep, var_header_rep, clause_header_rep,
        unconstrained_Assignment, variable_arrays_rep, solver_arrays_rep.
      Exists v_data cl_data.
      rewrite Hvalues, Hvalues_eq, Hlevels, Hreasons, Hrows,
        Hstates, Htrue, Hunassigned.
      unfold bcp_ready.
      cdcl_entailer.
      (* The folded invariant spells the clause summaries `full p live`; the
         exit's [solver_state] spells the same assertion `seg p 0 live`. *)
      sep_apply_l_atomic (IntArray.full_to_seg unassigned live cur_unassigned).
      sep_apply_l_atomic (IntArray.full_to_seg true_counts live cur_true).
      sep_apply_l_atomic (IntArray.full_to_seg states live cur_states).
      cancel.
Qed.
