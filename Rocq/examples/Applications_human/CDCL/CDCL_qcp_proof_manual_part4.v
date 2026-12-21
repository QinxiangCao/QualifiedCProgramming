From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_cdcl_solver_entail_wit_6_1 : cdcl_solver_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold conflict_levels_rep.
  pureIntros.
  assert (Htop : top_two_levels_exact
    (cdcl_view_of_snapshot n current_snap bcp_ranks logical_dl)
    learned_row n max1 max2).
  { assumption. }
  assert (Hmax1_neg : max1 = (-1)).
  { assumption. }
  assert (Hcoh : coherent_snapshot F n current_live original_count
    current_snap).
  { assumption. }
  assert (Hexit_cert : current_learning_exit_cert F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    (dense_decode learned_row)).
  { assumption. }
  assert (Hinstalls : snapshot_installs learned_row current_snap installed_snap).
  { assumption. }
  assert (Hinstall : installing_clause F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    n cap learned_row (dense_decode learned_row)
    current_live (current_live + 1)).
  { assumption. }
  assert (Hrow_len : Zlength learned_row = n).
  { exact (proj1 (proj1 (proj2 (proj2 Hinstall)))). }
  assert (Htop_minus :
    top_two_levels_exact
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      learned_row n (-1) max2).
  { rewrite <- Hmax1_neg. exact Htop. }
  assert (Hempty : dense_decode learned_row = nil).
  { eapply top_two_max1_minus1_empty_stable__decide_exit_solver_setup; eauto. }
  pose proof Hexit_cert as Hexit.
  unfold current_learning_exit_cert, learned_clause_sound in Hexit.
  destruct Hexit as [[Hentails _] _].
  rewrite Hempty in Hentails.
  assert (Hcnf_wf : cnf_wf n F).
  { eapply coherent_snapshot_cnf_wf__decide_exit_solver_setup. exact Hcoh. }
  assert (Hunsat : cnf_unsat n F).
  { eapply entails_empty_cnf_unsat; eauto. }
  pose proof Hcoh as Hcoherent_old.
  unfold coherent_snapshot in Hcoherent_old.
  destruct Hcoherent_old as [_ [_ [Hlengths_old _]]].
  unfold snapshot_lengths in Hlengths_old.
  destruct Hlengths_old as [_ [_ [_ [Hrows_old [_ [_ _]]]]]].
  assert (Hrows_new :
    Zlength (snap_rows current_snap ++ learned_row :: nil) =
      current_live + 1).
  { rewrite Zlength_app, Hrows_old, Zlength_cons, Zlength_nil. lia. }
  assert (Hrow_lookup :
    Znth current_live
      (snap_rows current_snap ++ learned_row :: nil) nil = learned_row).
  {
    rewrite app_Znth2 by lia.
    rewrite Hrows_old.
    replace (current_live - current_live) with 0 by lia.
    rewrite Znth0_cons.
    reflexivity.
  }
  Right.
  Exists current_snap bcp_ranks_2 logical_dl current_live retval
    current_snap installed_snap bcp_ranks_2.
  destruct Hinstalls as [Hiv [Hir [Hil [Hirows [Hists [Hitc Hiua]]]]]].
  destruct installed_snap as [iv ir il irows ists itc iua].
  cbn in Hiv, Hir, Hil, Hirows, Hists, Hitc, Hiua.
  subst iv ir il irows ists itc iua.
  unfold solver_state, unconstrained_Assignment, variable_arrays_rep,
         solver_arrays_rep, installed_rows_capacity_rep,
         sat_header_rep, var_header_rep, clause_header_rep, unsat_terminal.
  Exists v_data cl_data.
  cbn [snap_values snap_reasons snap_levels snap_rows snap_states
       snap_true_counts snap_unassigned].
  cdcl_entailer.
  1: sep_apply_r_atomic (int_ptr_array_publish_existing__decide_exit_solver_setup
    row_table current_live (current_live + 1) new_cl
    (snap_rows current_snap ++ learned_row :: nil)
    learned_row n ltac:(lia) Hrows_new Hrow_len Hrow_lookup).
  - sep_apply (IntArray.full_to_seg states (current_live + 1)
      (snap_states current_snap +:: 1)).
    sep_apply (IntArray.full_to_seg true_counts (current_live + 1)
      (snap_true_counts current_snap +:: 0)).
    sep_apply (IntArray.full_to_seg unassigned (current_live + 1)
      (snap_unassigned current_snap +:: 0)).
    cancel; reflexivity.
  - destruct Hinstall as [_ [_ [Hrow_wf [_ _]]]].
    eapply publish_false_learned_clause_record__decide_exit_solver_setup;
      eauto.
Qed.

Lemma proof_of_cdcl_solver_entail_wit_6_2 : cdcl_solver_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold conflict_levels_rep.
  pureIntros.
  assert (Htop : top_two_levels_exact
    (cdcl_view_of_snapshot n current_snap bcp_ranks logical_dl)
    learned_row n max1 max2).
  { assumption. }
  assert (Hmax1_ne : max1 <> (-1)).
  { assumption. }
  assert (Hmax2_neg : max2 = (-1)).
  { assumption. }
  assert (Hretval : retval = 0).
  { assumption. }
  assert (Hdl_pos : 0 < logical_dl).
  { assumption. }
  assert (Hcoh : coherent_snapshot F n current_live original_count
    current_snap).
  { assumption. }
  assert (Hstable_facts : stable_search_facts n current_snap bcp_ranks_2
    logical_dl).
  { assumption. }
  assert (Hexit_cert : current_learning_exit_cert F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    (dense_decode learned_row)).
  { assumption. }
  assert (Hassigned : clause_vars_assigned
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    (dense_decode learned_row)).
  { assumption. }
  assert (Hbatch : dense_conflict_batch
    (cdcl_view_of_snapshot n pre_snap pre_ranks logical_dl)
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    last).
  { assumption. }
  assert (Hinstalls : snapshot_installs learned_row current_snap installed_snap).
  { assumption. }
  assert (Hinstall : installing_clause F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    n cap learned_row (dense_decode learned_row)
    current_live (current_live + 1)).
  { assumption. }
  assert (Hrow_len : Zlength learned_row = n).
  { exact (proj1 (proj1 (proj2 (proj2 Hinstall)))). }
  pose proof Hcoh as Hcoh_parts.
  unfold coherent_snapshot in Hcoh_parts.
  destruct Hcoh_parts as [_ [_ [Hlens_c [Hcells_c _]]]].
  pose proof
    (installing_clause_rep_row_wf__decide_exit_solver_setup
      F
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      n cap learned_row (dense_decode learned_row)
      current_live (current_live + 1) Hinstall)
    as Hrow_learned.
  pose proof Hstable_facts as Hstable.
  unfold stable_search_facts in Hstable.
  destruct Hstable as [_ [Hclosed _]].
  assert (Htop_zero :
    top_two_levels_exact
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      learned_row n max1 (-1)).
  { rewrite <- Hmax2_neg. exact Htop. }
  pose proof
    (top_two_profile_zero__decide_exit_solver_setup
      F n learned_row
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      max1 Hrow_learned Hrow_len Hclosed Hdl_pos
      Hassigned Hexit_cert Htop_zero Hmax1_ne)
    as [Hsound [Hnode Hprofile]].
  pose proof
    (backjump_profile_cert__decide_exit_solver_setup
      F n learned_row
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      0 Hrow_learned Hclosed Hdl_pos Hsound Hnode Hprofile)
    as Hcert.
  pose proof Hcoh as Hcoherent_old.
  unfold coherent_snapshot in Hcoherent_old.
  destruct Hcoherent_old as [_ [_ [Hlengths_old _]]].
  unfold snapshot_lengths in Hlengths_old.
  destruct Hlengths_old as [_ [_ [_ [Hrows_old [_ [_ _]]]]]].
  assert (Hrows_new :
    Zlength (snap_rows current_snap ++ learned_row :: nil) =
      current_live + 1).
  { rewrite Zlength_app, Hrows_old, Zlength_cons, Zlength_nil. lia. }
  assert (Hrow_lookup :
    Znth current_live
      (snap_rows current_snap ++ learned_row :: nil) nil = learned_row).
  {
    rewrite app_Znth2 by lia.
    rewrite Hrows_old.
    replace (current_live - current_live) with 0 by lia.
    rewrite Znth0_cons.
    reflexivity.
  }
  Left.
  Exists current_snap bcp_ranks_2 logical_dl current_live retval last
    learned_row pre_snap installed_snap pre_ranks.
  destruct Hinstalls as [Hiv [Hir [Hil [Hirows [Hists [Hitc Hiua]]]]]].
  destruct installed_snap as [iv ir il irows ists itc iua].
  cbn in Hiv, Hir, Hil, Hirows, Hists, Hitc, Hiua.
  subst iv ir il irows ists itc iua.
  unfold backjump_state, variable_arrays_rep, solver_arrays_rep,
         installed_rows_capacity_rep, sat_header_rep, var_header_rep,
         clause_header_rep, pending_backjump_rep, pending_backjump_facts.
  Exists v_data cl_data.
  cbn [snap_values snap_reasons snap_levels snap_rows snap_states
       snap_true_counts snap_unassigned].
  cdcl_entailer.
  1: sep_apply_r_atomic (int_ptr_array_publish_existing__decide_exit_solver_setup
    row_table current_live (current_live + 1) new_cl
    (snap_rows current_snap ++ learned_row :: nil)
    learned_row n ltac:(lia) Hrows_new Hrow_len Hrow_lookup).
  2: {
    eapply publish_false_learned_clause_record__decide_exit_solver_setup;
      eauto.
  }
  sep_apply (IntArray.full_to_seg states (current_live + 1)
    (snap_states current_snap +:: 1)).
  sep_apply (IntArray.full_to_seg true_counts (current_live + 1)
    (snap_true_counts current_snap +:: 0)).
  sep_apply (IntArray.full_to_seg unassigned (current_live + 1)
    (snap_unassigned current_snap +:: 0)).
  cdcl_entailer.
  apply derivable1s_andp_intros.
  - cancel.
  - apply derivable1s_coq_prop_r.
    split; [ reflexivity | ].
    split; [ reflexivity | ].
    split; [ reflexivity | ].
    split; [ reflexivity | ].
    split.
    + eapply snapshot_reason_rows_append__decide_exit_solver_setup.
      * exact Hlens_c.
      * exact Hcells_c.
    + split; [ reflexivity | ].
      split; [ apply map_app | ].
      split; [ exact Hbatch | ].
      rewrite Hretval.
      split; [ exact Hprofile | exact Hcert ].
Qed.

Lemma proof_of_cdcl_solver_entail_wit_6_3 : cdcl_solver_entail_wit_6_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold conflict_levels_rep.
  pureIntros.
  assert (Htop : top_two_levels_exact
    (cdcl_view_of_snapshot n current_snap bcp_ranks logical_dl)
    learned_row n max1 max2).
  { assumption. }
  assert (Hmax1_ne : max1 <> (-1)).
  { assumption. }
  assert (Hmax2_ne : max2 <> (-1)).
  { assumption. }
  assert (Hretval : retval = max2).
  { assumption. }
  assert (Hdl_pos : 0 < logical_dl).
  { assumption. }
  assert (Hcoh : coherent_snapshot F n current_live original_count
    current_snap).
  { assumption. }
  pose proof Hcoh as Hcoh_parts3.
  unfold coherent_snapshot in Hcoh_parts3.
  destruct Hcoh_parts3 as [_ [_ [Hlens_c3 [Hcells_c3 _]]]].
  assert (Hstable : stable_search_facts n current_snap bcp_ranks_2 logical_dl).
  { assumption. }
  assert (Hexit_cert : current_learning_exit_cert F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    (dense_decode learned_row)).
  { assumption. }
  assert (Hassigned : clause_vars_assigned
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    (dense_decode learned_row)).
  { assumption. }
  assert (Hbatch : dense_conflict_batch
    (cdcl_view_of_snapshot n pre_snap pre_ranks logical_dl)
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl) last).
  { assumption. }
  assert (Hinstalls : snapshot_installs learned_row current_snap installed_snap).
  { assumption. }
  assert (Hinstall : installing_clause F
    (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
    n cap learned_row (dense_decode learned_row)
    current_live (current_live + 1)).
  { assumption. }
  assert (Hrow_wf : row_wf n learned_row).
  { exact (proj1 (proj2 (proj2 Hinstall))). }
  assert (Hrow_len : Zlength learned_row = n).
  { exact (proj1 Hrow_wf). }
  pose proof Hstable as Hstable_copy.
  unfold stable_search_facts in Hstable_copy.
  destruct Hstable_copy as [_ [Hclosed _]].
  pose proof
    (top_two_profile_nonzero__decide_exit_solver_setup
      F n learned_row
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      max1 max2 Hrow_wf Hrow_len Hclosed Hdl_pos
      Hassigned Hexit_cert Htop Hmax1_ne Hmax2_ne)
    as [Hsound [Hnode Hprofile]].
  assert (Htarget_bounds : 0 <= max2 < logical_dl).
  {
    pose proof Hprofile as Hprofile_bounds.
    unfold backjump_target_profile in Hprofile_bounds.
    destruct Hprofile_bounds as
      [_ [_ [_ [[Htarget_zero _] | [Htarget_positive _]]]]].
    - rewrite Htarget_zero. lia.
    - exact Htarget_positive.
  }
  pose proof
    (backjump_profile_cert__decide_exit_solver_setup
      F n learned_row
      (cdcl_view_of_snapshot n current_snap bcp_ranks_2 logical_dl)
      max2 Hrow_wf Hclosed Hdl_pos Hsound Hnode Hprofile)
    as Hcert.
  pose proof Hcoh as Hcoherent_old.
  unfold coherent_snapshot in Hcoherent_old.
  destruct Hcoherent_old as [_ [_ [Hlengths_old _]]].
  unfold snapshot_lengths in Hlengths_old.
  destruct Hlengths_old as [_ [_ [_ [Hrows_old [_ [_ _]]]]]].
  assert (Hrows_new :
    Zlength (snap_rows current_snap ++ learned_row :: nil) =
      current_live + 1).
  { rewrite Zlength_app, Hrows_old, Zlength_cons, Zlength_nil. lia. }
  assert (Hrow_lookup :
    Znth current_live
      (snap_rows current_snap ++ learned_row :: nil) nil = learned_row).
  {
    rewrite app_Znth2 by lia.
    rewrite Hrows_old.
    replace (current_live - current_live) with 0 by lia.
    rewrite Znth0_cons.
    reflexivity.
  }
  subst retval.
  Left.
  Exists current_snap bcp_ranks_2 logical_dl current_live max2 last
    learned_row pre_snap installed_snap pre_ranks.
  destruct Hinstalls as [Hiv [Hir [Hil [Hirows [Hists [Hitc Hiua]]]]]].
  destruct installed_snap as [iv ir il irows ists itc iua].
  cbn in Hiv, Hir, Hil, Hirows, Hists, Hitc, Hiua.
  subst iv ir il irows ists itc iua.
  unfold backjump_state, pending_backjump_rep, pending_backjump_facts,
         variable_arrays_rep, solver_arrays_rep,
         installed_rows_capacity_rep,
         sat_header_rep, var_header_rep, clause_header_rep.
  Exists v_data cl_data.
  cbn [snap_values snap_reasons snap_levels snap_rows snap_states
       snap_true_counts snap_unassigned].
  cdcl_entailer.
  1: sep_apply_r_atomic (int_ptr_array_publish_existing__decide_exit_solver_setup
    row_table current_live (current_live + 1) new_cl
    (snap_rows current_snap ++ learned_row :: nil)
    learned_row n ltac:(lia) Hrows_new Hrow_len Hrow_lookup).
  2: {
    eapply publish_false_learned_clause_record__decide_exit_solver_setup;
      eauto.
  }
  sep_apply (IntArray.full_to_seg states (current_live + 1)
    (snap_states current_snap +:: 1)).
  sep_apply (IntArray.full_to_seg true_counts (current_live + 1)
    (snap_true_counts current_snap +:: 0)).
  sep_apply (IntArray.full_to_seg unassigned (current_live + 1)
    (snap_unassigned current_snap +:: 0)).
  cdcl_entailer.
  apply _derivable1_andp_intros.
  - cancel.
  - apply derivable1s_coq_prop_r.
    split; [ reflexivity | ].
    split; [ reflexivity | ].
    split; [ reflexivity | ].
    split; [ reflexivity | ].
    split.
    + eapply snapshot_reason_rows_append__decide_exit_solver_setup.
      * exact Hlens_c3.
      * exact Hcells_c3.
    + split; [ reflexivity | ].
      split; [ apply map_app | ].
      split; [ exact Hbatch | ].
      split; [ exact Hprofile | ].
      exact Hcert.
Qed.
