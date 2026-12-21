From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_c_program.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_goal.
From SimpleC.EE.Applications_human.CDCL Require Import CDCL_qcp_solver_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.CDCL.CDCL_qcp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_qcpsat_fill_ints_entail_wit_1_split_goal_1 : qcpsat_fill_ints_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_qcpsat_fill_ints_entail_wit_1 : qcpsat_fill_ints_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qcpsat_fill_ints_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_qcpsat_fill_ints_entail_wit_2_split_goal_1 : qcpsat_fill_ints_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: symmetry. apply repeat_Z_tail. lia.
Qed.

Lemma proof_of_qcpsat_fill_ints_entail_wit_2 : qcpsat_fill_ints_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qcpsat_fill_ints_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_qcpsat_fill_ints_return_wit_1_split_goal_spatial : qcpsat_fill_ints_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: assert (i = n) by lia. subst i. cancel.
Qed.

Lemma proof_of_qcpsat_fill_ints_return_wit_1 : qcpsat_fill_ints_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qcpsat_fill_ints_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_clause_resolution_entail_wit_1_split_goal_1 : clause_resolution_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : row_wf n left |- _ => destruct H as [Hll _] end.
  match goal with H : row_wf n right |- _ => destruct H as [Hlr _] end.
  pose proof (Zlength_repeat_Z__dense_array_prefix_kernels 0 n ltac:(lia)) as Hzr.
  unfold resolution_prefix.
  repeat split; try lia.
  intros k Hk. unfold repeat_Z. apply Znth_repeat.
Qed.

Lemma proof_of_clause_resolution_entail_wit_1 : clause_resolution_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_clause_resolution_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_1_split_goal_1 : clause_resolution_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply resolution_prefix_advance__dense_array_prefix_kernels.
  - match goal with H : row_wf n left |- _ => destruct H as [Hleft _] end. lia.
  - rewrite dense_cancel_cell_left_nonzero.
    + lia.
    + assumption.
    + intros [[Ha Hb]|[Ha Hb]]; lia.
  - assumption.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_1 : clause_resolution_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_resolution_entail_wit_2_1_split_goal_1
    left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_2_split_goal_1 : clause_resolution_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply resolution_prefix_advance__dense_array_prefix_kernels.
  - match goal with H : row_wf n left |- _ => destruct H as [Hleft _] end. lia.
  - rewrite dense_cancel_cell_left_nonzero.
    + lia.
    + assumption.
    + intros [[Ha Hb]|[Ha Hb]]; lia.
  - assumption.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_2 : clause_resolution_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_resolution_entail_wit_2_2_split_goal_1
    left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_3_split_goal_1 : clause_resolution_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exfalso.
  assert (Hi : var_in_range n i) by (unfold var_in_range; lia).
  pose proof (row_wf_cell_domain n left i ltac:(assumption) Hi) as Hd.
  destruct Hd as [Hd | [Hd | Hd]]; lia.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_3 : clause_resolution_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_resolution_entail_wit_2_3_split_goal_1
    left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    PreH7 PreH8 PreH9 PreH10 PreH11).
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_4_split_goal_1 : clause_resolution_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply resolution_prefix_advance__dense_array_prefix_kernels.
  - match goal with H : row_wf n left |- _ => destruct H as [Hlen _] end. lia.
  - symmetry. assert (Hz : Znth i left 0 = 0) by assumption. rewrite Hz. apply dense_cancel_cell_left_zero.
  - assumption.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_4 : clause_resolution_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_resolution_entail_wit_2_4_split_goal_1
    left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    PreH7 PreH8 PreH9 PreH10 PreH11).
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_5_split_goal_1 : clause_resolution_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply resolution_prefix_advance__dense_array_prefix_kernels.
  - match goal with H : row_wf n left |- _ => destruct H as [Hlen _] end. lia.
  - symmetry. apply dense_cancel_cell_complementary. left; split; assumption.
  - assumption.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_5 : clause_resolution_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_resolution_entail_wit_2_5_split_goal_1
    left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_6_split_goal_1 : clause_resolution_entail_wit_2_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply resolution_prefix_advance__dense_array_prefix_kernels.
  - match goal with H : row_wf n left |- _ => destruct H as [Hlen _] end. lia.
  - symmetry. apply dense_cancel_cell_complementary. right; split; assumption.
  - assumption.
Qed.

Lemma proof_of_clause_resolution_entail_wit_2_6 : clause_resolution_entail_wit_2_6.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_clause_resolution_entail_wit_2_6_split_goal_1
    left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
    PreH7 PreH8 PreH9 PreH10 PreH11).
Qed.

Lemma proof_of_clause_resolution_return_wit_1_split_goal_1 : clause_resolution_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply dense_cancel_union_row_wf__dense_array_prefix_kernels; assumption.
Qed.

Lemma proof_of_clause_resolution_return_wit_1_split_goal_2 : clause_resolution_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: assert (i = n) by lia. subst i.
  match goal with
  | Hprefix : resolution_prefix left right out n,
    Hrow : row_wf n left |- _ =>
    destruct Hprefix as [Hb [Hlo [Hro [Hpre Htail]]]];
    destruct Hrow as [Hll _]
  end.
  apply list_eq_ext with (d := 0).
  split.
  - rewrite Zlength_dense_cancel_union__dense_array_prefix_kernels by congruence.
    congruence.
  - intros k Hk. rewrite Hpre by lia.
    symmetry. apply Znth_dense_cancel_union__dense_array_prefix_kernels; [congruence | lia].
Qed.

Lemma proof_of_clause_resolution_return_wit_1 : clause_resolution_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_clause_resolution_return_wit_1_split_goal_1
      left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
  - Goal_apply (proof_of_clause_resolution_return_wit_1_split_goal_2
      left right n out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_clause_learning_entail_wit_1_split_goal_1 : clause_learning_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; intros; unfold repeat_Z; apply Znth_repeat.
Qed.

Lemma proof_of_clause_learning_entail_wit_1_split_goal_2 : clause_learning_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; intros; lia.
Qed.

Lemma proof_of_clause_learning_entail_wit_1_split_goal_3 : clause_learning_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  assert (Hcoh : coherent_snapshot F n live original_count snap) by assumption.
  pose proof (coherent_snapshot_row_wf__learning_row_and_scan
    F n live original_count snap wi Hcoh ltac:(lia)) as [Hlen _].
  exact Hlen.
Qed.

Lemma proof_of_clause_learning_entail_wit_1_split_goal_4 : clause_learning_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; unfold repeat_Z;
    rewrite Zlength_correct, repeat_length, Z2Nat.id by lia; reflexivity.
Qed.

Lemma proof_of_clause_learning_entail_wit_1_split_goal_spatial : clause_learning_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcoh : coherent_snapshot F n live original_count snap) by assumption.
  assert (Hrows : Zlength (snap_rows snap) = live)
    by (unfold coherent_snapshot, snapshot_lengths in Hcoh; tauto).
  rewrite (Znth_indep (snap_rows snap) wi inhabitant nil)
    by (rewrite Hrows; lia).
  cancel.
Qed.

Lemma proof_of_clause_learning_entail_wit_1 : clause_learning_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_clause_learning_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_clause_learning_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_clause_learning_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_clause_learning_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_clause_learning_entail_wit_2_split_goal_1 : clause_learning_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Diff by lia.
  apply PreH19; lia.
Qed.

Lemma proof_of_clause_learning_entail_wit_2_split_goal_2 : clause_learning_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [Heq | Hne].
  - subst k. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH18; lia.
Qed.

Lemma proof_of_clause_learning_entail_wit_2_split_goal_3 : clause_learning_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_clause_learning_entail_wit_2 : clause_learning_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_clause_learning_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_clause_learning_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_clause_learning_entail_wit_3_split_goal_1 : clause_learning_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hdl : 0 < logical_dl) by assumption.
  assert (Hcoh : coherent_snapshot F n live original_count snap) by assumption.
  assert (Hstable : stable_search_facts n snap ranks logical_dl) by assumption.
  assert (Hready : learning_ready_conflict (cdcl_view_of_snapshot n snap ranks logical_dl) wi) by assumption.
  assert (Hprefix : forall k, 0 <= k /\ k < i ->
    Znth k copied 0 = Znth k (Znth wi (snap_rows snap) nil) 0) by assumption.
  destruct Hready as [c [Hnth Hfalse]].
  assert (Hi : i = n) by lia.
  subst i.
  assert (Hcopied : copied = Znth wi (snap_rows snap) nil).
  { apply (proj2 (list_eq_ext copied (Znth wi (snap_rows snap) nil) 0)).
    split; [lia | intros k Hk; apply Hprefix; lia]. }
  subst copied.
  pose proof (installed_conflict_learning_seed__learning_row_and_scan
    F n live original_count snap ranks logical_dl wi c
    Hdl ltac:(lia) Hcoh Hstable Hnth Hfalse) as [Hwf [Hentails [Hfalse' Hsupport]]].
  unfold learning_loop. cbv zeta.
  split; [exact Hwf | ]. split; [exact Hentails | ].
  split; [exact Hfalse' | ]. split; [exact Hsupport | ].
  split; [lia | intros x Hx; lia].
Qed.

Lemma proof_of_clause_learning_entail_wit_3_split_goal_spatial : clause_learning_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold installed_rows_capacity_rep.
  pose proof (installed_row_focus_merge row_table live wi
    conflict_row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
  unfold installed_row_focus_rep in Hmerge.
  sep_apply_l_atomic Hmerge.
  cdcl_entailer.
Qed.

Lemma proof_of_clause_learning_entail_wit_3 : clause_learning_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_entail_wit_3_split_goal_spatial.
  - Goal_apply proof_of_clause_learning_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_clause_learning_entail_wit_7_split_goal_1 : clause_learning_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (snapshot_reason_bounds__learning_row_and_scan
    F n live original_count snap scan ltac:(assumption)
    ltac:(unfold var_in_range; lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_clause_learning_entail_wit_7_split_goal_2 : clause_learning_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (snapshot_reason_bounds__learning_row_and_scan
    F n live original_count snap scan ltac:(assumption)
    ltac:(unfold var_in_range; lia) ltac:(assumption)) as Hbounds.
  lia.
Qed.

Lemma proof_of_clause_learning_entail_wit_7 : clause_learning_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_clause_learning_entail_wit_7_split_goal_2.
Qed.

Lemma proof_of_clause_learning_entail_wit_8_split_goal_1 : clause_learning_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (coherent_snapshot_row_wf__learning_row_and_scan
    F n live original_count snap wj ltac:(assumption) ltac:(lia)) as [Hlen _].
  cdcl_entailer.
Qed.

Lemma proof_of_clause_learning_entail_wit_8_split_goal_spatial : clause_learning_entail_wit_8_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrows : Zlength (snap_rows snap) = live)
    by (unfold coherent_snapshot, snapshot_lengths in *; tauto).
  rewrite (Znth_indep (snap_rows snap) wj inhabitant nil) by (rewrite Hrows; lia).
  cdcl_entailer.
Qed.

Lemma proof_of_clause_learning_entail_wit_8 : clause_learning_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_entail_wit_8_split_goal_spatial.
  - Goal_apply proof_of_clause_learning_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_clause_learning_entail_wit_9_1_split_goal_1 : clause_learning_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply learning_loop_scan_advance__learning_row_and_scan.
  - lia.
  - right. left. intro Hlevel.
    match goal with
    | Hne : Znth scan (snap_levels snap) 0 <> logical_dl |- _ => apply Hne
    end.
    eapply snapshot_level_cell__learning_row_and_scan;
      [ eassumption | unfold var_in_range; lia | exact Hlevel ].
  - assumption.
Qed.

Lemma proof_of_clause_learning_entail_wit_9_1 : clause_learning_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_clause_learning_entail_wit_9_1_split_goal_1.
Qed.

Lemma proof_of_clause_learning_entail_wit_9_2_split_goal_1 : clause_learning_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply learning_loop_scan_advance__learning_row_and_scan.
  - lia.
  - right. right.
    eapply snapshot_reason_none_from_cell__learning_row_and_scan;
      [eassumption | unfold var_in_range; lia | assumption].
  - assumption.
Qed.

Lemma proof_of_clause_learning_entail_wit_9_2 : clause_learning_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_clause_learning_entail_wit_9_2_split_goal_1.
Qed.

Lemma proof_of_clause_learning_entail_wit_9_3_split_goal_1 : clause_learning_entail_wit_9_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply learning_loop_scan_advance__learning_row_and_scan.
  - lia.
  - left. assumption.
  - assumption.
Qed.

Lemma proof_of_clause_learning_entail_wit_9_3 : clause_learning_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_clause_learning_entail_wit_9_3_split_goal_1.
Qed.

Lemma proof_of_clause_learning_entail_wit_10_1_split_goal_1 : clause_learning_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (scan = n) by lia. subst scan. assumption.
Qed.

Lemma proof_of_clause_learning_entail_wit_10_1 : clause_learning_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_clause_learning_entail_wit_10_1_split_goal_1.
Qed.

Lemma proof_of_clause_learning_entail_wit_10_2_split_goal_1 : clause_learning_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  exact (snapshot_learning_loop_resolution__learning_row_and_scan
    F n live original_count snap ranks logical_dl working i wj
    ltac:(lia) ltac:(assumption) ltac:(assumption)
    ltac:(unfold var_in_range; lia) ltac:(lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)).
Qed.

Lemma proof_of_clause_learning_entail_wit_10_2_split_goal_spatial : clause_learning_entail_wit_10_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold installed_rows_capacity_rep.
  pose proof (installed_row_focus_merge row_table live wj
    reason_row_ptr (snap_rows snap) ltac:(lia)) as Hmerge.
  unfold installed_row_focus_rep in Hmerge.
  match goal with Hlen : Zlength (Znth wj (snap_rows snap) nil) = n |- _ =>
    rewrite Hlen in Hmerge
  end.
  sep_apply_l_atomic Hmerge.
  cancel.
Qed.

Lemma proof_of_clause_learning_entail_wit_10_2 : clause_learning_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_entail_wit_10_2_split_goal_spatial.
  - Goal_apply proof_of_clause_learning_entail_wit_10_2_split_goal_1.
Qed.

Lemma proof_of_clause_learning_return_wit_1_split_goal_1 : clause_learning_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst scan.
  destruct PreH15 as [Hwf [Hentails [Hfalse [Hsupport [_ Hprocessed]]]]].
  exact (learning_loop_exit_cert__learning_row_and_scan
    F (cdcl_view_of_snapshot n snap ranks logical_dl) n working
    Hwf Hentails Hfalse Hsupport Hprocessed).
Qed.

Lemma proof_of_clause_learning_return_wit_1_split_goal_2 : clause_learning_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  exact (proj1 PreH15).
Qed.

Lemma proof_of_clause_learning_return_wit_1 : clause_learning_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_return_wit_1_split_goal_1.
  - Goal_apply proof_of_clause_learning_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_clause_learning_partial_solve_wit_13_pure_split_goal_1 : clause_learning_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  exact (proj1 PreH37).
Qed.

Lemma proof_of_clause_learning_partial_solve_wit_13_pure_split_goal_2 : clause_learning_partial_solve_wit_13_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  exact (coherent_snapshot_row_wf__learning_row_and_scan
    F n live original_count snap wj PreH18 ltac:(lia)).
Qed.

Lemma proof_of_clause_learning_partial_solve_wit_13_pure : clause_learning_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_clause_learning_partial_solve_wit_13_pure_split_goal_1.
  - Goal_apply proof_of_clause_learning_partial_solve_wit_13_pure_split_goal_2.
Qed.
