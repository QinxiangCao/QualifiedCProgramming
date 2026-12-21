From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9870 Require Import p9870_goal.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9870 Require Import p9870_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9870.p9870_lib.
Local Open Scope sac.

Lemma proof_of_extreme_position_safety_wit_3_split_goal_1 : extreme_position_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdir : direction = 1 \/ direction = -1) by nia.
  assert (Hindex_range : 0 <= index /\ index < length) by lia.
  assert (Hselected_range : 0 <= selected /\ selected < length) by lia.
  pose proof (PreH8 index Hindex_range) as Hbound_index.
  pose proof (PreH8 selected Hselected_range) as Hbound_selected.
  destruct Hdir as [Hdir | Hdir]; subst;
    dump_pre_spatial; nia.
Qed.

Lemma proof_of_extreme_position_safety_wit_3_split_goal_2 : extreme_position_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdir : direction = 1 \/ direction = -1) by nia.
  assert (Hindex_range : 0 <= index /\ index < length) by lia.
  assert (Hselected_range : 0 <= selected /\ selected < length) by lia.
  pose proof (PreH8 index Hindex_range) as Hbound_index.
  pose proof (PreH8 selected Hselected_range) as Hbound_selected.
  destruct Hdir as [Hdir | Hdir]; subst;
    dump_pre_spatial; nia.
Qed.

Lemma proof_of_extreme_position_safety_wit_3 : extreme_position_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_extreme_position_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_extreme_position_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_extreme_position_safety_wit_4_split_goal_1 : extreme_position_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdir : direction = 1 \/ direction = -1) by nia.
  assert (Hindex_range : 0 <= index /\ index < length) by lia.
  assert (Hselected_range : 0 <= selected /\ selected < length) by lia.
  pose proof (PreH8 index Hindex_range) as Hbound_index.
  pose proof (PreH8 selected Hselected_range) as Hbound_selected.
  destruct Hdir as [Hdir | Hdir]; subst;
    dump_pre_spatial; nia.
Qed.

Lemma proof_of_extreme_position_safety_wit_4_split_goal_2 : extreme_position_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdir : direction = 1 \/ direction = -1) by nia.
  assert (Hindex_range : 0 <= index /\ index < length) by lia.
  assert (Hselected_range : 0 <= selected /\ selected < length) by lia.
  pose proof (PreH8 index Hindex_range) as Hbound_index.
  pose proof (PreH8 selected Hselected_range) as Hbound_selected.
  destruct Hdir as [Hdir | Hdir]; subst;
    dump_pre_spatial; nia.
Qed.

Lemma proof_of_extreme_position_safety_wit_4 : extreme_position_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_extreme_position_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_extreme_position_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_extreme_position_entail_wit_1_split_goal_1 : extreme_position_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DirectedExtremum. split; [lia |].
  intros query Hquery.
  assert (query = 0) by lia. subst.
  lia.
Qed.

Lemma proof_of_extreme_position_entail_wit_1 : extreme_position_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_extreme_position_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_extreme_position_entail_wit_2_1_split_goal_1 : extreme_position_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DirectedExtremum in PreH10 |- *.
  destruct PreH10 as [Hsel_bounds Hold].
  split; [lia |].
  intros query Hquery.
  destruct (Z.lt_ge_cases query index) as [Hlt | Hge].
  - assert (Hquery_old : 0 <= query < index) by lia.
    pose proof (Hold query Hquery_old) as Hdom_old.
    assert (Hsel_old : 0 <= selected < index) by lia.
    pose proof (Hold selected Hsel_old) as Hold_sel.
    assert (Hdirprod : direction * direction = 1) by exact PreH8.
    assert (Hsel_new :
      direction * Znth selected data 0 <= direction * Znth index data 0) by nia.
    nia.
  - assert (query = index) by lia. subst. lia.
Qed.

Lemma proof_of_extreme_position_entail_wit_2_1 : extreme_position_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_extreme_position_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_extreme_position_entail_wit_2_2_split_goal_1 : extreme_position_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DirectedExtremum in PreH10 |- *.
  destruct PreH10 as [Hsel_bounds Hold].
  split; [lia |].
  intros query Hquery.
  destruct (Z.lt_ge_cases query index) as [Hlt | Hge].
  - assert (Hquery_old : 0 <= query < index) by lia.
    exact (Hold query Hquery_old).
  - assert (query = index) by lia. subst.
    assert (Hsel_old : 0 <= selected < index) by lia.
    pose proof (Hold selected Hsel_old) as Hold_sel.
    assert (Hnew_le :
      direction * Znth index data 0 <= direction * Znth selected data 0) by nia.
    nia.
Qed.

Lemma proof_of_extreme_position_entail_wit_2_2 : extreme_position_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_extreme_position_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_extreme_position_return_wit_1_split_goal_1 : extreme_position_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (index = length) by lia. subst.
  exact PreH9.
Qed.

Lemma proof_of_extreme_position_return_wit_1 : extreme_position_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_extreme_position_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_entail_wit_1 : scan_less_path_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (step = 1 \/ step = -1) as Hstep by nia.
  destruct Hstep as [Hstep | Hstep]; subst step.
  - Right.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; try solve [lia || int_auto].
      * pose proof (PreH6 first_column (conj PreH11 PreH12)) as Hy; lia.
      * unfold AlignmentFrontier;
        split; [intros row Hbefore; unfold BeforeCursor in Hbefore; lia
        | split; [rewrite Z.eqb_refl; reflexivity
          | split; [intros column Hbefore; unfold BeforeCursor in Hbefore; lia
            | rewrite Z.eqb_refl; reflexivity]]].
  - Left. Left.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; try solve [lia || int_auto].
      * pose proof (PreH6 first_column (conj PreH11 PreH12)) as Hy; lia.
      * unfold AlignmentFrontier;
        split; [intros row Hbefore; unfold BeforeCursor in Hbefore; lia
        | split; [rewrite Z.eqb_refl; reflexivity
          | split; [intros column Hbefore; unfold BeforeCursor in Hbefore; lia
            | rewrite Z.eqb_refl; reflexivity]]].
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_1_split_goal_1 : scan_less_path_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AlignmentFrontier in *.
  destruct PreH36 as [Hfloor [Hfloor_attained [Hcolumns Hpeak]]].
  eapply AlignmentFrontier_reverse_row__scan_enter_columns_reverse with
    (x := xs) (y := ys) (first_row := first_row) (first_column := first_column)
    (row_cursor := row) (column_cursor := column) (step := step)
    (row_floor := row_minimum) (column_peak := column_maximum)
    (new_row := first_row) (new_cursor := first_row + -1)
    (column_cursor' := column).
  - exact PreH25.
  - symmetry. exact PreH34.
  - exact PreH26.
  - rewrite <- PreH34. exact PreH1.
  - reflexivity.
  - lia.
  - exact Hfloor.
  - exact Hcolumns.
  - exact Hpeak.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_1_split_goal_2 : scan_less_path_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH7. lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_1 : scan_less_path_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_1_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_2_split_goal_1 : scan_less_path_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AlignmentFrontier in *.
  destruct PreH36 as [Hfloor [Hfloor_attained [Hcolumns Hpeak]]].
  eapply AlignmentFrontier_reverse_row__scan_enter_columns_reverse with
    (x := xs) (y := ys) (first_row := first_row) (first_column := first_column)
    (row_cursor := row) (column_cursor := column) (step := step)
    (row_floor := row_minimum) (column_peak := column_maximum)
    (new_row := first_row) (new_cursor := first_row + -1)
    (column_cursor' := last_column + step).
  - exact PreH25.
  - symmetry. exact PreH34.
  - exact PreH26.
  - rewrite <- PreH34. exact PreH1.
  - symmetry. exact PreH35.
  - lia.
  - exact Hfloor.
  - exact Hcolumns.
  - exact Hpeak.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_2_split_goal_2 : scan_less_path_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH7. lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_2 : scan_less_path_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_2_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_3_split_goal_1 : scan_less_path_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AlignmentFrontier in *.
  destruct PreH36 as [Hfloor [Hfloor_attained [Hcolumns Hpeak]]].
  eapply AlignmentFrontier_reverse_row__scan_enter_columns_reverse with
    (x := xs) (y := ys) (first_row := first_row) (first_column := first_column)
    (row_cursor := row) (column_cursor := column) (step := step)
    (row_floor := row_minimum) (column_peak := column_maximum)
    (new_row := row) (new_cursor := row + -1)
    (column_cursor' := column).
  - exact PreH25.
  - reflexivity.
  - exact PreH26.
  - exact PreH1.
  - reflexivity.
  - lia.
  - exact Hfloor.
  - exact Hcolumns.
  - exact Hpeak.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_3_split_goal_2 : scan_less_path_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH7. lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_3 : scan_less_path_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_3_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_4_split_goal_1 : scan_less_path_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AlignmentFrontier in *.
  destruct PreH36 as [Hfloor [Hfloor_attained [Hcolumns Hpeak]]].
  eapply AlignmentFrontier_reverse_row__scan_enter_columns_reverse with
    (x := xs) (y := ys) (first_row := first_row) (first_column := first_column)
    (row_cursor := row) (column_cursor := column) (step := step)
    (row_floor := row_minimum) (column_peak := column_maximum)
    (new_row := row) (new_cursor := row + -1)
    (column_cursor' := last_column + step).
  - exact PreH25.
  - reflexivity.
  - exact PreH26.
  - exact PreH1.
  - symmetry. exact PreH35.
  - lia.
  - exact Hfloor.
  - exact Hcolumns.
  - exact Hpeak.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_4_split_goal_2 : scan_less_path_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH7. lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_4 : scan_less_path_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_4_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_5_split_goal_1 : scan_less_path_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfrontier :=
    alignment_frontier_enter_row_forward__scan_enter_columns_forward
      xs ys first_row first_column row column step
      row_minimum column_maximum PreH25 PreH26 PreH1 PreH36).
  rewrite PreH34 in Hfrontier.
  exact Hfrontier.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_5_split_goal_2 : scan_less_path_entail_wit_2_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (PreH7 first_row (conj PreH9 PreH10))).
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_5 : scan_less_path_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_5_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_5_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_6_split_goal_1 : scan_less_path_entail_wit_2_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfrontier :=
    alignment_frontier_enter_row_forward__scan_enter_columns_forward
      xs ys first_row first_column row column step
      row_minimum column_maximum PreH25 PreH26 PreH1 PreH36).
  rewrite PreH34 in Hfrontier.
  rewrite PreH35 in Hfrontier.
  exact Hfrontier.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_6_split_goal_2 : scan_less_path_entail_wit_2_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (PreH7 first_row (conj PreH9 PreH10))).
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_6 : scan_less_path_entail_wit_2_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_6_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_6_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_7_split_goal_1 : scan_less_path_entail_wit_2_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact
    (alignment_frontier_enter_row_forward__scan_enter_columns_forward
      xs ys first_row first_column row column step
      row_minimum column_maximum PreH25 PreH26 PreH1 PreH36).
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_7_split_goal_2 : scan_less_path_entail_wit_2_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  assert (Hrow_nonneg : 0 <= row) by lia.
  assert (Hrow_le_last : row <= last_row) by lia.
  assert (Hrow_lt_length : row < smaller_length) by lia.
  exact (proj1 (PreH7 row (conj Hrow_nonneg Hrow_lt_length))).
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_7 : scan_less_path_entail_wit_2_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_7_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_7_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_2_8_split_goal_1 : scan_less_path_entail_wit_2_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfrontier :=
    alignment_frontier_enter_row_forward__scan_enter_columns_forward
      xs ys first_row first_column row column step
      row_minimum column_maximum PreH25 PreH26 PreH1 PreH36).
  rewrite PreH35 in Hfrontier.
  exact Hfrontier.
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_8_split_goal_2 : scan_less_path_entail_wit_2_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  assert (Hrow_nonneg : 0 <= row) by lia.
  assert (Hrow_le_last : row <= last_row) by lia.
  assert (Hrow_lt_length : row < smaller_length) by lia.
  exact (proj1 (PreH7 row (conj Hrow_nonneg Hrow_lt_length))).
Qed.

Lemma proof_of_scan_less_path_entail_wit_2_8 : scan_less_path_entail_wit_2_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_8_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_2_8_split_goal_2.


Qed.

Lemma proof_of_scan_less_path_entail_wit_3_1_split_goal_1 : scan_less_path_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  subst row_minimum.
  eapply alignment_frontier_add_greater_column_forward__scan_add_columns.
  - exact PreH40.
  - lia.
  - lia.
  - lia.
  - intro Heq. apply PreH37 in Heq. lia.
  - replace (row + 1 - 1) with row by lia. exact PreH34.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_1_split_goal_2 : scan_less_path_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  apply PreH9.
  lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_1 : scan_less_path_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_3_1_split_goal_2.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_2_split_goal_1 : scan_less_path_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  subst row_minimum.
  eapply alignment_frontier_add_greater_column_backward__scan_add_columns.
  - exact PreH40.
  - lia.
  - lia.
  - lia.
  - intro Heq. apply PreH37 in Heq. lia.
  - replace (row + -1 - -1) with row by lia. exact PreH34.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_2_split_goal_2 : scan_less_path_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  apply PreH9.
  lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_2 : scan_less_path_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_scan_less_path_entail_wit_3_2_split_goal_2.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_3_split_goal_1 : scan_less_path_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  subst row_minimum.
  eapply alignment_frontier_add_nongreater_column_forward__scan_add_columns.
  - exact PreH40.
  - exact PreH1.
  - lia.
  - exact PreH35.
  - lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_3 : scan_less_path_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_3_3_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_4_split_goal_1 : scan_less_path_entail_wit_3_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  subst row_minimum.
  eapply alignment_frontier_add_nongreater_column_backward__scan_add_columns.
  - exact PreH40.
  - exact PreH1.
  - lia.
  - exact PreH35.
  - lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_3_4 : scan_less_path_entail_wit_3_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_3_4_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_1 : scan_less_path_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  split_pure_spatial.
  + cancel.
  + split_pures; dump_pre_spatial; try solve [lia || int_auto || assumption].
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_2 : scan_less_path_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Right.
  split_pure_spatial.
  + cancel.
  + split_pures; dump_pre_spatial; try solve [lia || int_auto || assumption].
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_3_split_goal_1 : scan_less_path_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hcol.
  unfold AlignmentFrontier in PreH40.
  destruct PreH40 as [_ [_ [_ HpeakCase]]].
  rewrite Hcol in HpeakCase.
  rewrite Z.eqb_refl in HpeakCase.
  lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_3 : scan_less_path_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_4_3_split_goal_1.


Qed.

Lemma proof_of_scan_less_path_entail_wit_4_4_split_goal_1 : scan_less_path_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hcol.
  unfold AlignmentFrontier in PreH40.
  destruct PreH40 as [_ [_ [_ HpeakCase]]].
  rewrite Hcol in HpeakCase.
  rewrite Z.eqb_refl in HpeakCase.
  lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_4 : scan_less_path_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_entail_wit_4_4_split_goal_1.


Qed.

Lemma proof_of_scan_less_path_entail_wit_4_5 : scan_less_path_entail_wit_4_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH37 as [_ [HRattain [_ _]]].
  rewrite PreH35 in HRattain.
  destruct (Z.eqb first_row first_row) eqn:Hfirst.
  { assert (Hrange := PreH8 row).
    exfalso; lia. }
  { apply Z.eqb_neq in Hfirst.
    exfalso; apply Hfirst; reflexivity. }
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_6 : scan_less_path_entail_wit_4_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH37 as [_ [HRattain [_ _]]].
  rewrite PreH35 in HRattain.
  destruct (Z.eqb first_row first_row) eqn:Hfirst.
  { assert (Hrange := PreH8 row).
    exfalso; lia. }
  { apply Z.eqb_neq in Hfirst.
    exfalso; apply Hfirst; reflexivity. }
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_7 : scan_less_path_entail_wit_4_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  destruct (Z.eq_dec row first_row) as [Hfirst | Hold].
  { destruct PreH37 as [_ [HRattain [_ _]]].
    rewrite Hfirst in HRattain.
    destruct (Z.eqb first_row first_row) eqn:Hsame.
    { assert (Hrange := PreH8 row).
      exfalso; lia.
    }
    { apply Z.eqb_neq in Hsame.
      exfalso; apply Hsame; reflexivity.
    }
  }
  assert (Hfrontier : AlignmentFrontier xs ys first_row first_column (row + -1) column (-1) row_minimum column_maximum) by
    (apply AlignmentFrontier_reverse_advance_unchanged__scan_advance_rows_reverse; try assumption; try lia).
  Left.
    split_pure_spatial.
    * cancel.
    * split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_8 : scan_less_path_entail_wit_4_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  destruct (Z.eq_dec row first_row) as [Hfirst | Hold].
  { destruct PreH37 as [_ [HRattain [_ _]]].
    rewrite Hfirst in HRattain.
    destruct (Z.eqb first_row first_row) eqn:Hsame.
    { assert (Hrange := PreH8 row).
      exfalso; lia.
    }
    { apply Z.eqb_neq in Hsame.
      exfalso; apply Hsame; reflexivity.
    }
  }
  assert (Hfrontier : AlignmentFrontier xs ys first_row first_column (row + -1) column (-1) row_minimum column_maximum) by
    (apply AlignmentFrontier_reverse_advance_unchanged__scan_advance_rows_reverse; try assumption; try lia).
  Right.
    split_pure_spatial.
    * cancel.
    * split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_9 : scan_less_path_entail_wit_4_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AlignmentFrontier in PreH37.
  destruct PreH37 as (Hrow_bound & Hrow_att & Hcol_bound & Hcol_att).
  assert (Hrow_empty : (Z.eqb row first_row) = true) by (apply Z.eqb_eq; exact PreH35).
  rewrite Hrow_empty in Hrow_att.
  subst row.
  assert (Hrange : 0 <= first_row < smaller_length) by lia.
  destruct (PreH8 first_row Hrange) as (_ & Hxs).
  lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_10 : scan_less_path_entail_wit_4_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AlignmentFrontier in PreH37.
  destruct PreH37 as (Hrow_bound & Hrow_att & Hcol_bound & Hcol_att).
  assert (Hrow_empty : (Z.eqb row first_row) = true) by (apply Z.eqb_eq; exact PreH35).
  rewrite Hrow_empty in Hrow_att.
  subst row.
  assert (Hrange : 0 <= first_row < smaller_length) by lia.
  destruct (PreH8 first_row Hrange) as (_ & Hxs).
  lia.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_11 : scan_less_path_entail_wit_4_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename PreH1 into Hcur_lt, PreH2 into Hfloor_le_cur,
    PreH3 into Hrow_not_end, PreH8 into Hxs_range, PreH9 into Hys_range,
    PreH26 into Hstep, PreH35 into Hcol_not_first, PreH36 into Hcol_le_floor,
    PreH37 into Hfrontier.
  unfold AlignmentFrontier in Hfrontier.
  destruct Hfrontier as (Hrow_bound & Hrow_att & Hcol_bound & Hcol_att).
  subst step.
  assert (Hrow_att' : exists row',
      BeforeCursor first_row row 1 row' /\
      row_minimum = Znth row' xs 0).
  { destruct (Z.eqb row first_row) eqn:Hrow_empty.
    - apply Z.eqb_eq in Hrow_empty.
      assert (Hrange : 0 <= row < smaller_length) by lia.
      destruct (Hxs_range row Hrange) as (_ & Hxs).
      lia.
    - exact Hrow_att. }
  destruct Hrow_att' as (row' & Hrow_before & Hrow_min).
  assert (Hcol_att' : exists column',
      BeforeCursor first_column column 1 column' /\
      column_maximum = Znth column' ys 0 /\
      LessPath xs ys first_row first_column 1 (row - 1) column').
  { destruct (Z.eqb column first_column) eqn:Hcol_empty.
    - apply Z.eqb_eq in Hcol_empty; contradiction.
    - exact Hcol_att. }
  destruct Hcol_att' as (column' & Hcol_before & Hcol_max & Hpath).
  Left.
  repeat apply _derivable1_andp_intros.
  all: try solve [apply dump_spatial_left; reflexivity].
  all: try solve [apply dump_spatial_left; lia].
  all: try solve [apply dump_spatial_left; assumption].
  - apply dump_spatial_left.
    unfold DirectedExtremum in PreH21.
    exact (proj2 PreH21).
  - apply dump_spatial_left.
    intros row0 Hbefore.
    unfold BeforeCursor in Hbefore, Hrow_before.
    destruct Hbefore as (Hbefore0 & Hbefore1).
    destruct (Z.lt_trichotomy row0 row) as [Hlt | [Heq | Hgt]].
    + apply Hrow_bound. unfold BeforeCursor. lia.
    + subst row0. lia.
    + lia.
  - apply dump_spatial_left.
    assert (Hrow_ne : Z.eqb (row + 1) first_row = false) by (apply Z.eqb_neq; lia).
    rewrite Hrow_ne.
    exists row'. split.
    + unfold BeforeCursor. unfold BeforeCursor in Hrow_before. lia.
    + exact Hrow_min.
  - apply dump_spatial_left.
    assert (Hcol_ne : Z.eqb column first_column = false) by (apply Z.eqb_neq; exact Hcol_not_first).
    rewrite Hcol_ne.
    exists column'. split; [| split].
    + exact Hcol_before.
    + exact Hcol_max.
    + replace (row + 1 - 1) with (row - 1 + 1) by lia.
      apply LessPathRow.
      * exact Hpath.
      * rewrite Hcol_max in Hcur_lt.
        replace (row - 1 + 1) with row by lia.
        exact Hcur_lt.
  - cancel.
Qed.

Lemma proof_of_scan_less_path_entail_wit_4_12 : scan_less_path_entail_wit_4_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename PreH1 into Hcur_lt, PreH2 into Hfloor_le_cur,
    PreH3 into Hrow_not_end, PreH8 into Hxs_range, PreH9 into Hys_range,
    PreH26 into Hstep, PreH35 into Hcol_not_first, PreH36 into Hcol_is_end,
    PreH37 into Hfrontier.
  unfold AlignmentFrontier in Hfrontier.
  destruct Hfrontier as (Hrow_bound & Hrow_att & Hcol_bound & Hcol_att).
  subst step.
  assert (Hrow_att' : exists row',
      BeforeCursor first_row row 1 row' /\
      row_minimum = Znth row' xs 0).
  { destruct (Z.eqb row first_row) eqn:Hrow_empty.
    - apply Z.eqb_eq in Hrow_empty.
      assert (Hrange : 0 <= row < smaller_length) by lia.
      destruct (Hxs_range row Hrange) as (_ & Hxs).
      lia.
    - exact Hrow_att. }
  destruct Hrow_att' as (row' & Hrow_before & Hrow_min).
  assert (Hcol_att' : exists column',
      BeforeCursor first_column column 1 column' /\
      column_maximum = Znth column' ys 0 /\
      LessPath xs ys first_row first_column 1 (row - 1) column').
  { destruct (Z.eqb column first_column) eqn:Hcol_empty.
    - apply Z.eqb_eq in Hcol_empty; contradiction.
    - exact Hcol_att. }
  destruct Hcol_att' as (column' & Hcol_before & Hcol_max & Hpath).
  Right.
  repeat apply _derivable1_andp_intros.
  all: try solve [apply dump_spatial_left; reflexivity].
  all: try solve [apply dump_spatial_left; lia].
  all: try solve [apply dump_spatial_left; assumption].
  - apply dump_spatial_left.
    unfold DirectedExtremum in PreH21.
    exact (proj2 PreH21).
  - apply dump_spatial_left.
    intros row0 Hbefore.
    unfold BeforeCursor in Hbefore, Hrow_before.
    destruct Hbefore as (Hbefore0 & Hbefore1).
    destruct (Z.lt_trichotomy row0 row) as [Hlt | [Heq | Hgt]].
    + apply Hrow_bound. unfold BeforeCursor. lia.
    + subst row0. lia.
    + lia.
  - apply dump_spatial_left.
    assert (Hrow_ne : Z.eqb (row + 1) first_row = false) by (apply Z.eqb_neq; lia).
    rewrite Hrow_ne.
    exists row'. split.
    + unfold BeforeCursor. unfold BeforeCursor in Hrow_before. lia.
    + exact Hrow_min.
  - apply dump_spatial_left.
    assert (Hcol_ne : Z.eqb column first_column = false) by (apply Z.eqb_neq; exact Hcol_not_first).
    rewrite Hcol_ne.
    exists column'. split; [| split].
    + exact Hcol_before.
    + exact Hcol_max.
    + replace (row + 1 - 1) with (row - 1 + 1) by lia.
      apply LessPathRow.
      * exact Hpath.
      * rewrite Hcol_max in Hcur_lt.
        replace (row - 1 + 1) with row by lia.
        exact Hcur_lt.
  - cancel.
Qed.

Lemma proof_of_scan_less_path_return_wit_1_split_goal_1 : scan_less_path_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst step.
  lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_1 : scan_less_path_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_2_split_goal_1 : scan_less_path_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst step.
  lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_2 : scan_less_path_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_3_split_goal_1 : scan_less_path_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst step.
  lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_3 : scan_less_path_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_4_split_goal_1 : scan_less_path_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst step.
  eapply no_less_path_blocked_column_reverse__scan_returns_blkwin_reverse
    with (x := xs) (y := ys) (limit := smaller_length)
      (first_row := first_row) (first_column := first_column)
      (last_row := last_row) (last_column := last_column)
      (row_cursor := row) (column_cursor := column) (blocked := column)
      (row_floor := row_minimum) (column_peak := column_maximum).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH20.
  - exact PreH36.
  - exact PreH35.
Qed.

Lemma proof_of_scan_less_path_return_wit_4 : scan_less_path_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_5_split_goal_1 : scan_less_path_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst step.
  eapply less_path_from_frontier_reverse__scan_returns_blkwin_reverse
    with (x := xs) (y := ys) (limit := smaller_length)
      (first_row := first_row) (first_column := first_column)
      (last_row := last_row) (last_column := last_column)
      (row_cursor := row) (column_cursor := column)
      (row_floor := row_minimum) (column_peak := column_maximum).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH34.
  - lia.
  - exact PreH20.
  - exact PreH36.
Qed.

Lemma proof_of_scan_less_path_return_wit_5 : scan_less_path_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_6_split_goal_1 : scan_less_path_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  subst step.
  eapply less_path_from_frontier_reverse__scan_returns_blkwin_reverse
    with (x := xs) (y := ys) (limit := smaller_length)
      (first_row := first_row) (first_column := first_column)
      (last_row := last_row) (last_column := last_column)
      (row_cursor := row) (column_cursor := column)
      (row_floor := row_minimum) (column_peak := column_maximum).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH34.
  - lia.
  - exact PreH20.
  - exact PreH36.
Qed.

Lemma proof_of_scan_less_path_return_wit_6 : scan_less_path_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_7_split_goal_1 : scan_less_path_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Hpath.
  subst step.
  assert (Hblock_le_last : column <= last_column) by lia.
  assert (Hblock_ge_first : first_column <= column) by lia.
  destruct PreH20 as [Hlast_bounds Hext].
  destruct PreH36 as [Hfloor_bound [Hattain [Hcol_bound Hpeak]]].
  assert (Hrow_nonempty : row <> first_row) by lia.
  assert (Hbefore_last : BeforeCursor first_row row 1 last_row).
  { unfold BeforeCursor; lia. }
  assert (Hfloor_last : row_minimum <= Znth last_row xs 0) by
    (apply Hfloor_bound; exact Hbefore_last).
  destruct (Z.eqb row first_row) eqn:Hrow_empty.
  - apply Z.eqb_eq in Hrow_empty; contradiction.
  - destruct Hattain as [attained_row [Hattained_before Hattained_eq]].
    assert (Hattained_bounds : 0 <= attained_row < smaller_length) by
      (unfold BeforeCursor in Hattained_before; lia).
    specialize (Hext attained_row Hattained_bounds) as Hext_attained.
    assert (Hlast_floor : Znth last_row xs 0 = row_minimum) by lia.
    assert (Hblocked : forall rr,
        first_row <= rr <= last_row ->
        Znth column ys 0 <= Znth rr xs 0).
    { intros rr Hrr.
      assert (Hrr_bounds : 0 <= rr < smaller_length) by lia.
      specialize (Hext rr Hrr_bounds) as Hext_rr.
      lia. }
    assert (Hno_aux : forall rr cc,
        LessPath xs ys first_row first_column 1 rr cc ->
        first_row <= rr /\
        first_column <= cc /\
        (rr <= last_row -> column <= cc -> False)).
    { intros rr cc Hsub.
      induction Hsub as
        [ Hstart | r c Hsub IH Hlt | r c Hsub IH Hlt ].
      - split; [lia |].
        split; [lia |].
        intros Hrle Hcle.
        assert (c_eq : column = first_column) by lia.
        subst column.
        assert (Horigin_bounds : first_row <= first_row <= last_row) by lia.
        specialize (Hblocked first_row Horigin_bounds).
        simpl in Hstart.
        lia.
      - destruct IH as [IHrow [IHcol IHbad]].
        split; [lia |].
        split; [lia |].
        intros Hrle Hcle.
        destruct (Z_lt_dec column c) as [Hbefore | Hnotbefore].
        + apply IHbad; lia.
        + assert (c_eq : column = c) by lia.
          subst column.
          assert (Hrow_bounds : first_row <= r + 1 <= last_row) by lia.
          specialize (Hblocked (r + 1) Hrow_bounds).
          simpl in Hlt.
          lia.
      - destruct IH as [IHrow [IHcol IHbad]].
        split; [lia |].
        split; [lia |].
        intros Hrle Hcle.
        destruct (Z_lt_dec column c) as [Hbefore | Hnotbefore].
        + apply IHbad; lia.
        + assert (c_eq : column = c + 1) by lia.
          subst column.
          specialize (Hblocked r (conj IHrow Hrle)).
          simpl in Hlt.
          lia. }
    destruct (Hno_aux last_row last_column Hpath) as
      [_ [_ Hbad]].
    apply Hbad; lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_7 : scan_less_path_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_8_split_goal_1 : scan_less_path_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  destruct PreH20 as [Hlast_bounds Hext].
  destruct PreH36 as [Hfloor_bound [Hattain [Hcol_bound Hpeak]]].
  assert (Hrow_nonempty : row <> first_row) by lia.
  assert (Hbefore_last : BeforeCursor first_row row 1 last_row).
  { unfold BeforeCursor; lia. }
  assert (Hfloor_last : row_minimum <= Znth last_row xs 0) by
    (apply Hfloor_bound; exact Hbefore_last).
  destruct (Z.eqb row first_row) eqn:Hrow_empty.
  - apply Z.eqb_eq in Hrow_empty; contradiction.
  - destruct Hattain as [attained_row [Hattained_before Hattained_eq]].
    assert (Hattained_bounds : 0 <= attained_row < smaller_length) by
      (unfold BeforeCursor in Hattained_before; lia).
    specialize (Hext attained_row Hattained_bounds) as Hext_attained.
    assert (Hlast_floor : Znth last_row xs 0 = row_minimum) by lia.
    destruct (Z.eqb column first_column) eqn:Hcol_empty.
    + apply Z.eqb_eq in Hcol_empty; contradiction.
    + destruct Hpeak as [peak [Hpeak_before [Hpeak_eq Hpeak_path]]].
      assert (Hpeak_le_last : peak <= last_column) by
        (unfold BeforeCursor in Hpeak_before; lia).
      assert (Hpeak_ge_first : first_column <= peak) by
        (unfold BeforeCursor in Hpeak_before; lia).
      replace (row - 1) with last_row in Hpeak_path by lia.
      assert (Hsucc : forall z : Z, Z.succ z = z + 1).
      { intro z; destruct z as [ | p | p ]; simpl; lia. }
      assert (Hofnat_nonneg : forall k : nat, 0 <= Z.of_nat k).
      { intro k; induction k as [ | k IHk ].
        - simpl; lia.
        - rewrite Nat2Z.inj_succ; rewrite Hsucc; lia. }
      assert (Hextend : forall n : nat,
          peak + Z.of_nat n <= last_column ->
          LessPath xs ys first_row first_column 1 last_row
            (peak + Z.of_nat n)).
      { intro n.
        induction n as [ | n IHn ].
        - intros Hbound.
          replace (peak + Z.of_nat 0) with peak by (simpl; lia).
          exact Hpeak_path.
        - intros Hbound.
          assert (Hprev_bound : peak + Z.of_nat n <= last_column).
          { rewrite Nat2Z.inj_succ in Hbound; rewrite Hsucc in Hbound; lia. }
          specialize (IHn Hprev_bound).
          rewrite Nat2Z.inj_succ.
          rewrite Hsucc.
          replace (peak + (Z.of_nat n + 1)) with
            (peak + Z.of_nat n + 1) by lia.
          constructor; [exact IHn |].
          assert (Hnext_before : BeforeCursor first_column column 1
              (peak + Z.of_nat n + 1)).
          { assert (Hn_nonneg : 0 <= Z.of_nat n) by (apply Hofnat_nonneg).
            unfold BeforeCursor; rewrite Nat2Z.inj_succ in Hbound;
            rewrite Hsucc in Hbound; lia. }
          specialize (Hcol_bound (peak + Z.of_nat n + 1) Hnext_before) as Hy.
          lia. }
      assert (Hnat : Z.of_nat (Z.to_nat (last_column - peak)) =
          last_column - peak) by
        (rewrite Z2Nat.id by lia; reflexivity).
      specialize (Hextend (Z.to_nat (last_column - peak))).
      rewrite Hnat in Hextend.
      replace (peak + (last_column - peak)) with last_column in Hextend by lia.
      apply Hextend; lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_8 : scan_less_path_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_9_split_goal_1 : scan_less_path_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  destruct PreH20 as [Hlast_bounds Hext].
  destruct PreH36 as [Hfloor_bound [Hattain [Hcol_bound Hpeak]]].
  assert (Hrow_nonempty : row <> first_row) by lia.
  assert (Hbefore_last : BeforeCursor first_row row 1 last_row).
  { unfold BeforeCursor; lia. }
  assert (Hfloor_last : row_minimum <= Znth last_row xs 0) by
    (apply Hfloor_bound; exact Hbefore_last).
  destruct (Z.eqb row first_row) eqn:Hrow_empty.
  - apply Z.eqb_eq in Hrow_empty; contradiction.
  - destruct Hattain as [attained_row [Hattained_before Hattained_eq]].
    assert (Hattained_bounds : 0 <= attained_row < smaller_length) by
      (unfold BeforeCursor in Hattained_before; lia).
    specialize (Hext attained_row Hattained_bounds) as Hext_attained.
    assert (Hlast_floor : Znth last_row xs 0 = row_minimum) by lia.
    destruct (Z.eqb column first_column) eqn:Hcol_empty.
    + apply Z.eqb_eq in Hcol_empty; contradiction.
    + destruct Hpeak as [peak [Hpeak_before [Hpeak_eq Hpeak_path]]].
      assert (Hpeak_le_last : peak <= last_column) by
        (unfold BeforeCursor in Hpeak_before; lia).
      assert (Hpeak_ge_first : first_column <= peak) by
        (unfold BeforeCursor in Hpeak_before; lia).
      replace (row - 1) with last_row in Hpeak_path by lia.
      assert (Hsucc : forall z : Z, Z.succ z = z + 1).
      { intro z; destruct z as [ | p | p ]; simpl; lia. }
      assert (Hofnat_nonneg : forall k : nat, 0 <= Z.of_nat k).
      { intro k; induction k as [ | k IHk ].
        - simpl; lia.
        - rewrite Nat2Z.inj_succ; rewrite Hsucc; lia. }
      assert (Hextend : forall n : nat,
          peak + Z.of_nat n <= last_column ->
          LessPath xs ys first_row first_column 1 last_row
            (peak + Z.of_nat n)).
      { intro n.
        induction n as [ | n IHn ].
        - intros Hbound.
          replace (peak + Z.of_nat 0) with peak by (simpl; lia).
          exact Hpeak_path.
        - intros Hbound.
          assert (Hprev_bound : peak + Z.of_nat n <= last_column).
          { rewrite Nat2Z.inj_succ in Hbound; rewrite Hsucc in Hbound; lia. }
          specialize (IHn Hprev_bound).
          rewrite Nat2Z.inj_succ.
          rewrite Hsucc.
          replace (peak + (Z.of_nat n + 1)) with
            (peak + Z.of_nat n + 1) by lia.
          constructor; [exact IHn |].
          assert (Hnext_before : BeforeCursor first_column column 1
              (peak + Z.of_nat n + 1)).
          { assert (Hn_nonneg : 0 <= Z.of_nat n) by (apply Hofnat_nonneg).
            unfold BeforeCursor; rewrite Nat2Z.inj_succ in Hbound;
            rewrite Hsucc in Hbound; lia. }
          specialize (Hcol_bound (peak + Z.of_nat n + 1) Hnext_before) as Hy.
          lia. }
      assert (Hnat : Z.of_nat (Z.to_nat (last_column - peak)) =
          last_column - peak) by
        (rewrite Z2Nat.id by lia; reflexivity).
      specialize (Hextend (Z.to_nat (last_column - peak))).
      rewrite Hnat in Hextend.
      replace (peak + (last_column - peak)) with last_column in Hextend by lia.
      apply Hextend; lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_9 : scan_less_path_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_scan_less_path_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_10_split_goal_1 : scan_less_path_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros Hpath.
  rewrite <- PreH25 in Hpath.
  destruct PreH39 as [Hrow_bound Hrest].
  destruct Hrest as [_ Hrest].
  destruct Hrest as [Hcol_bound _].
  assert (Hcol_advance :
    step * (column - first_column) = step * (last_column - first_column) + 1)
    by (rewrite PreH2; nia).
  assert (Hend_col : BeforeCursor first_column column step last_column) by
    (unfold BeforeCursor; lia).
  assert (Htarget_nonneg : 0 <= step * (row - first_row)) by
    (rewrite PreH25; lia).
  assert (Hend_row : step * (last_row - first_row) >= step * (row - first_row)) by
    (rewrite PreH25; lia).
  destruct (LessPath_first_row_before_cursor__scan_failure_after_floor
      xs ys first_row first_column step last_row last_column column row
      PreH17 Hpath Hend_col Htarget_nonneg Hend_row) as [column' [Hpath' Hbefore']].
  assert (Hcol' := Hcol_bound column' Hbefore').
  assert (Hvalue := LessPath_value__scan_failure_after_floor
      xs ys first_row first_column step row column' Hpath').
  lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_10 : scan_less_path_return_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_11_split_goal_1 : scan_less_path_return_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros Hpath.
  rewrite <- PreH25 in Hpath.
  destruct PreH39 as [Hrow_bound Hrest].
  destruct Hrest as [_ Hrest].
  destruct Hrest as [Hcol_bound _].
  assert (Hcol_advance :
    step * (column - first_column) = step * (last_column - first_column) + 1)
    by (rewrite PreH2; nia).
  assert (Hend_col : BeforeCursor first_column column step last_column) by
    (unfold BeforeCursor; lia).
  assert (Htarget_nonneg : 0 <= step * (row - first_row)) by
    (rewrite PreH25; lia).
  assert (Hend_row : step * (last_row - first_row) >= step * (row - first_row)) by
    (rewrite PreH25; lia).
  destruct (LessPath_first_row_before_cursor__scan_failure_after_floor
      xs ys first_row first_column step last_row last_column column row
      PreH17 Hpath Hend_col Htarget_nonneg Hend_row) as [column' [Hpath' Hbefore']].
  assert (Hcol' := Hcol_bound column' Hbefore').
  assert (Hvalue := LessPath_value__scan_failure_after_floor
      xs ys first_row first_column step row column' Hpath').
  lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_11 : scan_less_path_return_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_11_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_12_split_goal_1 : scan_less_path_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros Hpath.
  rewrite <- PreH26 in Hpath.
  destruct PreH40 as [Hrow_bound Hrest].
  destruct Hrest as [_ Hrest].
  destruct Hrest as [Hcol_bound _].
  destruct (Z.eq_dec column first_column) as [Hempty_column | Hnonempty_column].
  - subst column.
    assert (Hempty_row : row = first_row) by (apply PreH37; reflexivity).
    subst row.
    assert (Hstart := LessPath_start_ineq__scan_failure_after_floor
      xs ys first_row first_column step last_row last_column Hpath).
    lia.
  - assert (Htarget_row_nonneg : 0 <= step * (row - first_row)) by
      (rewrite PreH26; lia).
    assert (Htarget_column_nonneg : 0 <= step * (column - first_column)) by
      (rewrite PreH26; lia).
    assert (Hend_row : step * (last_row - first_row) >= step * (row - first_row)) by
      (rewrite PreH26; lia).
    assert (Hend_column : step * (last_column - first_column) >= step * (column - first_column)) by
      (rewrite PreH26; lia).
    destruct (LessPath_first_rectangle_crossing__scan_failure_after_floor
        xs ys first_row first_column step last_row last_column row column
        PreH18 Hpath Htarget_row_nonneg Htarget_column_nonneg (or_introl Hend_row))
      as [Hstart_eq | Hcross].
    + destruct Hstart_eq as [_ Hcolumn_eq]; contradiction.
    + destruct Hcross as [Hrow_cross | Hcolumn_cross].
      * destruct Hrow_cross as [column' [Hpath' [Hcolumn_nonneg Hcolumn_before]]].
        assert (Hcolumn_scanned : BeforeCursor first_column column step column') by
          (unfold BeforeCursor; split; assumption).
        destruct (Hcol_bound column' Hcolumn_scanned) as [_ Hcolumn_peak].
        assert (Hvalue := LessPath_value__scan_failure_after_floor
          xs ys first_row first_column step row column' Hpath').
        lia.
      * destruct Hcolumn_cross as [row' [Hpath' [Hrow_nonneg Hrow_before]]].
        assert (Hcursor_advance :
          step * ((row + step) - first_row) = step * (row - first_row) + 1)
          by nia.
        assert (Hrow_scanned : BeforeCursor first_row (row + step) step row') by
          (unfold BeforeCursor; split; [assumption | lia]).
        assert (Hrow_floor := Hrow_bound row' Hrow_scanned).
        assert (Hvalue := LessPath_value__scan_failure_after_floor
          xs ys first_row first_column step row' column Hpath').
        lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_12 : scan_less_path_return_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_12_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_13_split_goal_1 : scan_less_path_return_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros Hpath.
  rewrite <- PreH26 in Hpath.
  destruct PreH40 as [Hrow_bound Hrest].
  destruct Hrest as [_ Hrest].
  destruct Hrest as [Hcol_bound _].
  destruct (Z.eq_dec column first_column) as [Hempty_column | Hnonempty_column].
  - subst column.
    assert (Hempty_row : row = first_row) by (apply PreH37; reflexivity).
    subst row.
    assert (Hstart := LessPath_start_ineq__scan_failure_after_floor
      xs ys first_row first_column step last_row last_column Hpath).
    lia.
  - assert (Htarget_row_nonneg : 0 <= step * (row - first_row)) by
      (rewrite PreH26; lia).
    assert (Htarget_column_nonneg : 0 <= step * (column - first_column)) by
      (rewrite PreH26; lia).
    assert (Hend_row : step * (last_row - first_row) >= step * (row - first_row)) by
      (rewrite PreH26; lia).
    assert (Hend_column : step * (last_column - first_column) >= step * (column - first_column)) by
      (rewrite PreH26; lia).
    destruct (LessPath_first_rectangle_crossing__scan_failure_after_floor
        xs ys first_row first_column step last_row last_column row column
        PreH18 Hpath Htarget_row_nonneg Htarget_column_nonneg (or_introl Hend_row))
      as [Hstart_eq | Hcross].
    + destruct Hstart_eq as [_ Hcolumn_eq]; contradiction.
    + destruct Hcross as [Hrow_cross | Hcolumn_cross].
      * destruct Hrow_cross as [column' [Hpath' [Hcolumn_nonneg Hcolumn_before]]].
        assert (Hcolumn_scanned : BeforeCursor first_column column step column') by
          (unfold BeforeCursor; split; assumption).
        destruct (Hcol_bound column' Hcolumn_scanned) as [_ Hcolumn_peak].
        assert (Hvalue := LessPath_value__scan_failure_after_floor
          xs ys first_row first_column step row column' Hpath').
        lia.
      * destruct Hcolumn_cross as [row' [Hpath' [Hrow_nonneg Hrow_before]]].
        assert (Hcursor_advance :
          step * ((row + step) - first_row) = step * (row - first_row) + 1)
          by nia.
        assert (Hrow_scanned : BeforeCursor first_row (row + step) step row') by
          (unfold BeforeCursor; split; [assumption | lia]).
        assert (Hrow_floor := Hrow_bound row' Hrow_scanned).
        assert (Hvalue := LessPath_value__scan_failure_after_floor
          xs ys first_row first_column step row' column Hpath').
        lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_13 : scan_less_path_return_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_13_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_14_split_goal_1 : scan_less_path_return_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  intro path.
  subst row.
  exact (LessPath_reverse_failed_origin__scan_failure_before_floor_reverse
    xs ys first_row first_column last_row last_column
    column row_minimum column_maximum PreH29 PreH1 PreH2 PreH36 PreH37 path).
Qed.

Lemma proof_of_scan_less_path_return_wit_14 : scan_less_path_return_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_14_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_15_split_goal_1 : scan_less_path_return_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  intro path.
  subst row.
  assert (column_below_origin : column < first_column) by lia.
  exact (LessPath_reverse_scanned_origin__scan_failure_before_floor_reverse
    xs ys first_row first_column last_row last_column
    column row_minimum column_maximum column_below_origin PreH1 PreH37 path).
Qed.

Lemma proof_of_scan_less_path_return_wit_15 : scan_less_path_return_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_15_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_16_split_goal_1 : scan_less_path_return_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  intro path.
  destruct (Z.eq_dec row first_row) as [failure_at_origin | failure_below_origin].
  - subst row.
    assert (column_below_origin : column < first_column) by lia.
    exact (LessPath_reverse_scanned_origin__scan_failure_before_floor_reverse
      xs ys first_row first_column last_row last_column
      column row_minimum column_maximum column_below_origin PreH1 PreH37 path).
  - assert (row_below_origin : row < first_row) by lia.
    assert (column_below_origin : column < first_column) by lia.
    assert (target_row_reaches_failure : last_row <= row) by lia.
    destruct (LessPath_reverse_safe_prefix__scan_failure_before_floor_reverse
      xs ys first_row first_column row column row_minimum column_maximum
      row_below_origin column_below_origin PreH1 PreH36 PreH37
      last_row last_column path) as
      [failure_below_target [target_le_origin [failure_column_below_target target_column_le_origin]]].
    lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_16 : scan_less_path_return_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_16_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_17_split_goal_1 : scan_less_path_return_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst step.
  intro path.
  destruct (Z.eq_dec row first_row) as [failure_at_origin | failure_below_origin].
  - subst row.
    assert (column_below_origin : column < first_column) by lia.
    exact (LessPath_reverse_scanned_origin__scan_failure_before_floor_reverse
      xs ys first_row first_column last_row last_column
      column row_minimum column_maximum column_below_origin PreH1 PreH37 path).
  - assert (row_below_origin : row < first_row) by lia.
    assert (target_row_reaches_failure : last_row <= row) by lia.
    assert (failure_row_le_origin : row <= first_row) by lia.
    destruct (LessPath_reverse_row_visit_column_lower__scan_failure_before_floor_reverse
      xs ys first_row first_column last_row last_column path
      row target_row_reaches_failure failure_row_le_origin) as
      [visited_column [target_column_le_visited [visited_le_origin visited_path]]].
    assert (column_below_visited : column < visited_column) by lia.
    destruct PreH37 as [_ [_ [scanned_columns _]]].
    assert (visited_column_is_scanned :
      BeforeCursor first_column column (-1) visited_column)
      by (unfold BeforeCursor; lia).
    specialize (scanned_columns visited_column visited_column_is_scanned) as [_ visited_column_le_peak].
    pose proof (LessPath_end_value__scan_failure_before_floor_reverse
      xs ys first_row first_column (-1) row visited_column visited_path) as visited_value.
    lia.
Qed.

Lemma proof_of_scan_less_path_return_wit_17 : scan_less_path_return_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_17_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_18_split_goal_1 : scan_less_path_return_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro path.
  subst row.
  unfold AlignmentFrontier in PreH37.
  destruct PreH37 as (scanned_rows_before & _ & scanned_columns_before & _).
  assert (scanned_rows_plain : forall row_index, first_row <= row_index -> row_index < first_row ->
      row_minimum <= Znth row_index xs 0).
  { intros row_index lower_bound upper_bound. lia. }
  assert (scanned_columns_plain : forall column_index, first_column <= column_index -> column_index < column ->
      Znth column_index ys 0 <= column_maximum).
  { intros column_index lower_bound upper_bound.
    assert (before_cursor : BeforeCursor first_column column step column_index).
    { unfold BeforeCursor. rewrite PreH26. lia. }
    specialize (scanned_columns_before column_index before_cursor).
    lia. }
  assert (first_row_le_last : first_row <= last_row).
  { rewrite PreH26 in PreH19. lia. }
  assert (current_row_floor : row_minimum <= Znth first_row xs 0) by lia.
  assert (current_row_peak : column_maximum <= Znth first_row xs 0) by lia.
  exact (LessPath_no_rectangle_forward__scan_failure_before_floor_forward xs ys
    first_row first_column first_row column row_minimum column_maximum
    last_row last_column path ltac:(lia) PreH29 current_row_floor current_row_peak
    scanned_rows_plain scanned_columns_plain PreH36 (or_introl first_row_le_last)).
Qed.

Lemma proof_of_scan_less_path_return_wit_18 : scan_less_path_return_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_18_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_19_split_goal_1 : scan_less_path_return_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro path.
  subst row.
  unfold AlignmentFrontier in PreH37.
  destruct PreH37 as (_ & _ & scanned_columns_before & _).
  assert (scanned_columns_plain : forall column_index, first_column <= column_index -> column_index < column ->
      Znth column_index ys 0 <= column_maximum).
  { intros column_index lower_bound upper_bound.
    assert (before_cursor : BeforeCursor first_column column step column_index).
    { unfold BeforeCursor. rewrite PreH26. lia. }
    specialize (scanned_columns_before column_index before_cursor).
    lia. }
  assert (first_row_le_last : first_row <= last_row).
  { rewrite PreH26 in PreH19. lia. }
  assert (last_column_lt_cursor : last_column < column).
  { rewrite PreH26 in PreH36. lia. }
  assert (current_row_peak : column_maximum <= Znth first_row xs 0) by lia.
  exact (LessPath_no_row_before_cursor__scan_failure_before_floor_forward xs ys
    first_row first_column first_row column last_column column_maximum
    last_row last_column path ltac:(lia) last_column_lt_cursor
    ltac:(lia) first_row_le_last current_row_peak scanned_columns_plain).
Qed.

Lemma proof_of_scan_less_path_return_wit_19 : scan_less_path_return_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_19_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_20_split_goal_1 : scan_less_path_return_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro path.
  unfold AlignmentFrontier in PreH37.
  destruct PreH37 as (scanned_rows_before & _ & scanned_columns_before & _).
  assert (scanned_rows_plain : forall row_index, first_row <= row_index -> row_index < row ->
      row_minimum <= Znth row_index xs 0).
  { intros row_index lower_bound upper_bound.
    assert (before_cursor : BeforeCursor first_row row step row_index).
    { unfold BeforeCursor. rewrite PreH26. lia. }
    exact (scanned_rows_before row_index before_cursor). }
  assert (scanned_columns_plain : forall column_index, first_column <= column_index -> column_index < column ->
      Znth column_index ys 0 <= column_maximum).
  { intros column_index lower_bound upper_bound.
    assert (before_cursor : BeforeCursor first_column column step column_index).
    { unfold BeforeCursor. rewrite PreH26. lia. }
    specialize (scanned_columns_before column_index before_cursor).
    lia. }
  assert (row_le_last : row <= last_row).
  { rewrite PreH26 in PreH3. lia. }
  assert (current_row_floor : row_minimum <= Znth row xs 0) by lia.
  assert (current_row_peak : column_maximum <= Znth row xs 0) by lia.
  exact (LessPath_no_rectangle_forward__scan_failure_before_floor_forward xs ys
    first_row first_column row column row_minimum column_maximum
    last_row last_column path PreH27 PreH29 current_row_floor current_row_peak
    scanned_rows_plain scanned_columns_plain PreH36 (or_introl row_le_last)).
Qed.

Lemma proof_of_scan_less_path_return_wit_20 : scan_less_path_return_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_20_split_goal_1.
Qed.

Lemma proof_of_scan_less_path_return_wit_21_split_goal_1 : scan_less_path_return_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro path.
  unfold AlignmentFrontier in PreH37.
  destruct PreH37 as (_ & _ & scanned_columns_before & _).
  assert (scanned_columns_plain : forall column_index, first_column <= column_index -> column_index < column ->
      Znth column_index ys 0 <= column_maximum).
  { intros column_index lower_bound upper_bound.
    assert (before_cursor : BeforeCursor first_column column step column_index).
    { unfold BeforeCursor. rewrite PreH26. lia. }
    specialize (scanned_columns_before column_index before_cursor).
    lia. }
  assert (row_le_last : row <= last_row).
  { rewrite PreH26 in PreH3. lia. }
  assert (last_column_lt_cursor : last_column < column).
  { rewrite PreH26 in PreH36. lia. }
  assert (current_row_peak : column_maximum <= Znth row xs 0) by lia.
  exact (LessPath_no_row_before_cursor__scan_failure_before_floor_forward xs ys
    first_row first_column row column last_column column_maximum
    last_row last_column path PreH27 last_column_lt_cursor
    ltac:(lia) row_le_last current_row_peak scanned_columns_plain).
Qed.

Lemma proof_of_scan_less_path_return_wit_21 : scan_less_path_return_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_scan_less_path_return_wit_21_split_goal_1.
Qed.

Lemma proof_of_ordered_expansion_exists_return_wit_1_split_goal_1 : ordered_expansion_exists_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro full_path.
  apply PreH2.
  eapply LessPath_full_reverse_tail__anchor_reroute.
  - exact full_path.
  - destruct PreH11 as [[Hmin0 HminLt] HminBound].
    lia.
  - destruct PreH8 as [[Hmax0 HmaxLt] HmaxBound].
    lia.
  - intros row_index Hbounds.
    eapply DirectedExtremum_min__anchor_reroute.
    + exact PreH11.
    + lia.
  - intros column_index Hbounds.
    eapply DirectedExtremum_max__anchor_reroute.
    + exact PreH8.
    + lia.
Qed.

Lemma proof_of_ordered_expansion_exists_return_wit_1 : ordered_expansion_exists_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ordered_expansion_exists_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_ordered_expansion_exists_return_wit_2_split_goal_1 : ordered_expansion_exists_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (LessPath_reverse__anchor_reroute xs ys
    (smaller_length - 1) (larger_length - 1) (-1)
    retval retval_2 PreH2) as tail.
  replace (- (-1)) with 1 in tail by lia.
  eapply LessPath_concat__anchor_reroute.
  - exact PreH5.
  - exact tail.
Qed.

Lemma proof_of_ordered_expansion_exists_return_wit_2 : ordered_expansion_exists_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ordered_expansion_exists_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_ordered_expansion_exists_return_wit_3_split_goal_1 : ordered_expansion_exists_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro full_path.
  apply PreH3.
  eapply LessPath_full_forward_prefix__anchor_reroute.
  - exact full_path.
  - destruct PreH9 as [[Hmin0 HminLt] HminBound].
    lia.
  - destruct PreH6 as [[Hmax0 HmaxLt] HmaxBound].
    lia.
  - intros row_index Hbounds.
    eapply DirectedExtremum_min__anchor_reroute.
    + exact PreH9.
    + lia.
  - intros column_index Hbounds.
    eapply DirectedExtremum_max__anchor_reroute.
    + exact PreH6.
    + lia.
Qed.

Lemma proof_of_ordered_expansion_exists_return_wit_3 : ordered_expansion_exists_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ordered_expansion_exists_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_1 : ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_2 : ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_ordered_expansion_exists_partial_solve_wit_4_pure : ordered_expansion_exists_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_ordered_expansion_exists_partial_solve_wit_4_pure_split_goal_2.


Qed.

Lemma proof_of_expansion_exists_return_wit_1_split_goal_1 : expansion_exists_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros Hpath.
  unfold ConstantSignExpansion in Hpath.
  destruct Hpath as [Hpath | Hpath].
  - induction Hpath as [Hstart | row column Hpath IH Hstep | row column Hpath IH Hstep].
    + lia.
    + exact IH.
    + exact IH.
  - induction Hpath as [Hstart | row column Hpath IH Hstep | row column Hpath IH Hstep].
    + lia.
    + exact IH.
    + exact IH.
Qed.

Lemma proof_of_expansion_exists_return_wit_1 : expansion_exists_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_expansion_exists_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_expansion_exists_return_wit_2 : expansion_exists_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength right right_length ys).
  prop_apply_p (IntArray.full_Zlength left left_length xs).
  Intros_p Hlen_ys.
  Intros_p Hlen_xs.
  apply derivable1s_andp_intros.
  - dump_pre_spatial. lia.
  - apply derivable1s_andp_intros.
    + dump_pre_spatial.
      intro Hsign.
      unfold ConstantSignExpansion in Hsign.
      destruct Hsign as [Hbad | Hbad].
      * induction Hbad as [Hstart | row column Hbad IH Hstep | row column Hbad IH Hstep].
        -- lia.
        -- exact IH.
        -- exact IH.
      * apply PreH2.
        rewrite <- Hlen_ys, <- Hlen_xs.
        exact Hbad.
    + cancel (IntArray.full left left_length xs); cancel (IntArray.full right right_length ys).
Qed.

Lemma proof_of_expansion_exists_return_wit_3 : expansion_exists_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength right right_length ys).
  prop_apply_p (IntArray.full_Zlength left left_length xs).
  Intros_p Hlen_ys.
  Intros_p Hlen_xs.
  apply derivable1s_andp_intros.
  - dump_pre_spatial. lia.
  - apply derivable1s_andp_intros.
    + dump_pre_spatial.
      unfold ConstantSignExpansion.
      right.
      rewrite <- Hlen_ys, <- Hlen_xs in PreH2.
      exact PreH2.
    + cancel (IntArray.full left left_length xs); cancel (IntArray.full right right_length ys).
Qed.

Lemma proof_of_expansion_exists_return_wit_4 : expansion_exists_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength left left_length xs).
  prop_apply_p (IntArray.full_Zlength right right_length ys).
  Intros_p Hlen_xs.
  Intros_p Hlen_ys.
  apply derivable1s_andp_intros.
  - dump_pre_spatial. lia.
  - apply derivable1s_andp_intros.
    + dump_pre_spatial.
      intro Hsign.
      unfold ConstantSignExpansion in Hsign.
      destruct Hsign as [Hbad | Hbad].
      * apply PreH2.
        rewrite <- Hlen_xs, <- Hlen_ys.
        exact Hbad.
      * induction Hbad as [Hstart | row column Hbad IH Hstep | row column Hbad IH Hstep].
        -- lia.
        -- exact IH.
        -- exact IH.
    + cancel (IntArray.full left left_length xs); cancel (IntArray.full right right_length ys).
Qed.

Lemma proof_of_expansion_exists_return_wit_5 : expansion_exists_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength left left_length xs).
  prop_apply_p (IntArray.full_Zlength right right_length ys).
  Intros_p Hlen_xs.
  Intros_p Hlen_ys.
  apply derivable1s_andp_intros.
  - dump_pre_spatial. lia.
  - apply derivable1s_andp_intros.
    + dump_pre_spatial.
      unfold ConstantSignExpansion.
      left.
      rewrite <- Hlen_xs, <- Hlen_ys in PreH2.
      exact PreH2.
    + cancel (IntArray.full left left_length xs); cancel (IntArray.full right right_length ys).
Qed.

