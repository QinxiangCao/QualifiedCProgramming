From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.

Local Open Scope Z_scope.

(* A nonempty alignment starts at (origin_row, origin_column), then advances
   one index at a time in direction step. Every visited pair satisfies x < y. *)
Inductive LessPath (x y : list Z) (origin_row origin_column step : Z) : Z -> Z -> Prop :=
| LessPathStart :
    Znth origin_row x 0 < Znth origin_column y 0 ->
    LessPath x y origin_row origin_column step origin_row origin_column
| LessPathRow : forall row column,
    LessPath x y origin_row origin_column step row column ->
    Znth (row + step) x 0 < Znth column y 0 ->
    LessPath x y origin_row origin_column step (row + step) column
| LessPathColumn : forall row column,
    LessPath x y origin_row origin_column step row column ->
    Znth row x 0 < Znth (column + step) y 0 ->
    LessPath x y origin_row origin_column step row (column + step).

(* The unit-step alignment represents positive repetitions. A diagonal
   advance can be made axial: if x_i < y_j and x_(i+1) < y_(j+1), at least
   one intermediate pair satisfies the same strict inequality. An alignment
   has at most length(x)+length(y)-1 pairs and can repeat its final pair to
   length 10^100. The disjunction selects the common sign. *)
Definition ConstantSignExpansion (x y : list Z) : Prop :=
  LessPath x y 0 0 1 (Zlength x - 1) (Zlength y - 1) \/
  LessPath y x 0 0 1 (Zlength y - 1) (Zlength x - 1).

Definition DirectedExtremum (values : list Z) (limit direction selected : Z) : Prop :=
  0 <= selected < limit /\
  forall index, 0 <= index < limit ->
    direction * Znth index values 0 <= direction * Znth selected values 0.

Definition BeforeCursor (origin cursor step index : Z) : Prop :=
  0 <= step * (index - origin) < step * (cursor - origin).

(* The row floor and column peak are attained extrema of visited prefixes,
   with sentinel values only for an empty prefix. Each inspected column
   must be traversable at a minimum row. A peak column can be reached on
   the immediately preceding row, even if the physical cursor is farther. *)
Definition AlignmentFrontier (x y : list Z)
    (first_row first_column row_cursor column_cursor step row_floor column_peak : Z) : Prop :=
  (forall row, BeforeCursor first_row row_cursor step row -> row_floor <= Znth row x 0) /\
  (if Z.eqb row_cursor first_row
   then row_floor = 1000000000
   else exists row, BeforeCursor first_row row_cursor step row /\ row_floor = Znth row x 0) /\
  (forall column, BeforeCursor first_column column_cursor step column ->
    row_floor < Znth column y 0 <= column_peak) /\
  (if Z.eqb column_cursor first_column
   then column_peak = -1
   else exists column,
      BeforeCursor first_column column_cursor step column /\
      column_peak = Znth column y 0 /\
      LessPath x y first_row first_column step (row_cursor - step) column).



From Stdlib Require Import Lia.
From Stdlib Require Import Lia NArith.
Lemma LessPath_at__anchor_reroute :
  forall x y origin_row origin_column step row column,
    LessPath x y origin_row origin_column step row column ->
    Znth row x 0 < Znth column y 0.
Proof.
  intros x y origin_row origin_column step row column path.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - exact start.
  - exact step_sign.
  - exact step_sign.
Qed.
Lemma LessPath_concat__anchor_reroute :
  forall x y origin_row origin_column step middle_row middle_column end_row end_column,
    LessPath x y origin_row origin_column step middle_row middle_column ->
    LessPath x y middle_row middle_column step end_row end_column ->
    LessPath x y origin_row origin_column step end_row end_column.
Proof.
  intros x y origin_row origin_column step middle_row middle_column end_row end_column
    first second.
  induction second as [start | row column second IH step_sign | row column second IH step_sign].
  - exact first.
  - eapply LessPathRow; eauto.
  - eapply LessPathColumn; eauto.
Qed.
Lemma LessPath_pos_bounds__anchor_reroute :
  forall x y origin_row origin_column row column,
    LessPath x y origin_row origin_column 1 row column ->
    origin_row <= row /\ origin_column <= column.
Proof.
  intros x y origin_row origin_column row column path.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - lia.
  - destruct IH as [Hrow Hcolumn]; lia.
  - destruct IH as [Hrow Hcolumn]; lia.
Qed.
Lemma DirectedExtremum_min__anchor_reroute :
  forall values limit selected index,
    DirectedExtremum values limit (-1) selected ->
    0 <= index < limit ->
    Znth selected values 0 <= Znth index values 0.
Proof.
  intros values limit selected index extremum Hbounds.
  unfold DirectedExtremum in extremum.
  destruct extremum as [[Hselected0 HselectedLt] Hb].
  specialize (Hb index Hbounds).
  lia.
Qed.
Lemma DirectedExtremum_max__anchor_reroute :
  forall values limit selected index,
    DirectedExtremum values limit 1 selected ->
    0 <= index < limit ->
    Znth index values 0 <= Znth selected values 0.
Proof.
  intros values limit selected index extremum Hbounds.
  unfold DirectedExtremum in extremum.
  destruct extremum as [[Hselected0 HselectedLt] Hb].
  specialize (Hb index Hbounds).
  lia.
Qed.
Lemma LessPath_column_sign_at_min__anchor_reroute :
  forall x y row column min_row selected_column,
    LessPath x y 0 0 1 row column ->
    0 <= selected_column <= column ->
    (forall row_index, 0 <= row_index <= row ->
      Znth min_row x 0 <= Znth row_index x 0) ->
    Znth min_row x 0 < Znth selected_column y 0.
Proof.
  intros x y row column min_row selected_column path Hcolumn Hmin.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - specialize (Hmin 0 ltac:(lia)).
    assert (Hsel : selected_column = 0) by lia.
    subst selected_column.
    lia.
  - apply IH; try lia.
    intros row_index Hbounds.
    apply Hmin; lia.
  - destruct (Z_le_gt_dec selected_column column) as [Hle | Hgt].
    + apply IH; try lia.
      intros row_index Hbounds.
      apply Hmin; lia.
    + assert (Hsel : selected_column = column + 1) by lia.
      subst selected_column.
      pose proof (LessPath_pos_bounds__anchor_reroute x y 0 0 row column path) as Hbounds.
      destruct Hbounds as [Hrow0 Hcolumn0].
      specialize (Hmin row ltac:(lia)).
      lia.
Qed.
Lemma LessPath_row_sign_at_max__anchor_reroute :
  forall x y row column selected_row max_column,
    LessPath x y 0 0 1 row column ->
    0 <= selected_row <= row ->
    (forall column_index, 0 <= column_index <= column ->
      Znth column_index y 0 <= Znth max_column y 0) ->
    Znth selected_row x 0 < Znth max_column y 0.
Proof.
  intros x y row column selected_row max_column path Hrow Hmax.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - specialize (Hmax 0 ltac:(lia)).
    assert (Hsel : selected_row = 0) by lia.
    subst selected_row.
    lia.
  - destruct (Z_le_gt_dec selected_row row) as [Hle | Hgt].
    + apply IH; try lia.
      intros column_index Hbounds.
      apply Hmax; lia.
    + assert (Hsel : selected_row = row + 1) by lia.
      subst selected_row.
      pose proof (LessPath_pos_bounds__anchor_reroute x y 0 0 row column path) as Hbounds.
      destruct Hbounds as [Hrow0 Hcolumn0].
      specialize (Hmax column ltac:(lia)).
      lia.
  - apply IH; try lia.
    intros column_index Hbounds.
    apply Hmax; lia.
Qed.
Lemma LessPath_row_projection__anchor_reroute :
  forall x y origin_row origin_column row column target_row,
    LessPath x y origin_row origin_column 1 row column ->
    origin_row <= target_row <= row ->
    exists selected_column,
      LessPath x y origin_row origin_column 1 target_row selected_column /\
      LessPath x y target_row selected_column 1 row column /\
      origin_column <= selected_column <= column.
Proof.
  intros x y origin_row origin_column row column target_row path Htarget.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - assert (Htarget_row : target_row = origin_row) by lia.
    subst target_row.
    exists origin_column.
    split; [apply LessPathStart; exact start |].
    split; [apply LessPathStart; exact start | lia].
  - destruct (Z_le_gt_dec target_row row) as [Hle | Hgt].
    + destruct (IH ltac:(lia)) as [selected_column [prefix [suffix Hbounds]]].
      exists selected_column.
      split; [exact prefix |].
      split.
      * assert (step : LessPath x y row column 1 (row + 1) column).
        { eapply LessPathRow.
          - apply LessPathStart.
            eapply LessPath_at__anchor_reroute; exact path.
          - exact step_sign. }
        eapply LessPath_concat__anchor_reroute; eauto.
      * lia.
    + assert (Htarget_row : target_row = row + 1) by lia.
      subst target_row.
      exists column.
      pose proof (LessPath_pos_bounds__anchor_reroute x y origin_row origin_column row column path) as Hbounds.
      destruct Hbounds as [Hrow_bound Hcolumn_bound].
      split; [eapply LessPathRow; eauto |].
      split; [apply LessPathStart; exact step_sign | lia].
  - destruct (IH ltac:(lia)) as [selected_column [prefix [suffix Hbounds]]].
    exists selected_column.
    split; [exact prefix |].
    split.
    + assert (step : LessPath x y row column 1 row (column + 1)).
      { eapply LessPathColumn.
        - apply LessPathStart.
          eapply LessPath_at__anchor_reroute; exact path.
        - exact step_sign. }
      eapply LessPath_concat__anchor_reroute; eauto.
    + lia.
Qed.
Lemma LessPath_column_projection__anchor_reroute :
  forall x y origin_row origin_column row column target_column,
    LessPath x y origin_row origin_column 1 row column ->
    origin_column <= target_column <= column ->
    exists selected_row,
      LessPath x y origin_row origin_column 1 selected_row target_column /\
      LessPath x y selected_row target_column 1 row column /\
      origin_row <= selected_row <= row.
Proof.
  intros x y origin_row origin_column row column target_column path Htarget.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - assert (Htarget_column : target_column = origin_column) by lia.
    subst target_column.
    exists origin_row.
    split; [apply LessPathStart; exact start |].
    split; [apply LessPathStart; exact start | lia].
  - destruct (IH ltac:(lia)) as [selected_row [prefix [suffix Hbounds]]].
    exists selected_row.
    split; [exact prefix |].
    split.
    + assert (step : LessPath x y row column 1 (row + 1) column).
      { eapply LessPathRow.
        - apply LessPathStart.
          eapply LessPath_at__anchor_reroute; exact path.
        - exact step_sign. }
      eapply LessPath_concat__anchor_reroute; eauto.
    + lia.
  - destruct (Z_le_gt_dec target_column column) as [Hle | Hgt].
    + destruct (IH ltac:(lia)) as [selected_row [prefix [suffix Hbounds]]].
      exists selected_row.
      split; [exact prefix |].
      split.
      * assert (step : LessPath x y row column 1 row (column + 1)).
        { eapply LessPathColumn.
          - apply LessPathStart.
            eapply LessPath_at__anchor_reroute; exact path.
          - exact step_sign. }
        eapply LessPath_concat__anchor_reroute; eauto.
      * lia.
    + assert (Htarget_column : target_column = column + 1) by lia.
      subst target_column.
      exists row.
      pose proof (LessPath_pos_bounds__anchor_reroute x y origin_row origin_column row column path) as Hbounds.
      destruct Hbounds as [Hrow_bound Hcolumn_bound].
      split; [eapply LessPathColumn; eauto |].
      split; [apply LessPathStart; exact step_sign | lia].
Qed.
Lemma LessPath_axis_column_minus__anchor_reroute :
  forall x y row start_column end_column,
    0 <= end_column <= start_column ->
    (forall column, end_column <= column <= start_column ->
      Znth row x 0 < Znth column y 0) ->
    LessPath x y row start_column (-1) row end_column.
Proof.
  intros x y row start_column end_column Hrange Hsign.
  assert (main : forall steps column,
    start_column - column = Z.of_nat steps ->
    0 <= column <= start_column ->
    (forall column_index, column <= column_index <= start_column ->
      Znth row x 0 < Znth column_index y 0) ->
    LessPath x y row start_column (-1) row column).
  { induction steps as [|steps IH].
    - intros column Hdistance Hcolumn Hlocal.
      assert (Heq : column = start_column) by (simpl in Hdistance; lia).
      subst column.
      apply LessPathStart.
      apply Hlocal; lia.
    - intros column Hdistance Hcolumn Hlocal.
      assert (Hnonneg_steps : 0 <= Z.of_nat steps) by lia.
      assert (Hcolumn_lt : column < start_column) by (simpl in Hdistance; lia).
      assert (Hdistance_next : start_column - (column + 1) = Z.of_nat steps) by
        (simpl in Hdistance; lia).
      assert (Hrange_next : 0 <= column + 1 <= start_column) by lia.
      assert (Hlocal_next : forall column_index,
        column + 1 <= column_index <= start_column ->
        Znth row x 0 < Znth column_index y 0) by
        (intros column_index Hbounds; apply Hlocal; lia).
      assert (Hpath_next := IH (column + 1) Hdistance_next Hrange_next Hlocal_next).
      assert (Hstep : LessPath x y row start_column (-1)
        row ((column + 1) + (-1))).
      { eapply LessPathColumn.
        - exact Hpath_next.
        - replace ((column + 1) + (-1)) with column by lia.
          apply Hlocal; lia. }
      assert (Heq : (column + 1) + (-1) = column) by lia.
      rewrite Heq in Hstep.
      exact Hstep. }
  apply main with (steps := Z.to_nat (start_column - end_column)).
  - rewrite Z2Nat.id; lia.
  - exact Hrange.
  - exact Hsign.
Qed.
Lemma LessPath_axis_row_minus__anchor_reroute :
  forall x y column start_row end_row,
    0 <= end_row <= start_row ->
    (forall row, end_row <= row <= start_row ->
      Znth row x 0 < Znth column y 0) ->
    LessPath x y start_row column (-1) end_row column.
Proof.
  intros x y column start_row end_row Hrange Hsign.
  assert (main : forall steps row,
    start_row - row = Z.of_nat steps ->
    0 <= row <= start_row ->
    (forall row_index, row <= row_index <= start_row ->
      Znth row_index x 0 < Znth column y 0) ->
    LessPath x y start_row column (-1) row column).
  { induction steps as [|steps IH].
    - intros row Hdistance Hrow Hlocal.
      assert (Heq : row = start_row) by (simpl in Hdistance; lia).
      subst row.
      apply LessPathStart.
      apply Hlocal; lia.
    - intros row Hdistance Hrow Hlocal.
      assert (Hnonneg_steps : 0 <= Z.of_nat steps) by lia.
      assert (Hrow_lt : row < start_row) by (simpl in Hdistance; lia).
      assert (Hdistance_next : start_row - (row + 1) = Z.of_nat steps) by
        (simpl in Hdistance; lia).
      assert (Hrange_next : 0 <= row + 1 <= start_row) by lia.
      assert (Hlocal_next : forall row_index,
        row + 1 <= row_index <= start_row ->
        Znth row_index x 0 < Znth column y 0) by
        (intros row_index Hbounds; apply Hlocal; lia).
      assert (Hpath_next := IH (row + 1) Hdistance_next Hrange_next Hlocal_next).
      assert (Hstep : LessPath x y start_row column (-1)
        ((row + 1) + (-1)) column).
      { eapply LessPathRow.
        - exact Hpath_next.
        - replace ((row + 1) + (-1)) with row by lia.
          apply Hlocal; lia. }
      assert (Heq : (row + 1) + (-1) = row) by lia.
      rewrite Heq in Hstep.
      exact Hstep. }
  apply main with (steps := Z.to_nat (start_row - end_row)).
  - rewrite Z2Nat.id; lia.
  - exact Hrange.
  - exact Hsign.
Qed.
Lemma LessPath_axis_column_plus__anchor_reroute :
  forall x y row start_column end_column,
    0 <= start_column <= end_column ->
    (forall column, start_column <= column <= end_column ->
      Znth row x 0 < Znth column y 0) ->
    LessPath x y row start_column 1 row end_column.
Proof.
  intros x y row start_column end_column Hrange Hsign.
  assert (main : forall steps column,
    column - start_column = Z.of_nat steps ->
    0 <= start_column <= column ->
    (forall column_index, start_column <= column_index <= column ->
      Znth row x 0 < Znth column_index y 0) ->
    LessPath x y row start_column 1 row column).
  { induction steps as [|steps IH].
    - intros column Hdistance Hcolumn Hlocal.
      assert (Heq : column = start_column) by (simpl in Hdistance; lia).
      subst column.
      apply LessPathStart.
      apply Hlocal; lia.
    - intros column Hdistance Hcolumn Hlocal.
      assert (Hnonneg_steps : 0 <= Z.of_nat steps) by lia.
      assert (Hcolumn_lt : start_column < column) by (simpl in Hdistance; lia).
      assert (Hdistance_prev : column - 1 - start_column = Z.of_nat steps) by
        (simpl in Hdistance; lia).
      assert (Hrange_prev : 0 <= start_column <= column - 1) by lia.
      assert (Hlocal_prev : forall column_index,
        start_column <= column_index <= column - 1 ->
        Znth row x 0 < Znth column_index y 0) by
        (intros column_index Hbounds; apply Hlocal; lia).
      assert (Hpath_prev := IH (column - 1) Hdistance_prev Hrange_prev Hlocal_prev).
      assert (Hstep : LessPath x y row start_column 1
        row ((column - 1) + 1)).
      { eapply LessPathColumn.
        - exact Hpath_prev.
        - replace ((column - 1) + 1) with column by lia.
          apply Hlocal; lia. }
      assert (Heq : (column - 1) + 1 = column) by lia.
      rewrite Heq in Hstep.
      exact Hstep. }
  apply main with (steps := Z.to_nat (end_column - start_column)).
  - rewrite Z2Nat.id; lia.
  - exact Hrange.
  - exact Hsign.
Qed.
Lemma LessPath_axis_row_plus__anchor_reroute :
  forall x y column start_row end_row,
    0 <= start_row <= end_row ->
    (forall row, start_row <= row <= end_row ->
      Znth row x 0 < Znth column y 0) ->
    LessPath x y start_row column 1 end_row column.
Proof.
  intros x y column start_row end_row Hrange Hsign.
  assert (main : forall steps row,
    row - start_row = Z.of_nat steps ->
    0 <= start_row <= row ->
    (forall row_index, start_row <= row_index <= row ->
      Znth row_index x 0 < Znth column y 0) ->
    LessPath x y start_row column 1 row column).
  { induction steps as [|steps IH].
    - intros row Hdistance Hrow Hlocal.
      assert (Heq : row = start_row) by (simpl in Hdistance; lia).
      subst row.
      apply LessPathStart.
      apply Hlocal; lia.
    - intros row Hdistance Hrow Hlocal.
      assert (Hnonneg_steps : 0 <= Z.of_nat steps) by lia.
      assert (Hrow_lt : start_row < row) by (simpl in Hdistance; lia).
      assert (Hdistance_prev : row - 1 - start_row = Z.of_nat steps) by
        (simpl in Hdistance; lia).
      assert (Hrange_prev : 0 <= start_row <= row - 1) by lia.
      assert (Hlocal_prev : forall row_index,
        start_row <= row_index <= row - 1 ->
        Znth row_index x 0 < Znth column y 0) by
        (intros row_index Hbounds; apply Hlocal; lia).
      assert (Hpath_prev := IH (row - 1) Hdistance_prev Hrange_prev Hlocal_prev).
      assert (Hstep : LessPath x y start_row column 1
        ((row - 1) + 1) column).
      { eapply LessPathRow.
        - exact Hpath_prev.
        - replace ((row - 1) + 1) with row by lia.
          apply Hlocal; lia. }
      assert (Heq : (row - 1) + 1 = row) by lia.
      rewrite Heq in Hstep.
      exact Hstep. }
  apply main with (steps := Z.to_nat (end_row - start_row)).
  - rewrite Z2Nat.id; lia.
  - exact Hrange.
  - exact Hsign.
Qed.
Lemma LessPath_reverse__anchor_reroute :
  forall x y origin_row origin_column step row column,
    LessPath x y origin_row origin_column step row column ->
    LessPath x y row column (-step) origin_row origin_column.
Proof.
  intros x y origin_row origin_column step row column path.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - apply LessPathStart; exact start.
  - assert (Hat := LessPath_at__anchor_reroute x y origin_row origin_column step row column path).
    assert (Hstep' : LessPath x y (row + step) column (-step)
      ((row + step) + (-step)) column).
    { eapply LessPathRow.
      - apply LessPathStart; exact step_sign.
      - replace ((row + step) + (-step)) with row by lia.
        exact Hat. }
    assert (Heq : (row + step) + (-step) = row) by lia.
    rewrite Heq in Hstep'.
    eapply LessPath_concat__anchor_reroute; eauto.
  - assert (Hat := LessPath_at__anchor_reroute x y origin_row origin_column step row column path).
    assert (Hstep' : LessPath x y row (column + step) (-step)
      row ((column + step) + (-step))).
    { eapply LessPathColumn.
      - apply LessPathStart; exact step_sign.
      - replace ((column + step) + (-step)) with column by lia.
        exact Hat. }
    assert (Heq : (column + step) + (-step) = column) by lia.
    rewrite Heq in Hstep'.
    eapply LessPath_concat__anchor_reroute; eauto.
Qed.
Lemma LessPath_full_reverse_tail__anchor_reroute :
  forall x y row column anchor_row anchor_column,
    LessPath x y 0 0 1 row column ->
    0 <= anchor_row <= row ->
    0 <= anchor_column <= column ->
    (forall row_index, 0 <= row_index <= row ->
      Znth anchor_row x 0 <= Znth row_index x 0) ->
    (forall column_index, 0 <= column_index <= column ->
      Znth column_index y 0 <= Znth anchor_column y 0) ->
    LessPath x y row column (-1) anchor_row anchor_column.
Proof.
  intros x y row column anchor_row anchor_column path Hanchor_row Hanchor_column.
  revert anchor_row anchor_column Hanchor_row Hanchor_column.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - intros anchor_row anchor_column Hanchor_row Hanchor_column Hmin Hmax.
    assert (Hrow : anchor_row = 0) by lia.
    assert (Hcolumn : anchor_column = 0) by lia.
    subst anchor_row anchor_column.
    apply LessPathStart; exact start.
  - intros anchor_row anchor_column Hanchor_row Hanchor_column Hmin Hmax.
    destruct (Z_le_gt_dec anchor_row row) as [Hle | Hgt].
    + assert (Htail := IH anchor_row anchor_column
        ltac:(lia) ltac:(lia)
        (fun row_index Hbounds => Hmin row_index ltac:(lia))
        (fun column_index Hbounds => Hmax column_index ltac:(lia))).
      assert (Hat := LessPath_at__anchor_reroute x y 0 0 1 row column path).
      assert (Hstep' : LessPath x y (row + 1) column (-1)
        ((row + 1) + (-1)) column).
      { eapply LessPathRow.
        - apply LessPathStart; exact step_sign.
        - replace ((row + 1) + (-1)) with row by lia.
          exact Hat. }
      assert (Heq : (row + 1) + (-1) = row) by lia.
      rewrite Heq in Hstep'.
      eapply LessPath_concat__anchor_reroute; eauto.
    + assert (Hrow : anchor_row = row + 1) by lia.
      subst anchor_row.
      apply LessPath_axis_column_minus__anchor_reroute; try lia.
      intros column_index Hbounds.
      eapply LessPath_column_sign_at_min__anchor_reroute with
        (row := row) (column := column); try lia.
      * exact path.
      * intros row_index Hrow_bounds.
        apply Hmin; lia.
  - intros anchor_row anchor_column Hanchor_row Hanchor_column Hmin Hmax.
    destruct (Z_le_gt_dec anchor_column column) as [Hle | Hgt].
    + assert (Htail := IH anchor_row anchor_column
        ltac:(lia) ltac:(lia)
        (fun row_index Hbounds => Hmin row_index ltac:(lia))
        (fun column_index Hbounds => Hmax column_index ltac:(lia))).
      assert (Hat := LessPath_at__anchor_reroute x y 0 0 1 row column path).
      assert (Hstep' : LessPath x y row (column + 1) (-1)
        row ((column + 1) + (-1))).
      { eapply LessPathColumn.
        - apply LessPathStart; exact step_sign.
        - replace ((column + 1) + (-1)) with column by lia.
          exact Hat. }
      assert (Heq : (column + 1) + (-1) = column) by lia.
      rewrite Heq in Hstep'.
      eapply LessPath_concat__anchor_reroute; eauto.
    + assert (Hcolumn : anchor_column = column + 1) by lia.
      subst anchor_column.
      apply LessPath_axis_row_minus__anchor_reroute; try lia.
      intros row_index Hbounds.
      eapply LessPath_row_sign_at_max__anchor_reroute with
        (row := row) (column := column); try lia.
      * exact path.
      * intros column_index Hcolumn_bounds.
        apply Hmax; lia.
Qed.
Lemma LessPath_full_forward_prefix__anchor_reroute :
  forall x y row column anchor_row anchor_column,
    LessPath x y 0 0 1 row column ->
    0 <= anchor_row <= row ->
    0 <= anchor_column <= column ->
    (forall row_index, 0 <= row_index <= row ->
      Znth anchor_row x 0 <= Znth row_index x 0) ->
    (forall column_index, 0 <= column_index <= column ->
      Znth column_index y 0 <= Znth anchor_column y 0) ->
    LessPath x y 0 0 1 anchor_row anchor_column.
Proof.
  intros x y row column anchor_row anchor_column path Hanchor_row Hanchor_column.
  revert anchor_row anchor_column Hanchor_row Hanchor_column.
  induction path as [start | row column path IH step_sign | row column path IH step_sign].
  - intros anchor_row anchor_column Hanchor_row Hanchor_column Hmin Hmax.
    assert (Hrow : anchor_row = 0) by lia.
    assert (Hcolumn : anchor_column = 0) by lia.
    subst anchor_row anchor_column.
    apply LessPathStart; exact start.
  - intros anchor_row anchor_column Hanchor_row Hanchor_column Hmin Hmax.
    destruct (Z_le_gt_dec anchor_row row) as [Hle | Hgt].
    + apply IH; try lia.
      * intros row_index Hbounds; apply Hmin; lia.
      * intros column_index Hbounds; apply Hmax; lia.
    + assert (Hrow : anchor_row = row + 1) by lia.
      subst anchor_row.
      destruct (Z.eq_dec anchor_column column) as [Heq_column | Hneq_column].
      * subst anchor_column.
        eapply LessPathRow; eauto.
      * assert (Hcolumn_lt : anchor_column < column) by lia.
        destruct (LessPath_column_projection__anchor_reroute x y 0 0 row column anchor_column path
          ltac:(lia)) as [projected_row [prefix [suffix Hbounds]]].
        assert (Haxis : LessPath x y projected_row anchor_column 1 (row + 1) anchor_column).
        { apply LessPath_axis_row_plus__anchor_reroute.
          - lia.
          - intros row_index Hrow_bounds.
            destruct (Z_le_gt_dec row_index row) as [Hrow_le | Hrow_gt].
            + eapply LessPath_row_sign_at_max__anchor_reroute with
                (row := row) (column := column); try lia.
              * exact path.
              * intros column_index Hcolumn_bounds.
                apply Hmax; lia.
            + assert (Hrow_eq : row_index = row + 1) by lia.
              subst row_index.
              specialize (Hmax column ltac:(lia)).
              lia. }
        eapply LessPath_concat__anchor_reroute; eauto.
  - intros anchor_row anchor_column Hanchor_row Hanchor_column Hmin Hmax.
    destruct (Z_le_gt_dec anchor_column column) as [Hle | Hgt].
    + apply IH; try lia.
      * intros row_index Hbounds; apply Hmin; lia.
      * intros column_index Hbounds; apply Hmax; lia.
    + assert (Hcolumn : anchor_column = column + 1) by lia.
      subst anchor_column.
      destruct (Z.eq_dec anchor_row row) as [Heq_row | Hneq_row].
      * subst anchor_row.
        eapply LessPathColumn; eauto.
      * assert (Hrow_lt : anchor_row < row) by lia.
        destruct (LessPath_row_projection__anchor_reroute x y 0 0 row column anchor_row path
          ltac:(lia)) as [projected_column [prefix [suffix Hbounds]]].
        assert (Haxis : LessPath x y anchor_row projected_column 1 anchor_row (column + 1)).
        { apply LessPath_axis_column_plus__anchor_reroute.
          - lia.
          - intros column_index Hcolumn_bounds.
            destruct (Z_le_gt_dec column_index column) as [Hcolumn_le | Hcolumn_gt].
            + eapply LessPath_column_sign_at_min__anchor_reroute with
                (row := row) (column := column); try lia.
              * exact path.
              * intros row_index Hrow_bounds.
                apply Hmin; lia.
            + assert (Hcolumn_eq : column_index = column + 1) by lia.
              subst column_index.
              specialize (Hmin row ltac:(lia)).
              lia. }
        eapply LessPath_concat__anchor_reroute; eauto.
Qed.
Lemma LessPath_endpoint_lt__scan_returns_blkwin_reverse :
  forall (x y : list Z) (origin_row origin_column step row column : Z),
    LessPath x y origin_row origin_column step row column ->
    Znth row x 0 < Znth column y 0.
Proof.
  intros x y origin_row origin_column step row column H.
  induction H as [Hstart | row column H IH Hstep | row column H IH Hstep].
  - exact Hstart.
  - exact Hstep.
  - exact Hstep.
Qed.
Lemma LessPath_endpoints_le_origin_reverse__scan_returns_blkwin_reverse :
  forall (x y : list Z) (origin_row origin_column row column : Z),
    LessPath x y origin_row origin_column (-1) row column ->
    row <= origin_row /\ column <= origin_column.
Proof.
  intros x y origin_row origin_column row column H.
  induction H as [Hstart | row column H IH Hstep | row column H IH Hstep].
  - split; lia.
  - destruct IH as [Hrow Hcolumn]; split; lia.
  - destruct IH as [Hrow Hcolumn]; split; lia.
Qed.
Lemma LessPath_cross_column_reverse__scan_returns_blkwin_reverse :
  forall (x y : list Z) (origin_row origin_column end_row end_column blocked : Z),
    LessPath x y origin_row origin_column (-1) end_row end_column ->
    blocked <= origin_column ->
    end_column <= blocked ->
    exists row,
      LessPath x y origin_row origin_column (-1) row blocked /\
      LessPath x y row blocked (-1) end_row end_column.
Proof.
  intros x y origin_row origin_column end_row end_column blocked H.
  induction H as [Hstart | row column H IH Hstep | row column H IH Hstep];
    intros Horigin Hend.
  - assert (blocked = origin_column) by lia.
    subst blocked.
    exists origin_row; split; apply LessPathStart; exact Hstart.
  - destruct (IH Horigin Hend) as [blocked_row [Hprefix Hsuffix]].
    exists blocked_row; split; [exact Hprefix |].
    eapply LessPathRow; [exact Hsuffix | exact Hstep].
  - destruct (Z_le_dec column blocked) as [Hprevious | Hprevious].
    + destruct (IH Horigin Hprevious) as [blocked_row [Hprefix Hsuffix]].
      exists blocked_row; split; [exact Hprefix |].
      eapply LessPathColumn; [exact Hsuffix | exact Hstep].
    + assert (blocked = column + (-1)) by lia.
      subst blocked.
      exists row; split.
      * eapply LessPathColumn; [exact H | exact Hstep].
      * apply LessPathStart; exact Hstep.
Qed.
Lemma LessPath_extend_column_reverse_nat__scan_returns_blkwin_reverse :
  forall (distance : nat) (x y : list Z) (origin_row origin_column row start target : Z),
    LessPath x y origin_row origin_column (-1) row start ->
    start - target = Z.of_nat distance ->
    target <= start ->
    (forall column, target <= column < start -> Znth row x 0 < Znth column y 0) ->
    LessPath x y origin_row origin_column (-1) row target.
Proof.
  induction distance as [| distance IH].
  - intros x y origin_row origin_column row start target Hpath Hdistance Hle Hgood.
    simpl in Hdistance.
    assert (start = target) by lia.
    subst start.
    exact Hpath.
  - intros x y origin_row origin_column row start target Hpath Hdistance Hle Hgood.
    simpl in Hdistance.
    assert (target < start) by lia.
    assert (Hnext : LessPath x y origin_row origin_column (-1) row (start + (-1))).
    { eapply LessPathColumn; [exact Hpath |].
      apply Hgood; lia. }
    eapply (IH x y origin_row origin_column row (start + (-1)) target Hnext).
    + lia.
    + lia.
    + intros column Hcolumn.
      apply Hgood; lia.
Qed.
Lemma LessPath_extend_column_reverse__scan_returns_blkwin_reverse :
  forall (x y : list Z) (origin_row origin_column row start target : Z),
    LessPath x y origin_row origin_column (-1) row start ->
    target <= start ->
    (forall column, target <= column < start -> Znth row x 0 < Znth column y 0) ->
    LessPath x y origin_row origin_column (-1) row target.
Proof.
  intros x y origin_row origin_column row start target Hpath Hle Hgood.
  eapply (LessPath_extend_column_reverse_nat__scan_returns_blkwin_reverse
            (Z.to_nat (start - target)) x y origin_row origin_column row start target Hpath).
  - symmetry; apply Z2Nat.id; lia.
  - exact Hle.
  - exact Hgood.
Qed.
Lemma row_floor_eq_last_reverse__scan_returns_blkwin_reverse :
  forall (x y : list Z) (limit first_row first_column last_row
    row_cursor column_cursor row_floor column_peak : Z),
    0 <= last_row ->
    first_row < limit ->
    last_row <= first_row ->
    row_cursor = last_row - 1 ->
    DirectedExtremum x limit (-1) last_row ->
    AlignmentFrontier x y first_row first_column row_cursor column_cursor (-1) row_floor column_peak ->
    Znth last_row x 0 = row_floor.
Proof.
  intros x y limit first_row first_column last_row row_cursor column_cursor row_floor column_peak
    Hlast_nonnegative Hfirst_limit Hlast_first Hcursor Hdirected Hfrontier.
  unfold AlignmentFrontier in Hfrontier.
  destruct Hfrontier as [Hrow_lower [Hrow_attained [Hcolumn_bounds Hcolumn_attained]]].
  destruct Hdirected as [Hselected Hdirected_bound].
  assert (Hlast_before : BeforeCursor first_row row_cursor (-1) last_row)
    by (unfold BeforeCursor; lia).
  pose proof (Hrow_lower last_row Hlast_before) as Hfloor_le_last.
  destruct (Z.eqb row_cursor first_row) eqn:Hrow_origin.
  - apply Z.eqb_eq in Hrow_origin; lia.
  - destruct Hrow_attained as [witness [Hwitness_before Hfloor_eq]].
    assert (Hwitness_bounds : 0 <= witness < limit)
      by (unfold BeforeCursor in Hwitness_before; lia).
    specialize (Hdirected_bound witness Hwitness_bounds).
    lia.
Qed.
Lemma no_less_path_blocked_column_reverse__scan_returns_blkwin_reverse :
  forall (x y : list Z) (limit first_row first_column last_row last_column
    row_cursor column_cursor blocked row_floor column_peak : Z),
    0 <= last_row ->
    first_row < limit ->
    last_row <= first_row ->
    last_column <= first_column ->
    row_cursor = last_row - 1 ->
    blocked <= first_column ->
    last_column <= blocked ->
    DirectedExtremum x limit (-1) last_row ->
    AlignmentFrontier x y first_row first_column row_cursor column_cursor (-1) row_floor column_peak ->
    Znth blocked y 0 <= row_floor ->
    ~ LessPath x y first_row first_column (-1) last_row last_column.
Proof.
  intros x y limit first_row first_column last_row last_column row_cursor column_cursor blocked
    row_floor column_peak Hlast_nonnegative Hfirst_limit Hlast_first Hcol_order Hcursor
    Hblocked_before Hblocked_after Hdirected Hfrontier Hblocked_value Hpath.
  pose proof (row_floor_eq_last_reverse__scan_returns_blkwin_reverse
    x y limit first_row first_column last_row row_cursor column_cursor row_floor column_peak
    Hlast_nonnegative Hfirst_limit Hlast_first Hcursor Hdirected Hfrontier) as Hfloor_eq.
  destruct (LessPath_cross_column_reverse__scan_returns_blkwin_reverse
    x y first_row first_column last_row last_column blocked Hpath Hblocked_before Hblocked_after)
    as [path_row [Hprefix Hsuffix]].
  pose proof (LessPath_endpoints_le_origin_reverse__scan_returns_blkwin_reverse
    x y first_row first_column path_row blocked Hprefix) as Hprefix_bounds.
  pose proof (LessPath_endpoints_le_origin_reverse__scan_returns_blkwin_reverse
    x y path_row blocked last_row last_column Hsuffix) as Hsuffix_bounds.
  assert (Hrow_bounds : 0 <= path_row < limit) by lia.
  destruct Hdirected as [Hselected Hdirected_bound].
  specialize (Hdirected_bound path_row Hrow_bounds).
  pose proof (LessPath_endpoint_lt__scan_returns_blkwin_reverse
    x y first_row first_column (-1) path_row blocked Hprefix) as Hprefix_ineq.
  lia.
Qed.
Lemma less_path_from_frontier_reverse__scan_returns_blkwin_reverse :
  forall (x y : list Z) (limit first_row first_column last_row last_column
    row_cursor column_cursor row_floor column_peak : Z),
    0 <= last_row ->
    first_row < limit ->
    0 <= last_column ->
    last_column <= first_column ->
    last_row <= first_row ->
    row_cursor = last_row - 1 ->
    column_cursor <> first_column ->
    column_cursor = last_column - 1 ->
    DirectedExtremum x limit (-1) last_row ->
    AlignmentFrontier x y first_row first_column row_cursor column_cursor (-1) row_floor column_peak ->
    LessPath x y first_row first_column (-1) last_row last_column.
Proof.
  intros x y limit first_row first_column last_row last_column row_cursor column_cursor
    row_floor column_peak Hlast_nonnegative Hfirst_limit Hlast_column_nonnegative
    Hcol_order Hlast_first Hcursor Hcolumn_origin Hcolumn_after Hdirected Hfrontier.
  pose proof (row_floor_eq_last_reverse__scan_returns_blkwin_reverse
    x y limit first_row first_column last_row row_cursor column_cursor row_floor column_peak
    Hlast_nonnegative Hfirst_limit Hlast_first Hcursor Hdirected Hfrontier) as Hfloor_eq.
  unfold AlignmentFrontier in Hfrontier.
  destruct Hfrontier as [Hrow_lower [Hrow_attained [Hcolumn_bounds Hcolumn_attained]]].
  destruct (Z.eqb column_cursor first_column) eqn:Hcolumn_test.
  - apply Z.eqb_eq in Hcolumn_test; contradiction.
  - destruct Hcolumn_attained as [start_column [Hstart_before [Hpeak_eq Hpath_start]]].
    assert (Hstart_bounds : start_column <= first_column /\ column_cursor < start_column)
      by (unfold BeforeCursor in Hstart_before; lia).
    replace (row_cursor - (-1)) with last_row in Hpath_start by lia.
    eapply LessPath_extend_column_reverse__scan_returns_blkwin_reverse with (start := start_column).
    + exact Hpath_start.
    + destruct Hstart_bounds as [Hstart_le Hstart_gt]; lia.
    + intros column Hcolumn_range.
      assert (Hcolumn_before : BeforeCursor first_column column_cursor (-1) column)
        by (destruct Hstart_bounds as [Hstart_le Hstart_gt]; unfold BeforeCursor; lia).
      specialize (Hcolumn_bounds column Hcolumn_before) as Hcolumn_facts.
      rewrite Hfloor_eq.
      exact (proj1 Hcolumn_facts).
Qed.
Lemma square_eq_one_cases__scan_failure_after_floor :
  forall step, step * step = 1 -> step = 1 \/ step = -1.
Proof.
  intros step Hsquare.
  assert ((step - 1) * (step + 1) = 0) by nia.
  apply Z.mul_eq_0 in H.
  destruct H as [H | H]; [left | right]; lia.
Qed.
Lemma LessPath_coord_bounds__scan_failure_after_floor :
  forall x y origin_row origin_column step row column,
  step * step = 1 ->
  LessPath x y origin_row origin_column step row column ->
  0 <= step * (row - origin_row) /\ 0 <= step * (column - origin_column).
Proof.
  intros x y origin_row origin_column step row column Hstep Hpath.
  induction Hpath as [|row column Hpath IH Hlt|row column Hpath IH Hlt].
  - split; lia.
  - destruct IH as [IHrow IHcolumn]; split; [| exact IHcolumn].
    assert (step * ((row + step) - origin_row) = step * (row - origin_row) + 1) by nia.
    lia.
  - destruct IH as [IHrow IHcolumn]; split; [exact IHrow |].
    assert (step * ((column + step) - origin_column) = step * (column - origin_column) + 1) by nia.
    lia.
Qed.
Lemma LessPath_before_barrier_column__scan_failure_after_floor :
  forall x y origin_row origin_column step row column barrier,
  LessPath x y origin_row origin_column step row column ->
  step * (column - origin_column) < step * (barrier - origin_column) ->
  exists row', LessPath x y origin_row origin_column step row' column.
Proof.
  intros x y origin_row origin_column step row column barrier Hpath Hbefore.
  exists row; assumption.
Qed.
Lemma LessPath_before_barrier_row__scan_failure_after_floor :
  forall x y origin_row origin_column step row column barrier,
  LessPath x y origin_row origin_column step row column ->
  step * (row - origin_row) < step * (barrier - origin_row) ->
  exists column', LessPath x y origin_row origin_column step row column'.
Proof.
  intros x y origin_row origin_column step row column barrier Hpath Hbefore.
  exists column; assumption.
Qed.
Lemma LessPath_first_row_crossing__scan_failure_after_floor :
  forall x y origin_row origin_column step end_row end_column barrier,
  step * step = 1 ->
  LessPath x y origin_row origin_column step end_row end_column ->
  0 <= step * (barrier - origin_row) ->
  step * (end_row - origin_row) >= step * (barrier - origin_row) ->
  exists column, LessPath x y origin_row origin_column step barrier column.
Proof.
  intros x y origin_row origin_column step end_row end_column barrier Hstep Hpath Hend_nonneg Hend.
  revert barrier Hend_nonneg Hend.
  induction Hpath as [|row column Hpath IH Hlt|row column Hpath IH Hlt]; intros barrier Hend_nonneg Hend.
  - assert (Heq : barrier = origin_row)
      by (destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia).
    subst barrier.
    exists origin_column; constructor; assumption.
  - destruct (Z_lt_ge_dec (step * (row - origin_row)) (step * (barrier - origin_row))) as [Hbefore | Hge].
    + assert (Heq : row + step = barrier)
        by (destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia).
      exists column. rewrite <- Heq. exact (LessPathRow x y origin_row origin_column step row column Hpath Hlt).
    + exact (IH barrier Hend_nonneg Hge).
  - exact (IH barrier Hend_nonneg Hend).
Qed.
Lemma LessPath_first_column_crossing__scan_failure_after_floor :
  forall x y origin_row origin_column step end_row end_column barrier,
  step * step = 1 ->
  LessPath x y origin_row origin_column step end_row end_column ->
  0 <= step * (barrier - origin_column) ->
  step * (end_column - origin_column) >= step * (barrier - origin_column) ->
  exists row, LessPath x y origin_row origin_column step row barrier.
Proof.
  intros x y origin_row origin_column step end_row end_column barrier Hstep Hpath Hend_nonneg Hend.
  revert barrier Hend_nonneg Hend.
  induction Hpath as [|row column Hpath IH Hlt|row column Hpath IH Hlt]; intros barrier Hend_nonneg Hend.
  - assert (Heq : barrier = origin_column)
      by (destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia).
    subst barrier.
    exists origin_row; constructor; assumption.
  - exact (IH barrier Hend_nonneg Hend).
  - destruct (Z_lt_ge_dec (step * (column - origin_column)) (step * (barrier - origin_column))) as [Hbefore | Hge].
    + assert (Heq : column + step = barrier)
        by (destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia).
      exists row. rewrite <- Heq. exact (LessPathColumn x y origin_row origin_column step row column Hpath Hlt).
    + exact (IH barrier Hend_nonneg Hge).
Qed.
Lemma step_mul_sub_zero__scan_failure_after_floor :
  forall step a b, step * step = 1 -> step * (a - b) = 0 -> a = b.
Proof.
  intros step a b Hstep Hzero.
  destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia.
Qed.
Lemma LessPath_start_ineq__scan_failure_after_floor :
  forall x y origin_row origin_column step row column,
  LessPath x y origin_row origin_column step row column ->
  Znth origin_row x 0 < Znth origin_column y 0.
Proof.
  intros x y origin_row origin_column step row column Hpath.
  induction Hpath as [|row column Hpath IH Hlt|row column Hpath IH Hlt]; assumption.
Qed.
Lemma LessPath_value__scan_failure_after_floor :
  forall x y origin_row origin_column step row column,
  LessPath x y origin_row origin_column step row column ->
  Znth row x 0 < Znth column y 0.
Proof.
  intros x y origin_row origin_column step row column Hpath.
  induction Hpath as [|row column Hpath IH Hlt|row column Hpath IH Hlt]; assumption.
Qed.
Lemma LessPath_first_row_before_cursor__scan_failure_after_floor :
  forall x y origin_row origin_column step end_row end_column column_cursor target_row,
  step * step = 1 ->
  LessPath x y origin_row origin_column step end_row end_column ->
  BeforeCursor origin_column column_cursor step end_column ->
  0 <= step * (target_row - origin_row) ->
  step * (end_row - origin_row) >= step * (target_row - origin_row) ->
  exists column,
    LessPath x y origin_row origin_column step target_row column /\
    BeforeCursor origin_column column_cursor step column.
Proof.
  intros x y origin_row origin_column step end_row end_column column_cursor target_row Hstep Hpath Hend_col Htarget_nonneg Hend_row.
  revert target_row column_cursor Hend_col Htarget_nonneg Hend_row.
  induction Hpath as [|row column Hpath IH Hlt|row column Hpath IH Hlt];
    intros target_row column_cursor Hend_col Htarget_nonneg Hend_row.
  - assert (Heq : target_row = origin_row)
      by (apply step_mul_sub_zero__scan_failure_after_floor with step; [assumption | lia]).
    subst target_row.
    exists origin_column; split; [constructor; assumption | assumption].
  - destruct (Z_lt_ge_dec (step * (row - origin_row)) (step * (target_row - origin_row))) as [Hbefore | Hge].
    + assert (Heq : row + step = target_row)
        by (destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia).
      exists column; split.
      * rewrite <- Heq; exact (LessPathRow x y origin_row origin_column step row column Hpath Hlt).
      * assumption.
    + exact (IH target_row column_cursor Hend_col Htarget_nonneg Hge).
  - apply IH with (column_cursor := column_cursor).
    + unfold BeforeCursor in *.
      destruct (LessPath_coord_bounds__scan_failure_after_floor x y origin_row origin_column step row column Hstep Hpath) as [_ Hcol_nonneg].
      destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia.
    + assumption.
    + assumption.
Qed.
Lemma LessPath_first_rectangle_crossing__scan_failure_after_floor :
  forall x y origin_row origin_column step end_row end_column target_row target_column,
  step * step = 1 ->
  LessPath x y origin_row origin_column step end_row end_column ->
  0 <= step * (target_row - origin_row) ->
  0 <= step * (target_column - origin_column) ->
  step * (end_row - origin_row) >= step * (target_row - origin_row) \/
  step * (end_column - origin_column) >= step * (target_column - origin_column) ->
  (target_row = origin_row /\ target_column = origin_column) \/
  (exists column,
     LessPath x y origin_row origin_column step target_row column /\
     0 <= step * (column - origin_column) /\
     step * (column - origin_column) < step * (target_column - origin_column)) \/
  (exists row,
     LessPath x y origin_row origin_column step row target_column /\
     0 <= step * (row - origin_row) /\
     step * (row - origin_row) < step * (target_row - origin_row)).
Proof.
  intros x y origin_row origin_column step end_row end_column target_row target_column Hstep Hpath Htarget_row Htarget_column Hend.
  revert target_row target_column Htarget_row Htarget_column Hend.
  induction Hpath as [Hstart|row column Hpath IH Hlt|row column Hpath IH Hlt];
    intros target_row target_column Htarget_row Htarget_column Hend.
  - destruct (Z.eq_dec target_row origin_row) as [Hrow | Hrow];
      destruct (Z.eq_dec target_column origin_column) as [Hcolumn | Hcolumn].
    + left; split; assumption.
    + subst target_row; right; left.
      exists origin_column; repeat split; [exact (LessPathStart x y origin_row origin_column step Hstart) | lia |].
      destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia.
    + subst target_column; right; right.
      exists origin_row; repeat split; [exact (LessPathStart x y origin_row origin_column step Hstart) | lia |].
      destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia.
    + exfalso. destruct Hend as [Hend_row | Hend_column].
      * destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia.
      * destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia.
  - destruct (Z_lt_ge_dec (step * (row - origin_row)) (step * (target_row - origin_row))) as [Hbefore_row | Hge_row];
      destruct (Z_lt_ge_dec (step * (column - origin_column)) (step * (target_column - origin_column))) as [Hbefore_column | Hge_column].
    + assert (Heq : row + step = target_row)
        by (destruct Hend as [Hend_row | Hend_column];
            [destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia | lia]).
      right; left.
      exists column; repeat split.
      * rewrite <- Heq; exact (LessPathRow x y origin_row origin_column step row column Hpath Hlt).
      * destruct (LessPath_coord_bounds__scan_failure_after_floor x y origin_row origin_column step row column Hstep Hpath) as [_ Hb]; exact Hb.
      * assumption.
    + exact (IH target_row target_column Htarget_row Htarget_column (or_intror Hge_column)).
    + exact (IH target_row target_column Htarget_row Htarget_column (or_introl Hge_row)).
    + exact (IH target_row target_column Htarget_row Htarget_column (or_introl Hge_row)).
  - destruct (Z_lt_ge_dec (step * (row - origin_row)) (step * (target_row - origin_row))) as [Hbefore_row | Hge_row];
      destruct (Z_lt_ge_dec (step * (column - origin_column)) (step * (target_column - origin_column))) as [Hbefore_column | Hge_column].
    + assert (Heq : column + step = target_column)
        by (destruct Hend as [Hend_row | Hend_column];
            [lia | destruct (square_eq_one_cases__scan_failure_after_floor step Hstep) as [Hs | Hs]; subst step; lia]).
      right; right.
      exists row; repeat split.
      * rewrite <- Heq; exact (LessPathColumn x y origin_row origin_column step row column Hpath Hlt).
      * destruct (LessPath_coord_bounds__scan_failure_after_floor x y origin_row origin_column step row column Hstep Hpath) as [Hb _]; exact Hb.
      * assumption.
    + exact (IH target_row target_column Htarget_row Htarget_column (or_intror Hge_column)).
    + exact (IH target_row target_column Htarget_row Htarget_column (or_introl Hge_row)).
    + exact (IH target_row target_column Htarget_row Htarget_column (or_intror Hge_column)).
Qed.
Lemma LessPath_start_value__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column step end_row end_column : Z),
  LessPath row_values column_values origin_row origin_column step end_row end_column ->
  Znth origin_row row_values 0 < Znth origin_column column_values 0.
Proof.
  intros row_values column_values origin_row origin_column step end_row end_column path.
  induction path as
    [ start_value
    | row_index column_index path induction_hypothesis step_value
    | row_index column_index path induction_hypothesis step_value ].
  - exact start_value.
  - exact induction_hypothesis.
  - exact induction_hypothesis.
Qed.
Lemma LessPath_end_value__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column step end_row end_column : Z),
  LessPath row_values column_values origin_row origin_column step end_row end_column ->
  Znth end_row row_values 0 < Znth end_column column_values 0.
Proof.
  intros row_values column_values origin_row origin_column step end_row end_column path.
  induction path as
    [ start_value
    | row_index column_index path induction_hypothesis step_value
    | row_index column_index path induction_hypothesis step_value ].
  - exact start_value.
  - exact step_value.
  - exact step_value.
Qed.
Lemma LessPath_reverse_end_bounds__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column end_row end_column : Z),
  LessPath row_values column_values origin_row origin_column (-1) end_row end_column ->
  end_row <= origin_row /\ end_column <= origin_column.
Proof.
  intros row_values column_values origin_row origin_column end_row end_column path.
  induction path as
    [ start_value
    | row_index column_index path induction_hypothesis step_value
    | row_index column_index path induction_hypothesis step_value ].
  - split; lia.
  - destruct induction_hypothesis as [row_le_origin column_le_origin].
    split; lia.
  - destruct induction_hypothesis as [row_le_origin column_le_origin].
    split; lia.
Qed.
Lemma LessPath_reverse_scanned_origin__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column target_row target_column : Z)
    (failure_column row_floor column_peak : Z),
  failure_column < origin_column ->
  Znth origin_row row_values 0 >= column_peak ->
  AlignmentFrontier row_values column_values origin_row origin_column
    origin_row failure_column (-1) row_floor column_peak ->
  ~ LessPath row_values column_values origin_row origin_column (-1)
    target_row target_column.
Proof.
  intros row_values column_values origin_row origin_column target_row target_column
    failure_column row_floor column_peak failure_column_below_origin
    column_peak_le_origin frontier path.
  pose proof (LessPath_start_value__scan_failure_before_floor_reverse
    row_values column_values origin_row origin_column (-1)
    target_row target_column path) as start_value.
  destruct frontier as [_ [_ [scanned_columns _]]].
  assert (origin_is_scanned : BeforeCursor origin_column failure_column (-1) origin_column)
    by (unfold BeforeCursor; lia).
  specialize (scanned_columns origin_column origin_is_scanned) as [_ origin_column_le_peak].
  lia.
Qed.
Lemma LessPath_reverse_failed_origin__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column target_row target_column : Z)
    (failure_column row_floor column_peak : Z),
  origin_column >= failure_column ->
  Znth origin_row row_values 0 >= column_peak ->
  Znth origin_row row_values 0 >= row_floor ->
  Znth failure_column column_values 0 <= row_floor ->
  AlignmentFrontier row_values column_values origin_row origin_column
    origin_row failure_column (-1) row_floor column_peak ->
  ~ LessPath row_values column_values origin_row origin_column (-1)
    target_row target_column.
Proof.
  intros row_values column_values origin_row origin_column target_row target_column
    failure_column row_floor column_peak
    failure_column_le_origin column_peak_le_origin row_floor_le_origin
    failure_column_le_floor frontier path.
  pose proof (LessPath_start_value__scan_failure_before_floor_reverse
    row_values column_values origin_row origin_column (-1)
    target_row target_column path) as start_value.
  destruct frontier as [scanned_rows [_ [scanned_columns _]]].
  destruct (Z.eq_dec failure_column origin_column) as [same_column | different_column].
  - subst failure_column.
    lia.
  - assert (origin_is_scanned : BeforeCursor origin_column failure_column (-1) origin_column)
      by (unfold BeforeCursor; lia).
    specialize (scanned_columns origin_column origin_is_scanned) as [_ origin_column_le_peak].
    lia.
Qed.
Lemma LessPath_reverse_safe_prefix__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column failure_row failure_column : Z)
    (row_floor column_peak : Z),
  failure_row < origin_row ->
  failure_column < origin_column ->
  Znth failure_row row_values 0 >= column_peak ->
  Znth failure_column column_values 0 <= row_floor ->
  AlignmentFrontier row_values column_values origin_row origin_column
    failure_row failure_column (-1) row_floor column_peak ->
  forall end_row end_column : Z,
  LessPath row_values column_values origin_row origin_column (-1) end_row end_column ->
  failure_row < end_row /\ end_row <= origin_row /\
  failure_column < end_column /\ end_column <= origin_column.
Proof.
  intros row_values column_values origin_row origin_column failure_row failure_column
    row_floor column_peak failure_row_below_origin failure_column_below_origin
    column_peak_le_failure failure_column_le_floor frontier.
  destruct frontier as [scanned_rows [_ [scanned_columns _]]].
  intros end_row end_column path.
  induction path as
    [ start_value
    | row_index column_index path induction_hypothesis step_value
    | row_index column_index path induction_hypothesis step_value ].
  - repeat split; lia.
  - destruct induction_hypothesis as
      [ failure_row_below_row [ row_le_origin [ failure_column_below_column column_le_origin ]]].
    destruct (Z.eq_dec (row_index + (-1)) failure_row) as [reached_failure | skipped_failure].
    + exfalso.
      assert (column_is_scanned : BeforeCursor origin_column failure_column (-1) column_index)
        by (unfold BeforeCursor; lia).
      specialize (scanned_columns column_index column_is_scanned) as [_ column_le_peak].
      rewrite reached_failure in step_value.
      lia.
    + repeat split; lia.
  - destruct induction_hypothesis as
      [ failure_row_below_row [ row_le_origin [ failure_column_below_column column_le_origin ]]].
    destruct (Z.eq_dec (column_index + (-1)) failure_column) as [reached_failure | skipped_failure].
    + exfalso.
      assert (row_is_scanned : BeforeCursor origin_row failure_row (-1) row_index)
        by (unfold BeforeCursor; lia).
      specialize (scanned_rows row_index row_is_scanned) as row_floor_le_row.
      rewrite reached_failure in step_value.
      lia.
    + repeat split; lia.
Qed.
Lemma LessPath_reverse_row_visit_column_lower__scan_failure_before_floor_reverse :
  forall (row_values column_values : list Z)
    (origin_row origin_column end_row end_column : Z),
  LessPath row_values column_values origin_row origin_column (-1) end_row end_column ->
  forall failure_row : Z,
  end_row <= failure_row ->
  failure_row <= origin_row ->
  exists visited_column : Z,
    end_column <= visited_column /\
    visited_column <= origin_column /\
    LessPath row_values column_values origin_row origin_column (-1)
      failure_row visited_column.
Proof.
  intros row_values column_values origin_row origin_column end_row end_column path.
  refine (LessPath_ind row_values column_values origin_row origin_column (-1)
    (fun end_row end_column =>
      forall failure_row : Z,
      end_row <= failure_row ->
      failure_row <= origin_row ->
      exists visited_column : Z,
        end_column <= visited_column /\
        visited_column <= origin_column /\
        LessPath row_values column_values origin_row origin_column (-1)
          failure_row visited_column)
    _ _ _ end_row end_column path).
  - intros start_value failure_row after_end before_origin.
    assert (failure_row = origin_row) by lia.
    subst failure_row.
    exact (ex_intro _ origin_column
      (conj (Z.le_refl origin_column)
        (conj (Z.le_refl origin_column)
          (LessPathStart row_values column_values origin_row origin_column (-1)
            start_value)))).
  - intros row_index column_index prefix_path induction_hypothesis step_value
      failure_row after_end before_origin.
    destruct (Z.eq_dec failure_row (row_index + (-1))) as [at_end | above_end].
    + subst failure_row.
      pose proof (LessPath_reverse_end_bounds__scan_failure_before_floor_reverse
        row_values column_values origin_row origin_column row_index column_index prefix_path) as
        [row_le_origin column_le_origin].
      exact (ex_intro _ column_index
        (conj (Z.le_refl column_index)
          (conj column_le_origin
            (LessPathRow row_values column_values origin_row origin_column (-1)
              row_index column_index prefix_path step_value)))).
    + assert (row_index <= failure_row) by lia.
      destruct (induction_hypothesis failure_row H before_origin) as
        [visited_column [end_column_le_visited [visited_le_origin visited_path]]].
      exact (ex_intro _ visited_column
        (conj end_column_le_visited (conj visited_le_origin visited_path))).
  - intros row_index column_index prefix_path induction_hypothesis step_value
      failure_row after_end before_origin.
    destruct (induction_hypothesis failure_row after_end before_origin) as
      [visited_column [end_column_le_visited [visited_le_origin visited_path]]].
    assert (end_column_le_visited_current : column_index + (-1) <= visited_column) by lia.
    exact (ex_intro _ visited_column
      (conj end_column_le_visited_current (conj visited_le_origin visited_path))).
Qed.
Lemma LessPath_start_lt__scan_failure_before_floor_forward :
  forall (xs ys : list Z) (origin_row origin_column step_value current_row current_column : Z),
    LessPath xs ys origin_row origin_column step_value current_row current_column ->
    Znth origin_row xs 0 < Znth origin_column ys 0.
Proof.
  intros xs ys origin_row origin_column step_value current_row current_column path.
  induction path as
    [ start_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt ].
  - exact start_lt.
  - exact induction_hypothesis.
  - exact induction_hypothesis.
Qed.
Lemma LessPath_forward_bounds__scan_failure_before_floor_forward :
  forall (xs ys : list Z) (origin_row origin_column current_row current_column : Z),
    LessPath xs ys origin_row origin_column 1 current_row current_column ->
    origin_row <= current_row /\ origin_column <= current_column.
Proof.
  intros xs ys origin_row origin_column current_row current_column path.
  induction path as
    [ start_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt ].
  - split; lia.
  - destruct induction_hypothesis as [row_bound column_bound].
    split; lia.
  - destruct induction_hypothesis as [row_bound column_bound].
    split; lia.
Qed.
Lemma LessPath_no_rectangle_forward__scan_failure_before_floor_forward :
  forall (xs ys : list Z) (origin_row origin_column barrier_row barrier_column
    row_floor column_peak current_row current_column : Z),
    LessPath xs ys origin_row origin_column 1 current_row current_column ->
    origin_row <= barrier_row ->
    origin_column <= barrier_column ->
    row_floor <= Znth barrier_row xs 0 ->
    column_peak <= Znth barrier_row xs 0 ->
    (forall row, origin_row <= row -> row < barrier_row -> row_floor <= Znth row xs 0) ->
    (forall column, origin_column <= column -> column < barrier_column ->
      Znth column ys 0 <= column_peak) ->
    Znth barrier_column ys 0 <= row_floor ->
    (barrier_row <= current_row \/ barrier_column <= current_column) ->
    False.
Proof.
  intros xs ys origin_row origin_column barrier_row barrier_column row_floor column_peak
    current_row current_column path.
  induction path as
    [ start_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt ].
  - intros origin_row_le_barrier origin_column_le_barrier barrier_row_floor barrier_row_peak
      scanned_rows scanned_columns barrier_column_floor endpoint.
    destruct endpoint as [barrier_le_start_row | barrier_le_start_column].
    + assert (origin_row_eq_barrier : origin_row = barrier_row) by lia.
      rewrite origin_row_eq_barrier in start_lt.
      destruct (Z.eq_dec origin_column barrier_column) as [origin_column_eq_barrier | origin_column_ne_barrier].
      * subst origin_column.
        lia.
      * assert (origin_column_lt_barrier : origin_column < barrier_column) by lia.
        pose proof (scanned_columns origin_column ltac:(lia) origin_column_lt_barrier) as column_bound.
        lia.
    + assert (origin_column_eq_barrier : origin_column = barrier_column) by lia.
      rewrite origin_column_eq_barrier in start_lt.
      destruct (Z.eq_dec origin_row barrier_row) as [origin_row_eq_barrier | origin_row_ne_barrier].
      * subst origin_row.
        lia.
      * assert (origin_row_lt_barrier : origin_row < barrier_row) by lia.
        pose proof (scanned_rows origin_row ltac:(lia) origin_row_lt_barrier) as row_bound.
        lia.
  - intros origin_row_le_barrier origin_column_le_barrier barrier_row_floor barrier_row_peak
      scanned_rows scanned_columns barrier_column_floor endpoint.
    destruct endpoint as [barrier_le_current_row | barrier_le_current_column].
    + destruct (Z_le_gt_dec barrier_row previous_row) as [barrier_le_previous_row | barrier_gt_previous_row].
      * exact (induction_hypothesis origin_row_le_barrier origin_column_le_barrier
          barrier_row_floor barrier_row_peak scanned_rows scanned_columns barrier_column_floor
          (or_introl barrier_le_previous_row)).
      * pose proof (LessPath_forward_bounds__scan_failure_before_floor_forward xs ys
          origin_row origin_column previous_row previous_column previous_path) as previous_bounds.
        destruct previous_bounds as [origin_le_previous_row origin_le_previous_column].
        assert (new_row_eq_barrier : previous_row + 1 = barrier_row) by lia.
        destruct (Z_le_gt_dec barrier_column previous_column) as [barrier_le_previous_column | barrier_gt_previous_column].
        -- exact (induction_hypothesis origin_row_le_barrier origin_column_le_barrier
            barrier_row_floor barrier_row_peak scanned_rows scanned_columns barrier_column_floor
            (or_intror barrier_le_previous_column)).
        -- assert (previous_column_lt_barrier : previous_column < barrier_column) by lia.
           pose proof (scanned_columns previous_column origin_le_previous_column previous_column_lt_barrier) as column_bound.
           rewrite new_row_eq_barrier in next_lt.
           lia.
    + exact (induction_hypothesis origin_row_le_barrier origin_column_le_barrier
        barrier_row_floor barrier_row_peak scanned_rows scanned_columns barrier_column_floor
        (or_intror barrier_le_current_column)).
  - intros origin_row_le_barrier origin_column_le_barrier barrier_row_floor barrier_row_peak
      scanned_rows scanned_columns barrier_column_floor endpoint.
    destruct endpoint as [barrier_le_current_row | barrier_le_current_column].
    + exact (induction_hypothesis origin_row_le_barrier origin_column_le_barrier
        barrier_row_floor barrier_row_peak scanned_rows scanned_columns barrier_column_floor
        (or_introl barrier_le_current_row)).
    + destruct (Z_le_gt_dec barrier_column previous_column) as [barrier_le_previous_column | barrier_gt_previous_column].
      * exact (induction_hypothesis origin_row_le_barrier origin_column_le_barrier
          barrier_row_floor barrier_row_peak scanned_rows scanned_columns barrier_column_floor
          (or_intror barrier_le_previous_column)).
      * pose proof (LessPath_forward_bounds__scan_failure_before_floor_forward xs ys
          origin_row origin_column previous_row previous_column previous_path) as previous_bounds.
        destruct previous_bounds as [origin_le_previous_row origin_le_previous_column].
        assert (new_column_eq_barrier : previous_column + 1 = barrier_column) by lia.
        destruct (Z_le_gt_dec barrier_row previous_row) as [barrier_le_previous_row | barrier_gt_previous_row].
        -- exact (induction_hypothesis origin_row_le_barrier origin_column_le_barrier
            barrier_row_floor barrier_row_peak scanned_rows scanned_columns barrier_column_floor
            (or_introl barrier_le_previous_row)).
        -- assert (previous_row_lt_barrier : previous_row < barrier_row) by lia.
           pose proof (scanned_rows previous_row origin_le_previous_row previous_row_lt_barrier) as row_bound.
           rewrite new_column_eq_barrier in next_lt.
           lia.
Qed.
Lemma LessPath_no_row_before_cursor__scan_failure_before_floor_forward :
  forall (xs ys : list Z) (origin_row origin_column barrier_row barrier_column
    upper_column column_peak current_row current_column : Z),
    LessPath xs ys origin_row origin_column 1 current_row current_column ->
    origin_row <= barrier_row ->
    upper_column < barrier_column ->
    current_column <= upper_column ->
    barrier_row <= current_row ->
    column_peak <= Znth barrier_row xs 0 ->
    (forall column, origin_column <= column -> column < barrier_column ->
      Znth column ys 0 <= column_peak) ->
    False.
Proof.
  intros xs ys origin_row origin_column barrier_row barrier_column upper_column column_peak
    current_row current_column path.
  induction path as
    [ start_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt
    | previous_row previous_column previous_path induction_hypothesis next_lt ].
  - intros origin_row_le_barrier upper_lt_barrier current_le_upper barrier_le_start_row
      barrier_row_peak scanned_columns.
    assert (origin_row_eq_barrier : origin_row = barrier_row) by lia.
    assert (origin_column_lt_barrier : origin_column < barrier_column) by lia.
    pose proof (scanned_columns origin_column ltac:(lia) origin_column_lt_barrier) as column_bound.
    rewrite origin_row_eq_barrier in start_lt.
    lia.
  - intros origin_row_le_barrier upper_lt_barrier current_le_upper barrier_le_current_row
      barrier_row_peak scanned_columns.
    destruct (Z_le_gt_dec barrier_row previous_row) as [barrier_le_previous_row | barrier_gt_previous_row].
    + exact (induction_hypothesis origin_row_le_barrier upper_lt_barrier current_le_upper
        barrier_le_previous_row barrier_row_peak scanned_columns).
    + pose proof (LessPath_forward_bounds__scan_failure_before_floor_forward xs ys
        origin_row origin_column previous_row previous_column previous_path) as previous_bounds.
      destruct previous_bounds as [origin_le_previous_row origin_le_previous_column].
      assert (new_row_eq_barrier : previous_row + 1 = barrier_row) by lia.
      assert (previous_column_lt_barrier : previous_column < barrier_column) by lia.
      pose proof (scanned_columns previous_column origin_le_previous_column previous_column_lt_barrier) as column_bound.
      rewrite new_row_eq_barrier in next_lt.
      lia.
  - intros origin_row_le_barrier upper_lt_barrier current_le_upper barrier_le_current_row
      barrier_row_peak scanned_columns.
    assert (previous_column_le_upper : previous_column <= upper_column) by lia.
    exact (induction_hypothesis origin_row_le_barrier upper_lt_barrier previous_column_le_upper
      barrier_le_current_row barrier_row_peak scanned_columns).
Qed.
Lemma before_cursor_add_forward__scan_add_columns : forall origin cursor index,
  BeforeCursor origin (cursor + 1) 1 index ->
  BeforeCursor origin cursor 1 index \/ index = cursor.
Proof.
  unfold BeforeCursor; intros.
  destruct (Z.eq_dec index cursor); [right | left]; lia.
Qed.
Lemma before_cursor_add_backward__scan_add_columns : forall origin cursor index,
  BeforeCursor origin (cursor - 1) (-1) index ->
  BeforeCursor origin cursor (-1) index \/ index = cursor.
Proof.
  unfold BeforeCursor; intros.
  destruct (Z.eq_dec index cursor); [right | left]; lia.
Qed.
Lemma less_path_column_forward__scan_add_columns : forall x y origin_row origin_column row start finish,
  LessPath x y origin_row origin_column 1 row start ->
  start <= finish ->
  (forall column, start < column -> column <= finish ->
    Znth row x 0 < Znth column y 0) ->
  LessPath x y origin_row origin_column 1 row finish.
Proof.
  intros x y origin_row origin_column row start finish Hpath Hstart Hbound.
  assert (Haux : forall (distance : nat) (begin_column : Z),
    LessPath x y origin_row origin_column 1 row begin_column ->
    (forall column, begin_column < column ->
      column <= begin_column + Z.of_nat distance ->
      Znth row x 0 < Znth column y 0) ->
    LessPath x y origin_row origin_column 1 row (begin_column + Z.of_nat distance)).
  { induction distance as [|distance IH]; intros begin_column Hbegin Hrange.
    - simpl. replace (begin_column + 0) with begin_column by lia. exact Hbegin.
    - rewrite Nat2Z.inj_succ in *.
      assert (Hnext : LessPath x y origin_row origin_column 1 row (begin_column + 1)).
      { eapply LessPathColumn with (row := row) (column := begin_column);
          [exact Hbegin | apply Hrange; lia]. }
      replace (begin_column + Z.succ (Z.of_nat distance))
        with (begin_column + 1 + Z.of_nat distance) by lia.
      apply (IH (begin_column + 1) Hnext).
      intros column Hlower Hupper.
      apply Hrange; lia. }
  assert (Hdistance : start + Z.of_nat (Z.to_nat (finish - start)) = finish).
  { pose proof (Z2Nat.id (finish - start) ltac:(lia)). lia. }
  pose proof (Haux (Z.to_nat (finish - start)) start Hpath) as Hresult.
  rewrite Hdistance in Hresult.
  apply Hresult.
  intros column Hlower Hupper.
  apply Hbound; lia.
Qed.
Lemma less_path_column_backward__scan_add_columns : forall x y origin_row origin_column row start finish,
  LessPath x y origin_row origin_column (-1) row start ->
  finish <= start ->
  (forall column, finish <= column -> column < start ->
    Znth row x 0 < Znth column y 0) ->
  LessPath x y origin_row origin_column (-1) row finish.
Proof.
  intros x y origin_row origin_column row start finish Hpath Hfinish Hbound.
  assert (Haux : forall (distance : nat) (begin_column : Z),
    LessPath x y origin_row origin_column (-1) row begin_column ->
    (forall column, begin_column - Z.of_nat distance <= column ->
      column < begin_column ->
      Znth row x 0 < Znth column y 0) ->
    LessPath x y origin_row origin_column (-1) row (begin_column - Z.of_nat distance)).
  { induction distance as [|distance IH]; intros begin_column Hbegin Hrange.
    - simpl. replace (begin_column - 0) with begin_column by lia. exact Hbegin.
    - rewrite Nat2Z.inj_succ in *.
      assert (Hnext : LessPath x y origin_row origin_column (-1) row (begin_column - 1)).
      { replace (begin_column - 1) with (begin_column + -1) by lia.
        eapply LessPathColumn with (row := row) (column := begin_column);
          [exact Hbegin | apply Hrange; lia]. }
      replace (begin_column - Z.succ (Z.of_nat distance))
        with (begin_column - 1 - Z.of_nat distance) by lia.
      apply (IH (begin_column - 1) Hnext).
      intros column Hlower Hupper.
      apply Hrange; lia. }
  assert (Hdistance : start - Z.of_nat (Z.to_nat (start - finish)) = finish).
  { pose proof (Z2Nat.id (start - finish) ltac:(lia)). lia. }
  pose proof (Haux (Z.to_nat (start - finish)) start Hpath) as Hresult.
  rewrite Hdistance in Hresult.
  apply Hresult.
  intros column Hlower Hupper.
  apply Hbound; lia.
Qed.
Lemma alignment_frontier_add_greater_column_forward__scan_add_columns : forall x y first_row first_column row_cursor column current peak,
  AlignmentFrontier x y first_row first_column row_cursor column 1 current peak ->
  current < Znth column y 0 ->
  peak < Znth column y 0 ->
  column + 1 <> first_column ->
  (column = first_column -> row_cursor - 1 = first_row) ->
  current = Znth (row_cursor - 1) x 0 ->
  AlignmentFrontier x y first_row first_column row_cursor (column + 1) 1 current (Znth column y 0).
Proof.
  intros x y first_row first_column row_cursor column current peak Hold Hnew Hpeak Hnewne Hemptyrow Hrowvalue.
  unfold AlignmentFrontier in Hold |- *.
  destruct Hold as [Hrowlower [Hrowwitness [Hcolumnrange Hcolumnwitness]]].
  split; [exact Hrowlower |].
  split; [exact Hrowwitness |].
  split.
  - intros index Hindex.
    apply before_cursor_add_forward__scan_add_columns in Hindex.
    destruct Hindex as [Holdindex | Heqindex].
    + destruct (Hcolumnrange index Holdindex) as [Hlow Hhigh].
      split; [exact Hlow | lia].
    + subst index; split; [exact Hnew | lia].
  - destruct (Z.eqb (column + 1) first_column) eqn:Hnewempty.
    + exfalso; apply Hnewne; apply Z.eqb_eq; exact Hnewempty.
    + destruct (Z.eqb column first_column) eqn:Holdempty.
      * apply Z.eqb_eq in Holdempty.
        exists column.
        split.
        { unfold BeforeCursor. rewrite Holdempty. lia. }
        split; [reflexivity |].
        assert (Hrowendpoint : row_cursor - 1 = first_row) by (apply Hemptyrow; exact Holdempty).
        rewrite Hrowendpoint, Holdempty.
        apply LessPathStart.
        rewrite <- Hrowendpoint, <- Holdempty, <- Hrowvalue.
        exact Hnew.
      *
        destruct Hcolumnwitness as [old_peak [Holdpeak [Hpeakvalue Holdpath]]].
        exists column.
        split.
        { unfold BeforeCursor. unfold BeforeCursor in Holdpeak. lia. }
        split; [reflexivity |].
        assert (Holdle : old_peak <= column) by (unfold BeforeCursor in Holdpeak; lia).
        eapply less_path_column_forward__scan_add_columns; [exact Holdpath | exact Holdle |].
        intros intermediate Hlower Hupper.
        destruct (Z.eq_dec intermediate column) as [Heqmid | Hneqmid].
        { subst intermediate; rewrite <- Hrowvalue; exact Hnew. }
        { assert (Holdmid : BeforeCursor first_column column 1 intermediate).
          { unfold BeforeCursor. unfold BeforeCursor in Holdpeak. lia. }
          rewrite <- Hrowvalue.
          exact (proj1 (Hcolumnrange intermediate Holdmid)). }
Qed.
Lemma alignment_frontier_add_greater_column_backward__scan_add_columns : forall x y first_row first_column row_cursor column current peak,
  AlignmentFrontier x y first_row first_column row_cursor column (-1) current peak ->
  current < Znth column y 0 ->
  peak < Znth column y 0 ->
  column - 1 <> first_column ->
  (column = first_column -> row_cursor - (-1) = first_row) ->
  current = Znth (row_cursor - (-1)) x 0 ->
  AlignmentFrontier x y first_row first_column row_cursor (column - 1) (-1) current (Znth column y 0).
Proof.
  intros x y first_row first_column row_cursor column current peak Hold Hnew Hpeak Hnewne Hemptyrow Hrowvalue.
  unfold AlignmentFrontier in Hold |- *.
  destruct Hold as [Hrowlower [Hrowwitness [Hcolumnrange Hcolumnwitness]]].
  split; [exact Hrowlower |].
  split; [exact Hrowwitness |].
  split.
  - intros index Hindex.
    apply before_cursor_add_backward__scan_add_columns in Hindex.
    destruct Hindex as [Holdindex | Heqindex].
    + destruct (Hcolumnrange index Holdindex) as [Hlow Hhigh].
      split; [exact Hlow | lia].
    + subst index; split; [exact Hnew | lia].
  - destruct (Z.eqb (column - 1) first_column) eqn:Hnewempty.
    + exfalso; apply Hnewne; apply Z.eqb_eq; exact Hnewempty.
    + destruct (Z.eqb column first_column) eqn:Holdempty.
      * apply Z.eqb_eq in Holdempty.
        exists column.
        split.
        { unfold BeforeCursor. rewrite Holdempty. lia. }
        split; [reflexivity |].
        assert (Hrowendpoint : row_cursor - (-1) = first_row) by (apply Hemptyrow; exact Holdempty).
        rewrite Hrowendpoint, Holdempty.
        apply LessPathStart.
        rewrite <- Hrowendpoint, <- Holdempty, <- Hrowvalue.
        exact Hnew.
      *
        destruct Hcolumnwitness as [old_peak [Holdpeak [Hpeakvalue Holdpath]]].
        exists column.
        split.
        { unfold BeforeCursor. unfold BeforeCursor in Holdpeak. lia. }
        split; [reflexivity |].
        assert (Hfinishle : column <= old_peak) by (unfold BeforeCursor in Holdpeak; lia).
        eapply less_path_column_backward__scan_add_columns; [exact Holdpath | exact Hfinishle |].
        intros intermediate Hlower Hupper.
        destruct (Z.eq_dec intermediate column) as [Heqmid | Hneqmid].
        { subst intermediate; rewrite <- Hrowvalue; exact Hnew. }
        { assert (Holdmid : BeforeCursor first_column column (-1) intermediate).
          { unfold BeforeCursor. unfold BeforeCursor in Holdpeak. lia. }
          rewrite <- Hrowvalue.
          exact (proj1 (Hcolumnrange intermediate Holdmid)). }
Qed.
Lemma alignment_frontier_add_nongreater_column_forward__scan_add_columns : forall x y first_row first_column row_cursor column current peak,
  AlignmentFrontier x y first_row first_column row_cursor column 1 current peak ->
  Znth column y 0 <= peak ->
  current < Znth column y 0 ->
  0 <= current ->
  column + 1 <> first_column ->
  AlignmentFrontier x y first_row first_column row_cursor (column + 1) 1 current peak.
Proof.
  intros x y first_row first_column row_cursor column current peak Hold Hnewle Hnewgt Hcurrent Hnewne.
  unfold AlignmentFrontier in Hold |- *.
  destruct Hold as [Hrowlower [Hrowwitness [Hcolumnrange Hcolumnwitness]]].
  split; [exact Hrowlower |].
  split; [exact Hrowwitness |].
  split.
  - intros index Hindex.
    apply before_cursor_add_forward__scan_add_columns in Hindex.
    destruct Hindex as [Holdindex | Heqindex].
    + exact (Hcolumnrange index Holdindex).
    + subst index; split; [exact Hnewgt | exact Hnewle].
  - destruct (Z.eqb (column + 1) first_column) eqn:Hnewempty.
    + exfalso; apply Hnewne; apply Z.eqb_eq; exact Hnewempty.
    + destruct (Z.eqb column first_column) eqn:Holdempty.
      *
        exfalso; lia.
      *
        destruct Hcolumnwitness as [old_peak [Holdpeak [Hpeakvalue Holdpath]]].
        exists old_peak.
        split.
        { unfold BeforeCursor. unfold BeforeCursor in Holdpeak. lia. }
        split; [exact Hpeakvalue | exact Holdpath].
Qed.
Lemma alignment_frontier_add_nongreater_column_backward__scan_add_columns : forall x y first_row first_column row_cursor column current peak,
  AlignmentFrontier x y first_row first_column row_cursor column (-1) current peak ->
  Znth column y 0 <= peak ->
  current < Znth column y 0 ->
  0 <= current ->
  column - 1 <> first_column ->
  AlignmentFrontier x y first_row first_column row_cursor (column - 1) (-1) current peak.
Proof.
  intros x y first_row first_column row_cursor column current peak Hold Hnewle Hnewgt Hcurrent Hnewne.
  unfold AlignmentFrontier in Hold |- *.
  destruct Hold as [Hrowlower [Hrowwitness [Hcolumnrange Hcolumnwitness]]].
  split; [exact Hrowlower |].
  split; [exact Hrowwitness |].
  split.
  - intros index Hindex.
    apply before_cursor_add_backward__scan_add_columns in Hindex.
    destruct Hindex as [Holdindex | Heqindex].
    + exact (Hcolumnrange index Holdindex).
    + subst index; split; [exact Hnewgt | exact Hnewle].
  - destruct (Z.eqb (column - 1) first_column) eqn:Hnewempty.
    + exfalso; apply Hnewne; apply Z.eqb_eq; exact Hnewempty.
    + destruct (Z.eqb column first_column) eqn:Holdempty.
      *
        exfalso; lia.
      *
        destruct Hcolumnwitness as [old_peak [Holdpeak [Hpeakvalue Holdpath]]].
        exists old_peak.
        split.
        { unfold BeforeCursor. unfold BeforeCursor in Holdpeak. lia. }
        split; [exact Hpeakvalue | exact Holdpath].
Qed.
Lemma AlignmentFrontier_reverse_row__scan_enter_columns_reverse :
  forall (x y : list Z)
    (first_row first_column row_cursor column_cursor step row_floor column_peak new_row new_cursor column_cursor' : Z),
    step = -1 ->
    new_row = row_cursor ->
    first_row >= row_cursor ->
    Znth new_row x 0 < row_floor ->
    column_cursor' = column_cursor ->
    new_cursor = new_row - 1 ->
    (forall row, BeforeCursor first_row row_cursor step row -> row_floor <= Znth row x 0) ->
    (forall column, BeforeCursor first_column column_cursor step column ->
      row_floor < Znth column y 0 <= column_peak) ->
    (if Z.eqb column_cursor first_column
     then column_peak = -1
     else exists column,
        BeforeCursor first_column column_cursor step column /\
        column_peak = Znth column y 0 /\
        LessPath x y first_row first_column step (row_cursor - step) column) ->
    AlignmentFrontier x y first_row first_column new_cursor column_cursor' (-1) (Znth new_row x 0) column_peak.
Proof.
  intros x y first_row first_column row_cursor column_cursor step row_floor column_peak new_row new_cursor column_cursor'
    Hstep Hnew Hdir Hstrict Hcol Hnewc Holdfloor Holdcolumns Holdpeak.
  subst step. subst new_row. subst column_cursor'. subst new_cursor.
  unfold AlignmentFrontier.
  split; [| split; [| split]].
  - intros row' Hbefore.
    unfold BeforeCursor in Hbefore.
    unfold BeforeCursor in Holdfloor.
    assert (row' = row_cursor \/ BeforeCursor first_row row_cursor (-1) row') as Hcases; [unfold BeforeCursor; lia |].
    destruct Hcases as [-> | Holdbefore]; [lia |].
    specialize (Holdfloor row' Holdbefore).
    lia.
  - destruct (Z.eqb (row_cursor - 1) first_row) eqn:Hsent.
    + apply Z.eqb_eq in Hsent.
      lia.
    + apply Z.eqb_neq in Hsent.
      exists row_cursor. unfold BeforeCursor. lia.
  - intros column' Hbefore.
    specialize (Holdcolumns column' Hbefore).
    split; [lia | exact (proj2 Holdcolumns)].
  - destruct (Z.eqb column_cursor first_column) eqn:Hempty.
    + apply Z.eqb_eq in Hempty. subst column_cursor.
      exact Holdpeak.
    + apply Z.eqb_neq in Hempty.
      destruct Holdpeak as [column' [Hbefore' [Hmax Hpath]]].
      exists column'. split; [assumption |]. split; [assumption |].
      assert (row_floor < Znth column' y 0) as Hfloorlt by (apply Holdcolumns in Hbefore'; exact (proj1 Hbefore')).
      assert (Znth row_cursor x 0 < Znth column' y 0) as Hnewlt by lia.
      assert (Znth (row_cursor - -1 + -1) x 0 < Znth column' y 0) as Hnewlt' by
        (assert (row_cursor - -1 + -1 = row_cursor) as Hrow by lia; rewrite Hrow; exact Hnewlt).
      assert (row_cursor - 1 - -1 = row_cursor - -1 + -1) as Hendpoint by lia.
      rewrite Hendpoint.
      exact (LessPathRow x y first_row first_column (-1)
        (row_cursor - -1) column' Hpath Hnewlt').
Qed.
Lemma alignment_frontier_enter_row_forward__scan_enter_columns_forward :
  forall (x y : list Z)
    (first_row first_column row column step row_floor column_peak : Z),
    step = 1 ->
    first_row <= row ->
    Znth row x 0 < row_floor ->
    AlignmentFrontier x y first_row first_column row column step row_floor column_peak ->
    AlignmentFrontier x y first_row first_column (row + 1) column 1
      (Znth row x 0) column_peak.
Proof.
  intros x y first_row first_column row column step row_floor column_peak
    Hstep Hfirst_row Hstrict Hfrontier.
  subst step.
  unfold AlignmentFrontier in Hfrontier |- *.
  destruct Hfrontier as [Hrow_lower [Hrow_attain [Hcolumn_scan Hcolumn_attain]]].
  split.
  - intros row0 Hbefore.
    destruct (Z.eq_dec row0 row) as [Hsame | Hdifferent].
    + subst row0. lia.
    + assert (Hbefore_old : BeforeCursor first_row row 1 row0) by
        (unfold BeforeCursor in Hbefore |- *; lia).
      assert (Hle := Hrow_lower row0 Hbefore_old).
      lia.
  - split.
    + destruct (Z.eqb (row + 1) first_row) eqn:Hrow_cursor.
      * exfalso. apply Z.eqb_eq in Hrow_cursor. lia.
      * try rewrite Hrow_cursor.
        exists row.
        split.
        -- unfold BeforeCursor. lia.
        -- reflexivity.
    + split.
      * intros column0 Hbefore.
        assert (Hscan := Hcolumn_scan column0 Hbefore).
        destruct Hscan as [Hfloor_lt Hle_peak].
        split; lia.
      * destruct (Z.eqb column first_column) eqn:Hcolumn_cursor.
        -- try rewrite Hcolumn_cursor in Hcolumn_attain.
           try rewrite Hcolumn_cursor.
           exact Hcolumn_attain.
        -- try rewrite Hcolumn_cursor in Hcolumn_attain.
           try rewrite Hcolumn_cursor.
           destruct Hcolumn_attain as [column_peak_witness [Hbefore_peak [Hpeak_eq Hpath_old]]].
           exists column_peak_witness.
           split; [exact Hbefore_peak |].
           split; [exact Hpeak_eq |].
           assert (Hscan_peak := Hcolumn_scan column_peak_witness Hbefore_peak).
           destruct Hscan_peak as [Hfloor_peak _].
           assert (Hpath_old' :
             LessPath x y first_row first_column 1
               (row + 1 - 1 - 1) column_peak_witness) by
             (replace (row + 1 - 1 - 1) with (row - 1) by lia;
              exact Hpath_old).
           assert (Hstep_path :
             Znth ((row + 1 - 1 - 1) + 1) x 0 <
               Znth column_peak_witness y 0) by
             (replace ((row + 1 - 1 - 1) + 1) with row by lia; lia).
           assert (Hstepped :
             LessPath x y first_row first_column 1 ((row + 1 - 1 - 1) + 1)
               column_peak_witness) by
             (eapply LessPathRow; [exact Hpath_old' | exact Hstep_path]).
           assert (Htarget_row : ((row + 1 - 1 - 1) + 1) = (row + 1 - 1)) by lia.
           rewrite Htarget_row in Hstepped.
           exact Hstepped.
Qed.
Lemma AlignmentFrontier_reverse_advance_unchanged__scan_advance_rows_reverse :
  forall (x y : list Z) (first_row first_column row_cursor column_cursor row_floor column_peak : Z),
    row_cursor <> first_row ->
    row_cursor + -1 <> first_row ->
    row_floor <= Znth row_cursor x 0 ->
    Znth row_cursor x 0 < column_peak ->
    AlignmentFrontier x y first_row first_column row_cursor column_cursor (-1) row_floor column_peak ->
    AlignmentFrontier x y first_row first_column (row_cursor + -1) column_cursor (-1) row_floor column_peak.
Proof.
  intros x y first_row first_column row_cursor column_cursor row_floor column_peak
    Hold Hnew Hfloor Hpeak Hfrontier.
  unfold AlignmentFrontier in Hfrontier |- *.
  destruct Hfrontier as [Hrow_bound [Hrow_attain [Hcol_bound Hcol_attain]]].
  split.
  - intros row' Hbefore.
    destruct (Z.eq_dec row' row_cursor) as [Heq | Hne].
    + subst row'. exact Hfloor.
    + apply Hrow_bound.
      unfold BeforeCursor in Hbefore |- *.
      lia.
  - split.
    + destruct (Z.eqb (row_cursor + -1) first_row) eqn:Hnew_empty.
      * apply Z.eqb_eq in Hnew_empty. contradiction Hnew.
      * destruct (Z.eqb row_cursor first_row) eqn:Hold_empty.
        -- apply Z.eqb_eq in Hold_empty. contradiction Hold.
        -- destruct Hrow_attain as [row' [Hbefore Hattain]].
           exists row'.
           split.
           ++ unfold BeforeCursor in Hbefore |- *. lia.
           ++ exact Hattain.
    + split.
      * exact Hcol_bound.
      * destruct (Z.eqb column_cursor first_column) eqn:Hcol_empty.
        -- exact Hcol_attain.
        -- destruct Hcol_attain as [column' [Hbefore [Hpeak_eq Hpath]]].
           exists column'.
           split; [exact Hbefore |].
           split; [exact Hpeak_eq |].
           assert (Hrow_lt : Znth row_cursor x 0 < Znth column' y 0) by lia.
           replace ((row_cursor + -1) - -1) with row_cursor by lia.
           assert (Hstep : (row_cursor - -1) + -1 = row_cursor) by lia.
           rewrite <- Hstep.
           eapply LessPathRow.
           ++ exact Hpath.
           ++ rewrite Hstep. exact Hrow_lt.
Qed.
