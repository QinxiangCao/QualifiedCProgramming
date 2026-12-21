From Stdlib Require Import Lia.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1074 Require Import p1074_goal.
Import naive_C_Rules.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1074 Require Import p1074_lib.
Local Open Scope sac.

Lemma nonzero_set_blank_legal : forall b r c d (inh : list Z),
  SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell b r c = 0 -> DigitAbsentFromRowColumnAndBox b r c d ->
  NonzeroDigitsRespectSudokuRules b ->
  NonzeroDigitsRespectSudokuRules
    (replace_Znth r (replace_Znth c d (Znth r b inh)) b).
Proof.
  intros b r c d inh Hshape Hr Hc Hblank Habs Hrules.
  rewrite (set_board_cell_inhab b r c d inh) by assumption.
  destruct Habs as [Hd Hforall].
  unfold NonzeroDigitsRespectSudokuRules in *.
  intros x y u v Hx Hy Hu Hv Hdiff Hnz Hnear.
  destruct (Z.eq_dec x r) as [Hxr | Hxr];
  destruct (Z.eq_dec y c) as [Hyc | Hyc].
  - subst x y.
    destruct (Z.eq_dec u r) as [Hur | Hur];
    destruct (Z.eq_dec v c) as [Hvc | Hvc].
    + subst u v; destruct Hdiff as [Hne | Hne]; contradiction.
    + subst u.
      rewrite board_cell_set_same in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply not_eq_sym; apply Hforall; assumption.
    + rewrite board_cell_set_same in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply not_eq_sym; apply Hforall; assumption.
    + rewrite board_cell_set_same in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply not_eq_sym; apply Hforall; assumption.
  - subst x.
    destruct (Z.eq_dec u r) as [Hur | Hur];
    destruct (Z.eq_dec v c) as [Hvc | Hvc].
    + subst u v.
      rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hforall;
      [ assumption | assumption
      | destruct Hnear as [Heqrow | [Heqcol | [Hboxrow Hboxcol]]];
        [ left; symmetry; exact Heqrow
        | right; left; symmetry; exact Heqcol
        | right; right; split; symmetry; assumption ] ].
    + subst u.
      rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
    + rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
    + rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
  - destruct (Z.eq_dec u r) as [Hur | Hur];
    destruct (Z.eq_dec v c) as [Hvc | Hvc].
    + subst u v.
      rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hforall;
      [ assumption | assumption
      | destruct Hnear as [Heqrow | [Heqcol | [Hboxrow Hboxcol]]];
        [ left; symmetry; exact Heqrow
        | right; left; symmetry; exact Heqcol
        | right; right; split; symmetry; assumption ] ].
    + subst u.
      rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
    + rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
    + rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
  - destruct (Z.eq_dec u r) as [Hur | Hur];
    destruct (Z.eq_dec v c) as [Hvc | Hvc].
    + subst u v.
      rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hforall;
      [ assumption | assumption
      | destruct Hnear as [Heqrow | [Heqcol | [Hboxrow Hboxcol]]];
        [ left; symmetry; exact Heqrow
        | right; left; symmetry; exact Heqcol
        | right; right; split; symmetry; assumption ] ].
    + subst u.
      rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
    + rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
    + rewrite board_cell_set_other in Hnz by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hrules; assumption.
Qed.

Lemma valid_board_set_blank_inhab : forall b r c d (inh : list Z),
  SudokuBoardWithDigitsOrBlanks b -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell b r c = 0 -> 1 <= d <= 9 ->
  SudokuBoardWithDigitsOrBlanks
    (replace_Znth r (replace_Znth c d (Znth r b inh)) b).
Proof.
  intros b r c d inh Hb Hr Hc Hblank Hd.
  rewrite (set_board_cell_inhab b r c d inh (proj1 Hb) Hr Hc).
  apply valid_board_set_blank; assumption.
Qed.

Lemma valid_board_set_zero_inhab : forall b r c (inh : list Z),
  SudokuBoardWithDigitsOrBlanks b -> 0 <= r < 9 -> 0 <= c < 9 ->
  SudokuBoardWithDigitsOrBlanks
    (replace_Znth r (replace_Znth c 0 (Znth r b inh)) b).
Proof.
  intros b r c inh Hb Hr Hc.
  rewrite (set_board_cell_inhab b r c 0 inh (proj1 Hb) Hr Hc).
  apply valid_board_set_zero; assumption.
Qed.

Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?A && ?B => apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | _ => cancel
  end.

Ltac qcp_fast_parts_last leaf last :=
  lazymatch goal with
  | |- _ |-- ?A && ?B =>
      lazymatch A with
      | “ _ ” => apply _derivable1_andp_intros; qcp_fast_parts_last leaf last
      | _ => fail
      end
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | _ => last
  end.

Ltac qcp_int_array2_read board base row column row_default :=
  pre_process_default;
  cbn [poly_store poly_undef_store];
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i base row 9 9 board);
  [ dump_pre_spatial; lia
  | cancel (IntArray2.missing_i base row 0 9 9 board);
    rewrite (Znth_indep board row [] row_default) by lia;
    change (IntArray2.ElemArray.full (IntArray2.row_addr base 9 row) 9
        (Znth row board row_default)) with
      (IntArray.full (base + row * 9 * sizeof(INT)) 9
        (Znth row board row_default));
    replace (base + row * 9 * sizeof(INT)) with
      (base + row * (9 * sizeof(INT))) by nia;
    sep_apply_l_atomic (IntArray.full_split_to_missing_i
        (base + row * (9 * sizeof(INT))) column 9 (Znth row board row_default) 0);
    [ dump_pre_spatial; lia
    | cancel (IntArray.missing_i (base + row * (9 * sizeof(INT))) column 0 9
        (Znth row board row_default));
      cbn [poly_store poly_undef_store];
      cancel ] ].

Ltac qcp_int_array2_read_any board base row column row_default :=
  pre_process_default;
  cbn [poly_store poly_undef_store];
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i base row 9 9 board);
  [ dump_pre_spatial; lia
  | cancel (IntArray2.missing_i base row 0 9 9 board);
    rewrite (Znth_indep board row [] row_default) by lia;
    change (IntArray2.ElemArray.full (IntArray2.row_addr base 9 row) 9
        (Znth row board row_default)) with
      (IntArray.full (base + row * 9 * sizeof(INT)) 9
        (Znth row board row_default));
    replace (base + row * 9 * sizeof(INT)) with
      (base + row * (9 * sizeof(INT))) by nia;
    sep_apply_l_atomic (IntArray.full_split_to_missing_i
        (base + row * (9 * sizeof(INT))) column 9 (Znth row board row_default) 0);
    [ dump_pre_spatial; lia
    | cancel (IntArray.missing_i (base + row * (9 * sizeof(INT))) column 0 9
        (Znth row board row_default));
      cbn [poly_store poly_undef_store];
      sep_apply_l_atomic (store_int_undef_store_int
        ((base + row * (9 * sizeof(INT))) + column * sizeof(INT))
        (Znth column (Znth row board row_default) 0));
      cancel ] ].

Ltac qcp_floor_bound :=
  lazymatch goal with
  | |- context [((?x ÷ 3) * 3)] =>
      assert (0 <= (x ÷ 3) * 3 <= 6);
      [ assert (0 <= x ÷ 3) by (apply Z.quot_le_lower_bound; lia);
        assert (x ÷ 3 < 3) by (apply Z.quot_lt_upper_bound; lia);
        nia
      | nia ]
  end.

Ltac qcp_min_once :=
  match goal with
  | |- context [Z.min ?a ?b] =>
      let Hmin := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[_ Hmin] | [_ Hmin]]; rewrite Hmin in *
  end.

Ltac qcp_min_solve :=
  unfold cell_weight;
  repeat qcp_min_once;
  lia.

Ltac qcp_znth_to_board :=
  lazymatch goal with
  | H : Znth ?c (Znth ?r ?b ?inh) 0 = ?v, Hb : SudokuBoardWithDigitsOrBlanks ?b
    |- board_cell ?b ?r ?c = ?v =>
      unfold board_cell;
      assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 Hb)));
      rewrite (Znth_indep b r [] inh) by lia;
      exact H
  | H : Znth ?c (Znth ?r ?b ?inh) 0 <> ?v, Hb : SudokuBoardWithDigitsOrBlanks ?b
    |- board_cell ?b ?r ?c <> ?v =>
      let Hcell := fresh "Hcell" in
      intro Hcell; apply H; unfold board_cell in Hcell;
      assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 Hb)));
      rewrite (Znth_indep b r [] inh) in Hcell by lia;
      exact Hcell
  end.

Ltac qcp_finite_compute :=
  lazymatch goal with
  | |- context [count_legal_digits_below ?b ?r ?c 1] =>
      unfold count_legal_digits_below; vm_compute; reflexivity
  | |- context [score_of_scanned_cells ?b 0 0] =>
      unfold score_of_scanned_cells, CellInRowMajorPrefix; cbn; reflexivity
  end.

Ltac qcp_count_step :=
  lazymatch goal with
  | Hcnt : ?n = count_legal_digits_below ?b ?r ?c ?d,
    Hnot : ~ DigitAbsentFromRowColumnAndBox ?b ?r ?c ?d
    |- ?n = count_legal_digits_below ?b ?r ?c (?d + 1) =>
      pose proof (count_legal_digits_below_step b r c d) as Hstep;
      assert (Hrange : 1 <= d < 10) by lia;
      specialize (Hstep Hrange);
      destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d)) as [Ha | Hna];
      [ contradiction | rewrite Hcnt; rewrite Hstep; cbn; lia ]
  | Hcnt : ?n = count_legal_digits_below ?b ?r ?c ?d,
    Ha : DigitAbsentFromRowColumnAndBox ?b ?r ?c ?d
    |- ?n + 1 = count_legal_digits_below ?b ?r ?c (?d + 1) =>
      pose proof (count_legal_digits_below_step b r c d) as Hstep;
      assert (Hrange : 1 <= d < 10) by lia;
      specialize (Hstep Hrange);
      destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d)) as [Ha' | Hna'];
      [ rewrite Hcnt; rewrite Hstep; cbn; lia | contradiction ]
  end.

Ltac qcp_shape_from_board :=
  lazymatch goal with
  | H : SudokuBoardWithDigitsOrBlanks ?b |- SudokuBoardShape ?b => exact (proj1 H)
  end.

Ltac qcp_digits_from_board :=
  lazymatch goal with
  | H : SudokuBoardWithDigitsOrBlanks ?b
    |- forall (r : Z) (c : Z), _ -> _ =>
      intros r c Hrange;
      apply (proj2 H r c);
      repeat destruct Hrange;
      repeat split; try assumption; try lia
  end.

Ltac qcp_shape_set_inhab :=
  lazymatch goal with
  | H : SudokuBoardWithDigitsOrBlanks ?b
    |- SudokuBoardShape
        (replace_Znth ?r (replace_Znth ?c ?d (Znth ?r ?b ?inh)) ?b) =>
      let Hr := fresh "Hr" in
      let Hc := fresh "Hc" in
      assert (Hr : 0 <= r < 9) by lia;
      assert (Hc : 0 <= c < 9) by lia;
      rewrite (set_board_cell_inhab b r c d inh (proj1 H) Hr Hc);
      apply set_board_cell_shape; [exact (proj1 H) | exact Hr | exact Hc]
  end.

Ltac qcp_digits_set_inhab :=
  lazymatch goal with
  | H : SudokuBoardWithDigitsOrBlanks ?b
    |- forall (r0 : Z) (c0 : Z), _ -> _ =>
      intros r0 c0 Hrange;
      lazymatch goal with
      | |- context
          [replace_Znth ?r (replace_Znth ?c ?d (Znth ?r ?b0 ?inh)) ?b0] =>
          assert (Hbnew : SudokuBoardWithDigitsOrBlanks
            (replace_Znth r (replace_Znth c d (Znth r b0 inh)) b0)) by
            first [ solve [apply valid_board_set_blank_inhab; try assumption; lia]
                  | solve [apply valid_board_set_zero_inhab; try assumption; lia] ];
          apply (proj2 Hbnew r0 c0);
          repeat destruct Hrange;
          repeat split; try assumption; try lia
      end
  end.

Ltac qcp_nonzero_set_blank_legal :=
  lazymatch goal with
  | H : SudokuBoardWithDigitsOrBlanks ?b
    |- NonzeroDigitsRespectSudokuRules
        (replace_Znth ?r (replace_Znth ?c ?d (Znth ?r ?b ?inh)) ?b) =>
      apply nonzero_set_blank_legal;
      [ exact (proj1 H) | lia | lia | assumption | assumption | assumption ]
  end.

Ltac qcp_rules_full_from_scan :=
  lazymatch goal with
  | H : ScannedCluesRespectSudokuRules ?b ?row 0
    |- NonzeroDigitsRespectSudokuRules ?b =>
      apply (scanned_rules_full b row);
      [ qcp_shape_from_board | lia | lia | exact H ]
  end.

Ltac qcp_znth_bounds_from_board :=
  lazymatch goal with
  | Hnz : Znth ?c (Znth ?r ?b inhabitant) 0 <> 0,
    Hb : SudokuBoardWithDigitsOrBlanks ?b
    |- context [Znth ?c (Znth ?r ?b inhabitant) 0] =>
      let Hcell := fresh "Hcell" in
      let Hlenb := fresh "Hlenb" in
      assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 Hb)));
      assert (Hcell : board_cell b r c = Znth c (Znth r b inhabitant) 0) by
        (unfold board_cell; rewrite (Znth_indep b r [] inhabitant) by lia; reflexivity);
      rewrite <- Hcell in *;
      assert (Hbnd := (proj2 Hb r c ltac:(lia) ltac:(lia)));
      lia
  end.

Ltac qcp_board_from_parts :=
  lazymatch goal with
  | Hs : SudokuBoardShape ?b, Hd : forall _ _, _ |- SudokuBoardWithDigitsOrBlanks ?b =>
      unfold SudokuBoardWithDigitsOrBlanks; split; [exact Hs | exact Hd]
  end.

Ltac qcp_score_row :=
  lazymatch goal with
  | Htot : ?total = score_of_scanned_cells ?b ?i ?j |- ?total = score_of_scanned_cells ?b (?i + 1) 0 =>
      assert (Hj : j = 9) by lia; subst j; rewrite (score_scanned_row_step b i); exact Htot
  | |- score_of_scanned_cells ?b (?i + 1) 0 = score_of_scanned_cells ?b ?i ?j =>
      assert (Hj : j = 9) by lia; subst j; apply score_scanned_row_step
  end.

Ltac qcp_subset1 :=
  lazymatch goal with
  | H : forall x : Z, ?P -> ?Q x |- forall x : Z, ?P' -> ?Q x =>
      intros x Hx; apply H; repeat destruct Hx; repeat split; try assumption; try lia
  end.
Ltac qcp_subset2 :=
  lazymatch goal with
  | H : forall x y : Z, ?P -> ?Q x y |- forall x y : Z, ?P' -> ?Q x y =>
      intros x y Hxy; apply H; repeat destruct Hxy; repeat split; try assumption; try lia
  end.
Ltac qcp_step1 :=
  lazymatch goal with
  | H : forall x : Z, ?P -> ?Q x, Hnew : ?Q ?j |- forall x : Z, ?P' -> ?Q x =>
      intros x Hx; destruct (Z.eq_dec x j) as [Hxj | Hxj];
      [ subst x; exact Hnew
      | apply H; repeat destruct Hx; repeat split; try assumption; try lia ]
  end.
Ltac qcp_step_pair :=
  lazymatch goal with
  | H : forall x : Z, ?P -> ?Q x /\ ?R x, Hq : ?Q ?j, Hr : ?R ?j
    |- forall x : Z, ?P' -> ?Q x /\ ?R x =>
      intros x Hx; destruct (Z.eq_dec x j) as [Hxj | Hxj];
      [ subst x; split; assumption
      | apply H; repeat destruct Hx; repeat split; try assumption; try lia ]
  end.
Ltac qcp_step_pair_from H Hnext :=
  lazymatch type of Hnext with
  | ?Q ?j /\ ?R ?j =>
      lazymatch goal with
      | |- forall x : Z, ?P' -> ?Q x /\ ?R x =>
          intros x Hx; destruct (Z.eq_dec x j) as [Hxj | Hxj];
          [ subst x; exact Hnext
          | apply H; repeat destruct Hx; repeat split; try assumption; try lia ]
      end
  end.
Ltac qcp_step2 :=
  lazymatch goal with
  | H : forall x y : Z, ?P -> ?Q x y |- forall x y : Z, ?P' -> ?Q x y =>
      intros x y Hxy; apply H; repeat destruct Hxy; repeat split; try assumption; try lia
  end.

Ltac qcp_step_current_row :=
  lazymatch goal with
  | Hprev : forall s t : Z, ?P -> ?Q s t,
    Hrow : forall t : Z, ?Prow -> ?Q ?scan t
    |- forall s t : Z, ?Pnew -> ?Q s t =>
      intros s t Hst; destruct (Z.eq_dec s scan) as [Hs | Hs];
      [ subst s; apply Hrow; repeat destruct Hst; repeat split; try assumption; try lia
      | apply Hprev; repeat destruct Hst; repeat split; try assumption; try lia ]
  end.

Ltac qcp_pure_leaf :=
  first [ assumption | reflexivity
        | qcp_shape_from_board | qcp_shape_set_inhab
        | qcp_digits_from_board | qcp_digits_set_inhab
        | qcp_nonzero_set_blank_legal | qcp_rules_full_from_scan
        | qcp_znth_bounds_from_board
        | qcp_board_from_parts | qcp_znth_to_board
        | solve [ apply restore_cleared_cell_inhab; qcp_pure_leaf ]
        | solve [ apply set_then_clear_inhab; qcp_pure_leaf ]
        | solve [ apply blank_step_nonzero_znth; qcp_pure_leaf ]
        | solve [ apply blank_step_blank_keep_znth; qcp_pure_leaf ]
        | solve [ apply blank_step_blank_new_znth; qcp_pure_leaf ]
        | solve [ apply blank_step_nonzero; qcp_pure_leaf ]
        | solve [ apply blank_step_blank_keep; qcp_pure_leaf ]
        | solve [ apply blank_step_blank_new; qcp_pure_leaf ]
        | solve [ apply blank_row_step; qcp_pure_leaf ]
        | solve [ apply blank_full_restate; qcp_pure_leaf ]
        | solve [ apply score_scanned_cell_step_znth; qcp_pure_leaf ]
        | qcp_finite_compute | qcp_count_step | qcp_score_row | qcp_min_solve
        | solve [qcp_subset1] | solve [qcp_subset2] | solve [qcp_step_pair]
        | solve [qcp_step1] | solve [qcp_step2] | solve [qcp_step_current_row]
        | solve [ intros; repeat split; try assumption; try lia ]
        | solve [ timeout 2 lia | timeout 3 nia ]
        | qcp_floor_bound ].

Ltac qcp_pure :=
  first [
    solve [qcp_subset1] | solve [qcp_subset2] | solve [qcp_step_pair]
  | solve [qcp_step1] | solve [qcp_step2] | solve [qcp_step_current_row]
  | solve [
      intros;
      first [ qcp_pure_leaf
            | repeat match goal with
              | H : _ /\ _ |- _ => destruct H
              | H : _ \/ _ |- _ => destruct H
              | |- _ /\ _ => split
              | |- _ -> _ => intro
              end;
              first [ qcp_pure_leaf | assumption | reflexivity | qcp_floor_bound
                    | solve [ unfold BlankWithFewestLegalDigitsInPrefix in *;
                              unfold CellInRowMajorPrefix in *;
                              repeat match goal with
                              | H : _ /\ _ |- _ => destruct H
                              | H : _ \/ _ |- _ => destruct H
                              | |- _ /\ _ => split
                              | |- _ -> _ => intro
                              end;
                              first [ assumption | lia | nia | intuition lia | firstorder; try lia ] ]
                    | lia | nia | intuition lia | firstorder; try lia ] ] ] ].

Ltac qcp_spatial :=
  first [
    solve [ intros; exfalso; lia ]
  | solve [ pre_process_default; qcp_fast_parts qcp_pure_leaf ]
  | solve [ pre_process_default; repeat split_pures; dump_pre_spatial; qcp_pure_leaf ]
  | solve [ pre_process_default; split_pure_spatial; [ cancel
                                                     | repeat split_pures; dump_pre_spatial; qcp_pure_leaf ] ]
  | solve [ pre_process_default; split_pures; dump_pre_spatial;
            repeat match goal with H : _ /\ _ |- _ => destruct H end; qcp_pure_leaf ]
  | solve [ LLM_pre_process ltac:(int_auto) ]
  | solve [ LLM_pre_process ltac:(first [assumption | reflexivity | qcp_floor_bound | lia | nia]) ] ].

Ltac qcp_disj := first [ left; qcp_spatial | right; qcp_spatial ].

Ltac qcp_split_preserve :=
  repeat lazymatch goal with
  | |- _ |-- ?R =>
      lazymatch R with
      | ?A && ?B =>
          lazymatch A with
          | “ _ ” => apply _derivable1_andp_intros
          | _ => fail
          end
      | _ => fail
      end
  end.

Ltac qcp_partial target :=
  unfold target;
  lazymatch goal with
  | |- forall _, _ => fail
  | |- _ -> _ => let HP := fresh "HP" in intro HP;
      first [ qcp_spatial
            | fail ]
  end.

Ltac aggressive_pre_process :=
  timeout 5 (
    try Unfold;
    match goal with
    | |- _ \/ _ => right
    | _ => idtac
    end;
    intros).

Ltac Goal_apply_finish H :=
  first [ solve [ TT_simpl; eapply H; try eauto; try typeclasses eauto ]
        | solve [ TT_simpl; apply dump_spatial_left; eapply H; try eauto; try typeclasses eauto ] ].

Ltac Goal_apply_trivial_or_keep :=
  first [ solve [ TT_simpl; apply derivable1_refl ] | solve [ cancel ] | idtac ].

Ltac Goal_apply_remove H :=
  let rec remove :=
    lazymatch goal with
    | |- _ |-- ?A && ?B =>
        first [ apply _derivable1_andp_intros; [ Goal_apply_finish H | Goal_apply_trivial_or_keep ]
              | apply _derivable1_andp_intros; [ Goal_apply_trivial_or_keep | Goal_apply_finish H ]
              | apply _derivable1_andp_intros; [ remove | Goal_apply_trivial_or_keep ]
              | apply _derivable1_andp_intros; [ Goal_apply_trivial_or_keep | remove ] ]
    | _ => fail
    end
  in remove.

Ltac Goal_apply H :=
  first [ TT_simpl; Goal_apply_remove H
        | TT_simpl; Goal_apply_finish H
        | Goal_apply_trivial_or_keep
        | idtac ].

Ltac qcp_all target :=
  timeout 5 (
    unfold target;
    lazymatch goal with
    | |- _ \/ _ => first [ timeout 1 qcp_disj | qcp_pure ]
    | _ =>
        intros;
        lazymatch goal with
        | |- _ \/ _ => first [ timeout 1 qcp_disj | qcp_pure ]
        | |- _ |-- _ => qcp_spatial
        | _ => qcp_pure
        end
    end).

Lemma proof_of_can_place_digit_safety_wit_3_split_goal_1 : can_place_digit_safety_wit_3_split_goal_1.
Proof. qcp_all can_place_digit_safety_wit_3_split_goal_1. Qed.

Lemma proof_of_can_place_digit_safety_wit_3_split_goal_2 : can_place_digit_safety_wit_3_split_goal_2.
Proof. qcp_all can_place_digit_safety_wit_3_split_goal_2. Qed.

Lemma proof_of_can_place_digit_safety_wit_3 : can_place_digit_safety_wit_3.
Proof.
  unfold can_place_digit_safety_wit_3.
  right.
  intros b board row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  apply _derivable1_andp_intros.
  - exact (proof_of_can_place_digit_safety_wit_3_split_goal_1 b board row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
  - exact (proof_of_can_place_digit_safety_wit_3_split_goal_2 b board row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_can_place_digit_safety_wit_7_split_goal_1 : can_place_digit_safety_wit_7_split_goal_1.
Proof. qcp_all can_place_digit_safety_wit_7_split_goal_1. Qed.

Lemma proof_of_can_place_digit_safety_wit_7_split_goal_2 : can_place_digit_safety_wit_7_split_goal_2.
Proof. qcp_all can_place_digit_safety_wit_7_split_goal_2. Qed.

Lemma proof_of_can_place_digit_safety_wit_7 : can_place_digit_safety_wit_7.
Proof.
  unfold can_place_digit_safety_wit_7.
  right.
  intros b board row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  apply _derivable1_andp_intros.
  - exact (proof_of_can_place_digit_safety_wit_7_split_goal_1 b board row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
  - exact (proof_of_can_place_digit_safety_wit_7_split_goal_2 b board row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_can_place_digit_entail_wit_1_split_goal_1 : can_place_digit_entail_wit_1_split_goal_1.
Proof. qcp_all can_place_digit_entail_wit_1_split_goal_1. Qed.

Lemma proof_of_can_place_digit_entail_wit_1_split_goal_2 : can_place_digit_entail_wit_1_split_goal_2.
Proof. unfold can_place_digit_entail_wit_1_split_goal_2; intros;
  unfold SudokuBoardWithDigitsOrBlanks; split.
  - exact PreH1.
  - intros board_row board_col Hrow Hcol. apply PreH2. destruct Hrow; destruct Hcol; repeat split; assumption. Qed.

Lemma proof_of_can_place_digit_entail_wit_1_split_goal_3 : can_place_digit_entail_wit_1_split_goal_3.
Proof. qcp_all can_place_digit_entail_wit_1_split_goal_3. Qed.

Lemma proof_of_can_place_digit_entail_wit_1_split_goal_4 : can_place_digit_entail_wit_1_split_goal_4.
Proof. qcp_all can_place_digit_entail_wit_1_split_goal_4. Qed.

Lemma proof_of_can_place_digit_entail_wit_1_split_goal_5 : can_place_digit_entail_wit_1_split_goal_5.
Proof. qcp_all can_place_digit_entail_wit_1_split_goal_5. Qed.

Lemma proof_of_can_place_digit_entail_wit_1_split_goal_6 : can_place_digit_entail_wit_1_split_goal_6.
Proof. qcp_all can_place_digit_entail_wit_1_split_goal_6. Qed.

Lemma proof_of_can_place_digit_entail_wit_1 : can_place_digit_entail_wit_1.
Proof.
  unfold can_place_digit_entail_wit_1.
  right.
  intros b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  TT_simpl.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply _derivable1_andp_intros.
      * apply _derivable1_andp_intros.
        -- apply _derivable1_andp_intros.
           ++ apply _derivable1_andp_intros.
              ** apply dump_spatial_left.
                 exact (proof_of_can_place_digit_entail_wit_1_split_goal_1 b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
              ** apply dump_spatial_left.
                 exact (proof_of_can_place_digit_entail_wit_1_split_goal_2 b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
           ++ apply dump_spatial_left.
              exact (proof_of_can_place_digit_entail_wit_1_split_goal_3 b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
        -- apply dump_spatial_left.
           exact (proof_of_can_place_digit_entail_wit_1_split_goal_4 b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
      * apply dump_spatial_left.
        exact (proof_of_can_place_digit_entail_wit_1_split_goal_5 b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
    + apply dump_spatial_left.
      exact (proof_of_can_place_digit_entail_wit_1_split_goal_6 b row col digit PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_can_place_digit_entail_wit_3_split_goal_1 : can_place_digit_entail_wit_3_split_goal_1.
Proof. qcp_all can_place_digit_entail_wit_3_split_goal_1. Qed.

Lemma proof_of_can_place_digit_entail_wit_3_split_goal_2 : can_place_digit_entail_wit_3_split_goal_2.
Proof.
  unfold can_place_digit_entail_wit_3_split_goal_2;
  intros b row col digit box_top box_left scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17.
  intros t Ht.
  assert (Hscan : scan_index = 9) by lia.
  apply PreH17; repeat split; try assumption; try lia.
Qed.

Lemma proof_of_can_place_digit_entail_wit_3 : can_place_digit_entail_wit_3.
Proof.
  unfold can_place_digit_entail_wit_3.
  right.
  intros b row col digit box_top box_left scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17.
  TT_simpl.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply dump_spatial_left.
      exact (proof_of_can_place_digit_entail_wit_3_split_goal_1 b row col digit box_top box_left scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17).
    + apply dump_spatial_left.
      exact (proof_of_can_place_digit_entail_wit_3_split_goal_2 b row col digit box_top box_left scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_can_place_digit_entail_wit_4_split_goal_1 : can_place_digit_entail_wit_4_split_goal_1.
Proof. qcp_all can_place_digit_entail_wit_4_split_goal_1. Qed.

Lemma proof_of_can_place_digit_entail_wit_4 : can_place_digit_entail_wit_4.
Proof.
  unfold can_place_digit_entail_wit_4.
  right.
  intros b row col digit box_top box_left scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18.
  TT_simpl.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    exact (proof_of_can_place_digit_entail_wit_4_split_goal_1 b row col digit box_top box_left scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_can_place_digit_entail_wit_6_split_goal_1 : can_place_digit_entail_wit_6_split_goal_1.
Proof.
  unfold can_place_digit_entail_wit_6_split_goal_1;
  intros b row col digit box_top box_left box_column scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27.
  intros s t Hst.
  assert (Hbox_column : box_column = box_left + 3) by lia.
  destruct Hst as [[[Hs_top Hs_scan] Ht_left] Ht_right].
  destruct (Z.eq_dec s scan_index) as [Hs_eq | Hs_ne].
  - subst s. apply PreH26; split; [assumption | lia].
  - apply PreH27; repeat split; try assumption; try lia.
Qed.

Lemma proof_of_can_place_digit_entail_wit_6 : can_place_digit_entail_wit_6.
Proof.
  unfold can_place_digit_entail_wit_6.
  right.
  intros b row col digit box_top box_left box_column scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27.
  TT_simpl.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    exact (proof_of_can_place_digit_entail_wit_6_split_goal_1 b row col digit box_top box_left box_column scan_index PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_can_place_digit_return_wit_1_split_goal_1 : can_place_digit_return_wit_1_split_goal_1.
Proof.
  unfold can_place_digit_return_wit_1_split_goal_1; intros.
  assert (HtopDiv : box_top = row / 3 * 3) by (rewrite Z.quot_div_nonneg in PreH2 by lia; exact PreH2).
  assert (HleftDiv : box_left = col / 3 * 3) by (rewrite Z.quot_div_nonneg in PreH3 by lia; exact PreH3).
  assert (Hrow_bounds : 0 <= row < 9) by lia.
  assert (Hcol_bounds : 0 <= col < 9) by lia.
  assert (Hdigit_bounds : 1 <= digit <= 9) by lia.
  assert (Hbox_end : scan_index = box_top + 3) by lia.
  apply can_place_absent_from_scans with (top:=box_top) (left:=box_left).
  - exact PreH8.
  - exact Hrow_bounds.
  - exact Hcol_bounds.
  - exact Hdigit_bounds.
  - exact HtopDiv.
  - exact HleftDiv.
  - exact PreH4.
  - exact PreH5.
  - exact PreH6.
  - exact PreH7.
  - intros t Ht. apply PreH15. exact Ht.
  - intros s t Hs_top Hs_lt Ht_left Ht_right.
    apply PreH18; repeat split; try assumption; try lia.
Qed.

Lemma proof_of_can_place_digit_return_wit_1 : can_place_digit_return_wit_1.
Proof. aggressive_pre_process; Goal_apply proof_of_can_place_digit_return_wit_1_split_goal_1. Qed.

Lemma proof_of_can_place_digit_return_wit_2_split_goal_1 : can_place_digit_return_wit_2_split_goal_1.
Proof. unfold can_place_digit_return_wit_2_split_goal_1; intros;
  assert (HtopDiv : box_top = row / 3 * 3) by (rewrite Z.quot_div_nonneg in PreH3 by lia; exact PreH3);
  assert (HleftDiv : box_left = col / 3 * 3) by (rewrite Z.quot_div_nonneg in PreH4 by lia; exact PreH4);
  apply not_absent_from_box with (s:=scan_index) (t:=box_column).
  - lia.
  - lia.
  - lia.
  - lia.
  - apply block_bounds_same_quot; [lia | lia | rewrite <- HtopDiv; split; assumption].
  - apply block_bounds_same_quot; [lia | lia | rewrite <- HleftDiv; split; assumption].
  - unfold board_cell.
    assert (Hshape : SudokuBoardShape b) by (unfold SudokuBoardWithDigitsOrBlanks in PreH9; exact (proj1 PreH9)).
    assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
    assert (Hlenrow : Zlength (Znth scan_index b []) = 9) by (unfold SudokuBoardShape in Hshape; apply (proj2 Hshape); lia).
    rewrite (Znth_indep b scan_index [] inhabitant) by lia.
    exact PreH1. Qed.

Lemma proof_of_can_place_digit_return_wit_2 : can_place_digit_return_wit_2.
Proof. aggressive_pre_process; Goal_apply proof_of_can_place_digit_return_wit_2_split_goal_1. Qed.

Lemma proof_of_can_place_digit_return_wit_3_split_goal_1 : can_place_digit_return_wit_3_split_goal_1.
Proof. unfold can_place_digit_return_wit_3_split_goal_1; intros;
  apply not_absent_from_row with (i:=scan_index).
  - lia.
  - lia.
  - lia.
  - unfold board_cell.
    assert (Hshape : SudokuBoardShape b) by (unfold SudokuBoardWithDigitsOrBlanks in PreH9; exact (proj1 PreH9)).
    assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
    assert (Hlenrow : Zlength (Znth row b []) = 9) by (unfold SudokuBoardShape in Hshape; apply (proj2 Hshape); lia).
    rewrite (Znth_indep b row [] inhabitant) by lia.
    exact PreH1. Qed.

Lemma proof_of_can_place_digit_return_wit_3 : can_place_digit_return_wit_3.
Proof. aggressive_pre_process; Goal_apply proof_of_can_place_digit_return_wit_3_split_goal_1. Qed.

Lemma proof_of_can_place_digit_return_wit_4_split_goal_1 : can_place_digit_return_wit_4_split_goal_1.
Proof. unfold can_place_digit_return_wit_4_split_goal_1; intros;
  apply not_absent_from_col with (i:=scan_index).
  - lia.
  - lia.
  - lia.
  - unfold board_cell.
    assert (Hshape : SudokuBoardShape b) by (unfold SudokuBoardWithDigitsOrBlanks in PreH10; exact (proj1 PreH10)).
    assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
    assert (Hlenrow : Zlength (Znth scan_index b []) = 9) by (unfold SudokuBoardShape in Hshape; apply (proj2 Hshape); lia).
    rewrite (Znth_indep b scan_index [] inhabitant) by lia.
    exact PreH1. Qed.

Lemma proof_of_can_place_digit_return_wit_4 : can_place_digit_return_wit_4.
Proof. aggressive_pre_process; Goal_apply proof_of_can_place_digit_return_wit_4_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_24_split_goal_1 : search_best_sudoku_score_safety_wit_24_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_24_split_goal_1; intros.
  apply dump_spatial_left.
  pose proof (count_legal_digits_below_le b scan_row scan_column candidate_digit) as Hcnt.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_24_split_goal_2 : search_best_sudoku_score_safety_wit_24_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_24_split_goal_2; intros.
  apply dump_spatial_left.
  pose proof (count_legal_digits_below_nonneg b scan_row scan_column candidate_digit) as Hcnt.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_24 : search_best_sudoku_score_safety_wit_24.
Proof.
  unfold search_best_sudoku_score_safety_wit_24.
  right; intros.
  apply _derivable1_andp_intros.
  - eapply proof_of_search_best_sudoku_score_safety_wit_24_split_goal_1; eauto.
  - eapply proof_of_search_best_sudoku_score_safety_wit_24_split_goal_2; eauto.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_62_split_goal_1 : search_best_sudoku_score_safety_wit_62_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_62_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hedge : 6 + (8 - scan_column) = cell_weight scan_row scan_column) by
    (apply edge_distance_eq_cell_weight_col_branch; lia).
  pose proof (score_scanned_cell_step_znth b scan_row scan_column total_score (8 - scan_column) inhabitant Hshape Hrow Hcol PreH12 Hedge) as Hstep.
  pose proof (score_scanned_bound b scan_row (scan_column + 1) PreH5) as Hbound.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_62_split_goal_2 : search_best_sudoku_score_safety_wit_62_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_62_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_column)) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + (8 - scan_column))) by nia.
  assert (Htotal : 0 <= total_score) by
    (rewrite PreH12; exact (score_scanned_nonneg b scan_row scan_column PreH5)).
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_62 : search_best_sudoku_score_safety_wit_62.
Proof.
  unfold search_best_sudoku_score_safety_wit_62.
  right.
  intros b board row col fewest_candidates scan_row scan_column candidate_digit candidate_count best_score completion_score total_score inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12.
  apply _derivable1_andp_intros.
  - exact (proof_of_search_best_sudoku_score_safety_wit_62_split_goal_1 b board row col fewest_candidates scan_row scan_column candidate_digit candidate_count best_score completion_score total_score inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
  - exact (proof_of_search_best_sudoku_score_safety_wit_62_split_goal_2 b board row col fewest_candidates scan_row scan_column candidate_digit candidate_count best_score completion_score total_score inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_63_split_goal_1 : search_best_sudoku_score_safety_wit_63_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_63_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_column) <= 14) by lia.
  nia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_63_split_goal_2 : search_best_sudoku_score_safety_wit_63_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_63_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_column)) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + (8 - scan_column))) by nia.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_63 : search_best_sudoku_score_safety_wit_63.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_63_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_63_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_66_split_goal_1 : search_best_sudoku_score_safety_wit_66_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_66_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hedge : 6 + (8 - scan_column) = cell_weight scan_row scan_column) by
    (apply edge_distance_eq_cell_weight_row_branch; lia).
  pose proof (score_scanned_cell_step_znth b scan_row scan_column total_score (8 - scan_column) inhabitant Hshape Hrow Hcol PreH12 Hedge) as Hstep.
  pose proof (score_scanned_bound b scan_row (scan_column + 1) PreH5) as Hbound.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_66_split_goal_2 : search_best_sudoku_score_safety_wit_66_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_66_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_column)) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + (8 - scan_column))) by nia.
  assert (Htotal : 0 <= total_score) by
    (rewrite PreH12; exact (score_scanned_nonneg b scan_row scan_column PreH5)).
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_66 : search_best_sudoku_score_safety_wit_66.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_66_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_66_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_67_split_goal_1 : search_best_sudoku_score_safety_wit_67_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_67_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_column) <= 14) by lia.
  nia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_67_split_goal_2 : search_best_sudoku_score_safety_wit_67_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_67_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_column)) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + (8 - scan_column))) by nia.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_67 : search_best_sudoku_score_safety_wit_67.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_67_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_67_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_70_split_goal_1 : search_best_sudoku_score_safety_wit_70_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_70_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hedge : 6 + scan_column = cell_weight scan_row scan_column) by
    (apply edge_distance_eq_cell_weight_left_col_branch; lia).
  pose proof (score_scanned_cell_step_znth b scan_row scan_column total_score scan_column inhabitant Hshape Hrow Hcol PreH12 Hedge) as Hstep.
  pose proof (score_scanned_bound b scan_row (scan_column + 1) PreH5) as Hbound.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_70_split_goal_2 : search_best_sudoku_score_safety_wit_70_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_70_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_column) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + scan_column)) by nia.
  assert (Htotal : 0 <= total_score) by
    (rewrite PreH12; exact (score_scanned_nonneg b scan_row scan_column PreH5)).
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_70 : search_best_sudoku_score_safety_wit_70.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_70_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_70_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_71_split_goal_1 : search_best_sudoku_score_safety_wit_71_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_71_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_column <= 14) by lia.
  nia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_71_split_goal_2 : search_best_sudoku_score_safety_wit_71_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_71_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_column) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + scan_column)) by nia.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_71 : search_best_sudoku_score_safety_wit_71.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_71_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_71_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_74_split_goal_1 : search_best_sudoku_score_safety_wit_74_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_74_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hedge : 6 + scan_column = cell_weight scan_row scan_column) by
    (apply edge_distance_eq_cell_weight_left_col_row_branch; lia).
  pose proof (score_scanned_cell_step_znth b scan_row scan_column total_score scan_column inhabitant Hshape Hrow Hcol PreH12 Hedge) as Hstep.
  pose proof (score_scanned_bound b scan_row (scan_column + 1) PreH5) as Hbound.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_74_split_goal_2 : search_best_sudoku_score_safety_wit_74_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_74_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_column) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + scan_column)) by nia.
  assert (Htotal : 0 <= total_score) by
    (rewrite PreH12; exact (score_scanned_nonneg b scan_row scan_column PreH5)).
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_74 : search_best_sudoku_score_safety_wit_74.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_74_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_74_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_75_split_goal_1 : search_best_sudoku_score_safety_wit_75_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_75_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_column <= 14) by lia.
  nia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_75_split_goal_2 : search_best_sudoku_score_safety_wit_75_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_75_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_column) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + scan_column)) by nia.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_75 : search_best_sudoku_score_safety_wit_75.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_75_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_75_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_78_split_goal_1 : search_best_sudoku_score_safety_wit_78_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_78_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hedge : 6 + (8 - scan_row) = cell_weight scan_row scan_column) by
    (apply edge_distance_eq_cell_weight_row_distance_branch; lia).
  pose proof (score_scanned_cell_step_znth b scan_row scan_column total_score (8 - scan_row) inhabitant Hshape Hrow Hcol PreH12 Hedge) as Hstep.
  pose proof (score_scanned_bound b scan_row (scan_column + 1) PreH5) as Hbound.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_78_split_goal_2 : search_best_sudoku_score_safety_wit_78_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_78_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_row)) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + (8 - scan_row))) by nia.
  assert (Htotal : 0 <= total_score) by
    (rewrite PreH12; exact (score_scanned_nonneg b scan_row scan_column PreH5)).
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_78 : search_best_sudoku_score_safety_wit_78.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_78_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_78_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_79_split_goal_1 : search_best_sudoku_score_safety_wit_79_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_79_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_row) <= 14) by lia.
  nia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_79_split_goal_2 : search_best_sudoku_score_safety_wit_79_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_79_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + (8 - scan_row)) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + (8 - scan_row))) by nia.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_79 : search_best_sudoku_score_safety_wit_79.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_79_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_79_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_82_split_goal_1 : search_best_sudoku_score_safety_wit_82_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_82_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hedge : 6 + scan_row = cell_weight scan_row scan_column) by
    (apply edge_distance_eq_cell_weight_row_distance_inner_branch; lia).
  pose proof (score_scanned_cell_step_znth b scan_row scan_column total_score scan_row inhabitant Hshape Hrow Hcol PreH12 Hedge) as Hstep.
  pose proof (score_scanned_bound b scan_row (scan_column + 1) PreH5) as Hbound.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_82_split_goal_2 : search_best_sudoku_score_safety_wit_82_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_82_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_row) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + scan_row)) by nia.
  assert (Htotal : 0 <= total_score) by
    (rewrite PreH12; exact (score_scanned_nonneg b scan_row scan_column PreH5)).
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_82 : search_best_sudoku_score_safety_wit_82.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_82_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_82_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_83_split_goal_1 : search_best_sudoku_score_safety_wit_83_split_goal_1.
Proof.
  unfold search_best_sudoku_score_safety_wit_83_split_goal_1; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_row <= 14) by lia.
  nia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_83_split_goal_2 : search_best_sudoku_score_safety_wit_83_split_goal_2.
Proof.
  unfold search_best_sudoku_score_safety_wit_83_split_goal_2; intros.
  apply dump_spatial_left.
  assert (Hshape : SudokuBoardShape b) by
    (unfold SudokuBoardWithDigitsOrBlanks in PreH5; exact (proj1 PreH5)).
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hrow : 0 <= scan_row < 9) by lia.
  assert (Hcol : 0 <= scan_column < 9) by lia.
  assert (Hcell : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 <= 9) by
    (assert (Hcell0 : 0 <= board_cell b scan_row scan_column <= 9) by
       (unfold SudokuBoardWithDigitsOrBlanks in PreH5; apply (proj2 PreH5); lia);
     unfold board_cell in Hcell0;
     rewrite (Znth_indep b scan_row [] inhabitant) in Hcell0 by lia;
     exact Hcell0).
  assert (Hweight : 0 <= 6 + scan_row) by lia.
  assert (Hproduct : 0 <= Znth scan_column (Znth scan_row b inhabitant) 0 * (6 + scan_row)) by nia.
  lia.
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_83 : search_best_sudoku_score_safety_wit_83.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_safety_wit_83_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_safety_wit_83_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_1_split_goal_1 : search_best_sudoku_score_entail_wit_1_split_goal_1.
Proof. unfold search_best_sudoku_score_entail_wit_1_split_goal_1; intros;
  unfold BlankWithFewestLegalDigitsInPrefix, CellInRowMajorPrefix; left; repeat split; try lia;
  intros x y Hxy; repeat destruct Hxy as [Hxy | Hxy]; try destruct Hxy; lia. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_1_split_goal_2 : search_best_sudoku_score_entail_wit_1_split_goal_2.
Proof. unfold search_best_sudoku_score_entail_wit_1_split_goal_2; intros;
  unfold SudokuBoardWithDigitsOrBlanks; split.
  - exact PreH1.
  - intros board_row board_col Hrow Hcol. apply PreH2. destruct Hrow; destruct Hcol; repeat split; assumption. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_1 : search_best_sudoku_score_entail_wit_1.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_1_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_entail_wit_1_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_3_split_goal_1 : search_best_sudoku_score_entail_wit_3_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_3_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_3_split_goal_2 : search_best_sudoku_score_entail_wit_3_split_goal_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_3_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_3 : search_best_sudoku_score_entail_wit_3.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_3_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_entail_wit_3_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_6_1_split_goal_1 : search_best_sudoku_score_entail_wit_6_1_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_6_1_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_6_1 : search_best_sudoku_score_entail_wit_6_1.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_6_1_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_6_2_split_goal_1 : search_best_sudoku_score_entail_wit_6_2_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_6_2_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_6_2 : search_best_sudoku_score_entail_wit_6_2.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_6_2_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_7_1_split_goal_1 : search_best_sudoku_score_entail_wit_7_1_split_goal_1.
Proof.
  unfold search_best_sudoku_score_entail_wit_7_1_split_goal_1; intros.
  assert (Hdigit : candidate_digit = 10) by lia.
  assert (Hcount : candidate_count = count_legal_digits_below b scan_row scan_column 10) by
    (rewrite PreH15; rewrite Hdigit; reflexivity).
  assert (Hless : count_legal_digits_below b scan_row scan_column 10 < fewest_candidates) by lia.
  rewrite Hcount.
  apply blank_step_blank_new with (r:=row) (c:=col) (least:=fewest_candidates).
  - lia.
  - lia.
  - exact PreH11.
  - exact Hless.
  - exact PreH12.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_7_1 : search_best_sudoku_score_entail_wit_7_1.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_7_1_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_7_2_split_goal_1 : search_best_sudoku_score_entail_wit_7_2_split_goal_1.
Proof.
  unfold search_best_sudoku_score_entail_wit_7_2_split_goal_1; intros.
  assert (Hdigit : candidate_digit = 10) by lia.
  assert (Hcount : candidate_count = count_legal_digits_below b scan_row scan_column 10) by
    (rewrite PreH15; rewrite Hdigit; reflexivity).
  assert (Hle : fewest_candidates <= count_legal_digits_below b scan_row scan_column 10) by lia.
  apply blank_step_blank_keep with (r:=row) (c:=col) (least:=fewest_candidates).
  - lia.
  - lia.
  - exact PreH11.
  - exact Hle.
  - exact PreH12.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_7_2 : search_best_sudoku_score_entail_wit_7_2.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_7_2_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_7_3_split_goal_1 : search_best_sudoku_score_entail_wit_7_3_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_7_3_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_7_3 : search_best_sudoku_score_entail_wit_7_3.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_7_3_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_8_split_goal_1 : search_best_sudoku_score_entail_wit_8_split_goal_1.
Proof.
  unfold search_best_sudoku_score_entail_wit_8_split_goal_1; intros.
  apply blank_row_step with (j:=scan_column).
  - lia.
  - lia.
  - exact PreH10.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_8 : search_best_sudoku_score_entail_wit_8.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_8_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_9_split_goal_1 : search_best_sudoku_score_entail_wit_9_split_goal_1.
Proof.
  unfold search_best_sudoku_score_entail_wit_9_split_goal_1; intros.
  symmetry. exact (score_scanned_empty b).
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_9_split_goal_2 : search_best_sudoku_score_entail_wit_9_split_goal_2.
Proof.
  unfold search_best_sudoku_score_entail_wit_9_split_goal_2; intros.
  apply blank_full_restate with (i:=scan_row) (col:=col) (few:=fewest_candidates).
  - lia.
  - lia.
  - subst row. exact PreH9.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_9 : search_best_sudoku_score_entail_wit_9.
Proof.
  unfold search_best_sudoku_score_entail_wit_9.
  right; intros.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply dump_spatial_left.
      exact (proof_of_search_best_sudoku_score_entail_wit_9_split_goal_1 b row col fewest_candidates scan_row best_score total_score PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
    + apply dump_spatial_left.
      exact (proof_of_search_best_sudoku_score_entail_wit_9_split_goal_2 b row col fewest_candidates scan_row best_score total_score PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_1_split_goal_1 : search_best_sudoku_score_entail_wit_11_1_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_11_1_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_1 : search_best_sudoku_score_entail_wit_11_1.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_11_1_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_2_split_goal_1 : search_best_sudoku_score_entail_wit_11_2_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_11_2_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_2 : search_best_sudoku_score_entail_wit_11_2.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_11_2_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_3_split_goal_1 : search_best_sudoku_score_entail_wit_11_3_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_11_3_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_3 : search_best_sudoku_score_entail_wit_11_3.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_11_3_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_4_split_goal_1 : search_best_sudoku_score_entail_wit_11_4_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_11_4_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_4 : search_best_sudoku_score_entail_wit_11_4.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_11_4_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_5_split_goal_1 : search_best_sudoku_score_entail_wit_11_5_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_11_5_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_5 : search_best_sudoku_score_entail_wit_11_5.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_11_5_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_6_split_goal_1 : search_best_sudoku_score_entail_wit_11_6_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_11_6_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_11_6 : search_best_sudoku_score_entail_wit_11_6.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_11_6_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_12_split_goal_1 : search_best_sudoku_score_entail_wit_12_split_goal_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_12_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_12 : search_best_sudoku_score_entail_wit_12.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_12_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13_split_goal_1 : search_best_sudoku_score_entail_wit_13_split_goal_1.
Proof. unfold search_best_sudoku_score_entail_wit_13_split_goal_1; intros;
  unfold BestCompletionScoreBelowDigit; split.
  - left; reflexivity.
  - intros d completed Hrange Habs Hcomp; lia.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13_split_goal_2 : search_best_sudoku_score_entail_wit_13_split_goal_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_13_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13_split_goal_3 : search_best_sudoku_score_entail_wit_13_split_goal_3.
Proof. qcp_all search_best_sudoku_score_entail_wit_13_split_goal_3. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13_split_goal_4 : search_best_sudoku_score_entail_wit_13_split_goal_4.
Proof. qcp_all search_best_sudoku_score_entail_wit_13_split_goal_4. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13_split_goal_5 : search_best_sudoku_score_entail_wit_13_split_goal_5.
Proof. qcp_all search_best_sudoku_score_entail_wit_13_split_goal_5. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13_split_goal_6 : search_best_sudoku_score_entail_wit_13_split_goal_6.
Proof. qcp_all search_best_sudoku_score_entail_wit_13_split_goal_6. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_13 : search_best_sudoku_score_entail_wit_13.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_13_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_entail_wit_13_split_goal_2; Goal_apply proof_of_search_best_sudoku_score_entail_wit_13_split_goal_3; Goal_apply proof_of_search_best_sudoku_score_entail_wit_13_split_goal_4; Goal_apply proof_of_search_best_sudoku_score_entail_wit_13_split_goal_5; Goal_apply proof_of_search_best_sudoku_score_entail_wit_13_split_goal_6. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_1_split_goal_1 : search_best_sudoku_score_entail_wit_16_1_split_goal_1.
Proof. unfold search_best_sudoku_score_entail_wit_16_1_split_goal_1; intros b row col candidate_digit best_score retval_2 retval Hinh Hgt Hmax Hr2 Habs Hd9 Hboard Hrules Hrow0 Hrow9 Hcol0 Hcol9 Hblank Hdigit1 Hdigit10 Hbest Hret.
  assert (HboundCand : 1 <= candidate_digit < 10) by lia.
  assert (Hshape : SudokuBoardShape b) by (exact (proj1 Hboard)).
  pose proof (best_step_absent_max b row col candidate_digit best_score retval HboundCand Hblank Hshape Habs Hbest) as Hstep.
  assert (Hset : replace_Znth row (replace_Znth col candidate_digit (Znth row b (@inhabitant _ Hinh))) b = set_board_cell b row col candidate_digit)
    by (apply set_board_cell_inhab; solve [reflexivity | assumption | lia]).
  rewrite Hset in Hmax. pose proof (Hstep Hmax) as Hres.
  assert (HmaxEq : Z.max best_score retval = retval) by lia.
  rewrite HmaxEq in Hres. exact Hres. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_1_split_goal_2 : search_best_sudoku_score_entail_wit_16_1_split_goal_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_16_1_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_1 : search_best_sudoku_score_entail_wit_16_1.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_16_1_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_entail_wit_16_1_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_2_split_goal_1 : search_best_sudoku_score_entail_wit_16_2_split_goal_1.
Proof. unfold search_best_sudoku_score_entail_wit_16_2_split_goal_1; intros b row col candidate_digit best_score retval retval_2 Hinh Hle Hmax Hret Habs Hd9 Hboard Hrules Hrow0 Hrow9 Hcol0 Hcol9 Hblank Hdigit1 Hdigit10 Hbest Hretnz.
  assert (HboundCand : 1 <= candidate_digit < 10) by lia.
  assert (Hshape : SudokuBoardShape b) by (exact (proj1 Hboard)).
  pose proof (best_step_absent_max b row col candidate_digit best_score retval_2 HboundCand Hblank Hshape Habs Hbest) as Hstep.
  assert (Hset : replace_Znth row (replace_Znth col candidate_digit (Znth row b (@inhabitant _ Hinh))) b = set_board_cell b row col candidate_digit)
    by (apply set_board_cell_inhab; solve [reflexivity | assumption | lia]).
  rewrite Hset in Hmax. pose proof (Hstep Hmax) as Hres.
  assert (HmaxEq : Z.max best_score retval_2 = best_score) by lia.
  rewrite HmaxEq in Hres. exact Hres. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_2_split_goal_2 : search_best_sudoku_score_entail_wit_16_2_split_goal_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_16_2_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_2 : search_best_sudoku_score_entail_wit_16_2.
Proof.
  unfold search_best_sudoku_score_entail_wit_16_2.
  right; intros b row col candidate_digit best_score retval retval_2 Hinh PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply dump_spatial_left.
      exact (proof_of_search_best_sudoku_score_entail_wit_16_2_split_goal_1 b row col candidate_digit best_score retval retval_2 Hinh PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16).
    + apply dump_spatial_left.
      exact (proof_of_search_best_sudoku_score_entail_wit_16_2_split_goal_2 b row col candidate_digit best_score retval retval_2 Hinh PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_3_split_goal_1 : search_best_sudoku_score_entail_wit_16_3_split_goal_1.
Proof. unfold search_best_sudoku_score_entail_wit_16_3_split_goal_1; intros b row col candidate_digit best_score retval Hret Hnot Hd9 Hboard Hrules Hrow0 Hrow9 Hcol0 Hcol9 Hblank Hdigit1 Hdigit10 Hbest Hret2.
  assert (Hrange : 1 <= candidate_digit < 10) by lia.
  apply best_step_not_absent; assumption. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_16_3 : search_best_sudoku_score_entail_wit_16_3.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_entail_wit_16_3_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_return_wit_1_split_goal_1 : search_best_sudoku_score_return_wit_1_split_goal_1.
Proof. unfold search_best_sudoku_score_return_wit_1_split_goal_1; intros b row col candidate_digit best_score Hgt Hboard Hrules Hrow0 Hrow9 Hcol0 Hcol9 Hblank Hdigit1 Hdigit10 Hbest.
  assert (Hupto : candidate_digit = 10) by lia.
  apply maximum_from_best_blank with (r := row) (c := col) (upto := candidate_digit); solve [reflexivity | assumption | lia]. Qed.

Lemma proof_of_search_best_sudoku_score_return_wit_1 : search_best_sudoku_score_return_wit_1.
Proof.
  unfold search_best_sudoku_score_return_wit_1.
  right.
  intros b row col candidate_digit best_score PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  TT_simpl.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    exact (proof_of_search_best_sudoku_score_return_wit_1_split_goal_1 b row col candidate_digit best_score PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_search_best_sudoku_score_return_wit_2_split_goal_1 : search_best_sudoku_score_return_wit_2_split_goal_1.
Proof. unfold search_best_sudoku_score_return_wit_2_split_goal_1; intros b scan_row total_score Hscan9 Hboard Hrules Hblank Hscan0 HscanLE Htotal.
  assert (Hrow : scan_row = 9) by lia; subst scan_row.
  assert (Hno : forall r c, 0 <= r < 9 -> 0 <= c < 9 -> board_cell b r c <> 0)
    by (apply blank_full_no_blanks; assumption).
  pose proof (maximum_full_board b Hboard Hrules Hno) as Hmax.
  assert (Hscore : total_score = sudoku_score b).
  { rewrite Htotal. apply score_scanned_full. }
  rewrite Hscore. exact Hmax. Qed.

Lemma proof_of_search_best_sudoku_score_return_wit_2 : search_best_sudoku_score_return_wit_2.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_return_wit_2_split_goal_1. Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_1 : search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_1.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_1; intros.
  apply dump_spatial_left.
  exact (proj1 PreH26).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_2 : search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_2.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_2; intros.
  apply dump_spatial_left.
  intros board_row board_col Hrange.
  destruct Hrange as [[[Hrow Hrow9] Hcol] Hcol9].
  exact (proj2 PreH26 board_row board_col (conj Hrow Hrow9) (conj Hcol Hcol9)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_2_pure : search_best_sudoku_score_partial_solve_wit_2_pure.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_2_pure_split_goal_2. Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_1 : search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_1.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_1; intros.
  apply dump_spatial_left.
  exact (proj1 PreH24).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_2 : search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_2.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_2; intros.
  apply dump_spatial_left.
  intros board_row board_col Hrange.
  destruct Hrange as [[[Hrow Hrow9] Hcol] Hcol9].
  exact (proj2 PreH24 board_row board_col (conj Hrow Hrow9) (conj Hcol Hcol9)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_9_pure : search_best_sudoku_score_partial_solve_wit_9_pure.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_9_pure_split_goal_2. Qed.

Lemma qcp_set_board_cell_rules_absent : forall b r c d,
  SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  NonzeroDigitsRespectSudokuRules b ->
  DigitAbsentFromRowColumnAndBox b r c d ->
  NonzeroDigitsRespectSudokuRules (set_board_cell b r c d).
Proof.
  intros b r c d Hshape Hr Hc Hrules Habs.
  destruct Habs as [Hd Hanget].
  intros x y s t Hx Hy Hs Ht Hneq Hnz Hnear.
  destruct (Z.eq_dec r x) as [Hrx | Hrx]; [subst x |].
  - destruct (Z.eq_dec c y) as [Hcy | Hcy]; [subst y |].
    + destruct (Z.eq_dec r s) as [Hrs | Hrs]; [subst s |].
      * destruct (Z.eq_dec c t) as [Hct | Hct]; [subst t |].
        -- destruct Hneq as [Hbad | Hbad]; contradiction.
        -- rewrite board_cell_set_same by (solve [exact Hshape | lia]).
           rewrite board_cell_set_other with (x := r) (y := t) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
           intro Heq. exact (Hanget r t Hs Ht Hnear (eq_sym Heq)).
      * rewrite board_cell_set_same by (solve [exact Hshape | lia]).
        rewrite board_cell_set_other with (x := s) (y := t) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
        intro Heq. exact (Hanget s t Hs Ht Hnear (eq_sym Heq)).
    + destruct (Z.eq_dec r s) as [Hrs | Hrs]; [subst s |].
      * destruct (Z.eq_dec c t) as [Hct | Hct]; [subst t |].
        -- rewrite board_cell_set_other with (x := r) (y := y) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
           rewrite board_cell_set_same by (solve [exact Hshape | lia]).
           intro Heq. exact (Hanget r y Hx Hy (or_introl eq_refl) Heq).
        -- assert (Hnz0 : board_cell b r y <> 0) by
             (intro Hz; apply Hnz; rewrite board_cell_set_other with (x := r) (y := y) by (solve [exact Hshape | lia | left; contradiction | right; assumption]); exact Hz).
           rewrite board_cell_set_other with (x := r) (y := y) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
           rewrite board_cell_set_other with (x := r) (y := t) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
           exact (Hrules r y r t Hx Hy Hs Ht Hneq Hnz0 Hnear).
      * assert (Hnz0 : board_cell b r y <> 0) by
          (intro Hz; apply Hnz; rewrite board_cell_set_other with (x := r) (y := y) by (solve [exact Hshape | lia | left; contradiction | right; assumption]); exact Hz).
        rewrite board_cell_set_other with (x := r) (y := y) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
        rewrite board_cell_set_other with (x := s) (y := t) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
        exact (Hrules r y s t Hx Hy Hs Ht Hneq Hnz0 Hnear).
  - destruct (Z.eq_dec c y) as [Hcy | Hcy]; [subst y |].
    + destruct (Z.eq_dec r s) as [Hrs | Hrs]; [subst s |].
      * destruct (Z.eq_dec c t) as [Hct | Hct]; [subst t |].
        -- rewrite board_cell_set_other with (x := x) (y := c) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
           rewrite board_cell_set_same by (solve [exact Hshape | lia]).
           intro Heq. exact (Hanget x c Hx Hy (or_intror (or_introl eq_refl)) Heq).
        -- assert (Hnz0 : board_cell b x c <> 0) by
             (intro Hz; apply Hnz; rewrite board_cell_set_other with (x := x) (y := c) by (solve [exact Hshape | lia | left; assumption | right; contradiction]); exact Hz).
           rewrite board_cell_set_other with (x := x) (y := c) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
           rewrite board_cell_set_other with (x := r) (y := t) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
           exact (Hrules x c r t Hx Hy Hs Ht Hneq Hnz0 Hnear).
      * assert (Hnz0 : board_cell b x c <> 0) by
          (intro Hz; apply Hnz; rewrite board_cell_set_other with (x := x) (y := c) by (solve [exact Hshape | lia | left; assumption | right; contradiction]); exact Hz).
        rewrite board_cell_set_other with (x := x) (y := c) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
        rewrite board_cell_set_other with (x := s) (y := t) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
        exact (Hrules x c s t Hx Hy Hs Ht Hneq Hnz0 Hnear).
    + destruct (Z.eq_dec r s) as [Hrs | Hrs]; [subst s |].
      * destruct (Z.eq_dec c t) as [Hct | Hct]; [subst t |].
        -- rewrite board_cell_set_other with (x := x) (y := y) by (solve [exact Hshape | lia | left; assumption | right; assumption]).
           rewrite board_cell_set_same by (solve [exact Hshape | lia]).
           assert (HnearTX : r = x \/ c = y \/ (r / 3 = x / 3 /\ c / 3 = y / 3)) by
             (destruct Hnear as [Hxs | [Hyt | Hbox]];
              [ left; symmetry; exact Hxs
              | right; left; symmetry; exact Hyt
              | right; right; destruct Hbox as [Hbx Hby]; split; symmetry; assumption ]).
           intro Heq. exact (Hanget x y Hx Hy HnearTX Heq).
        -- assert (Hnz0 : board_cell b x y <> 0) by
             (intro Hz; apply Hnz; rewrite board_cell_set_other with (x := x) (y := y) by (solve [exact Hshape | lia | left; assumption | right; assumption]); exact Hz).
           rewrite board_cell_set_other with (x := x) (y := y) by (solve [exact Hshape | lia | left; assumption | right; assumption]).
           rewrite board_cell_set_other with (x := r) (y := t) by (solve [exact Hshape | lia | left; contradiction | right; assumption]).
           exact (Hrules x y r t Hx Hy Hs Ht Hneq Hnz0 Hnear).
      * assert (Hnz0 : board_cell b x y <> 0) by
          (intro Hz; apply Hnz; rewrite board_cell_set_other with (x := x) (y := y) by (solve [exact Hshape | lia | left; assumption | right; assumption]); exact Hz).
        rewrite board_cell_set_other with (x := x) (y := y) by (solve [exact Hshape | lia | left; assumption | right; assumption]).
        rewrite board_cell_set_other with (x := s) (y := t) by (solve [exact Hshape | lia | left; assumption | right; contradiction]).
        exact (Hrules x y s t Hx Hy Hs Ht Hneq Hnz0 Hnear).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_1 : search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_1.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_1; intros.
  apply dump_spatial_left.
  rewrite (set_board_cell_inhab b row col candidate_digit inhabitant (proj1 PreH26) (conj PreH28 PreH29) (conj PreH30 PreH31)).
  exact (proj1 (valid_board_set_blank b row col candidate_digit PreH26
          (conj PreH28 PreH29) (conj PreH30 PreH31) PreH32 (conj PreH33 PreH25))).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_2 : search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_2.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_2; intros.
  apply dump_spatial_left.
  rewrite (set_board_cell_inhab b row col candidate_digit inhabitant (proj1 PreH26) (conj PreH28 PreH29) (conj PreH30 PreH31)).
  intros board_row board_col Hrange.
  destruct Hrange as [[[Hrow Hrow9] Hcol] Hcol9].
  exact (proj2 (valid_board_set_blank b row col candidate_digit PreH26
          (conj PreH28 PreH29) (conj PreH30 PreH31) PreH32 (conj PreH33 PreH25))
          board_row board_col (conj Hrow Hrow9) (conj Hcol Hcol9)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_3 : search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_3.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_3; intros.
  apply dump_spatial_left.
  rewrite (set_board_cell_inhab b row col candidate_digit inhabitant (proj1 PreH26) (conj PreH28 PreH29) (conj PreH30 PreH31)).
  exact (qcp_set_board_cell_rules_absent b row col candidate_digit (proj1 PreH26)
          (conj PreH28 PreH29) (conj PreH30 PreH31) PreH27 PreH24).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_11_pure : search_best_sudoku_score_partial_solve_wit_11_pure.
Proof. aggressive_pre_process; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_1; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_2; Goal_apply proof_of_search_best_sudoku_score_partial_solve_wit_11_pure_split_goal_3. Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_1_split_goal_1 : solve_target_sudoku_entail_wit_1_split_goal_1.
Proof.
  unfold solve_target_sudoku_entail_wit_1_split_goal_1; intros b PreH1 PreH2.
  unfold ScannedCluesRespectSudokuRules; intros r c Hpref Hnz.
  exfalso. unfold CellInRowMajorPrefix in Hpref; lia.
Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_1_split_goal_2 : solve_target_sudoku_entail_wit_1_split_goal_2.
Proof. unfold solve_target_sudoku_entail_wit_1_split_goal_2; intros;
  unfold SudokuBoardWithDigitsOrBlanks; split.
  - exact PreH1.
  - intros board_row board_col Hrow Hcol. apply PreH2. destruct Hrow; destruct Hcol; repeat split; assumption. Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_1 : solve_target_sudoku_entail_wit_1.
Proof. aggressive_pre_process; Goal_apply proof_of_solve_target_sudoku_entail_wit_1_split_goal_1; Goal_apply proof_of_solve_target_sudoku_entail_wit_1_split_goal_2. Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_3_1_split_goal_1 : solve_target_sudoku_entail_wit_3_1_split_goal_1.
Proof.
  unfold solve_target_sudoku_entail_wit_3_1_split_goal_1;
  intros b column row retval inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  unfold ScannedCluesRespectSudokuRules; unfold ScannedCluesRespectSudokuRules in PreH11.
  intros x y Hprefix Hnz.
  destruct (cell_prefix_next_cases row column x y Hprefix) as [Hold | [Hxrow Hycol]].
  - exact (PreH11 x y Hold Hnz).
  - subst x; subst y.
    assert (Hshape : SudokuBoardShape b) by (exact (proj1 PreH6)).
    assert (Hcell : board_cell b row column =
        Znth column (Znth row b (@p1074_lib.inhabitant (list Z) inhabitant)) 0) by
      (apply board_cell_inhab; solve [reflexivity | assumption | lia]).
    rewrite Hcell.
    rewrite <- (clear_board_cell_inhab b row column (@p1074_lib.inhabitant (list Z) inhabitant) Hshape) by lia.
    exact PreH3.
Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_3_1_split_goal_2 : solve_target_sudoku_entail_wit_3_1_split_goal_2.
Proof. qcp_all solve_target_sudoku_entail_wit_3_1_split_goal_2. Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_3_1 : solve_target_sudoku_entail_wit_3_1.
Proof.
  unfold solve_target_sudoku_entail_wit_3_1.
  right.
  intros b column row retval inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11.
  TT_simpl.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply dump_spatial_left.
      exact (proof_of_solve_target_sudoku_entail_wit_3_1_split_goal_1 b column row retval inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
    + apply dump_spatial_left.
      exact (proof_of_solve_target_sudoku_entail_wit_3_1_split_goal_2 b column row retval inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11).
  - TT_simpl. apply derivable1_refl.
Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_3_2_split_goal_1 : solve_target_sudoku_entail_wit_3_2_split_goal_1.
Proof.
  unfold solve_target_sudoku_entail_wit_3_2_split_goal_1;
  intros b column row inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  unfold ScannedCluesRespectSudokuRules; unfold ScannedCluesRespectSudokuRules in PreH8.
  intros x y Hprefix Hnz.
  destruct (cell_prefix_next_cases row column x y Hprefix) as [Hold | [Hxrow Hycol]].
  - exact (PreH8 x y Hold Hnz).
  - subst x; subst y. exfalso. apply Hnz.
    assert (Hshape : SudokuBoardShape b) by (exact (proj1 PreH3)).
    assert (Hcell : board_cell b row column =
        Znth column (Znth row b (@p1074_lib.inhabitant (list Z) inhabitant)) 0) by
      (apply board_cell_inhab; solve [reflexivity | assumption | lia]).
    rewrite Hcell. exact PreH1.
Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_3_2 : solve_target_sudoku_entail_wit_3_2.
Proof. aggressive_pre_process; Goal_apply proof_of_solve_target_sudoku_entail_wit_3_2_split_goal_1. Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_4_split_goal_1 : solve_target_sudoku_entail_wit_4_split_goal_1.
Proof.
  unfold solve_target_sudoku_entail_wit_4_split_goal_1;
  intros b column row PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  unfold ScannedCluesRespectSudokuRules; unfold ScannedCluesRespectSudokuRules in PreH7.
  intros x y Hprefix Hnz.
  assert (Hcolumn : column = 9) by lia; subst column.
  exact (PreH7 x y (cell_prefix_row_subset row x y Hprefix) Hnz).
Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_4 : solve_target_sudoku_entail_wit_4.
Proof. aggressive_pre_process; Goal_apply proof_of_solve_target_sudoku_entail_wit_4_split_goal_1. Qed.

Lemma proof_of_solve_target_sudoku_return_wit_2_split_goal_1 : solve_target_sudoku_return_wit_2_split_goal_1.
Proof. unfold solve_target_sudoku_return_wit_2_split_goal_1; intros b column row retval inhabitant Hret0 Hret0b Hnot Hnz Hcol9 Hboard Hrow0 Hrow9 Hcol0 HcolLE Hscan.
  assert (Hshape : SudokuBoardShape b) by (exact (proj1 Hboard)).
  apply maximum_conflict_inhab with (r := row) (c := column)
    (old := Znth column (Znth row b (@p1074_lib.inhabitant (list Z) inhabitant)) 0)
    (inh := @p1074_lib.inhabitant (list Z) inhabitant); solve [reflexivity | assumption | lia]. Qed.

Lemma proof_of_solve_target_sudoku_return_wit_2_split_goal_2 : solve_target_sudoku_return_wit_2_split_goal_2.
Proof. qcp_all solve_target_sudoku_return_wit_2_split_goal_2. Qed.

Lemma proof_of_solve_target_sudoku_return_wit_2 : solve_target_sudoku_return_wit_2.
Proof. aggressive_pre_process; Goal_apply proof_of_solve_target_sudoku_return_wit_2_split_goal_1; Goal_apply proof_of_solve_target_sudoku_return_wit_2_split_goal_2. Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_1 : solve_target_sudoku_partial_solve_wit_3_pure_split_goal_1.
Proof.
  timeout 10 (
  unfold solve_target_sudoku_partial_solve_wit_3_pure_split_goal_1;
  intros b board column digit_fits row inhabitant HrowMax HfitMax HcellMax HcolMax HrowMin HfitMin HcellMin HcolMin Hnz Hcol9 Hboard Hrow0 Hrow9 Hcol0 HcolLE Hscan;
  apply dump_spatial_left;
  assert (Hshape : SudokuBoardShape b) by (exact (proj1 Hboard));
  rewrite (clear_board_cell_inhab b row column (@p1074_lib.inhabitant (list Z) inhabitant) Hshape) by lia;
  apply set_board_cell_shape; solve [reflexivity | assumption | lia]).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_2 : solve_target_sudoku_partial_solve_wit_3_pure_split_goal_2.
Proof.
  timeout 10 (
  unfold solve_target_sudoku_partial_solve_wit_3_pure_split_goal_2;
  intros b board column digit_fits row inhabitant HrowMax HfitMax HcellMax HcolMax HrowMin HfitMin HcellMin HcolMin Hnz Hcol9 Hboard Hrow0 Hrow9 Hcol0 HcolLE Hscan;
  apply dump_spatial_left;
  assert (Hshape : SudokuBoardShape b) by (exact (proj1 Hboard));
  rewrite (clear_board_cell_inhab b row column (@p1074_lib.inhabitant (list Z) inhabitant) Hshape) by lia;
  intros board_row board_col Hrange;
  destruct Hrange as [[[Hrow HrowLt] Hcol] HcolLt];
  exact (proj2 (valid_board_set_zero b row column Hboard
          (conj Hrow0 Hrow9) (conj Hcol0 Hcol9))
          board_row board_col (conj Hrow HrowLt) (conj Hcol HcolLt))).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_3 : solve_target_sudoku_partial_solve_wit_3_pure_split_goal_3.
Proof.
  timeout 10 (
  unfold solve_target_sudoku_partial_solve_wit_3_pure_split_goal_3;
  intros b board column digit_fits row inhabitant HrowMax HfitMax HcellMax HcolMax HrowMin HfitMin HcellMin HcolMin Hnz Hcol9 Hboard Hrow0 Hrow9 Hcol0 HcolLE Hscan;
  apply dump_spatial_left;
  assert (Hcell : board_cell b row column =
      Znth column (Znth row b (@p1074_lib.inhabitant (list Z) inhabitant)) 0) by
    (exact (board_cell_inhab b row column (@p1074_lib.inhabitant (list Z) inhabitant)
            (proj1 Hboard) (conj Hrow0 Hrow9) (conj Hcol0 Hcol9)));
  assert (Hbounds := (proj2 Hboard) row column (conj Hrow0 Hrow9) (conj Hcol0 Hcol9));
  rewrite <- Hcell;
  rewrite <- Hcell in Hnz;
  lia).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_4 : solve_target_sudoku_partial_solve_wit_3_pure_split_goal_4.
Proof.
  timeout 10 (
  unfold solve_target_sudoku_partial_solve_wit_3_pure_split_goal_4;
  intros b board column digit_fits row inhabitant HrowMax HfitMax HcellMax HcolMax HrowMin HfitMin HcellMin HcolMin Hnz Hcol9 Hboard Hrow0 Hrow9 Hcol0 HcolLE Hscan;
  apply dump_spatial_left;
  assert (Hcell : board_cell b row column =
      Znth column (Znth row b (@p1074_lib.inhabitant (list Z) inhabitant)) 0) by
    (exact (board_cell_inhab b row column (@p1074_lib.inhabitant (list Z) inhabitant)
            (proj1 Hboard) (conj Hrow0 Hrow9) (conj Hcol0 Hcol9)));
  assert (Hbounds := (proj2 Hboard) row column (conj Hrow0 Hrow9) (conj Hcol0 Hcol9));
  rewrite <- Hcell;
  exact (proj2 Hbounds)).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_3_pure : solve_target_sudoku_partial_solve_wit_3_pure.
Proof. aggressive_pre_process; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_1; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_2; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_3; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_3_pure_split_goal_4. Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_6_pure_split_goal_1 : solve_target_sudoku_partial_solve_wit_6_pure_split_goal_1.
Proof. qcp_all solve_target_sudoku_partial_solve_wit_6_pure_split_goal_1. Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_6_pure_split_goal_2 : solve_target_sudoku_partial_solve_wit_6_pure_split_goal_2.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_6_pure_split_goal_2; intros.
  apply dump_spatial_left.
  intros board_row board_col Hrange.
  destruct Hrange as [[[Hrow Hrow9] Hcol] Hcol9].
  exact (proj2 PreH10 board_row board_col (conj Hrow Hrow9) (conj Hcol Hcol9)).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_6_pure_split_goal_3 : solve_target_sudoku_partial_solve_wit_6_pure_split_goal_3.
Proof. unfold solve_target_sudoku_partial_solve_wit_6_pure_split_goal_3; intros b board column given_digit digit_fits row HrowMax HfitMax HgMax HcolMax HrowMin HfitMin HgMin HcolMin Hrow9 Hboard Hrow0 HrowLE Hscan.
  pre_process_default; repeat split_pures; dump_pre_spatial.
  apply scanned_rules_full with (row := row); try assumption; try lia. exact (proj1 Hboard). Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_6_pure : solve_target_sudoku_partial_solve_wit_6_pure.
Proof. aggressive_pre_process; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_6_pure_split_goal_1; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_6_pure_split_goal_2; Goal_apply proof_of_solve_target_sudoku_partial_solve_wit_6_pure_split_goal_3. Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_can_place_digit_safety_wit_1 : can_place_digit_safety_wit_1.
Proof. qcp_all can_place_digit_safety_wit_1. Qed.

Lemma proof_of_can_place_digit_safety_wit_2 : can_place_digit_safety_wit_2.
Proof. qcp_all can_place_digit_safety_wit_2. Qed.

Lemma proof_of_can_place_digit_safety_wit_4 : can_place_digit_safety_wit_4.
Proof. qcp_all can_place_digit_safety_wit_4. Qed.

Lemma proof_of_can_place_digit_safety_wit_5 : can_place_digit_safety_wit_5.
Proof. qcp_all can_place_digit_safety_wit_5. Qed.

Lemma proof_of_can_place_digit_safety_wit_6 : can_place_digit_safety_wit_6.
Proof. qcp_all can_place_digit_safety_wit_6. Qed.

Lemma proof_of_can_place_digit_safety_wit_8 : can_place_digit_safety_wit_8.
Proof. qcp_all can_place_digit_safety_wit_8. Qed.

Lemma proof_of_can_place_digit_safety_wit_9 : can_place_digit_safety_wit_9.
Proof. qcp_all can_place_digit_safety_wit_9. Qed.

Lemma proof_of_can_place_digit_safety_wit_10 : can_place_digit_safety_wit_10.
Proof. qcp_all can_place_digit_safety_wit_10. Qed.

Lemma proof_of_can_place_digit_safety_wit_11 : can_place_digit_safety_wit_11.
Proof. qcp_all can_place_digit_safety_wit_11. Qed.

Lemma proof_of_can_place_digit_safety_wit_12 : can_place_digit_safety_wit_12.
Proof. qcp_all can_place_digit_safety_wit_12. Qed.

Lemma proof_of_can_place_digit_safety_wit_13 : can_place_digit_safety_wit_13.
Proof. qcp_all can_place_digit_safety_wit_13. Qed.

Lemma proof_of_can_place_digit_safety_wit_14 : can_place_digit_safety_wit_14.
Proof. qcp_all can_place_digit_safety_wit_14. Qed.

Lemma proof_of_can_place_digit_safety_wit_16 : can_place_digit_safety_wit_16.
Proof. qcp_all can_place_digit_safety_wit_16. Qed.

Lemma proof_of_can_place_digit_safety_wit_17 : can_place_digit_safety_wit_17.
Proof. qcp_all can_place_digit_safety_wit_17. Qed.

Lemma proof_of_can_place_digit_safety_wit_18 : can_place_digit_safety_wit_18.
Proof. qcp_all can_place_digit_safety_wit_18. Qed.

Lemma proof_of_can_place_digit_safety_wit_19 : can_place_digit_safety_wit_19.
Proof. qcp_all can_place_digit_safety_wit_19. Qed.

Lemma proof_of_can_place_digit_safety_wit_20 : can_place_digit_safety_wit_20.
Proof. qcp_all can_place_digit_safety_wit_20. Qed.

Lemma proof_of_can_place_digit_safety_wit_21 : can_place_digit_safety_wit_21.
Proof. qcp_all can_place_digit_safety_wit_21. Qed.

Lemma proof_of_can_place_digit_safety_wit_23 : can_place_digit_safety_wit_23.
Proof. qcp_all can_place_digit_safety_wit_23. Qed.

Lemma proof_of_can_place_digit_safety_wit_24 : can_place_digit_safety_wit_24.
Proof. qcp_all can_place_digit_safety_wit_24. Qed.

Lemma proof_of_can_place_digit_entail_wit_2 : can_place_digit_entail_wit_2.
Proof.
  unfold can_place_digit_entail_wit_2; left; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH10))).
  assert (Hcol : board_cell b scan_index col <> digit) by
    (intro Hcell; apply PreH1; unfold board_cell in Hcell;
     rewrite (Znth_indep b scan_index [] inhabitant) in Hcell by lia;
     exact Hcell).
  assert (Hrow : board_cell b row scan_index <> digit) by
    (intro Hcell; apply PreH2; unfold board_cell in Hcell;
     rewrite (Znth_indep b row [] inhabitant) in Hcell by lia;
     exact Hcell).
  assert (Hnext :
    (board_cell b row scan_index <> digit) /\
    (board_cell b scan_index col <> digit)) by (split; assumption).
  timeout 5 (qcp_fast_parts ltac:(first [ assumption | reflexivity
                                         | lazymatch goal with
                                           | |- forall cell : Z, _ -> _ /\ _ =>
                                               intros cell HcellRange;
                                               destruct (Z.eq_dec cell scan_index) as [Heq | Hne];
                                               [ subst cell; exact Hnext
                                               | apply PreH19;
                                                 destruct HcellRange as [Hcell_nonneg Hcell_lt];
                                                 split; [exact Hcell_nonneg | lia] ]
                                           end
                                         | lia | solve [timeout 1 qcp_pure] ])).
Qed.

Lemma proof_of_can_place_digit_entail_wit_5 : can_place_digit_entail_wit_5.
Proof.
  unfold can_place_digit_entail_wit_5; left; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH9))).
  assert (Hcol : board_cell b scan_index box_column <> digit) by
    (intro Hcell; apply PreH1; unfold board_cell in Hcell;
     rewrite (Znth_indep b scan_index [] inhabitant) in Hcell by lia;
     exact Hcell).
  timeout 10 (qcp_fast_parts ltac:(first [ assumption | reflexivity
                                          | lazymatch goal with
                                            | |- forall cell : Z, _ -> board_cell b scan_index cell <> digit =>
                                                intros cell HcellRange;
                                                destruct (Z.eq_dec cell box_column) as [Heq | Hne];
                                                [ subst cell; exact Hcol
                                                | apply PreH27;
                                                  destruct HcellRange as [Hcell_ge Hcell_lt];
                                                  split; [exact Hcell_ge | lia] ]
                                            end
                                          | lia | solve [timeout 1 qcp_pure] ])).
Qed.

Lemma proof_of_can_place_digit_partial_solve_wit_1 : can_place_digit_partial_solve_wit_1.
Proof.
  unfold can_place_digit_partial_solve_wit_1; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH8))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board row scan_index inhabitant)).
Qed.

Lemma proof_of_can_place_digit_partial_solve_wit_2 : can_place_digit_partial_solve_wit_2.
Proof.
  unfold can_place_digit_partial_solve_wit_2; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH9))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_index col inhabitant)).
Qed.

Lemma proof_of_can_place_digit_partial_solve_wit_3 : can_place_digit_partial_solve_wit_3.
Proof.
  unfold can_place_digit_partial_solve_wit_3; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH8))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_index box_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_1 : search_best_sudoku_score_safety_wit_1.
Proof. qcp_all search_best_sudoku_score_safety_wit_1. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_2 : search_best_sudoku_score_safety_wit_2.
Proof. qcp_all search_best_sudoku_score_safety_wit_2. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_3 : search_best_sudoku_score_safety_wit_3.
Proof. qcp_all search_best_sudoku_score_safety_wit_3. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_4 : search_best_sudoku_score_safety_wit_4.
Proof. qcp_all search_best_sudoku_score_safety_wit_4. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_5 : search_best_sudoku_score_safety_wit_5.
Proof. qcp_all search_best_sudoku_score_safety_wit_5. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_6 : search_best_sudoku_score_safety_wit_6.
Proof. qcp_all search_best_sudoku_score_safety_wit_6. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_7 : search_best_sudoku_score_safety_wit_7.
Proof. qcp_all search_best_sudoku_score_safety_wit_7. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_8 : search_best_sudoku_score_safety_wit_8.
Proof. qcp_all search_best_sudoku_score_safety_wit_8. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_9 : search_best_sudoku_score_safety_wit_9.
Proof. qcp_all search_best_sudoku_score_safety_wit_9. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_10 : search_best_sudoku_score_safety_wit_10.
Proof. qcp_all search_best_sudoku_score_safety_wit_10. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_11 : search_best_sudoku_score_safety_wit_11.
Proof. qcp_all search_best_sudoku_score_safety_wit_11. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_12 : search_best_sudoku_score_safety_wit_12.
Proof. qcp_all search_best_sudoku_score_safety_wit_12. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_13 : search_best_sudoku_score_safety_wit_13.
Proof. qcp_all search_best_sudoku_score_safety_wit_13. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_14 : search_best_sudoku_score_safety_wit_14.
Proof. qcp_all search_best_sudoku_score_safety_wit_14. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_15 : search_best_sudoku_score_safety_wit_15.
Proof. qcp_all search_best_sudoku_score_safety_wit_15. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_16 : search_best_sudoku_score_safety_wit_16.
Proof. qcp_all search_best_sudoku_score_safety_wit_16. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_17 : search_best_sudoku_score_safety_wit_17.
Proof. qcp_all search_best_sudoku_score_safety_wit_17. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_18 : search_best_sudoku_score_safety_wit_18.
Proof. qcp_all search_best_sudoku_score_safety_wit_18. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_19 : search_best_sudoku_score_safety_wit_19.
Proof. qcp_all search_best_sudoku_score_safety_wit_19. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_20 : search_best_sudoku_score_safety_wit_20.
Proof. qcp_all search_best_sudoku_score_safety_wit_20. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_21 : search_best_sudoku_score_safety_wit_21.
Proof. qcp_all search_best_sudoku_score_safety_wit_21. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_22 : search_best_sudoku_score_safety_wit_22.
Proof. qcp_all search_best_sudoku_score_safety_wit_22. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_23 : search_best_sudoku_score_safety_wit_23.
Proof. qcp_all search_best_sudoku_score_safety_wit_23. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_26 : search_best_sudoku_score_safety_wit_26.
Proof. qcp_all search_best_sudoku_score_safety_wit_26. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_28 : search_best_sudoku_score_safety_wit_28.
Proof. qcp_all search_best_sudoku_score_safety_wit_28. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_30 : search_best_sudoku_score_safety_wit_30.
Proof. qcp_all search_best_sudoku_score_safety_wit_30. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_32 : search_best_sudoku_score_safety_wit_32.
Proof. qcp_all search_best_sudoku_score_safety_wit_32. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_34 : search_best_sudoku_score_safety_wit_34.
Proof. qcp_all search_best_sudoku_score_safety_wit_34. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_36 : search_best_sudoku_score_safety_wit_36.
Proof. qcp_all search_best_sudoku_score_safety_wit_36. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_38 : search_best_sudoku_score_safety_wit_38.
Proof. qcp_all search_best_sudoku_score_safety_wit_38. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_39 : search_best_sudoku_score_safety_wit_39.
Proof. qcp_all search_best_sudoku_score_safety_wit_39. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_40 : search_best_sudoku_score_safety_wit_40.
Proof. qcp_all search_best_sudoku_score_safety_wit_40. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_41 : search_best_sudoku_score_safety_wit_41.
Proof. qcp_all search_best_sudoku_score_safety_wit_41. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_42 : search_best_sudoku_score_safety_wit_42.
Proof. qcp_all search_best_sudoku_score_safety_wit_42. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_43 : search_best_sudoku_score_safety_wit_43.
Proof. qcp_all search_best_sudoku_score_safety_wit_43. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_44 : search_best_sudoku_score_safety_wit_44.
Proof. qcp_all search_best_sudoku_score_safety_wit_44. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_45 : search_best_sudoku_score_safety_wit_45.
Proof. qcp_all search_best_sudoku_score_safety_wit_45. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_46 : search_best_sudoku_score_safety_wit_46.
Proof. qcp_all search_best_sudoku_score_safety_wit_46. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_47 : search_best_sudoku_score_safety_wit_47.
Proof. qcp_all search_best_sudoku_score_safety_wit_47. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_48 : search_best_sudoku_score_safety_wit_48.
Proof. qcp_all search_best_sudoku_score_safety_wit_48. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_49 : search_best_sudoku_score_safety_wit_49.
Proof. qcp_all search_best_sudoku_score_safety_wit_49. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_50 : search_best_sudoku_score_safety_wit_50.
Proof. qcp_all search_best_sudoku_score_safety_wit_50. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_51 : search_best_sudoku_score_safety_wit_51.
Proof. qcp_all search_best_sudoku_score_safety_wit_51. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_52 : search_best_sudoku_score_safety_wit_52.
Proof. qcp_all search_best_sudoku_score_safety_wit_52. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_53 : search_best_sudoku_score_safety_wit_53.
Proof. qcp_all search_best_sudoku_score_safety_wit_53. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_54 : search_best_sudoku_score_safety_wit_54.
Proof. qcp_all search_best_sudoku_score_safety_wit_54. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_55 : search_best_sudoku_score_safety_wit_55.
Proof. qcp_all search_best_sudoku_score_safety_wit_55. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_56 : search_best_sudoku_score_safety_wit_56.
Proof. qcp_all search_best_sudoku_score_safety_wit_56. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_57 : search_best_sudoku_score_safety_wit_57.
Proof. qcp_all search_best_sudoku_score_safety_wit_57. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_58 : search_best_sudoku_score_safety_wit_58.
Proof. qcp_all search_best_sudoku_score_safety_wit_58. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_59 : search_best_sudoku_score_safety_wit_59.
Proof. qcp_all search_best_sudoku_score_safety_wit_59. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_60 : search_best_sudoku_score_safety_wit_60.
Proof. qcp_all search_best_sudoku_score_safety_wit_60. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_61 : search_best_sudoku_score_safety_wit_61.
Proof. qcp_all search_best_sudoku_score_safety_wit_61. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_64 : search_best_sudoku_score_safety_wit_64.
Proof. qcp_all search_best_sudoku_score_safety_wit_64. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_65 : search_best_sudoku_score_safety_wit_65.
Proof. qcp_all search_best_sudoku_score_safety_wit_65. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_68 : search_best_sudoku_score_safety_wit_68.
Proof. qcp_all search_best_sudoku_score_safety_wit_68. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_69 : search_best_sudoku_score_safety_wit_69.
Proof. qcp_all search_best_sudoku_score_safety_wit_69. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_72 : search_best_sudoku_score_safety_wit_72.
Proof. qcp_all search_best_sudoku_score_safety_wit_72. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_73 : search_best_sudoku_score_safety_wit_73.
Proof. qcp_all search_best_sudoku_score_safety_wit_73. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_76 : search_best_sudoku_score_safety_wit_76.
Proof. qcp_all search_best_sudoku_score_safety_wit_76. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_77 : search_best_sudoku_score_safety_wit_77.
Proof. qcp_all search_best_sudoku_score_safety_wit_77. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_80 : search_best_sudoku_score_safety_wit_80.
Proof. qcp_all search_best_sudoku_score_safety_wit_80. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_81 : search_best_sudoku_score_safety_wit_81.
Proof. qcp_all search_best_sudoku_score_safety_wit_81. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_84 : search_best_sudoku_score_safety_wit_84.
Proof. qcp_all search_best_sudoku_score_safety_wit_84. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_85 : search_best_sudoku_score_safety_wit_85.
Proof. qcp_all search_best_sudoku_score_safety_wit_85. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_86 : search_best_sudoku_score_safety_wit_86.
Proof. qcp_all search_best_sudoku_score_safety_wit_86. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_88 : search_best_sudoku_score_safety_wit_88.
Proof. qcp_all search_best_sudoku_score_safety_wit_88. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_90 : search_best_sudoku_score_safety_wit_90.
Proof. qcp_all search_best_sudoku_score_safety_wit_90. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_92 : search_best_sudoku_score_safety_wit_92.
Proof. qcp_all search_best_sudoku_score_safety_wit_92. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_94 : search_best_sudoku_score_safety_wit_94.
Proof. qcp_all search_best_sudoku_score_safety_wit_94. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_96 : search_best_sudoku_score_safety_wit_96.
Proof. qcp_all search_best_sudoku_score_safety_wit_96. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_98 : search_best_sudoku_score_safety_wit_98.
Proof. qcp_all search_best_sudoku_score_safety_wit_98. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_100 : search_best_sudoku_score_safety_wit_100.
Proof. qcp_all search_best_sudoku_score_safety_wit_100. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_101 : search_best_sudoku_score_safety_wit_101.
Proof. qcp_all search_best_sudoku_score_safety_wit_101. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_102 : search_best_sudoku_score_safety_wit_102.
Proof. qcp_all search_best_sudoku_score_safety_wit_102. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_103 : search_best_sudoku_score_safety_wit_103.
Proof. qcp_all search_best_sudoku_score_safety_wit_103. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_104 : search_best_sudoku_score_safety_wit_104.
Proof. qcp_all search_best_sudoku_score_safety_wit_104. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_105 : search_best_sudoku_score_safety_wit_105.
Proof. qcp_all search_best_sudoku_score_safety_wit_105. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_107 : search_best_sudoku_score_safety_wit_107.
Proof. qcp_all search_best_sudoku_score_safety_wit_107. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_109 : search_best_sudoku_score_safety_wit_109.
Proof. qcp_all search_best_sudoku_score_safety_wit_109. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_2 : search_best_sudoku_score_entail_wit_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_4_1 : search_best_sudoku_score_entail_wit_4_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_4_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_4_2 : search_best_sudoku_score_entail_wit_4_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_4_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_5_1 : search_best_sudoku_score_entail_wit_5_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_5_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_5_2 : search_best_sudoku_score_entail_wit_5_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_5_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_10 : search_best_sudoku_score_entail_wit_10.
Proof. qcp_all search_best_sudoku_score_entail_wit_10. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_14_1 : search_best_sudoku_score_entail_wit_14_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_14_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_14_2 : search_best_sudoku_score_entail_wit_14_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_14_2. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_15_1 : search_best_sudoku_score_entail_wit_15_1.
Proof. qcp_all search_best_sudoku_score_entail_wit_15_1. Qed.

Lemma proof_of_search_best_sudoku_score_entail_wit_15_2 : search_best_sudoku_score_entail_wit_15_2.
Proof. qcp_all search_best_sudoku_score_entail_wit_15_2. Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_1 : search_best_sudoku_score_partial_solve_wit_1.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_1; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH4))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_2 : search_best_sudoku_score_partial_solve_wit_2.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_2; intro HP;
  unfold search_best_sudoku_score_partial_solve_wit_2_aux; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH4))).
  pre_process_default;
  timeout 20 (qcp_fast_parts qcp_pure_leaf).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_3 : search_best_sudoku_score_partial_solve_wit_3.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_3; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_4 : search_best_sudoku_score_partial_solve_wit_4.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_4; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_5 : search_best_sudoku_score_partial_solve_wit_5.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_5; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_6 : search_best_sudoku_score_partial_solve_wit_6.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_6; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_7 : search_best_sudoku_score_partial_solve_wit_7.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_7; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_8 : search_best_sudoku_score_partial_solve_wit_8.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_8; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board scan_row scan_column inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_9 : search_best_sudoku_score_partial_solve_wit_9.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_9; intro HP;
  unfold search_best_sudoku_score_partial_solve_wit_9_aux; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH2))).
  pre_process_default;
  timeout 20 (qcp_fast_parts qcp_pure_leaf).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_10 : search_best_sudoku_score_partial_solve_wit_10.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_10; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH4))).
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read_any b board row col inhabitant)).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_11 : search_best_sudoku_score_partial_solve_wit_11.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_11; intro HP;
  unfold search_best_sudoku_score_partial_solve_wit_11_aux; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH4))).
  pre_process_default;
  timeout 20 (qcp_fast_parts qcp_pure_leaf).
Qed.

Lemma proof_of_search_best_sudoku_score_partial_solve_wit_12 : search_best_sudoku_score_partial_solve_wit_12.
Proof.
  unfold search_best_sudoku_score_partial_solve_wit_12; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5)));
  assert (Hshape' : SudokuBoardShape
      (replace_Znth row (replace_Znth col candidate_digit (Znth row b inhabitant)) b)) by
    qcp_shape_set_inhab;
  assert (Hlenb' : Zlength
      (replace_Znth row (replace_Znth col candidate_digit (Znth row b inhabitant)) b) = 9) by
    exact (proj1 Hshape');
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read_any
      (replace_Znth row (replace_Znth col candidate_digit (Znth row b inhabitant)) b)
      board row col inhabitant)).
Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_1 : solve_target_sudoku_safety_wit_1.
Proof. qcp_all solve_target_sudoku_safety_wit_1. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_2 : solve_target_sudoku_safety_wit_2.
Proof. qcp_all solve_target_sudoku_safety_wit_2. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_3 : solve_target_sudoku_safety_wit_3.
Proof. qcp_all solve_target_sudoku_safety_wit_3. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_4 : solve_target_sudoku_safety_wit_4.
Proof. qcp_all solve_target_sudoku_safety_wit_4. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_5 : solve_target_sudoku_safety_wit_5.
Proof. qcp_all solve_target_sudoku_safety_wit_5. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_6 : solve_target_sudoku_safety_wit_6.
Proof. qcp_all solve_target_sudoku_safety_wit_6. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_7 : solve_target_sudoku_safety_wit_7.
Proof. qcp_all solve_target_sudoku_safety_wit_7. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_8 : solve_target_sudoku_safety_wit_8.
Proof. qcp_all solve_target_sudoku_safety_wit_8. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_9 : solve_target_sudoku_safety_wit_9.
Proof. qcp_all solve_target_sudoku_safety_wit_9. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_10 : solve_target_sudoku_safety_wit_10.
Proof. qcp_all solve_target_sudoku_safety_wit_10. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_11 : solve_target_sudoku_safety_wit_11.
Proof. qcp_all solve_target_sudoku_safety_wit_11. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_12 : solve_target_sudoku_safety_wit_12.
Proof. qcp_all solve_target_sudoku_safety_wit_12. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_13 : solve_target_sudoku_safety_wit_13.
Proof. qcp_all solve_target_sudoku_safety_wit_13. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_14 : solve_target_sudoku_safety_wit_14.
Proof. qcp_all solve_target_sudoku_safety_wit_14. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_16 : solve_target_sudoku_safety_wit_16.
Proof. qcp_all solve_target_sudoku_safety_wit_16. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_18 : solve_target_sudoku_safety_wit_18.
Proof. qcp_all solve_target_sudoku_safety_wit_18. Qed.

Lemma proof_of_solve_target_sudoku_entail_wit_2 : solve_target_sudoku_entail_wit_2.
Proof. qcp_all solve_target_sudoku_entail_wit_2. Qed.

Lemma proof_of_solve_target_sudoku_return_wit_1 : solve_target_sudoku_return_wit_1.
Proof. qcp_all solve_target_sudoku_return_wit_1. Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_1 : solve_target_sudoku_partial_solve_wit_1.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_1; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH2)));
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read b board row column inhabitant)).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_2 : solve_target_sudoku_partial_solve_wit_2.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_2; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH3)));
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read_any b board row column inhabitant)).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_3 : solve_target_sudoku_partial_solve_wit_3.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_3; intro HP;
  unfold solve_target_sudoku_partial_solve_wit_3_aux; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH3))).
  pre_process_default;
  timeout 20 (qcp_fast_parts qcp_pure_leaf).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_4 : solve_target_sudoku_partial_solve_wit_4.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_4; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5)));
  assert (Hshape' : SudokuBoardShape
      (replace_Znth row (replace_Znth column 0 (Znth row b inhabitant)) b)) by
    qcp_shape_set_inhab;
  assert (Hlenb' : Zlength
      (replace_Znth row (replace_Znth column 0 (Znth row b inhabitant)) b) = 9) by
    exact (proj1 Hshape');
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read_any
      (replace_Znth row (replace_Znth column 0 (Znth row b inhabitant)) b)
      board row column inhabitant)).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_5 : solve_target_sudoku_partial_solve_wit_5.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_5; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH5)));
  assert (Hshape' : SudokuBoardShape
      (replace_Znth row (replace_Znth column 0 (Znth row b inhabitant)) b)) by
    qcp_shape_set_inhab;
  assert (Hlenb' : Zlength
      (replace_Znth row (replace_Znth column 0 (Znth row b inhabitant)) b) = 9) by
    exact (proj1 Hshape');
  pre_process_default;
  timeout 20 (qcp_fast_parts_last qcp_pure_leaf
    ltac:(qcp_int_array2_read_any
      (replace_Znth row (replace_Znth column 0 (Znth row b inhabitant)) b)
      board row column inhabitant)).
Qed.

Lemma proof_of_solve_target_sudoku_partial_solve_wit_6 : solve_target_sudoku_partial_solve_wit_6.
Proof.
  unfold solve_target_sudoku_partial_solve_wit_6; intro HP;
  unfold solve_target_sudoku_partial_solve_wit_6_aux; intros.
  assert (Hlenb : Zlength b = 9) by (exact (proj1 (proj1 PreH2))).
  pre_process_default;
  timeout 20 (qcp_fast_parts qcp_pure_leaf).
Qed.

Lemma proof_of_can_place_digit_safety_wit_15 : can_place_digit_safety_wit_15.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_can_place_digit_safety_wit_22 : can_place_digit_safety_wit_22.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_can_place_digit_safety_wit_25 : can_place_digit_safety_wit_25.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_25 : search_best_sudoku_score_safety_wit_25.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_27 : search_best_sudoku_score_safety_wit_27.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_29 : search_best_sudoku_score_safety_wit_29.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_31 : search_best_sudoku_score_safety_wit_31.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_33 : search_best_sudoku_score_safety_wit_33.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_35 : search_best_sudoku_score_safety_wit_35.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_37 : search_best_sudoku_score_safety_wit_37.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_87 : search_best_sudoku_score_safety_wit_87.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_89 : search_best_sudoku_score_safety_wit_89.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_91 : search_best_sudoku_score_safety_wit_91.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_93 : search_best_sudoku_score_safety_wit_93.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_95 : search_best_sudoku_score_safety_wit_95.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_97 : search_best_sudoku_score_safety_wit_97.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_99 : search_best_sudoku_score_safety_wit_99.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_106 : search_best_sudoku_score_safety_wit_106.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_108 : search_best_sudoku_score_safety_wit_108.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_search_best_sudoku_score_safety_wit_110 : search_best_sudoku_score_safety_wit_110.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_15 : solve_target_sudoku_safety_wit_15.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_17 : solve_target_sudoku_safety_wit_17.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_solve_target_sudoku_safety_wit_19 : solve_target_sudoku_safety_wit_19.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

End CheckedAutomaticObligations.
