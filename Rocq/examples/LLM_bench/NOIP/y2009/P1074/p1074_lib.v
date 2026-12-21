From Stdlib Require Import ZArith List Lia ClassicalDescription.
From SimpleC.Verification Require Import VCPrelude.
Import ListNotations.
Local Open Scope Z_scope.
Definition board_cell (b:list (list Z)) (r c:Z) := Znth c (Znth r b []) 0.
Definition SudokuBoardShape (b:list (list Z)) := Zlength b=9 /\ forall r,0<=r<9 -> Zlength (Znth r b [])=9.
(* A 9 by 9 board with digits 0 through 9. Zero marks an empty cell. *)
Definition SudokuBoardWithDigitsOrBlanks (b:list (list Z)) := SudokuBoardShape b /\ forall r c,0<=r<9 -> 0<=c<9 -> 0<=board_cell b r c<=9.
Definition NonzeroDigitsRespectSudokuRules (b:list (list Z)) := forall r c s t,0<=r<9 -> 0<=c<9 -> 0<=s<9 -> 0<=t<9 -> (r<>s \/ c<>t) -> board_cell b r c<>0 -> (r=s \/ c=t \/ (r/3=s/3 /\ c/3=t/3)) -> board_cell b r c<>board_cell b s t.
(* The digit does not occur in the target row, column or box. The caller clears the target cell when testing a given. *)
Definition DigitAbsentFromRowColumnAndBox (b:list (list Z)) (r c d:Z) := 1<=d<=9 /\ forall s t,0<=s<9 -> 0<=t<9 -> (r=s \/ c=t \/ (r/3=s/3 /\ c/3=t/3)) -> board_cell b s t<>d.
Definition set_board_cell (b:list (list Z)) (r c d:Z) := replace_Znth r (replace_Znth c d (Znth r b [])) b.
Definition CompletionPreservesClues (a b:list (list Z)) := forall r c,0<=r<9 -> 0<=c<9 -> board_cell a r c<>0 -> board_cell a r c=board_cell b r c.
(* A completely filled, conflict-free board that agrees with every original given. *)
Definition ValidSudokuCompletion (a b:list (list Z)) := SudokuBoardWithDigitsOrBlanks b /\ NonzeroDigitsRespectSudokuRules b /\ CompletionPreservesClues a b /\ forall r c,0<=r<9 -> 0<=c<9 -> 1<=board_cell b r c<=9.
Definition cell_weight r c := 6+Z.min (Z.min r (8-r)) (Z.min c (8-c)).
Definition sudoku_score (b:list (list Z)) := fold_right Z.add 0 (map (fun r=>fold_right Z.add 0 (map (fun c=>cell_weight r c * board_cell b r c) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]).
(* Return -1 exactly when no completion exists. Otherwise the score is attained and bounds all legal scores. *)
Definition MaximumSudokuScore (clues : list (list Z)) (answer : Z) : Prop :=
  (answer = -1 /\ forall completed, ~ ValidSudokuCompletion clues completed) \/
  ((exists completed,
      ValidSudokuCompletion clues completed /\ sudoku_score completed = answer) /\
   forall completed,
     ValidSudokuCompletion clues completed -> sudoku_score completed <= answer).
Definition BestCompletionScoreBelowDigit (a:list (list Z)) r c upto v := (v = -1 \/ exists d b,1<=d<upto /\ DigitAbsentFromRowColumnAndBox a r c d /\ ValidSudokuCompletion (set_board_cell a r c d) b /\ sudoku_score b=v) /\ forall d b,1<=d<upto -> DigitAbsentFromRowColumnAndBox a r c d -> ValidSudokuCompletion (set_board_cell a r c d) b -> sudoku_score b<=v.
Definition CellInRowMajorPrefix (i j r c:Z) := 0<=r<9 /\ 0<=c<9 /\ (r<i \/ (r=i /\ c<j)).
Definition count_legal_digits_below (b:list (list Z)) r c upto := fold_right Z.add 0 (map (fun d=>if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d) then 1 else 0) (filter (fun d=>Z.ltb d upto) [1;2;3;4;5;6;7;8;9])).
Definition BlankWithFewestLegalDigitsInPrefix (b:list (list Z)) i j r c least :=
 (r = -1 /\ c = -1 /\ least=10 /\ forall x y, CellInRowMajorPrefix i j x y -> board_cell b x y<>0) \/
 (CellInRowMajorPrefix i j r c /\ board_cell b r c=0 /\ least=count_legal_digits_below b r c 10 /\ forall x y, CellInRowMajorPrefix i j x y -> board_cell b x y=0 -> least<=count_legal_digits_below b x y 10).
Definition score_of_scanned_cells (b:list (list Z)) i j := fold_right Z.add 0 (map (fun r=>fold_right Z.add 0 (map (fun c=>if excluded_middle_informative (CellInRowMajorPrefix i j r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]).
Definition ScannedCluesRespectSudokuRules (b:list (list Z)) i j := forall r c,CellInRowMajorPrefix i j r c -> board_cell b r c<>0 -> DigitAbsentFromRowColumnAndBox (set_board_cell b r c 0) r c (board_cell b r c).

Lemma replace_Znth_twice_same_aux : forall {A : Type} (l : list A) (i : Z) (v w : A),
  0 <= i < Zlength l -> replace_Znth i w (replace_Znth i v l) = replace_Znth i w l.
Proof.
  intros A l. induction l as [|a l IH]; intros i v w Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
    + subst i. unfold replace_Znth. simpl. reflexivity.
    + assert (Hipos : i > 0) by lia.
      repeat rewrite replace_Znth_cons by lia.
      f_equal.
      apply IH with (i := i - 1).
      lia.
Qed.

Class Inhabited (A : Type) : Type := { inhabitant : A }.
Global Instance list_Z_inhabited : Inhabited (list Z) := {| inhabitant := [] |}.
From Stdlib Require Export ClassicalDescription.

Lemma block_member_bounds : forall x y, 0 <= x < 9 -> 0 <= y < 9 ->
  x / 3 = y / 3 -> y / 3 * 3 <= x < y / 3 * 3 + 3.
Proof.
  intros x y Hx Hy Hsame.
  assert (0 < 3) by lia.
  assert (3 <> 0) as Hne by lia.
  pose proof (Z.div_mod x 3 Hne) as Hxdiv.
  pose proof (Z.mod_pos_bound x 3 H) as Hxmod.
  assert (x / 3 * 3 <= x) as Hxlo by nia.
  assert (x < (x / 3 + 1) * 3) as Hxhi by nia.
  rewrite Hsame in Hxlo, Hxhi.
  lia.
Qed.

Lemma block_bounds_same_quot : forall x y, 0 <= x < 9 -> 0 <= y < 9 ->
  x / 3 * 3 <= y < x / 3 * 3 + 3 -> x / 3 = y / 3.
Proof.
  intros x y Hx Hy Hbounds.
  assert (0 < 3) as Hpos by lia.
  assert (3 <> 0) as Hne by lia.
  pose proof (Z.div_mod y 3 Hne) as Hydiv.
  pose proof (Z.mod_pos_bound y 3 Hpos) as Hymod.
  destruct Hbounds as [Hlo Hhi].
  assert (y / 3 <= x / 3) as Hle by nia.
  assert (x / 3 <= y / 3) as Hge by nia.
  lia.
Qed.

Lemma floor_block_bounds : forall x, 0 <= x < 9 -> 0 <= (x / 3) * 3 <= 6.
Proof.
  intros x Hx.
  assert (0 < 3) as Hpos by lia.
  assert (3 <> 0) as Hne by lia.
  pose proof (Z.div_mod x 3 Hne) as Hdiv.
  pose proof (Z.mod_pos_bound x 3 Hpos) as Hmod.
  nia.
Qed.

Lemma board_cell_set_same : forall b r c d, SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell (set_board_cell b r c d) r c = d.
Proof.
  intros b r c d Hshape Hr Hc.
  destruct Hshape as [Hb Hrows].
  assert (Zlength (Znth r b []) = 9) as Hrow by (apply Hrows; lia).
  unfold board_cell, set_board_cell.
  rewrite Znth_replace_Znth_Same with (d := ([] : list Z)) (l := b) (i := r)
    (v := replace_Znth c d (Znth r b [])) by (rewrite Hb; lia).
  rewrite Znth_replace_Znth_Same with (d := 0) (l := Znth r b []) (i := c)
    (v := d) by (rewrite Hrow; lia).
  reflexivity.
Qed.

Lemma board_cell_set_other : forall b r c d x y, SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  0 <= x < 9 -> 0 <= y < 9 -> (r<>x \/ c<>y) ->
  board_cell (set_board_cell b r c d) x y = board_cell b x y.
Proof.
  intros b r c d x y Hshape Hr Hc Hx Hy Hother.
  destruct Hshape as [Hb Hrows].
  assert (Zlength (Znth r b []) = 9) as Hrow by (apply Hrows; lia).
  assert (0 <= c < Zlength (Znth r b [])) as Hcin by (rewrite Hrow; lia).
  assert (0 <= y < Zlength (Znth r b [])) as Hyin by (rewrite Hrow; lia).
  assert (0 <= r < Zlength b) as Hrin by (rewrite Hb; lia).
  assert (0 <= x < Zlength b) as Hxin by (rewrite Hb; lia).
  unfold board_cell, set_board_cell.
  destruct (Z.eq_dec r x) as [Hrx | Hrx].
  - subst x.
    destruct Hother as [Hbad | Hcy]; [contradiction |].
    rewrite Znth_replace_Znth_Same with (d := ([] : list Z)) (l := b) (i := r)
      (v := replace_Znth c d (Znth r b [])) by (rewrite Hb; lia).
    rewrite Znth_replace_Znth_Diff with (d := 0) (l := Znth r b []) (i := c)
      (j := y) (v := d) by first [exact Hcin | exact Hyin | exact Hcy].
    reflexivity.
  - rewrite Znth_replace_Znth_Diff with (d := ([] : list Z)) (l := b) (i := r)
      (j := x) (v := replace_Znth c d (Znth r b [])) by
        first [exact Hrin | exact Hxin | exact Hrx].
    reflexivity.
Qed.

Lemma set_board_cell_shape : forall b r c d, SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  SudokuBoardShape (set_board_cell b r c d).
Proof.
  intros b r c d Hshape Hr Hc.
  destruct Hshape as [Hb Hrows].
  assert (0 <= r < Zlength b) as Hrin by (rewrite Hb; lia).
  unfold SudokuBoardShape, set_board_cell.
  split.
  - rewrite ListLib.Zlength_replace_Znth; exact Hb.
  - intros z Hz.
    assert (0 <= z < Zlength b) as Hzin by (rewrite Hb; lia).
    destruct (Z.eq_dec r z) as [Hrz | Hrz].
    + subst z.
      rewrite Znth_replace_Znth_Same with (d := ([] : list Z)) by (rewrite Hb; lia).
      rewrite ListLib.Zlength_replace_Znth.
      apply Hrows; lia.
    + rewrite Znth_replace_Znth_Diff with (d := ([] : list Z)) (l := b) (i := r)
        (j := z) (v := replace_Znth c d (Znth r b [])) by
          first [exact Hrin | exact Hzin | exact Hrz].
      apply Hrows; lia.
Qed.

Lemma set_board_cell_idem : forall b r c d, SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  set_board_cell (set_board_cell b r c d) r c 0 = set_board_cell b r c 0.
Proof.
  intros b r c d Hshape Hr Hc.
  destruct Hshape as [Hb Hrows].
  unfold set_board_cell.
  rewrite Znth_replace_Znth_Same with (d := ([] : list Z)) (l := b) (i := r)
    (v := replace_Znth c d (Znth r b [])) by (rewrite Hb; lia).
  change (replace_Znth r (replace_Znth c 0 (replace_Znth c d (Znth r b [])))
            (replace_Znth r (replace_Znth c d (Znth r b [])) b) =
          replace_Znth r (replace_Znth c 0 (Znth r b [])) b).
  rewrite (replace_Znth_twice_same_aux b r (replace_Znth c d (Znth r b []))
             (replace_Znth c 0 (replace_Znth c d (Znth r b [])))) by (rewrite Hb; lia).
  rewrite (replace_Znth_twice_same_aux (Znth r b []) c d 0)
    by (rewrite (Hrows r) by lia; lia).
  reflexivity.
Qed.

Lemma set_board_cell_restore : forall b r c d, SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell b r c = d -> set_board_cell b r c d = b.
Proof.
  intros b r c d Hshape Hr Hc Hcell.
  unfold set_board_cell.
  unfold board_cell in Hcell.
  rewrite <- Hcell.
  change (replace_Znth r (replace_Znth c (Znth c (Znth r b []) 0) (Znth r b [])) b = b).
  rewrite (replace_Znth_Znth c (Znth r b []) 0).
  rewrite (replace_Znth_Znth r b ([] : list Z)).
  reflexivity.
Qed.

Lemma valid_board_set_blank : forall b r c d, SudokuBoardWithDigitsOrBlanks b -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell b r c = 0 -> 1 <= d <= 9 -> SudokuBoardWithDigitsOrBlanks (set_board_cell b r c d).
Proof.
  intros b r c d Hb Hr Hc Hblank Hd.
  destruct Hb as [Hshape Hdigits].
  assert (Hshape0 : SudokuBoardShape b) by exact Hshape.
  split; [apply set_board_cell_shape with (r := r) (c := c); assumption |].
  intros x y Hx Hy.
  destruct (Z.eq_dec r x) as [Hrx | Hrx].
  - destruct (Z.eq_dec c y) as [Hcy | Hcy]; subst; [rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]); lia |].
    rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    apply Hdigits; lia.
  - rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    apply Hdigits; lia.
Qed.

Lemma valid_board_set_zero : forall b r c, SudokuBoardWithDigitsOrBlanks b -> 0 <= r < 9 -> 0 <= c < 9 ->
  SudokuBoardWithDigitsOrBlanks (set_board_cell b r c 0).
Proof.
  intros b r c Hb Hr Hc.
  destruct Hb as [Hshape Hdigits].
  split; [apply set_board_cell_shape with (r := r) (c := c); assumption |].
  intros x y Hx Hy.
  destruct (Z.eq_dec r x) as [Hrx | Hrx].
  - destruct (Z.eq_dec c y) as [Hcy | Hcy]; subst; [rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]); lia |].
    rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    apply Hdigits; lia.
  - rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    apply Hdigits; lia.
Qed.

Lemma absent_set_zero_same : forall b r c d, SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  DigitAbsentFromRowColumnAndBox b r c d -> DigitAbsentFromRowColumnAndBox (set_board_cell b r c 0) r c d.
Proof.
  intros b r c d Hshape Hr Hc Habs.
  destruct Habs as [Hd Hforall].
  split; [exact Hd |].
  intros s t Hs Ht Hnear.
  destruct (Z.eq_dec r s) as [Hrs | Hrs].
  - destruct (Z.eq_dec c t) as [Hct | Hct]; subst; [rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]); lia |].
    rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    exact (Hforall s t Hs Ht Hnear).
  - rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    exact (Hforall s t Hs Ht Hnear).
Qed.

Lemma completion_digit_bounds : forall clues completed r c, ValidSudokuCompletion clues completed ->
  0 <= r < 9 -> 0 <= c < 9 -> 1 <= board_cell completed r c <= 9.
Proof.
  intros clues completed r c Hcomp Hr Hc.
  destruct Hcomp as [Hvalid [Hrules [Hpreserve Hfilled]]].
  apply Hfilled; lia.
Qed.

Lemma completion_restrict_digit : forall clues completed r c, SudokuBoardShape clues -> ValidSudokuCompletion clues completed ->
  board_cell clues r c = 0 -> 0 <= r < 9 -> 0 <= c < 9 ->
  ValidSudokuCompletion (set_board_cell clues r c (board_cell completed r c)) completed.
Proof.
  intros clues completed r c Hshape Hcomp Hblank Hr Hc.
  destruct Hcomp as [Hvalid [Hrules [Hpreserve Hfilled]]].
  split; [exact Hvalid |].
  split; [exact Hrules |].
  split; [| exact Hfilled].
  intros x y Hx Hy HnewNonzero.
  destruct (Z.eq_dec r x) as [Hrx | Hrx].
  - destruct (Z.eq_dec c y) as [Hcy | Hcy]; subst.
    + rewrite board_cell_set_same in HnewNonzero by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_same by (solve [assumption | lia | left; assumption | right; assumption]).
      reflexivity.
    + rewrite board_cell_set_other in HnewNonzero by (solve [assumption | lia | left; assumption | right; assumption]).
      rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hpreserve; lia.
  - rewrite board_cell_set_other in HnewNonzero by (solve [assumption | lia | left; assumption | right; assumption]).
    rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]).
    apply Hpreserve; lia.
Qed.

Lemma completion_cell_legal : forall clues completed r c, ValidSudokuCompletion clues completed ->
  board_cell clues r c = 0 -> 0 <= r < 9 -> 0 <= c < 9 ->
  DigitAbsentFromRowColumnAndBox clues r c (board_cell completed r c).
Proof.
  intros clues completed r c Hcomp Hblank Hr Hc.
  destruct Hcomp as [Hvalid [Hrules [Hpreserve Hfilled]]].
  assert (Hd : 1 <= board_cell completed r c <= 9) by (apply Hfilled; lia).
  split; [exact Hd |].
  intros s t Hs Ht Hnear Heq.
  assert (Hcompnonzero : board_cell completed r c <> 0) by lia.
  destruct (Z.eq_dec r s) as [Hrs | Hrs].
  - destruct (Z.eq_dec c t) as [Hct | Hct].
    + subst s; subst t.
      apply Hcompnonzero.
      rewrite <- Heq.
      exact Hblank.
    + assert (Hne : r <> s \/ c <> t) by (right; exact Hct).
      assert (Hclue_nonzero : board_cell clues s t <> 0).
      { intro Hz; apply Hcompnonzero; rewrite <- Heq; exact Hz. }
      assert (Hpres_st := Hpreserve s t Hs Ht Hclue_nonzero).
      assert (Hbad := Hrules r c s t Hr Hc Hs Ht Hne Hcompnonzero Hnear).
      apply Hbad.
      rewrite <- Hpres_st.
      rewrite Heq.
      reflexivity.
  - assert (Hne : r <> s \/ c <> t) by (left; exact Hrs).
    assert (Hclue_nonzero : board_cell clues s t <> 0).
    { intro Hz; apply Hcompnonzero; rewrite <- Heq; exact Hz. }
    assert (Hpres_st := Hpreserve s t Hs Ht Hclue_nonzero).
    assert (Hbad := Hrules r c s t Hr Hc Hs Ht Hne Hcompnonzero Hnear).
    apply Hbad.
    rewrite <- Hpres_st.
    rewrite Heq.
    reflexivity.
Qed.

Lemma edge_distance_eq_cell_weight : forall r c, 0 <= r < 9 -> 0 <= c < 9 ->
  6 + Z.min (Z.min r (8-r)) (Z.min c (8-c)) = cell_weight r c.
Proof.
  intros r c Hr Hc. unfold cell_weight. reflexivity.
Qed.

Lemma not_absent_from_row : forall b r c d i, 0<=r<9 -> 0<=c<9 -> 0<=i<9 ->
  board_cell b r i = d -> ~ DigitAbsentFromRowColumnAndBox b r c d.
Proof.
  intros b r c d i Hr Hc Hi Heq Habs.
  destruct Habs as [Hd Hforall].
  assert (Hnear : r = r \/ c = i \/ (r/3=r/3 /\ c/3=i/3)) by (left; reflexivity).
  apply (Hforall r i Hr Hi Hnear). exact Heq.
Qed.

Lemma not_absent_from_col : forall b r c d i, 0<=r<9 -> 0<=c<9 -> 0<=i<9 ->
  board_cell b i c = d -> ~ DigitAbsentFromRowColumnAndBox b r c d.
Proof.
  intros b r c d i Hr Hc Hi Heq Habs.
  destruct Habs as [Hd Hforall].
  assert (Hnear : r = i \/ c = c \/ (r/3=i/3 /\ c/3=c/3)) by (right; left; reflexivity).
  apply (Hforall i c Hi Hc Hnear). exact Heq.
Qed.

Lemma not_absent_from_box : forall b r c d s t, 0<=r<9 -> 0<=c<9 -> 0<=s<9 -> 0<=t<9 ->
  r/3=s/3 -> c/3=t/3 -> board_cell b s t = d -> ~ DigitAbsentFromRowColumnAndBox b r c d.
Proof.
  intros b r c d s t Hr Hc Hs Ht Hrq Hcq Heq Habs.
  destruct Habs as [Hd Hforall].
  assert (Hnear : r=s \/ c=t \/ (r/3=s/3 /\ c/3=t/3)) by (right; right; split; assumption).
  apply (Hforall s t Hs Ht Hnear). exact Heq.
Qed.

Lemma can_place_absent_from_scans : forall b r c d top left, SudokuBoardWithDigitsOrBlanks b ->
  0<=r<9 -> 0<=c<9 -> 1<=d<=9 -> top = r/3*3 -> left = c/3*3 ->
  0<=top -> top<=6 -> 0<=left -> left<=6 ->
  (forall t, 0<=t<9 -> board_cell b r t <> d /\ board_cell b t c <> d) ->
  (forall s t, top<=s -> s<top+3 -> left<=t -> t<left+3 -> board_cell b s t <> d) ->
  DigitAbsentFromRowColumnAndBox b r c d.
Proof.
  intros b r c d top left Hb Hr Hc Hd Htop Hleft Htop0 Htop6 Hleft0 Hleft6 Hscan Hbox.
  split; [exact Hd |].
  intros s t Hs Ht Hnear.
  destruct Hnear as [Hrs | [Hct | [Hrq Hcq]]].
  - subst s. exact (proj1 (Hscan t Ht)).
  - subst t. exact (proj2 (Hscan s Hs)).
  - apply Hbox.
    + pose proof (block_member_bounds s r Hs Hr (eq_sym Hrq)).
      rewrite Htop in *; lia.
    + pose proof (block_member_bounds s r Hs Hr (eq_sym Hrq)).
      rewrite Htop in *; lia.
    + pose proof (block_member_bounds t c Ht Hc (eq_sym Hcq)).
      rewrite Hleft in *; lia.
    + pose proof (block_member_bounds t c Ht Hc (eq_sym Hcq)).
      rewrite Hleft in *; lia.
Qed.

Lemma fold_right_append_singleton_Z : forall (xs:list Z) (a:Z),
  fold_right Z.add 0 (xs ++ [a]) = fold_right Z.add 0 xs + a.
Proof.
  induction xs as [|x xs IH]; intros a; cbn.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma fold_right_singleton_Z : forall (a:Z),
  fold_right Z.add 0 [a] = a.
Proof.
  intros a; cbn; lia.
Qed.

Lemma fold_right_append_Z : forall (xs ys:list Z),
  fold_right Z.add 0 (xs ++ ys) = fold_right Z.add 0 xs + fold_right Z.add 0 ys.
Proof.
  induction xs as [|x xs IH]; intros ys; cbn.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma fold_right_map_congr_Z : forall {A : Type} (xs:list A) (f g:A -> Z),
  (forall x, In x xs -> f x = g x) -> fold_right Z.add 0 (map f xs) = fold_right Z.add 0 (map g xs).
Proof.
  intros A xs. induction xs as [|a xs IH]; intros f g H; cbn.
  - reflexivity.
  - assert (Ha : f a = g a) by (apply H; left; reflexivity).
    assert (Htail : fold_right Z.add 0 (map f xs) = fold_right Z.add 0 (map g xs))
      by (apply IH; intros x Hx; apply H; right; exact Hx).
    lia.
Qed.

Lemma count_legal_digits_below_step : forall b r c d, 1 <= d < 10 ->
  count_legal_digits_below b r c (d+1) = count_legal_digits_below b r c d +
    (if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d) then 1 else 0).
Proof.
  intros b r c d Hd.
  assert (d=1 \/ d=2 \/ d=3 \/ d=4 \/ d=5 \/ d=6 \/ d=7 \/ d=8 \/ d=9) as Hcases by lia.
  assert (filter (fun x => Z.ltb x (d+1)) [1;2;3;4;5;6;7;8;9] =
          filter (fun x => Z.ltb x d) [1;2;3;4;5;6;7;8;9] ++ [d]) as Hfilter by
    (destruct Hcases as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; subst; reflexivity).
  unfold count_legal_digits_below.
  rewrite Hfilter.
  rewrite map_app.
  cbn.
  rewrite fold_right_append_singleton_Z.
  reflexivity.
Qed.

Lemma count_legal_digits_below_nonneg : forall b r c upto,
  0 <= count_legal_digits_below b r c upto.
Proof.
  intros b r c upto. unfold count_legal_digits_below.
  induction (filter (fun d => Z.ltb d upto) [1;2;3;4;5;6;7;8;9]) as [|d ds IH]; cbn.
  - lia.
  - destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d)); lia.
Qed.

Lemma length_filter_digits_le_nine : forall upto,
  Zlength (filter (fun d => Z.ltb d upto) [1;2;3;4;5;6;7;8;9]) <= 9.
Proof.
  intros upto. cbn.
  destruct (Z.ltb 1 upto) eqn:H1; cbn;
  destruct (Z.ltb 2 upto) eqn:H2; cbn;
  destruct (Z.ltb 3 upto) eqn:H3; cbn;
  destruct (Z.ltb 4 upto) eqn:H4; cbn;
  destruct (Z.ltb 5 upto) eqn:H5; cbn;
  destruct (Z.ltb 6 upto) eqn:H6; cbn;
  destruct (Z.ltb 7 upto) eqn:H7; cbn;
  destruct (Z.ltb 8 upto) eqn:H8; cbn;
  destruct (Z.ltb 9 upto) eqn:H9; cbn;
  rewrite ?Zlength_nil, ?Zlength_cons; lia.
Qed.

Lemma count_legal_digits_below_le_aux : forall (b:list (list Z)) r c (ds:list Z),
  fold_right Z.add 0 (map (fun d => if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d) then 1 else 0) ds) <= Zlength ds.
Proof.
  intros b r c ds. induction ds as [|d ds IH].
  - rewrite Zlength_nil; cbn; lia.
  - change ((if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d) then 1 else 0) +
            fold_right Z.add 0 (map (fun e => if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c e) then 1 else 0) ds) <=
            Zlength (d :: ds)).
    rewrite Zlength_cons.
    destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d)) as [Hok | Hbad].
    + change (1 + fold_right Z.add 0 (map (fun e => if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c e) then 1 else 0) ds) <= Zlength ds + 1).
      lia.
    + change (0 + fold_right Z.add 0 (map (fun e => if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c e) then 1 else 0) ds) <= Zlength ds + 1).
      lia.
Qed.

Lemma count_legal_digits_below_le : forall b r c upto,
  count_legal_digits_below b r c upto <= 9.
Proof.
  intros b r c upto. unfold count_legal_digits_below.
  pose proof (count_legal_digits_below_le_aux b r c (filter (fun d => Z.ltb d upto) [1;2;3;4;5;6;7;8;9])) as H1.
  pose proof (length_filter_digits_le_nine upto) as H2.
  lia.
Qed.

Lemma count_legal_digits_below_mono_aux : forall (b:list (list Z)) r c u v (ds:list Z), u <= v ->
  fold_right Z.add 0 (map (fun d => if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d) then 1 else 0) (filter (fun d => Z.ltb d u) ds)) <=
  fold_right Z.add 0 (map (fun d => if excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d) then 1 else 0) (filter (fun d => Z.ltb d v) ds)).
Proof.
  intros b r c u v ds. induction ds as [|a ds IH]; intro Huv; cbn.
  - lia.
  - destruct (Z.ltb a v) eqn:Hav; destruct (Z.ltb a u) eqn:Hau.
    + cbn.
      destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c a));
      specialize (IH Huv); lia.
    + cbn.
      destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c a));
      specialize (IH Huv); lia.
    + cbn.
      apply Z.ltb_lt in Hau. apply Z.ltb_ge in Hav. lia.
    + cbn. specialize (IH Huv); lia.
Qed.

Lemma count_legal_digits_below_mono : forall b r c u v, u <= v ->
  count_legal_digits_below b r c u <= count_legal_digits_below b r c v.
Proof.
  intros b r c u v Huv. unfold count_legal_digits_below.
  apply count_legal_digits_below_mono_aux. exact Huv.
Qed.

Lemma count_zero_no_completion : forall clues r c completed, SudokuBoardWithDigitsOrBlanks clues ->
  0 <= r < 9 -> 0 <= c < 9 -> board_cell clues r c = 0 ->
  count_legal_digits_below clues r c 10 = 0 -> ValidSudokuCompletion clues completed -> False.
Proof.
  intros clues r c completed Hclues Hr Hc Hblank Hcount Hcomp.
  pose proof (completion_cell_legal clues completed r c Hcomp Hblank Hr Hc) as Hlegal.
  pose proof (completion_digit_bounds clues completed r c Hcomp Hr Hc) as Hd.
  assert (Hd10 : 1 <= board_cell completed r c < 10) by lia.
  assert (Hterm : (if excluded_middle_informative (DigitAbsentFromRowColumnAndBox clues r c (board_cell completed r c)) then 1 else 0) = 1).
  { destruct (excluded_middle_informative _) as [Ht | Hf]; [reflexivity | contradiction]. }
  pose proof (count_legal_digits_below_step clues r c (board_cell completed r c) Hd10) as Hstep.
  rewrite Hterm in Hstep.
  pose proof (count_legal_digits_below_nonneg clues r c (board_cell completed r c)) as Hnon.
  pose proof (count_legal_digits_below_mono clues r c (board_cell completed r c + 1) 10) as Hmono.
  assert (Hmono' : count_legal_digits_below clues r c (board_cell completed r c + 1) <= count_legal_digits_below clues r c 10) by (apply Hmono; lia).
  lia.
Qed.

Lemma fold_right_nonneg_aux : forall {A : Type} (xs : list A) (f : A -> Z),
  (forall x, In x xs -> 0 <= f x) -> 0 <= fold_right Z.add 0 (map f xs).
Proof.
  intros A xs. induction xs as [|a xs IH]; intros f H; cbn.
  - lia.
  - assert (Ha : 0 <= f a) by (apply H; left; reflexivity).
    assert (Htail : 0 <= fold_right Z.add 0 (map f xs)).
    { apply IH. intros x Hx; apply H; right; exact Hx. }
    lia.
Qed.

Lemma fold_right_le_aux : forall {A : Type} (xs : list A) (f g : A -> Z),
  (forall x, In x xs -> f x <= g x) -> fold_right Z.add 0 (map f xs) <= fold_right Z.add 0 (map g xs).
Proof.
  intros A xs. induction xs as [|a xs IH]; intros f g H; cbn.
  - lia.
  - assert (Ha : f a <= g a) by (apply H; left; reflexivity).
    assert (Htail : fold_right Z.add 0 (map f xs) <= fold_right Z.add 0 (map g xs)).
    { apply IH. intros x Hx; apply H; right; exact Hx. }
    lia.
Qed.

Lemma fold_right_add_aux : forall {A : Type} (xs : list A) (f g : A -> Z),
  fold_right Z.add 0 (map (fun x => f x + g x) xs) =
  fold_right Z.add 0 (map f xs) + fold_right Z.add 0 (map g xs).
Proof.
  intros A xs. induction xs as [|a xs IH]; intros f g; cbn.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma cell_weight_nonneg : forall r c, 0 <= r < 9 -> 0 <= c < 9 -> 0 <= cell_weight r c.
Proof.
  intros r c Hr Hc. unfold cell_weight.
  assert (Hrd : 0 <= Z.min r (8-r)).
  { destruct (Z.min_spec r (8-r)) as [[Hle Hmin] | [Hgt Hmin]]; rewrite Hmin; lia. }
  assert (Hcd : 0 <= Z.min c (8-c)).
  { destruct (Z.min_spec c (8-c)) as [[Hle Hmin] | [Hgt Hmin]]; rewrite Hmin; lia. }
  destruct (Z.min_spec (Z.min r (8-r)) (Z.min c (8-c))) as [[Hle Hmin] | [Hgt Hmin]]; rewrite Hmin; lia.
Qed.

Lemma score_scanned_cell_step : forall b i j,
  0 <= i < 9 -> 0 <= j < 9 ->
  score_of_scanned_cells b i (j+1) = score_of_scanned_cells b i j + cell_weight i j * board_cell b i j.
Proof.
  intros b i j Hi Hj. unfold score_of_scanned_cells.
  assert (Hrow : forall r, 0 <= r < 9 ->
    fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i (j+1) r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) =
    fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i j r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) +
    (if Z.eqb r i then cell_weight r j * board_cell b r j else 0)).
  {
    intros r Hr.
    destruct (Z.eq_dec r i) as [Hri | Hri].
    - subst r.
      assert (Hself : (if Z.eqb i i then cell_weight i j * board_cell b i j else 0) =
                      cell_weight i j * board_cell b i j) by
        (destruct (Z.eqb i i) eqn:Hz; [reflexivity | rewrite Z.eqb_refl in Hz; discriminate]).
      rewrite Hself.
      assert (Hpoint : forall c, In c [0;1;2;3;4;5;6;7;8] ->
          (if excluded_middle_informative (CellInRowMajorPrefix i (j+1) i c) then cell_weight i c * board_cell b i c else 0) =
          (if excluded_middle_informative (CellInRowMajorPrefix i j i c) then cell_weight i c * board_cell b i c else 0) +
          (if Z.eq_dec c j then cell_weight i j * board_cell b i j else 0)) by
        (intros c Hcin; assert (Hc : 0 <= c < 9) by (cbn in Hcin; intuition; lia);
         destruct (excluded_middle_informative (CellInRowMajorPrefix i (j+1) i c)) as [HF | HF];
         destruct (excluded_middle_informative (CellInRowMajorPrefix i j i c)) as [HG | HG];
         destruct (Z.eq_dec c j) as [Hcj | Hcj]; try subst c; try lia;
         [unfold CellInRowMajorPrefix in HG; lia
         | exfalso; apply HG; unfold CellInRowMajorPrefix in HF; unfold CellInRowMajorPrefix; lia
         | unfold CellInRowMajorPrefix in HG; lia
         | exfalso; apply HF; unfold CellInRowMajorPrefix in HG; unfold CellInRowMajorPrefix; lia
         | exfalso; apply HF; unfold CellInRowMajorPrefix; lia]).
      assert (Hsum : fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i (j+1) i c) then cell_weight i c * board_cell b i c else 0) [0;1;2;3;4;5;6;7;8]) =
                     fold_right Z.add 0 (map (fun c => (if excluded_middle_informative (CellInRowMajorPrefix i j i c) then cell_weight i c * board_cell b i c else 0) +
                                                        (if Z.eq_dec c j then cell_weight i j * board_cell b i j else 0)) [0;1;2;3;4;5;6;7;8])) by
        (apply fold_right_map_congr_Z; exact Hpoint).
      assert (Hextra : fold_right Z.add 0 (map (fun c => if Z.eq_dec c j then cell_weight i j * board_cell b i j else 0) [0;1;2;3;4;5;6;7;8]) =
                       cell_weight i j * board_cell b i j) by
        (assert (j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6 \/ j=7 \/ j=8) as Hjc by lia;
         destruct Hjc as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; subst; cbn; lia).
      rewrite Hsum.
      rewrite (fold_right_add_aux [0;1;2;3;4;5;6;7;8]
        (fun c => if excluded_middle_informative (CellInRowMajorPrefix i j i c) then cell_weight i c * board_cell b i c else 0)
        (fun c => if Z.eq_dec c j then cell_weight i j * board_cell b i j else 0)).
      rewrite Hextra.
      lia.
    - assert (Hother : (if Z.eqb r i then cell_weight r j * board_cell b r j else 0) = 0) by
        (destruct (Z.eqb r i) eqn:Hz; [exfalso; apply Hri; apply Z.eqb_eq; exact Hz | reflexivity]).
      rewrite Hother.
      assert (Heqrow : fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i (j+1) r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) =
                       fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i j r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) by
        (apply fold_right_map_congr_Z; intros x Hxin;
         destruct (excluded_middle_informative (CellInRowMajorPrefix i (j+1) r x)) as [HF | HF];
         destruct (excluded_middle_informative (CellInRowMajorPrefix i j r x)) as [HG | HG]; try reflexivity;
         [exfalso; apply HG | exfalso; apply HF]; unfold CellInRowMajorPrefix in *; lia).
      lia.
  }
  assert (Hmap : map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i (j+1) r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8] =
    map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i j r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) + (if Z.eqb r i then cell_weight r j * board_cell b r j else 0)) [0;1;2;3;4;5;6;7;8]).
  { apply map_ext_in. intros r HrIn. apply Hrow. cbn in HrIn; intuition; lia. }
  rewrite Hmap.
  rewrite (fold_right_add_aux [0;1;2;3;4;5;6;7;8]
    (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i j r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]))
    (fun r => if Z.eqb r i then cell_weight r j * board_cell b r j else 0)).
  assert (Hextra : fold_right Z.add 0 (map (fun r => if Z.eqb r i then cell_weight r j * board_cell b r j else 0) [0;1;2;3;4;5;6;7;8]) = cell_weight i j * board_cell b i j).
  { assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8) as Hic by lia.
    destruct Hic as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; subst; cbn; lia. }
  rewrite Hextra. lia.
Qed.

Lemma score_scanned_row_step : forall b i,
  score_of_scanned_cells b (i+1) 0 = score_of_scanned_cells b i 9.
Proof.
  intros b i. unfold score_of_scanned_cells.
  assert (Hrow : forall r, 0 <= r < 9 ->
    fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix (i+1) 0 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) =
    fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i 9 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])).
  {
    intros r Hr.
    apply fold_right_map_congr_Z.
    intros x Hxin.
    assert (Hx : 0 <= x < 9) by (cbn in Hxin; intuition; lia).
    destruct (excluded_middle_informative (CellInRowMajorPrefix (i+1) 0 r x)) as [HF | HF];
    destruct (excluded_middle_informative (CellInRowMajorPrefix i 9 r x)) as [HG | HG]; try reflexivity;
    [exfalso; apply HG | exfalso; apply HF]; unfold CellInRowMajorPrefix in *; lia.
  }
  assert (Hmap : map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix (i+1) 0 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8] =
    map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i 9 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]).
  { apply map_ext_in. intros r HrIn. apply Hrow. cbn in HrIn; intuition; lia. }
  rewrite Hmap. reflexivity.
Qed.

Lemma score_scanned_full : forall b, score_of_scanned_cells b 9 0 = sudoku_score b.
Proof.
  intros b. unfold score_of_scanned_cells, sudoku_score.
  assert (Hrow : forall r, 0 <= r < 9 ->
    fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix 9 0 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) =
    fold_right Z.add 0 (map (fun c => cell_weight r c * board_cell b r c) [0;1;2;3;4;5;6;7;8])).
  {
    intros r Hr.
    apply fold_right_map_congr_Z.
    intros x Hxin.
    assert (Hx : 0 <= x < 9) by (cbn in Hxin; intuition; lia).
    destruct (excluded_middle_informative (CellInRowMajorPrefix 9 0 r x)) as [HF | HF]; try reflexivity.
    exfalso. apply HF. unfold CellInRowMajorPrefix. lia.
  }
  assert (Hmap : map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix 9 0 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8] =
    map (fun r => fold_right Z.add 0 (map (fun c => cell_weight r c * board_cell b r c) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]).
  { apply map_ext_in. intros r HrIn. apply Hrow. cbn in HrIn; intuition; lia. }
  rewrite Hmap. reflexivity.
Qed.

Lemma score_scanned_nonneg : forall b i j, SudokuBoardWithDigitsOrBlanks b ->
  0 <= score_of_scanned_cells b i j.
Proof.
  intros b i j Hb. destruct Hb as [Hshape Hdigits].
  unfold score_of_scanned_cells.
  apply fold_right_nonneg_aux.
  intros r HrIn.
  apply fold_right_nonneg_aux.
  intros c HcIn.
  destruct (excluded_middle_informative (CellInRowMajorPrefix i j r c)) as [Hpref | Hpref].
  - assert (Hr : 0 <= r < 9) by (unfold CellInRowMajorPrefix in Hpref; lia).
    assert (Hc : 0 <= c < 9) by (unfold CellInRowMajorPrefix in Hpref; lia).
    assert (Hw := cell_weight_nonneg r c Hr Hc).
    assert (Hd := Hdigits r c Hr Hc).
    change (0 <= cell_weight r c * board_cell b r c).
    nia.
  - lia.
Qed.

Lemma score_scanned_bound : forall b i j, SudokuBoardWithDigitsOrBlanks b ->
  score_of_scanned_cells b i j <= 5130.
Proof.
  intros b i j Hb. destruct Hb as [Hshape Hdigits].
  unfold score_of_scanned_cells.
  assert (Hle : fold_right Z.add 0 (map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix i j r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]) <=
    fold_right Z.add 0 (map (fun r => fold_right Z.add 0 (map (fun c => cell_weight r c * 9) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8])).
  {
    apply fold_right_le_aux.
    intros r HrIn.
    assert (Hr : 0 <= r < 9) by (cbn in HrIn; intuition; lia).
    apply fold_right_le_aux.
    intros c HcIn.
    assert (Hc : 0 <= c < 9) by (cbn in HcIn; intuition; lia).
    assert (Hw := cell_weight_nonneg r c Hr Hc).
    destruct (excluded_middle_informative (CellInRowMajorPrefix i j r c)) as [Hpref | Hpref].
    - assert (Hd := Hdigits r c Hr Hc).
      change (cell_weight r c * board_cell b r c <= cell_weight r c * 9).
      nia.
    - change (0 <= cell_weight r c * 9).
      nia.
  }
  assert (Hmax : fold_right Z.add 0 (map (fun r => fold_right Z.add 0 (map (fun c => cell_weight r c * 9) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]) = 5130).
  { unfold cell_weight. vm_compute. reflexivity. }
  rewrite Hmax in Hle. exact Hle.
Qed.

Lemma sudoku_score_bound : forall clues b, ValidSudokuCompletion clues b -> sudoku_score b <= 5130.
Proof.
  intros clues b Hcomp.
  destruct Hcomp as [Hb [Hrules [Hpreserve Hfilled]]].
  rewrite <- (score_scanned_full b).
  apply score_scanned_bound with (i := 9) (j := 0). exact Hb.
Qed.


Lemma sudoku_score_nonneg : forall clues b, ValidSudokuCompletion clues b -> 0 <= sudoku_score b.
Proof.
  intros clues b Hcomp.
  destruct Hcomp as [Hb [Hrules [Hpreserve Hfilled]]].
  rewrite <- (score_scanned_full b).
  apply score_scanned_nonneg with (i := 9) (j := 0). exact Hb.
Qed.


Lemma count_below_one : forall b r c, 0 = count_legal_digits_below b r c 1.
Proof.
  intros b r c. unfold count_legal_digits_below. cbn. reflexivity.
Qed.

Lemma count_step_not_absent_eq : forall b r c d n, 1 <= d < 10 ->
  ~ DigitAbsentFromRowColumnAndBox b r c d ->
  n = count_legal_digits_below b r c d ->
  n = count_legal_digits_below b r c (d+1).
Proof.
  intros b r c d n Hd Hnot Hn.
  pose proof (count_legal_digits_below_step b r c d Hd) as Hs.
  destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d)) as [Ha | Hna].
  - contradiction.
  - subst n. rewrite Hs. cbn. lia.
Qed.

Lemma count_step_absent_eq : forall b r c d n, 1 <= d < 10 ->
  DigitAbsentFromRowColumnAndBox b r c d ->
  n = count_legal_digits_below b r c d ->
  n + 1 = count_legal_digits_below b r c (d+1).
Proof.
  intros b r c d n Hd Ha Hn.
  pose proof (count_legal_digits_below_step b r c d Hd) as Hs.
  destruct (excluded_middle_informative (DigitAbsentFromRowColumnAndBox b r c d)) as [Ha' | Hna'].
  - subst n. rewrite Hs. cbn. lia.
  - contradiction.
Qed.

Lemma board_cell_inhab : forall b r c (inh:list Z), SudokuBoardShape b ->
  0 <= r < 9 -> 0 <= c < 9 -> board_cell b r c = Znth c (Znth r b inh) 0.
Proof.
  intros b r c inh Hshape Hr Hc. unfold board_cell.
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  rewrite (Znth_indep b r [] inh) by lia. reflexivity.
Qed.

Lemma set_board_cell_inhab : forall b r c d (inh:list Z), SudokuBoardShape b ->
  0 <= r < 9 -> 0 <= c < 9 -> replace_Znth r (replace_Znth c d (Znth r b inh)) b = set_board_cell b r c d.
Proof.
  intros b r c d inh Hshape Hr Hc. unfold set_board_cell.
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  rewrite (Znth_indep b r [] inh) by lia. reflexivity.
Qed.

Lemma clear_board_cell_inhab : forall b r c (inh:list Z), SudokuBoardShape b ->
  0 <= r < 9 -> 0 <= c < 9 -> replace_Znth r (replace_Znth c 0 (Znth r b inh)) b = set_board_cell b r c 0.
Proof.
  intros b r c inh Hshape Hr Hc. apply set_board_cell_inhab; solve [reflexivity | assumption | lia].
Qed.

Lemma restore_cleared_cell_inhab : forall b r c old (inh:list Z), SudokuBoardShape b ->
  0 <= r < 9 -> 0 <= c < 9 -> old = Znth c (Znth r b inh) 0 ->
  replace_Znth r (replace_Znth c old (Znth r (replace_Znth r (replace_Znth c 0 (Znth r b inh)) b) inh))
    (replace_Znth r (replace_Znth c 0 (Znth r b inh)) b) = b.
Proof.
  intros b r c old inh Hshape Hr Hc Hold.
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hlenrow : Zlength (Znth r b []) = 9) by
    (unfold SudokuBoardShape in Hshape; apply (proj2 Hshape); lia).
  assert (Hold0 : old = Znth c (Znth r b []) 0).
  { rewrite (Znth_indep b r [] inh) by lia. exact Hold. }
  rewrite <- (Znth_indep b r [] inh) by lia.
  assert (Hrow : Znth r (replace_Znth r (replace_Znth c 0 (Znth r b [])) b) inh = replace_Znth c 0 (Znth r b [])).
  { rewrite Znth_replace_Znth_Same with (d := inh) (l := b) (i := r)
      (v := replace_Znth c 0 (Znth r b [])) by lia. reflexivity. }
  rewrite Hrow. rewrite Hold0.
  rewrite (replace_Znth_twice_same_aux b r (replace_Znth c 0 (Znth r b []))
      (replace_Znth c (Znth c (Znth r b []) 0) (replace_Znth c 0 (Znth r b [])))) by lia.
  rewrite (replace_Znth_twice_same_aux (Znth r b []) c 0 (Znth c (Znth r b []) 0)) by lia.
  rewrite (replace_Znth_Znth c (Znth r b []) 0).
  rewrite (replace_Znth_Znth r b ([] : list Z)).
  reflexivity.
Qed.

Lemma set_then_clear_inhab : forall b r c d (inh:list Z), SudokuBoardShape b ->
  0 <= r < 9 -> 0 <= c < 9 -> board_cell b r c = 0 ->
  replace_Znth r (replace_Znth c 0 (Znth r (replace_Znth r (replace_Znth c d (Znth r b inh)) b) inh))
    (replace_Znth r (replace_Znth c d (Znth r b inh)) b) = b.
Proof.
  intros b r c d inh Hshape Hr Hc Hblank.
  assert (Hlenb : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  assert (Hlenrow : Zlength (Znth r b []) = 9) by
    (unfold SudokuBoardShape in Hshape; apply (proj2 Hshape); lia).
  assert (Hblank0 : Znth c (Znth r b []) 0 = 0) by (unfold board_cell in Hblank; exact Hblank).
  rewrite <- (Znth_indep b r [] inh) by lia.
  assert (Hrow : Znth r (replace_Znth r (replace_Znth c d (Znth r b [])) b) inh = replace_Znth c d (Znth r b [])).
  { rewrite Znth_replace_Znth_Same with (d := inh) (l := b) (i := r)
      (v := replace_Znth c d (Znth r b [])) by lia. reflexivity. }
  rewrite Hrow.
  rewrite (replace_Znth_twice_same_aux b r (replace_Znth c d (Znth r b []))
      (replace_Znth c 0 (replace_Znth c d (Znth r b [])))) by lia.
  rewrite (replace_Znth_twice_same_aux (Znth r b []) c d 0) by lia.
  rewrite <- Hblank0.
  rewrite (replace_Znth_Znth c (Znth r b []) 0).
  rewrite (replace_Znth_Znth r b ([] : list Z)).
  reflexivity.
Qed.

Lemma cell_prefix_next : forall i j r c,
  CellInRowMajorPrefix i j r c -> CellInRowMajorPrefix i (j+1) r c.
Proof.
  intros i j r c H. unfold CellInRowMajorPrefix in *.
  destruct H as [[Hr Hrl] [[Hc Hcl] [Hrow | Heq]]].
  - repeat split; try assumption; left; exact Hrow.
  - destruct Heq as [Hri Hcj]. repeat split; try assumption.
    right; split; [exact Hri | lia].
Qed.

Lemma cell_prefix_next_cases : forall i j r c,
  CellInRowMajorPrefix i (j+1) r c ->
  CellInRowMajorPrefix i j r c \/ (r = i /\ c = j).
Proof.
  intros i j r c H. unfold CellInRowMajorPrefix in *.
  destruct H as [[Hr Hrl] [[Hc Hcl] [Hrow | Heq]]].
  - left; repeat split; try assumption; left; exact Hrow.
  - destruct Heq as [Hri Hcj].
    destruct (Z.eq_dec c j) as [Hcj' | Hcj'].
    + right; split; assumption.
    + left; repeat split; try assumption; right; split; [exact Hri | lia].
Qed.

Lemma cell_prefix_row_subset : forall i r c,
  CellInRowMajorPrefix (i+1) 0 r c -> CellInRowMajorPrefix i 9 r c.
Proof.
  intros i r c H. unfold CellInRowMajorPrefix in *.
  destruct H as [[Hr Hrl] [[Hc Hcl] [Hrow | Heq]]].
  - destruct (Z.eq_dec r i) as [Hri | Hri].
    + repeat split; try assumption; right; split; [exact Hri | lia].
    + repeat split; try assumption; left; lia.
  - destruct Heq as [Hri Hclt]; lia.
Qed.

Lemma cell_prefix_row_next : forall i r c,
  CellInRowMajorPrefix i 9 r c -> CellInRowMajorPrefix (i+1) 0 r c.
Proof.
  intros i r c H. unfold CellInRowMajorPrefix in *.
  destruct H as [[Hr Hrl] [[Hc Hcl] [Hrow | Heq]]].
  - repeat split; try assumption; left; lia.
  - destruct Heq as [Hri _]. repeat split; try assumption; left; lia.
Qed.

Lemma blank_step_nonzero : forall b i j r c least, 0 <= i < 9 -> 0 <= j < 9 ->
  board_cell b i j <> 0 -> BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b i (j+1) r c least.
Proof.
  intros b i j r c least Hi Hj Hnz H.
  unfold BlankWithFewestLegalDigitsInPrefix in *.
  destruct H as [[Hr [Hc [Hleast Hnone]]] | [Hpref [Hblank [Hleast Hmin]]]].
  - left. repeat split; try assumption.
    intros x y Hxy. destruct (cell_prefix_next_cases i j x y Hxy) as [Hold | [Hxi Hyj]].
    + exact (Hnone x y Hold).
    + subst x; subst y; exact Hnz.
  - right. split; [exact (cell_prefix_next i j r c Hpref) |].
    split; [exact Hblank |].
    split; [exact Hleast |].
    intros x y Hxy Hzero. destruct (cell_prefix_next_cases i j x y Hxy) as [Hold | [Hxi Hyj]].
    * exact (Hmin x y Hold Hzero).
    * subst x; subst y; contradiction.
Qed.

Lemma blank_step_blank_keep : forall b i j r c least, 0 <= i < 9 -> 0 <= j < 9 ->
  board_cell b i j = 0 -> least <= count_legal_digits_below b i j 10 ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b i (j+1) r c least.
Proof.
  intros b i j r c least Hi Hj Hz Hle H.
  assert (Hcntle : count_legal_digits_below b i j 10 <= 9) by
    (apply count_legal_digits_below_le).
  assert (HrowNe : r <> -1).
  { intro Hr. destruct H as [[Hr' [_ [Hleast _]]] | [Hpref [_ [_ _]]]].
    - subst r; rewrite Hleast in Hle; lia.
    - subst r; unfold CellInRowMajorPrefix in Hpref; intuition lia. }
  unfold BlankWithFewestLegalDigitsInPrefix in *.
  destruct H as [[Hr [_ [_ Hnone]]] | [Hpref [Hblank [Hleast Hmin]]]].
  - exfalso; apply HrowNe; exact Hr.
  - right. split; [exact (cell_prefix_next i j r c Hpref) |].
    split; [exact Hblank |].
    split; [exact Hleast |].
    intros x y Hxy Hzero. destruct (cell_prefix_next_cases i j x y Hxy) as [Hold | [Hxi Hyj]].
    * exact (Hmin x y Hold Hzero).
    * subst x; subst y; exact Hle.
Qed.

Lemma blank_step_blank_new : forall b i j r c least, 0 <= i < 9 -> 0 <= j < 9 ->
  board_cell b i j = 0 -> count_legal_digits_below b i j 10 < least ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b i (j+1) i j (count_legal_digits_below b i j 10).
Proof.
  intros b i j r c least Hi Hj Hz HltCnt H.
  unfold BlankWithFewestLegalDigitsInPrefix in *.
  right. split.
  - unfold CellInRowMajorPrefix; repeat split; try (right; split; [reflexivity | lia]); lia.
  - split; [exact Hz |].
    split; [reflexivity |].
    intros x y Hxy Hzero. destruct (cell_prefix_next_cases i j x y Hxy) as [Hold | [Hxi Hyj]].
    + destruct H as [[_ [_ [_ Hnone]]] | [_ [_ [Hleast Hmin]]]].
      * exfalso; exact (Hnone x y Hold Hzero).
      * assert (Hge := Hmin x y Hold Hzero); lia.
    + subst x; subst y; lia.
Qed.

Lemma blank_step_nonzero_znth : forall b i j r c least (inh:list Z), SudokuBoardShape b ->
  0 <= i < 9 -> 0 <= j < 9 -> Znth j (Znth i b inh) 0 <> 0 ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b i (j+1) r c least.
Proof.
  intros b i j r c least inh Hshape Hi Hj Hnz H.
  apply blank_step_nonzero; try assumption.
  intro Hz. apply Hnz. rewrite <- (board_cell_inhab b i j inh Hshape Hi Hj). exact Hz.
Qed.

Lemma blank_step_blank_keep_znth : forall b i j r c least (inh:list Z), SudokuBoardShape b ->
  0 <= i < 9 -> 0 <= j < 9 -> Znth j (Znth i b inh) 0 = 0 ->
  least <= count_legal_digits_below b i j 10 ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b i (j+1) r c least.
Proof.
  intros b i j r c least inh Hshape Hi Hj Hz Hle H.
  apply blank_step_blank_keep; try assumption.
  rewrite (board_cell_inhab b i j inh Hshape Hi Hj). exact Hz.
Qed.

Lemma blank_step_blank_new_znth : forall b i j r c least (inh:list Z), SudokuBoardShape b ->
  0 <= i < 9 -> 0 <= j < 9 -> Znth j (Znth i b inh) 0 = 0 ->
  count_legal_digits_below b i j 10 < least ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b i (j+1) i j (count_legal_digits_below b i j 10).
Proof.
  intros b i j r c least inh Hshape Hi Hj Hz Hlt H.
  apply blank_step_blank_new with (r := r) (c := c) (least := least); try assumption.
  rewrite (board_cell_inhab b i j inh Hshape Hi Hj). exact Hz.
Qed.

Lemma blank_row_step : forall b i j r c least, j >= 9 -> j <= 9 ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  BlankWithFewestLegalDigitsInPrefix b (i+1) 0 r c least.
Proof.
  intros b i j r c least Hj9a Hj9b H. assert (Hj : j=9) by lia. subst j.
  unfold BlankWithFewestLegalDigitsInPrefix in *.
  destruct H as [[Hr [Hc [Hleast Hnone]]] | [Hpref [Hblank [Hleast Hmin]]]].
  - left. repeat split; try assumption.
    intros x y Hxy. exact (Hnone x y (cell_prefix_row_subset i x y Hxy)).
  - right. split; [exact (cell_prefix_row_next i r c Hpref) |].
    split; [exact Hblank |].
    split; [exact Hleast |].
    intros x y Hxy Hzero. exact (Hmin x y (cell_prefix_row_subset i x y Hxy) Hzero).
Qed.

Lemma blank_full_restate : forall b i col few, i >= 9 -> i <= 9 ->
  BlankWithFewestLegalDigitsInPrefix b i 0 (-1) col few ->
  BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10.
Proof.
  intros b i col few Hi1 Hi2 H. assert (Hi : i=9) by lia. subst i.
  unfold BlankWithFewestLegalDigitsInPrefix in *.
  destruct H as [[_ [Hc [Hleast Hnone]]] | [Hpref [_ [_ _]]]].
  - subst col; subst few. left. repeat split; try reflexivity; try assumption.
  - exfalso. unfold CellInRowMajorPrefix in Hpref; intuition lia.
Qed.

Lemma blank_result_bounds : forall b i j r c least, r <> -1 ->
  BlankWithFewestLegalDigitsInPrefix b i j r c least ->
  0 <= r < 9 /\ 0 <= c < 9 /\ board_cell b r c = 0.
Proof.
  intros b i j r c least Hne H. unfold BlankWithFewestLegalDigitsInPrefix in H.
  destruct H as [[Hr [_ [_ _]]] | [Hpref [Hzero [_ _]]]].
  - contradiction.
  - unfold CellInRowMajorPrefix in Hpref.
    destruct Hpref as [[Hr0 Hr9] [[Hc0 Hc9] _]].
    repeat split; try assumption.
Qed.

Lemma blank_full_no_blanks : forall b, BlankWithFewestLegalDigitsInPrefix b 9 0 (-1) (-1) 10 ->
  forall r c, 0 <= r < 9 -> 0 <= c < 9 -> board_cell b r c <> 0.
Proof.
  intros b H r c Hr Hc. unfold BlankWithFewestLegalDigitsInPrefix in H.
  destruct H as [[_ [_ [_ Hnone]]] | [Hpref _]].
  - apply Hnone. unfold CellInRowMajorPrefix. repeat split; try assumption; lia.
  - exfalso. unfold CellInRowMajorPrefix in Hpref; intuition lia.
Qed.

Lemma score_scanned_empty : forall b, score_of_scanned_cells b 0 0 = 0.
Proof.
  intros b. unfold score_of_scanned_cells.
  assert (Hrow : forall r, 0 <= r < 9 ->
    fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix 0 0 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8]) =
    fold_right Z.add 0 (map (fun c => 0) [0;1;2;3;4;5;6;7;8])) by
    (intros r Hr; apply fold_right_map_congr_Z; intros c Hcin;
     assert (Hc : 0 <= c < 9) by (cbn in Hcin; intuition; lia);
     destruct (excluded_middle_informative (CellInRowMajorPrefix 0 0 r c)) as [HPref | HPref]; try reflexivity;
     exfalso; unfold CellInRowMajorPrefix in HPref; lia).
  assert (Hmap : map (fun r => fold_right Z.add 0 (map (fun c => if excluded_middle_informative (CellInRowMajorPrefix 0 0 r c) then cell_weight r c * board_cell b r c else 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8] =
    map (fun r => fold_right Z.add 0 (map (fun c => 0) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]) by
    (apply map_ext_in; intros r Hrin; apply Hrow; cbn in Hrin; intuition; lia).
  rewrite Hmap. vm_compute. reflexivity.
Qed.

Lemma score_scanned_cell_step_znth : forall b i j total edge (inh:list Z), SudokuBoardShape b ->
  0 <= i < 9 -> 0 <= j < 9 -> total = score_of_scanned_cells b i j ->
  6 + edge = cell_weight i j ->
  total + Znth j (Znth i b inh) 0 * (6+edge) = score_of_scanned_cells b i (j+1).
Proof.
  intros b i j total edge inh Hshape Hi Hj Htot Hedge.
  rewrite <- (board_cell_inhab b i j inh Hshape Hi Hj).
  pose proof (score_scanned_cell_step b i j Hi Hj) as Hs.
  subst total. rewrite Hedge. lia.
Qed.

Lemma valid_completion_set_blank : forall clues r c d completed,
  SudokuBoardWithDigitsOrBlanks clues -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell clues r c = 0 -> 1 <= d <= 9 ->
  ValidSudokuCompletion (set_board_cell clues r c d) completed ->
  ValidSudokuCompletion clues completed.
Proof.
  intros clues r c d completed Hclues Hr Hc Hblank Hd Hcomp.
  destruct Hcomp as [Hb [Hrules [Hpres Hfilled]]].
  split; [exact Hb |]; split; [exact Hrules |]; split; [| exact Hfilled].
  intros x y Hx Hy Hnz.
  destruct (Z.eq_dec r x) as [Hrx | Hrx].
  - destruct (Z.eq_dec c y) as [Hcy | Hcy].
    + subst x; subst y. contradiction.
    + assert (Hother : board_cell (set_board_cell clues r c d) x y = board_cell clues x y) by
        (apply board_cell_set_other with (r := r) (c := c) (d := d) (x := x) (y := y);
         solve [exact (proj1 Hclues) | lia | left; assumption | right; assumption]).
      assert (Hsetnz : board_cell (set_board_cell clues r c d) x y <> 0) by (rewrite Hother; exact Hnz).
      rewrite <- Hother.
      exact (Hpres x y Hx Hy Hsetnz).
  - assert (Hother : board_cell (set_board_cell clues r c d) x y = board_cell clues x y) by
      (apply board_cell_set_other with (r := r) (c := c) (d := d) (x := x) (y := y);
       solve [exact (proj1 Hclues) | lia | left; assumption | right; assumption]).
    assert (Hsetnz : board_cell (set_board_cell clues r c d) x y <> 0) by (rewrite Hother; exact Hnz).
    rewrite <- Hother.
    exact (Hpres x y Hx Hy Hsetnz).
Qed.

Lemma completion_nonzero_clue_absent_cleared : forall clues r c completed,
  SudokuBoardShape clues -> ValidSudokuCompletion clues completed -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell clues r c <> 0 ->
  DigitAbsentFromRowColumnAndBox (set_board_cell clues r c 0) r c (board_cell clues r c).
Proof.
  intros clues r c completed Hshape Hcomp Hr Hc Hnz.
  destruct Hcomp as [Hvalid [Hrules [Hpres Hfilled]]].
  assert (Hpresrc := Hpres r c Hr Hc Hnz).
  assert (Hd : 1 <= board_cell clues r c <= 9) by (rewrite Hpresrc; apply Hfilled; lia).
  assert (Hcompnzrc : board_cell completed r c <> 0) by (assert (Htmp := Hfilled r c Hr Hc); lia).
  split; [exact Hd |].
  intros s t Hs Ht Hnear Heq.
  destruct (Z.eq_dec r s) as [Hrs | Hrs].
  - destruct (Z.eq_dec c t) as [Hct | Hct].
    + subst s; subst t.
      rewrite board_cell_set_same in Heq by (solve [assumption | lia | left; assumption | right; assumption]).
      apply Hnz. exact (eq_sym Heq).
    + rewrite board_cell_set_other in Heq by (solve [assumption | lia | left; assumption | right; assumption]).
      assert (Hne : r <> s \/ c <> t) by (right; exact Hct).
      assert (Hstnz : board_cell clues s t <> 0) by (intro Hz; apply Hnz; rewrite <- Heq; exact Hz).
      assert (Hpresst := Hpres s t Hs Ht Hstnz).
      assert (Hbad := Hrules r c s t Hr Hc Hs Ht Hne Hcompnzrc Hnear).
      apply Hbad. rewrite <- Hpresrc, <- Hpresst, Heq. reflexivity.
  - rewrite board_cell_set_other in Heq by (solve [assumption | lia | left; assumption | right; assumption]).
    assert (Hne : r <> s \/ c <> t) by (left; exact Hrs).
    assert (Hstnz : board_cell clues s t <> 0) by (intro Hz; apply Hnz; rewrite <- Heq; exact Hz).
    assert (Hpresst := Hpres s t Hs Ht Hstnz).
    assert (Hbad := Hrules r c s t Hr Hc Hs Ht Hne Hcompnzrc Hnear).
    apply Hbad. rewrite <- Hpresrc, <- Hpresst, Heq. reflexivity.
Qed.

Lemma maximum_conflict_inhab : forall b r c old (inh:list Z),
  SudokuBoardShape b -> 0 <= r < 9 -> 0 <= c < 9 ->
  old = Znth c (Znth r b inh) 0 -> old <> 0 ->
  ~ DigitAbsentFromRowColumnAndBox (replace_Znth r (replace_Znth c 0 (Znth r b inh)) b) r c old ->
  MaximumSudokuScore b (-1).
Proof.
  intros b r c old inh Hshape Hr Hc Hold Hnz Hnot.
  assert (Hlen : Zlength b = 9) by (unfold SudokuBoardShape in Hshape; exact (proj1 Hshape)).
  left. split; [reflexivity |].
  intros completed Hcomp.
  assert (Holdb : old = board_cell b r c).
  { unfold board_cell. rewrite (Znth_indep b r [] inh) by (rewrite Hlen; lia). exact Hold. }
  rewrite Holdb in Hnot.
  apply Hnot.
  rewrite (clear_board_cell_inhab b r c inh Hshape Hr Hc).
  apply completion_nonzero_clue_absent_cleared with completed; try assumption.
  rewrite <- Holdb. exact Hnz.
Qed.

Lemma scanned_rules_full : forall b row,
  SudokuBoardShape b -> row >= 9 -> row <= 9 ->
  ScannedCluesRespectSudokuRules b row 0 -> NonzeroDigitsRespectSudokuRules b.
Proof.
  intros b row Hshape Hrow1 Hrow2 Hscan.
  assert (Hrow : row = 9) by lia; subst row.
  intros r c s t Hr Hc Hs Ht Hne Hnz Hnear Heq.
  assert (Hrpref : CellInRowMajorPrefix 9 0 r c).
  { unfold CellInRowMajorPrefix. repeat split; try lia. }
  assert (Hascan := Hscan r c Hrpref Hnz).
  destruct Hascan as [Hd Havoid].
  apply (Havoid s t Hs Ht Hnear).
  destruct (Z.eq_dec r s) as [Hrs | Hrs].
  - destruct (Z.eq_dec c t) as [Hct | Hct].
    + exfalso. destruct Hne as [Hneq | Hneq]; apply Hneq; assumption.
    + rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]). exact (eq_sym Heq).
  - rewrite board_cell_set_other by (solve [assumption | lia | left; assumption | right; assumption]). exact (eq_sym Heq).
Qed.

Lemma best_initial : forall a r c, BestCompletionScoreBelowDigit a r c 1 (-1).
Proof.
  intros a r c. unfold BestCompletionScoreBelowDigit.
  split.
  - left; reflexivity.
  - intros d b Hrange Habs Hcomp. lia.
Qed.

Lemma best_step_not_absent : forall a r c d best,
  1 <= d < 10 -> ~ DigitAbsentFromRowColumnAndBox a r c d ->
  BestCompletionScoreBelowDigit a r c d best ->
  BestCompletionScoreBelowDigit a r c (d+1) best.
Proof.
  intros a r c d best Hd Hnot Hbest.
  unfold BestCompletionScoreBelowDigit in *.
  destruct Hbest as [Hattain Hbound].
  split.
  - destruct Hattain as [Hnone | Hex].
    + left; exact Hnone.
    + right. destruct Hex as [d0 [completed [Hd0 [Habs0 [Hcomp0 Hscore]]]]].
      exists d0, completed.
      split; [lia |].
      split; [exact Habs0 |].
      split; [exact Hcomp0 | exact Hscore].
  - intros e completed He Habs Hcomp.
    assert (Hed : e < d \/ e = d) by lia.
    destruct Hed as [Hed | Hed].
    + assert (Hrange : 1 <= e < d) by lia.
      exact (Hbound e completed Hrange Habs Hcomp).
    + subst e. contradiction.
Qed.

Lemma best_step_absent_max : forall a r c d best rec,
  1 <= d < 10 -> board_cell a r c = 0 -> SudokuBoardShape a ->
  DigitAbsentFromRowColumnAndBox a r c d ->
  BestCompletionScoreBelowDigit a r c d best ->
  MaximumSudokuScore (set_board_cell a r c d) rec ->
  BestCompletionScoreBelowDigit a r c (d+1) (Z.max best rec).
Proof.
  intros a r c d best rec Hd Hblank Hshape Habs Hbest Hmax.
  unfold BestCompletionScoreBelowDigit in *.
  destruct Hbest as [HbestAtt HbestBound].
  destruct Hmax as [HmaxNone | HmaxSome].
  - destruct HmaxNone as [Hrec HnoComp].
    split.
    + destruct (Z.max_spec best rec) as [[Hle Hmax] | [Hle Hmax]]; rewrite Hmax.
      * left. exact Hrec.
      * destruct HbestAtt as [HbestNone | HbestEx].
        -- left. exact HbestNone.
        -- right. destruct HbestEx as [d0 [completed [Hd0 [Habs0 [Hcomp0 Hscore]]]]].
           exists d0, completed.
           split; [lia |].
           split; [exact Habs0 |].
           split; [exact Hcomp0 | exact Hscore].
    + intros e completed He HabsE HcompE.
      assert (Hed : e < d \/ e = d) by lia.
      destruct Hed as [Hlt | Heq].
      * assert (Hrange : 1 <= e < d) by lia.
        assert (Hle := HbestBound e completed Hrange HabsE HcompE).
        apply Z.le_trans with best; [exact Hle | apply Z.le_max_l].
      * subst e. exfalso. apply (HnoComp completed). exact HcompE.
  - destruct HmaxSome as [[ce [HcompCe HscoreCe]] HmaxBound].
    split.
    + destruct (Z.max_spec best rec) as [[Hle Hmax] | [Hle Hmax]]; rewrite Hmax.
      * right. exists d, ce.
        split; [lia |].
        split; [exact Habs |].
        split; [exact HcompCe | exact HscoreCe].
      * destruct HbestAtt as [HbestNone | HbestEx].
        -- left. exact HbestNone.
        -- right. destruct HbestEx as [d0 [completed [Hd0 [Habs0 [Hcomp0 Hscore]]]]].
           exists d0, completed.
           split; [lia |].
           split; [exact Habs0 |].
           split; [exact Hcomp0 | exact Hscore].
    + intros e completed He HabsE HcompE.
      assert (Hed : e < d \/ e = d) by lia.
      destruct Hed as [Hlt | Heq].
      * assert (Hrange : 1 <= e < d) by lia.
        assert (Hle := HbestBound e completed Hrange HabsE HcompE).
        apply Z.le_trans with best; [exact Hle | apply Z.le_max_l].
      * subst e.
        apply Z.le_trans with rec; [apply HmaxBound; exact HcompE | apply Z.le_max_r].
Qed.

Lemma maximum_from_best_blank : forall b r c upto best,
  BestCompletionScoreBelowDigit b r c upto best ->
  SudokuBoardWithDigitsOrBlanks b -> 0 <= r < 9 -> 0 <= c < 9 ->
  board_cell b r c = 0 -> upto = 10 -> MaximumSudokuScore b best.
Proof.
  intros b r c upto best Hbest Hb Hr Hc Hblank Hupto; subst upto.
  unfold BestCompletionScoreBelowDigit in Hbest.
  destruct Hbest as [Hattain Hbound].
  destruct Hattain as [Hnone | Hex].
  - left. split; [exact Hnone |].
    intros completed Hcomp.
    pose proof (completion_cell_legal b completed r c Hcomp Hblank Hr Hc) as Hlegal.
    pose proof (completion_digit_bounds b completed r c Hcomp Hr Hc) as Hd.
    pose proof (completion_restrict_digit b completed r c (proj1 Hb) Hcomp Hblank Hr Hc) as HcompRestrict.
    assert (Hdlt : 1 <= board_cell completed r c < 10) by lia.
    assert (Hle := Hbound (board_cell completed r c) completed Hdlt Hlegal HcompRestrict).
    rewrite Hnone in Hle.
    pose proof (sudoku_score_nonneg b completed Hcomp) as Hscore.
    lia.
  - destruct Hex as [d [completed [Hd [Habs [HcompSet Hscore]]]]].
    right. split.
    + exists completed. split.
      * apply valid_completion_set_blank with (clues := b) (r := r) (c := c) (d := d) (completed := completed);
          solve [reflexivity | assumption | lia].
      * exact Hscore.
    + intros ce HcompCe.
      pose proof (completion_cell_legal b ce r c HcompCe Hblank Hr Hc) as Hlegal.
      pose proof (completion_digit_bounds b ce r c HcompCe Hr Hc) as Hdigit.
      pose proof (completion_restrict_digit b ce r c (proj1 Hb) HcompCe Hblank Hr Hc) as HcompRestrict.
      assert (HdigitLt : 1 <= board_cell ce r c < 10) by lia.
      assert (Hle := Hbound (board_cell ce r c) ce HdigitLt Hlegal HcompRestrict).
      lia.
Qed.


Lemma fold_right_eq_aux : forall {A : Type} (xs : list A) (f g : A -> Z),
  (forall x, In x xs -> f x = g x) -> fold_right Z.add 0 (map f xs) = fold_right Z.add 0 (map g xs).
Proof.
  intros A xs. induction xs as [|a xs IH]; intros f g H; cbn.
  - reflexivity.
  - assert (Ha : f a = g a) by (apply H; left; reflexivity).
    assert (Htail : fold_right Z.add 0 (map f xs) = fold_right Z.add 0 (map g xs)).
    { apply IH. intros x Hx; apply H; right; exact Hx. }
    rewrite Ha, Htail. reflexivity.
Qed.

Lemma sudoku_score_ext : forall a b, (forall r c, 0 <= r < 9 -> 0 <= c < 9 -> board_cell a r c = board_cell b r c) ->
  sudoku_score a = sudoku_score b.
Proof.
  intros a b Heq. unfold sudoku_score.
  assert (Hrows : map (fun r => fold_right Z.add 0 (map (fun c => cell_weight r c * board_cell a r c) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8] =
                  map (fun r => fold_right Z.add 0 (map (fun c => cell_weight r c * board_cell b r c) [0;1;2;3;4;5;6;7;8])) [0;1;2;3;4;5;6;7;8]).
  { apply map_ext_in. intros r Hr.
    apply fold_right_eq_aux. intros c Hc.
    assert (Hrb : 0 <= r < 9) by (cbn in Hr; intuition lia).
    assert (Hcb : 0 <= c < 9) by (cbn in Hc; intuition lia).
    rewrite (Heq r c Hrb Hcb). reflexivity. }
  rewrite Hrows. reflexivity.
Qed.

Lemma maximum_full_board : forall b,
  SudokuBoardWithDigitsOrBlanks b -> NonzeroDigitsRespectSudokuRules b ->
  (forall r c, 0 <= r < 9 -> 0 <= c < 9 -> board_cell b r c <> 0) ->
  MaximumSudokuScore b (sudoku_score b).
Proof.
  intros b Hb Hrules HnoBlank.
  right. split.
  - exists b. split.
    + unfold ValidSudokuCompletion. split; [exact Hb |]; split; [exact Hrules |]; split.
      * unfold CompletionPreservesClues. intros r c Hr Hc Hnz. reflexivity.
      * intros r c Hr Hc. assert (Hcell := (proj2 Hb) r c Hr Hc). assert (Hnz := HnoBlank r c Hr Hc). lia.
    + reflexivity.
  - intros completed Hcomp.
    destruct Hcomp as [Hb2 [Hrules2 [Hpres Hfilled]]].
    assert (Hscore : sudoku_score completed = sudoku_score b).
    { apply sudoku_score_ext. intros r c Hr Hc. symmetry. apply Hpres; try assumption. apply HnoBlank; assumption. }
    lia.
Qed.

Lemma edge_distance_eq_cell_weight_col_branch : forall r c,
  0 <= r < 9 -> 0 <= c < 9 ->
  8 - c < 8 - r -> c >= 8 - r -> 8 - r < r ->
  6 + (8 - c) = cell_weight r c.
Proof.
  intros r c Hr Hc Houter Hcol Hrow.
  unfold cell_weight.
  assert (Hrow_min : Z.min r (8 - r) = 8 - r) by
    (destruct (Z.min_spec r (8 - r)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Hcol_min : Z.min c (8 - c) = 8 - c) by
    (destruct (Z.min_spec c (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Houter_min : Z.min (8 - r) (8 - c) = 8 - c) by
    (destruct (Z.min_spec (8 - r) (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Hrow_min, Hcol_min, Houter_min. lia.
Qed.

Lemma edge_distance_eq_cell_weight_row_branch : forall r c,
  0 <= r < 9 -> 0 <= c < 9 ->
  8 - c < r -> c >= r -> 8 - r >= r ->
  6 + (8 - c) = cell_weight r c.
Proof.
  intros r c Hr Hc Houter Hcol Hrow.
  unfold cell_weight.
  assert (Hrow_min : Z.min r (8 - r) = r) by
    (destruct (Z.min_spec r (8 - r)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Hcol_min : Z.min c (8 - c) = 8 - c) by
    (destruct (Z.min_spec c (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Houter_min : Z.min r (8 - c) = 8 - c) by
    (destruct (Z.min_spec r (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Hrow_min, Hcol_min, Houter_min. lia.
Qed.

Lemma edge_distance_eq_cell_weight_left_col_branch : forall r c,
  0 <= r < 9 -> 0 <= c < 9 ->
  8 - c >= c -> c < 8 - r -> 8 - r < r ->
  6 + c = cell_weight r c.
Proof.
  intros r c Hr Hc Hleft Hcol Hrow.
  unfold cell_weight.
  assert (Hrow_min : Z.min r (8 - r) = 8 - r) by
    (destruct (Z.min_spec r (8 - r)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Hcol_min : Z.min c (8 - c) = c) by
    (destruct (Z.min_spec c (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Houter_min : Z.min (8 - r) c = c) by
    (destruct (Z.min_spec (8 - r) c) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Hrow_min, Hcol_min, Houter_min. lia.
Qed.

Lemma edge_distance_eq_cell_weight_left_col_row_branch : forall r c,
  0 <= r < 9 -> 0 <= c < 9 ->
  8 - c >= c -> c < r -> 8 - r >= r ->
  6 + c = cell_weight r c.
Proof.
  intros r c Hr Hc Hleft Hcol Hrow.
  unfold cell_weight.
  assert (Hrow_min : Z.min r (8 - r) = r) by
    (destruct (Z.min_spec r (8 - r)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Hcol_min : Z.min c (8 - c) = c) by
    (destruct (Z.min_spec c (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Houter_min : Z.min r c = c) by
    (destruct (Z.min_spec r c) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Hrow_min, Hcol_min, Houter_min. lia.
Qed.

Lemma edge_distance_eq_cell_weight_row_distance_branch : forall r c,
  0 <= r < 9 -> 0 <= c < 9 ->
  8 - c >= 8 - r -> c >= 8 - r -> 8 - r < r ->
  6 + (8 - r) = cell_weight r c.
Proof.
  intros r c Hr Hc HcolEdge Hcol Hrow.
  unfold cell_weight.
  assert (Hrow_min : Z.min r (8 - r) = 8 - r) by
    (destruct (Z.min_spec r (8 - r)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Hcol_ge : 8 - r <= Z.min c (8 - c)) by
    (destruct (Z.min_spec c (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Hrow_min.
  assert (Houter_min : Z.min (8 - r) (Z.min c (8 - c)) = 8 - r) by
    (destruct (Z.min_spec (8 - r) (Z.min c (8 - c))) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Houter_min. lia.
Qed.

Lemma edge_distance_eq_cell_weight_row_distance_inner_branch : forall r c,
  0 <= r < 9 -> 0 <= c < 9 ->
  8 - c >= r -> c >= r -> 8 - r >= r ->
  6 + r = cell_weight r c.
Proof.
  intros r c Hr Hc HcolEdge Hcol Hrow.
  unfold cell_weight.
  assert (Hrow_min : Z.min r (8 - r) = r) by
    (destruct (Z.min_spec r (8 - r)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  assert (Hcol_ge : r <= Z.min c (8 - c)) by
    (destruct (Z.min_spec c (8 - c)) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Hrow_min.
  assert (Houter_min : Z.min r (Z.min c (8 - c)) = r) by
    (destruct (Z.min_spec r (Z.min c (8 - c))) as [[Hcase Hmin] | [Hcase Hmin]]; rewrite Hmin; lia).
  rewrite Houter_min. lia.
Qed.
