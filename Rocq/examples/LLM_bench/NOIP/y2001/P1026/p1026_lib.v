From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange FiniteExtra.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

Definition WordMatches
    (text words lengths : list Z) (start word_index : Z) : Prop :=
  let word_length := Znth word_index lengths 0 in
  0 <= start /\ 0 <= word_index < Zlength lengths /\
  1 <= word_length /\ start + word_length <= Zlength text /\
  sublist start (start + word_length) text =
    sublist (word_index * 201) (word_index * 201 + word_length) words.

#[local] Instance finite_starts_half_open (low high : Z) :
  Finite (fun start_index : Z => low <= start_index < high).
Proof.
  apply finite_Z_range.
Defined.

#[local] Instance finite_text_starts (text : list Z) :
  Finite (fun start_index : Z => 0 <= start_index < Zlength text).
Proof.
  apply finite_Z_range.
Defined.

#[export] Instance finite_starts_in_partition
    (text words lengths : list Z) (segment_count : Z) (cuts : list Z) :
  Finite (fun start_index : Z =>
    0 <= start_index < Zlength text /\
    (exists segment_index,
      0 <= segment_index < segment_count /\
      Znth segment_index cuts 0 <= start_index /\
      (exists word_index,
        0 <= word_index < Zlength lengths /\
        start_index + Znth word_index lengths 0 <=
          Znth (segment_index + 1) cuts 0 /\
        WordMatches text words lengths start_index word_index))).
Proof.
  exact (@Finite_subset Z
    (fun start_index : Z => 0 <= start_index < Zlength text)
    (fun start_index : Z =>
      exists segment_index,
        0 <= segment_index < segment_count /\
        Znth segment_index cuts 0 <= start_index /\
        exists word_index,
          0 <= word_index < Zlength lengths /\
          start_index + Znth word_index lengths 0 <=
            Znth (segment_index + 1) cuts 0 /\
          WordMatches text words lengths start_index word_index)
    (finite_text_starts text)).
Defined.

(* Representation: the unchanged IO wrapper stores lowercase letters as c - a,
   i.e. integers0..25. WordMatches uses equality of slices; this injective
   letter encoding preserves exactly the original lowercase word matches.
   Length201 is an overlong-word sentinel, which cannot fit a text of length<=200. *)
Definition Pre
    (text_length segment_count word_count : Z)
    (text words lengths : list Z) : Prop :=
  2 <= segment_count /\ segment_count <= 40 /\
  1 <= word_count /\ word_count <= 6 /\
  1 <= text_length /\ text_length <= 200 /\
  segment_count <= text_length /\
  Zlength text = text_length /\
  Zlength lengths = word_count /\
  Zlength words = 201 * word_count /\
  (forall character_index,
     0 <= character_index < text_length ->
     0 <= Znth character_index text 0 <= 25) /\
  (forall word_index,
     0 <= word_index < word_count ->
     1 <= Znth word_index lengths 0 <= 201 /\
     forall character_index,
       0 <= character_index < Znth word_index lengths 0 -> character_index < 200 ->
       0 <= Znth (word_index * 201 + character_index) words 0 <= 25).

Definition ExactPartition
    (text_length segment_count : Z) (cuts : list Z) : Prop :=
  Zlength cuts = segment_count + 1 /\
  Znth 0 cuts 0 = 0 /\
  Znth segment_count cuts 0 = text_length /\
  (forall segment_index,
     0 <= segment_index < segment_count ->
     Znth segment_index cuts 0 <
       Znth (segment_index + 1) cuts 0).

Definition PartitionScore
    (text words lengths : list Z)
    (segment_count : Z) (cuts : list Z) (score : Z) : Prop :=
  score =
    @SumLib.Sum.sum Z
      (fun start_index : Z =>
         0 <= start_index < Zlength text /\
         (exists segment_index,
           0 <= segment_index < segment_count /\
           Znth segment_index cuts 0 <= start_index /\
           (exists word_index,
             0 <= word_index < Zlength lengths /\
             start_index + Znth word_index lengths 0 <=
               Znth (segment_index + 1) cuts 0 /\
             WordMatches text words lengths start_index word_index)))
      _ (fun _ : Z => 1).

Definition ExactSegmentsValue
    (text words lengths : list Z) (prefix segments value : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun scored : list Z * Z =>
       ExactPartition prefix segments (fst scored) /\
       PartitionScore text words lengths segments (fst scored) (snd scored))
    (fun scored_partition : list Z * Z => snd scored_partition)
    0 value.

Definition MaximumWordCount
    (text_length segment_count word_count : Z)
    (text words lengths : list Z) (answer : Z) : Prop :=
  ExactSegmentsValue text words lengths text_length segment_count answer.

Definition EarliestEnd
    (text words lengths ending : list Z) : Prop :=
  forall start_index,
    0 <= start_index < Zlength text ->
    (Znth start_index ending 0 = Zlength text /\
     forall word_index,
       0 <= word_index < Zlength lengths ->
       ~ WordMatches text words lengths start_index word_index) \/
    (exists chosen,
       0 <= chosen < Zlength lengths /\
       WordMatches text words lengths start_index chosen /\
       Znth start_index ending 0 =
         start_index + Znth chosen lengths 0 - 1 /\
       forall word_index,
         0 <= word_index < Zlength lengths ->
         WordMatches text words lengths start_index word_index ->
         Znth start_index ending 0 <=
           start_index + Znth word_index lengths 0 - 1).

Definition EarliestEndPrefix
    (text words lengths ending : list Z) (positions_done : Z) : Prop :=
  forall start_index,
    0 <= start_index < positions_done ->
    (Znth start_index ending 0 = Zlength text /\
     forall word_index,
       0 <= word_index < Zlength lengths ->
       ~ WordMatches text words lengths start_index word_index) \/
    (exists chosen,
       0 <= chosen < Zlength lengths /\
       WordMatches text words lengths start_index chosen /\
       Znth start_index ending 0 =
         start_index + Znth chosen lengths 0 - 1 /\
       forall word_index,
         0 <= word_index < Zlength lengths ->
         WordMatches text words lengths start_index word_index ->
         Znth start_index ending 0 <=
           start_index + Znth word_index lengths 0 - 1).

Definition EarliestEndScan
    (text words lengths ending : list Z)
    (start_index words_done current_end : Z) : Prop :=
  EarliestEndPrefix text words lengths ending start_index /\
  Znth start_index ending 0 = current_end /\
  ((current_end = Zlength text /\
   forall word_index,
     0 <= word_index < words_done ->
     ~ WordMatches text words lengths start_index word_index) \/
  (exists chosen,
     0 <= chosen < words_done /\
     WordMatches text words lengths start_index chosen /\
     current_end = start_index + Znth chosen lengths 0 - 1 /\
     forall word_index,
       0 <= word_index < words_done ->
       WordMatches text words lengths start_index word_index ->
       current_end <= start_index + Znth word_index lengths 0 - 1)).

Definition PrefixMatchChecked
    (text words lengths : list Z)
    (start word_index checked : Z) : Prop :=
  forall character_index,
    0 <= character_index < checked ->
    Znth (start + character_index) text 0 =
      Znth (word_index * 201 + character_index) words 0.

Definition MixedPrefixCells
    (cells : list (option Z)) (values : list Z) (positions : Z) : Prop :=
  forall index,
    0 <= index < Zlength cells ->
    (index < positions ->
      Znth index cells None = Some (Znth index values 0)) /\
    (positions <= index -> Znth index cells None = None).

Definition CountZeroInit
    (cells : list (option Z)) (row_done column_done : Z) : Prop :=
  forall row column,
    0 <= row < 201 -> 0 <= column < 201 ->
    (((row < row_done) \/ (row = row_done /\ column < column_done)) ->
      Znth (row * 201 + column) cells None = Some 0) /\
    (((row > row_done) \/ (row = row_done /\ column_done <= column)) ->
      Znth (row * 201 + column) cells None = None).

Definition TableCells
    (cells : list (option Z)) (values : list Z) : Prop :=
  forall index,
    0 <= index < Zlength cells ->
    Znth index cells None = Some (Znth index values 0).

Definition DPZeroInit
    (cells : list (option Z)) (row_done column_done : Z) : Prop :=
  forall row column,
    0 <= row < 201 -> 0 <= column < 41 ->
    ((row < row_done \/ (row = row_done /\ column < column_done)) ->
      Znth (row * 41 + column) cells None = Some 0) /\
    ((row > row_done \/ (row = row_done /\ column_done <= column)) ->
      Znth (row * 41 + column) cells None = None).

Definition DPCells
    (cells : list (option Z)) (values : list Z)
    (rows_done columns_done : Z) : Prop :=
  forall prefix segments,
    0 <= prefix < rows_done -> 0 <= segments < columns_done ->
    Znth (prefix * 41 + segments) cells None =
      Some (Znth (prefix * 41 + segments) values 0).

Definition DPTableFutureZero
    (table : list Z) (text_length segment_count segments : Z) : Prop :=
  forall prefix column,
    0 <= prefix <= text_length -> segments < column <= segment_count ->
    Znth (prefix * 41 + column) table 0 = 0.

#[export] Instance finite_interval_counts
    (text words lengths ending : list Z) (low high : Z) :
  Finite (fun start_index : Z =>
    low <= start_index < high + 1 /\
    0 <= low /\ high < Zlength text /\
    (exists word_index,
       0 <= word_index < Zlength lengths /\
       WordMatches text words lengths start_index word_index /\
       start_index + Znth word_index lengths 0 - 1 =
         Znth start_index ending 0 /\
       Znth start_index ending 0 <= high)).
Proof.
  exact (@Finite_subset Z
    (fun start_index : Z => low <= start_index < high + 1)
    (fun start_index : Z =>
       0 <= low /\ high < Zlength text /\
       exists word_index,
         0 <= word_index < Zlength lengths /\
         WordMatches text words lengths start_index word_index /\
         start_index + Znth word_index lengths 0 - 1 =
           Znth start_index ending 0 /\
         Znth start_index ending 0 <= high)
    (finite_starts_half_open low (high + 1))).
Defined.

Definition IntervalCount
    (text words lengths ending : list Z) (low high value : Z) : Prop :=
  value =
    @SumLib.Sum.sum Z
      (fun start_index : Z =>
         low <= start_index < high + 1 /\
         0 <= low /\ high < Zlength text /\
         (exists word_index,
            0 <= word_index < Zlength lengths /\
            WordMatches text words lengths start_index word_index /\
            start_index + Znth word_index lengths 0 - 1 =
              Znth start_index ending 0 /\
            Znth start_index ending 0 <= high))
      _ (fun _ : Z => 1).

Definition IntervalTableDone
    (text words lengths ending : list Z)
    (table : list Z) (low_done : Z) : Prop :=
  forall low high,
    0 <= low < Zlength text ->
    low_done < low ->
    low <= high < Zlength text ->
    IntervalCount text words lengths ending low high
      (Znth (low * 201 + high) table 0).

Definition IntervalTableReady
    (text words lengths ending : list Z)
    (table : list Z) (low_current : Z) : Prop :=
  IntervalTableDone text words lengths ending table low_current /\
  forall high,
    0 <= low_current ->
    low_current <= high < Zlength text ->
    IntervalCount text words lengths ending (low_current + 1) high
      (Znth ((low_current + 1) * 201 + high) table 0).

Definition IntervalRowProgress
    (text words lengths ending : list Z)
    (table : list Z) (low high_done : Z) : Prop :=
  IntervalTableDone text words lengths ending table low /\
  (forall current_high,
    low <= current_high < Zlength text ->
    IntervalCount text words lengths ending (low + 1) current_high
      (Znth ((low + 1) * 201 + current_high) table 0)) /\
  (forall high,
    low <= high < high_done ->
    IntervalCount text words lengths ending low high
      (Znth (low * 201 + high) table 0)).

Definition ExactSegmentsCandidate
    (text words lengths ending : list Z)
    (prefix segments previous_limit : Z) (candidate : Z) : Prop :=
  (segments = 1 /\
   exists interval_value,
     IntervalCount text words lengths ending 0 (prefix - 1)
       interval_value /\ candidate = interval_value) \/
  (2 <= segments /\
   exists previous,
     segments - 1 <= previous < previous_limit /\
     exists previous_value interval_value,
       ExactSegmentsValue text words lengths previous
         (segments - 1) previous_value /\
       IntervalCount text words lengths ending previous
         (prefix - 1) interval_value /\
       candidate = previous_value + interval_value).

Definition DPTableDone
    (text words lengths : list Z) (table : list Z)
    (segments_done prefix_limit : Z) : Prop :=
  forall prefix segments,
    0 <= prefix ->
    0 <= segments < segments_done ->
    (prefix <= prefix_limit ->
     ExactSegmentsValue text words lengths prefix segments
       (Znth (prefix * 41 + segments) table 0)) /\
    (prefix < segments -> Znth (prefix * 41 + segments) table 0 = 0).

Definition DPTablePrefix
    (text words lengths : list Z) (table : list Z)
    (segments prefix_done : Z) : Prop :=
  DPTableDone text words lengths table segments (Zlength text) /\
  (forall prefix,
    0 <= prefix < segments ->
    Znth (prefix * 41 + segments) table 0 = 0) /\
  forall prefix,
    segments <= prefix < prefix_done ->
    ExactSegmentsValue text words lengths prefix segments
      (Znth (prefix * 41 + segments) table 0).

Definition DPBestPrefix
    (text words lengths ending : list Z)
    (prefix segments previous_done : Z) (table : list Z) (best : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (ExactSegmentsCandidate text words lengths ending
       prefix segments previous_done)
    (fun candidate => candidate)
    0 best.


From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Sorting.Permutation Logic.Classical_Prop.
Lemma fold_perm__interval_rows : forall (a b : list Z),
  Permutation a b ->
  fold_right (fun _ acc => 1 + acc) 0 a =
  fold_right (fun _ acc => 1 + acc) 0 b.
Proof.
  intros a b H; induction H; cbn [fold_right]; congruence.
Qed.
Lemma sum_same__interval_rows (P Q : Z -> Prop) (FP : Finite P) (FQ : Finite Q) :
  (forall x, P x <-> Q x) ->
  @SumLib.Sum.sum Z P FP (fun _ => 1) = @SumLib.Sum.sum Z Q FQ (fun _ => 1).
Proof.
  intros H. unfold SumLib.Sum.sum. apply fold_perm__interval_rows.
  apply NoDup_Permutation; try apply enum_nodup.
  intro x; rewrite <- !enum_ok; apply H.
Qed.
Lemma sum_cons__interval_rows (P Q : Z -> Prop) (FP : Finite P) (FQ : Finite Q) (a : Z) :
  ~ Q a -> (forall x, P x <-> x = a \/ Q x) ->
  @SumLib.Sum.sum Z P FP (fun _ => 1) = 1 + @SumLib.Sum.sum Z Q FQ (fun _ => 1).
Proof.
  intros Hnot H. unfold SumLib.Sum.sum.
  change (fold_right (fun _ acc => 1 + acc) 0 (@enum Z P FP) =
    fold_right (fun _ acc => 1 + acc) 0 (a :: @enum Z Q FQ)).
  apply fold_perm__interval_rows. apply NoDup_Permutation.
  - apply enum_nodup.
  - constructor; [intro Hin; apply Hnot; apply enum_ok; exact Hin | apply enum_nodup].
  - intro x. simpl. rewrite <- !enum_ok, H. intuition congruence.
Qed.
Lemma interval_step__interval_rows : forall text words lengths ending l r old,
  EarliestEnd text words lengths ending ->
  0 <= l <= r -> r < Zlength text ->
  IntervalCount text words lengths ending (l+1) r old ->
  (Znth l ending 0 <= r -> IntervalCount text words lengths ending l r (old+1)) /\
  (r < Znth l ending 0 -> IntervalCount text words lengths ending l r old).
Proof.
  intros text words lengths ending l r old HE Hl Hr Hold.
  unfold IntervalCount in *. subst old. split.
  - intros Hend. symmetry. rewrite Z.add_comm.
    apply sum_cons__interval_rows with (a:=l).
    + intros [H _]; lia.
    + intros x. split.
      * intros [Hx [Hlow [Hhigh Hword]]].
        destruct (Z.eq_dec x l); [left; assumption|right].
        repeat split; try lia; exact Hword.
      * intros [->|[Hx [Hlow [Hhigh Hword]]]].
        -- repeat split; try lia.
           destruct (HE l ltac:(lia)) as [[E Hnone]|[w [Hw [HM [E Hmin]]]]].
           ++ lia.
           ++ exists w; split; [exact Hw|]. split; [exact HM|]. split; lia.
        -- repeat split; try lia; exact Hword.
  - intros Hend. symmetry. apply sum_same__interval_rows.
    intros x. split.
    + intros [Hx [Hlow [Hhigh [w [Hw [HM [E Hle]]]]]]].
      assert (x <> l) by (intro Eql; subst x; lia).
      repeat split; try lia. exists w; split; [exact Hw|]. split; [exact HM|]. split; assumption.
    + intros [Hx [Hlow [Hhigh Hword]]]. repeat split; try lia; exact Hword.
Qed.
Lemma row_update__interval_rows : forall text words lengths ending table l r v,
  Zlength text <= 200 -> Zlength table = 201*201 ->
  0 <= l <= r -> r < Zlength text ->
  IntervalRowProgress text words lengths ending table l r ->
  IntervalCount text words lengths ending l r v ->
  IntervalRowProgress text words lengths ending (replace_Znth (l*201+r) v table) l (r+1).
Proof.
  intros text words lengths ending table l r v Hn Hlen Hl Hr [Hdone [Hnext Hrow]] Hv.
  unfold IntervalRowProgress. split.
  - unfold IntervalTableDone in *. intros a b Ha Hal Hab.
    rewrite Znth_replace_Znth_Diff by lia. apply Hdone; assumption.
  - split.
    + intros b Hb. rewrite Znth_replace_Znth_Diff by lia. apply Hnext; assumption.
    + intros b Hb. destruct (Z.eq_dec b r) as [->|Hneq].
      * rewrite Znth_replace_Znth_Same by lia. exact Hv.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hrow; lia.
Qed.
Lemma diagonal_update__interval_rows : forall table n l r v,
  0 <= l <= r -> r < n -> n <= 200 -> Zlength table = 40401 ->
  (forall a, 1 <= a <= n -> Znth (a*201+a-1) table 0 = 0) ->
  forall a, 1 <= a <= n ->
    Znth (a*201+a-1) (replace_Znth (l*201+r) v table) 0 = 0.
Proof.
  intros table n l r v Hl Hr Hn Hlen Hzero a Ha.
  assert (Hneq : a*201+a-1 <> l*201+r).
  { destruct (Z_le_gt_dec a l); lia. }
  rewrite Znth_replace_Znth_Diff by lia. apply Hzero; exact Ha.
Qed.
Lemma ending_text_bound__interval_rows : forall text words lengths ending n,
  EarliestEnd text words lengths ending -> Zlength ending = n ->
  1 <= n -> Zlength text <= n.
Proof.
  intros text words lengths ending n HE Hlen Hn.
  destruct (Z_le_gt_dec (Zlength text) n); [assumption|].
  assert (Hz : Znth n ending 0 = 0).
  { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hlen. lia. }
  destruct (HE n ltac:(lia)) as [[E Hnone]|[w [Hw [HM [E Hmin]]]]].
  - lia.
  - unfold WordMatches in HM. destruct HM as [Ha [Hb [Hpos Hrest]]]. lia.
Qed.
Lemma empty_interval__interval_rows : forall text words lengths ending low high,
  high < low -> IntervalCount text words lengths ending low high 0.
Proof.
  intros text words lengths ending low high Hlt.
  unfold IntervalCount, SumLib.Sum.sum.
  destruct (@enum Z _ (finite_interval_counts text words lengths ending low high))
    as [|a xs] eqn:E.
  - reflexivity.
  - assert (Hmem : In a (@enum Z _ (finite_interval_counts text words lengths ending low high))).
    { rewrite E. simpl. auto. }
    apply enum_ok in Hmem. destruct Hmem as [Ha Hrest]. lia.
Qed.
Lemma row_finish__interval_rows : forall text words lengths ending table l n,
  Zlength text <= n -> 0 <= l < n ->
  IntervalRowProgress text words lengths ending table l n ->
  (forall a, 1 <= a <= n -> Znth (a*201+a-1) table 0 = 0) ->
  IntervalTableReady text words lengths ending table (l-1).
Proof.
  intros text words lengths ending table l n Hn Hl [Hdone [Hnext Hrow]] Hzero.
  unfold IntervalTableReady. split.
  - unfold IntervalTableDone in *. intros a b Ha Hal Hab.
    destruct (Z.eq_dec a l) as [->|Hneq].
    + apply Hrow. lia.
    + apply Hdone; lia.
  - intros b Hactive Hb.
    replace (l-1+1) with l by lia.
    destruct (Z.eq_dec b (l-1)) as [->|Hneq].
    + replace (l*201+(l-1)) with (l*201+l-1) by lia.
      rewrite Hzero by lia. apply empty_interval__interval_rows. lia.
    + apply Hrow. lia.
Qed.
Lemma step_zero__count_initialization : forall cells l r,
  Zlength cells = 40401 -> 0 <= l < 201 -> 0 <= r < 201 ->
  CountZeroInit cells l r ->
  CountZeroInit (replace_Znth (l*201+r) (Some 0) cells) l (r+1).
Proof.
  intros cells l r Hlen Hl Hr Hinit row col Hrow Hcol.
  destruct (Z.eq_dec (l*201+r) (row*201+col)) as [Heq|Hne].
  - assert (row=l /\ col=r) by lia. destruct H as [-> ->].
    rewrite Znth_replace_Znth_Same by lia. split; intros; [reflexivity|lia].
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (Hinit row col Hrow Hcol) as [Ha Hb].
    split; intros; [apply Ha|apply Hb]; lia.
Qed.
Lemma zero_length__count_initialization : forall size : nat,
  Zlength (repeat 0 size) = Z.of_nat size.
Proof. intros; rewrite Zlength_correct, repeat_length; reflexivity. Qed.
Lemma zero_cells__count_initialization : forall cells,
  Zlength cells = 40401 -> CountZeroInit cells 201 0 ->
  cells = map (@Some Z) (repeat 0 (Z.to_nat 40401)).
Proof.
  intros cells Hlen Hinit.
  apply (proj2 (list_eq_ext _ _ None)). split.
  - rewrite Zlength_map, zero_length__count_initialization, Z2Nat.id by lia. exact Hlen.
  - intros i Hi.
    rewrite (Znth_map _ _ _ 0 None) by (rewrite zero_length__count_initialization, Z2Nat.id by lia; lia).
    rewrite Znth_repeat_lt by (rewrite Z2Nat.id by lia; lia).
    specialize (Hinit (i / 201) (i mod 201)).
    assert (0 <= i / 201 < 201) as Hrow by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
    assert (0 <= i mod 201 < 201) as Hcol by (apply Z.mod_pos_bound; lia).
    destruct (Hinit Hrow Hcol) as [Ha Hb].
    replace i with (i/201*201+i mod 201) by (pose proof (Z.div_mod i 201 ltac:(lia)); lia).
    apply Ha. left. lia.
Qed.
Lemma ready_zero__count_initialization : forall text words lengths ending n,
  Zlength text = n -> 1 <= n <= 200 ->
  IntervalTableReady text words lengths ending (repeat 0 (Z.to_nat 40401)) (n-1).
Proof.
  intros text words lengths ending n Hlen Hn. split.
  - intros low high Hlow Hdone Hhigh. lia.
  - intros high Hnon Hhigh.
    unfold IntervalCount.
    rewrite Znth_repeat.
    match goal with
    | |- 0 = @SumLib.Sum.sum ?A ?P ?F ?f =>
      transitivity (@SumLib.Sum.sum A P F (fun _ => 0));
      [symmetry; apply sum_zero | apply sum_ext; intros x Hx; destruct Hx as [Hx _]; lia]
    end.
Qed.
Lemma sum_one_length__dp_commit {A} (P : A -> Prop) (F : Finite P) :
  @SumLib.Sum.sum A P F (fun _ => 1) = Z.of_nat (length (@enum A P F)).
Proof.
  unfold SumLib.Sum.sum. induction (@enum A P F) as [|a l IH]; [reflexivity|]. change (1 + fold_right (fun _ acc => 1 + acc) 0 l = Z.of_nat (S (length l))). rewrite Nat2Z.inj_succ, IH. lia.
Qed.
Lemma sum_one_equiv__dp_commit {A} (P Q : A -> Prop)
    (FP : Finite P) (FQ : Finite Q) :
  (forall x, P x <-> Q x) ->
  @SumLib.Sum.sum A P FP (fun _ => 1) =
  @SumLib.Sum.sum A Q FQ (fun _ => 1).
Proof.
  intro H. rewrite !sum_one_length__dp_commit.
  apply Nat2Z.inj_iff. apply Permutation_length.
  apply NoDup_Permutation; try apply enum_nodup.
  intro x. rewrite <- !enum_ok. apply H.
Qed.
Lemma sum_one_bound__dp_commit {A} (P Q : A -> Prop)
    (FP : Finite P) (FQ : Finite Q) :
  (forall x, P x -> Q x) ->
  @SumLib.Sum.sum A P FP (fun _ => 1) <=
  @SumLib.Sum.sum A Q FQ (fun _ => 1).
Proof.
  intro H. rewrite !sum_one_length__dp_commit.
  apply Nat2Z.inj_le. apply NoDup_incl_length; [apply enum_nodup|].
  intros x Hx. apply enum_ok, H, enum_ok. exact Hx.
Qed.
Lemma sum_one_disjoint__dp_commit {A} (P Q R : A -> Prop)
    (FP : Finite P) (FQ : Finite Q) (FR : Finite R) :
  (forall x, R x <-> P x \/ Q x) ->
  (forall x, P x -> Q x -> False) ->
  @SumLib.Sum.sum A R FR (fun _ => 1) =
  @SumLib.Sum.sum A P FP (fun _ => 1) +
  @SumLib.Sum.sum A Q FQ (fun _ => 1).
Proof.
  intros H Hdis. rewrite !sum_one_length__dp_commit.
  rewrite <- Nat2Z.inj_add, <- length_app.
  apply Nat2Z.inj_iff, Permutation_length, NoDup_Permutation.
  - apply enum_nodup.
  - assert (HN : NoDup (@enum A Q FQ)) by apply enum_nodup.
    assert (HP : NoDup (@enum A P FP)) by apply enum_nodup.
    assert (HD : forall x, In x (@enum A P FP) -> ~ In x (@enum A Q FQ)).
    { intros x Hx Hy. apply (Hdis x); apply enum_ok; assumption. }
    induction (@enum A P FP); simpl; auto.
    inversion HP; subst. constructor.
    + rewrite in_app_iff. intros [Hx|Hx]; [contradiction|]. exact (HD a (or_introl eq_refl) Hx).
    + apply IHl; auto. intros x Hx. apply HD. right. exact Hx.
  - intro x. rewrite in_app_iff, <- !enum_ok. apply H.
Qed.
Lemma interval_fit__dp_commit text words lengths ending lo hi x :
  EarliestEnd text words lengths ending ->
  0 <= lo -> hi < Zlength text ->
  ((lo <= x < hi+1 /\
    exists w, 0 <= w < Zlength lengths /\ WordMatches text words lengths x w /\
      x + Znth w lengths 0 - 1 = Znth x ending 0 /\ Znth x ending 0 <= hi)
  <-> (0 <= x < Zlength text /\ lo <= x /\
    exists w, 0 <= w < Zlength lengths /\ x + Znth w lengths 0 <= hi+1 /\
      WordMatches text words lengths x w)).
Proof.
  intros HE HL HH. split.
  - intros [HX [w [HW [HM [HV HB]]]]].
    split; [lia|]. split; [lia|]. exists w. split; [exact HW|]. split; [lia|exact HM].
  - intros [HX [HLX [w [HW [HB HM]]]]].
    assert (HP : 1 <= Znth w lengths 0) by (unfold WordMatches in HM; tauto).
    split; [lia|]. destruct (HE x HX) as [[_ Hnone]|[v [HV [HMV [HEV Hmin]]]]].
    + exfalso. exact (Hnone w HW HM).
    + exists v. split; [exact HV|]. split; [exact HMV|]. split; [lia|]. specialize (Hmin w HW HM). lia.
Qed.
Lemma partition_one_score__dp_commit text words lengths ending i cuts value :
  EarliestEnd text words lengths ending -> 1 <= i <= Zlength text ->
  ExactPartition i 1 cuts -> IntervalCount text words lengths ending 0 (i-1) value ->
  PartitionScore text words lengths 1 cuts value.
Proof.
  intros HE HI [_ [H0 [H1 _]]] HC. unfold PartitionScore, IntervalCount in *.
  rewrite HC. apply sum_one_equiv__dp_commit. intro x.
  pose proof (interval_fit__dp_commit text words lengths ending 0 (i-1) x HE ltac:(lia) ltac:(lia)) as HF.
  replace (i-1+1) with i in * by lia.
  split.
  - intros [HX [_ [_ HW]]].
    destruct (proj1 HF (conj HX HW)) as [HB [HLX [w [HW' [HBW HM]]]]].
    split; [exact HB|]. exists 0. rewrite H0. replace (0+1) with 1 by lia.
    rewrite H1. split; [lia|]. split; [lia|]. exists w. auto.
  - intros [HX [j [HJ [HLX HW]]]].
    assert (j=0) by lia. subst j. rewrite H0 in HLX. replace (0+1) with 1 in HW by lia. rewrite H1 in HW.
    destruct (proj2 HF (conj HX (conj HLX HW))) as [HB HC'].
    repeat split; try lia. exact HC'.
Qed.
Lemma interval_nonneg__dp_commit text words lengths ending lo hi value :
  IntervalCount text words lengths ending lo hi value -> 0 <= value.
Proof.
  unfold IntervalCount. intro H. rewrite H. apply sum_nonneg. intros; lia.
Qed.
Lemma partition_one_value__dp_commit text words lengths ending i value :
  EarliestEnd text words lengths ending -> 1 <= i <= Zlength text ->
  IntervalCount text words lengths ending 0 (i-1) value ->
  ExactSegmentsValue text words lengths i 1 value.
Proof.
  intros HE HI HC.
  assert (HP : ExactPartition i 1 [0;i]).
  { unfold ExactPartition. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros j Hj. assert (j=0) by lia. subst. change (0<i). lia. }
  unfold ExactSegmentsValue, max_value_of_subset_with_default.
  left. split.
  - exists ([0;i],value). split; [|reflexivity]. split.
    + split; [exact HP|]. eapply partition_one_score__dp_commit; eauto.
    + intros [cuts score] [Hcuts Hscore]. simpl in *.
      pose proof (partition_one_score__dp_commit text words lengths ending i cuts value HE HI Hcuts HC) as HS.
      unfold PartitionScore in *. lia.
  - eapply interval_nonneg__dp_commit; eauto.
Qed.
Lemma index_unique__dp_commit i p row col :
  0 <= p <= 40 -> 0 <= col <= 40 ->
  i*41+p = row*41+col -> i=row /\ p=col.
Proof.
  intros HP HC HE. assert (i<row \/ i=row \/ row<i) by lia.
  destruct H as [H|[H|H]]; nia.
Qed.
Lemma table_update_other__dp_commit table i p value row col :
  Zlength table = 201*41 -> 0<=i<=200 -> 0<=p<=40 ->
  0<=row<=200 -> 0<=col<=40 -> (row<>i \/ col<>p) ->
  Znth (row*41+col) (replace_Znth (i*41+p) value table) 0 =
  Znth (row*41+col) table 0.
Proof.
  intros HL HI HP HR HC HN. apply Znth_replace_Znth_Diff; try lia.
Qed.
Lemma table_update_prefix__dp_commit text words lengths table n p i value :
  Zlength text=n -> Zlength table=201*41 ->
  1<=p<=40 -> p<=i<=n -> n<=200 ->
  DPTablePrefix text words lengths table p i ->
  ExactSegmentsValue text words lengths i p value ->
  DPTablePrefix text words lengths (replace_Znth (i*41+p) value table) p (i+1).
Proof.
  intros HT HL HP HI HN [HD [HZ HC]] HV.
  split.
  - intros row col HR HC'. specialize (HD row col HR HC').
    destruct HD as [HD HZ']. split; intro HB.
    + rewrite table_update_other__dp_commit by lia. auto.
    + rewrite table_update_other__dp_commit by lia. auto.
  - split.
    + intros row HR. rewrite table_update_other__dp_commit by lia. auto.
    + intros row HR. destruct (Z.eq_dec row i) as [->|HE].
      * rewrite Znth_replace_Znth_Same by lia. exact HV.
      * rewrite table_update_other__dp_commit by lia. apply HC. lia.
Qed.
Lemma table_update_future__dp_commit table n k p i value :
  Zlength table=201*41 -> 0<=n<=200 -> 1<=p<=k /\ k<=40 -> p<=i<=n ->
  DPTableFutureZero table n k p ->
  DPTableFutureZero (replace_Znth (i*41+p) value table) n k p.
Proof.
  intros HL HN HP HI HF row col HR HC.
  rewrite table_update_other__dp_commit by lia. auto.
Qed.
Lemma partition_distance__dp_commit i p cuts a b :
  ExactPartition i p cuts -> 0<=a<=b -> b<=p ->
  Znth a cuts 0 + (b-a) <= Znth b cuts 0.
Proof.
  intros [_ [_ [_ HS]]] HAB HBP.
  assert (Hstep : forall d:nat, a+Z.of_nat d<=p ->
    Znth a cuts 0 + Z.of_nat d <= Znth (a+Z.of_nat d) cuts 0).
  { induction d as [|d IH]; intro HD.
    - simpl. replace (a+0) with a by lia. lia.
    - rewrite Nat2Z.inj_succ in *.
      specialize (IH ltac:(lia)).
      specialize (HS (a+Z.of_nat d) ltac:(lia)).
      replace (a+Z.succ (Z.of_nat d)) with (a+Z.of_nat d+1) by lia. lia. }
  specialize (Hstep (Z.to_nat (b-a))).
  rewrite Z2Nat.id in Hstep by lia. replace (a+(b-a)) with b in Hstep by lia.
  apply Hstep. lia.
Qed.
Lemma partition_bounds__dp_commit i p cuts j :
  ExactPartition i p cuts -> 0<=j<=p ->
  j <= Znth j cuts 0 /\ Znth j cuts 0 <= i-(p-j).
Proof.
  intros HP HJ. destruct HP as [HL [H0 [HE HS]]].
  pose proof (partition_distance__dp_commit i p cuts 0 j ltac:(repeat split; assumption) ltac:(lia) ltac:(lia)).
  pose proof (partition_distance__dp_commit i p cuts j p ltac:(repeat split; assumption) ltac:(lia) ltac:(lia)).
  rewrite H0 in H. rewrite HE in H1. lia.
Qed.
Lemma partition_prefix__dp_commit i p cuts :
  2<=p -> ExactPartition i p cuts ->
  ExactPartition (Znth (p-1) cuts 0) (p-1) (sublist 0 p cuts).
Proof.
  intros HP [HL [H0 [HE HS]]]. unfold ExactPartition.
  rewrite Zlength_sublist0 by lia. rewrite Znth_sublist0 by lia.
  rewrite Znth_sublist0 by lia. split; [lia|]. split; [exact H0|]. split; [reflexivity|].
  intros j HJ. rewrite !Znth_sublist0 by lia. apply HS. lia.
Qed.
Lemma partition_append__dp_commit q p cuts i :
  1<=p -> ExactPartition q p cuts -> q<i ->
  ExactPartition i (p+1) (cuts++[i]).
Proof.
  intros HP [HL [H0 [HE HS]]] HQ. unfold ExactPartition.
  rewrite Zlength_app. change (Zlength [i]) with 1. rewrite HL.
  rewrite app_Znth1 by lia. rewrite H0.
  rewrite app_Znth2 by lia. rewrite HL. replace (p+1-(p+1)) with 0 by lia.
  change (Znth 0 [i] 0) with i. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
  intros j HJ. destruct (Z.eq_dec j p) as [->|HN].
  - rewrite app_Znth1 by lia. rewrite HE.
    rewrite app_Znth2 by lia. rewrite HL. replace (p+1-(p+1)) with 0 by lia.
    change (q<i). exact HQ.
  - rewrite !app_Znth1 by lia. apply HS. lia.
Qed.
Lemma partition_split_score__dp_commit text words lengths ending i p cuts prefix q a b :
  EarliestEnd text words lengths ending -> 2<=p -> i<=Zlength text ->
  ExactPartition i p cuts -> ExactPartition q (p-1) prefix ->
  (forall j, 0<=j<p -> Znth j cuts 0=Znth j prefix 0) ->
  PartitionScore text words lengths (p-1) prefix a ->
  IntervalCount text words lengths ending q (i-1) b ->
  PartitionScore text words lengths p cuts (a+b).
Proof.
  intros HE HP HI HC Hpre Heq HA HB.
  assert (HQ : p-1<=q<i).
  { pose proof (partition_bounds__dp_commit q (p-1) prefix (p-1) Hpre ltac:(lia)) as Hbound.
    destruct Hpre as [_ [_ [Hlast _]]].
    destruct HC as [_ [_ [Hlast2 HS]]].
    specialize (Heq (p-1) ltac:(lia)). rewrite Hlast in Heq.
    specialize (HS (p-1) ltac:(lia)). replace (p-1+1) with p in HS by lia.
    rewrite Hlast2, Heq in HS. rewrite Hlast in Hbound. lia. }
  unfold PartitionScore in HA |-*. unfold IntervalCount in HB. rewrite HA, HB.
  symmetry. eapply sum_one_disjoint__dp_commit.
  - intro x.
    pose proof (interval_fit__dp_commit text words lengths ending q (i-1) x HE ltac:(lia) ltac:(lia)) as HF.
    replace (i-1+1) with i in * by lia.
    split.
    + intros [HX [j [HJ [HJX [w [HW [HWX HM]]]]]]].
      destruct (Z.eq_dec j (p-1)) as [->|HN].
      * right. destruct Hpre as [_ [_ [Hlast _]]].
        rewrite (Heq (p-1) ltac:(lia)), Hlast in HJX.
        destruct HC as [_ [_ [Hlast2 _]]]. replace (p-1+1) with p in HWX by lia.
        rewrite Hlast2 in HWX.
        destruct (proj2 HF ltac:(split; [exact HX|]; split; [exact HJX|]; exists w; auto)) as [HR HW'].
        split; [exact HR|]. split; [lia|]. split; [lia|exact HW'].
      * left. split; [exact HX|]. exists j. split; [lia|].
        rewrite <- (Heq j ltac:(lia)). split; [exact HJX|].
        exists w. rewrite <- (Heq (j+1) ltac:(lia)). auto.
    + intros [[HX [j [HJ [HJX HW]]]]|[HR [_ [_ HW]]]].
      * split; [exact HX|]. exists j. split; [lia|]. rewrite (Heq j ltac:(lia)).
        split; [exact HJX|]. rewrite (Heq (j+1) ltac:(lia)). exact HW.
      * destruct (proj1 HF (conj HR HW)) as [HX [HQX HW']].
        split; [exact HX|]. exists (p-1). split; [lia|].
        rewrite (Heq (p-1) ltac:(lia)). destruct Hpre as [_ [_ [Hlast _]]]. rewrite Hlast.
        split; [exact HQX|]. replace (p-1+1) with p by lia.
        destruct HC as [_ [_ [Hlast2 _]]]. rewrite Hlast2. exact HW'.
  - intros x [HX [j [HJ [HJX [w [HW [HWX HM]]]]]]] [HR _].
    pose proof (partition_bounds__dp_commit q (p-1) prefix (j+1) Hpre ltac:(lia)) as Hcut.
    assert (HL : 1<=Znth w lengths 0) by (unfold WordMatches in HM; tauto). lia.
Qed.
Lemma partition_exists_nat__dp_commit (m:nat) :
  forall i, Z.of_nat (S m)<=i -> exists cuts, ExactPartition i (Z.of_nat (S m)) cuts.
Proof.
  induction m as [|m IH]; intros i HI.
  - exists [0;i]. change (ExactPartition i 1 [0;i]). unfold ExactPartition.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros j HJ. assert (j=0) by lia. subst. change (0<i). simpl in HI. lia.
  - destruct (IH (Z.of_nat (S m)) ltac:(lia)) as [cuts HC].
    exists (cuts++[i]). rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat (S m))) with (Z.of_nat (S m)+1) by lia.
    apply partition_append__dp_commit with (q:=Z.of_nat (S m)); try lia; auto.
Qed.
Lemma partition_exists__dp_commit i p :
  1<=p<=i -> exists cuts, ExactPartition i p cuts.
Proof.
  intros HP. pose proof (partition_exists_nat__dp_commit (Z.to_nat (p-1)) i) as H.
  rewrite Nat2Z.inj_succ, Z2Nat.id in H by lia.
  replace (Z.succ (p-1)) with p in H by lia. apply H. lia.
Qed.
Lemma score_nonneg__dp_commit text words lengths p cuts score :
  PartitionScore text words lengths p cuts score -> 0<=score.
Proof.
  unfold PartitionScore. intro H. rewrite H. apply sum_nonneg. intros; lia.
Qed.
Lemma value_dominates__dp_commit text words lengths i p value cuts score :
  ExactSegmentsValue text words lengths i p value -> ExactPartition i p cuts ->
  PartitionScore text words lengths p cuts score -> score<=value.
Proof.
  intros [[[[c v] [[[HC HV] Hmax] Heq]] Hnonneg]|[Hmax Heq]] HC' HS'.
  - simpl in *. specialize (Hmax (cuts,score) (conj HC' HS')). simpl in Hmax. lia.
  - specialize (Hmax (cuts,score) (conj HC' HS')). simpl in Hmax. lia.
Qed.
Lemma value_attained__dp_commit text words lengths i p value :
  1<=p<=i -> ExactSegmentsValue text words lengths i p value ->
  exists cuts, ExactPartition i p cuts /\ PartitionScore text words lengths p cuts value.
Proof.
  intros HP [[[[cuts score] [[[HC HS] Hmax] Heq]] Hnonneg]|[Hmax Heq]].
  - simpl in *. subst score. exists cuts. auto.
  - destruct (partition_exists__dp_commit i p HP) as [cuts HC].
    assert (exists score, PartitionScore text words lengths p cuts score) as [score HS]
      by (eexists; reflexivity).
    specialize (Hmax (cuts,score) (conj HC HS)). simpl in Hmax.
    pose proof (score_nonneg__dp_commit text words lengths p cuts score HS).
    assert (score=value) by lia. subst score. exists cuts. auto.
Qed.
Lemma recurrence_upper__dp_commit text words lengths ending i p cuts score :
  EarliestEnd text words lengths ending -> 2<=p -> i<=Zlength text ->
  (forall q, p-1<=q<i -> exists v, ExactSegmentsValue text words lengths q (p-1) v) ->
  ExactPartition i p cuts -> PartitionScore text words lengths p cuts score ->
  exists candidate, ExactSegmentsCandidate text words lengths ending i p i candidate /\ score<=candidate.
Proof.
  intros HE HP HI Hvalues HC HS.
  set (q:=Znth (p-1) cuts 0).
  assert (HQ : p-1<=q<i).
  { pose proof (partition_bounds__dp_commit i p cuts (p-1) HC ltac:(lia)). unfold q. lia. }
  destruct (Hvalues q HQ) as [v HV].
  pose proof (partition_prefix__dp_commit i p cuts HP HC) as HCpre.
  assert (exists a, PartitionScore text words lengths (p-1) (sublist 0 p cuts) a) as [a HA]
    by (eexists; reflexivity).
  assert (exists b, IntervalCount text words lengths ending q (i-1) b) as [b HB]
    by (eexists; reflexivity).
  assert (Hdom : a<=v) by (eapply value_dominates__dp_commit; eauto).
  pose proof (partition_split_score__dp_commit text words lengths ending i p cuts (sublist 0 p cuts) q a b HE HP HI HC HCpre) as Hsplit.
  specialize (Hsplit ltac:(intros j HJ; rewrite Znth_sublist0 by lia; reflexivity) HA HB).
  unfold PartitionScore in HS,Hsplit. assert (score=a+b) by lia.
  exists (v+b). split; [|lia]. right. split; [exact HP|].
  exists q. split; [exact HQ|]. exists v,b. auto.
Qed.
Lemma recurrence_attain__dp_commit text words lengths ending i p candidate :
  EarliestEnd text words lengths ending -> 2<=p -> i<=Zlength text ->
  ExactSegmentsCandidate text words lengths ending i p i candidate ->
  exists cuts, ExactPartition i p cuts /\ PartitionScore text words lengths p cuts candidate.
Proof.
  intros HE HP HI [[Hone _]|[_ [q [HQ [v [b [HV [HB Hcandidate]]]]]]]]; [lia|].
  destruct (value_attained__dp_commit text words lengths q (p-1) v ltac:(lia) HV) as [prefix [HCpre HA]].
  assert (HC : ExactPartition i p (prefix++[i])).
  { replace p with ((p-1)+1) by lia. eapply partition_append__dp_commit; eauto; lia. }
  exists (prefix++[i]). split; [exact HC|]. rewrite Hcandidate.
  eapply partition_split_score__dp_commit; eauto.
  intros j HJ. apply app_Znth1. destruct HCpre as [HL _]. lia.
Qed.
Lemma partition_recurrence__dp_commit text words lengths ending table i p best :
  EarliestEnd text words lengths ending -> 2<=p -> i<=Zlength text ->
  (forall q, p-1<=q<i -> exists v, ExactSegmentsValue text words lengths q (p-1) v) ->
  DPBestPrefix text words lengths ending i p i table best ->
  ExactSegmentsValue text words lengths i p best.
Proof.
  intros HE HP HI Hvalues HB.
  assert (Hupper : forall cuts score, ExactPartition i p cuts ->
    PartitionScore text words lengths p cuts score -> score<=best).
  { intros cuts score HC HS.
    destruct (recurrence_upper__dp_commit text words lengths ending i p cuts score HE HP HI Hvalues HC HS)
      as [candidate [Hcandidate Hle]].
    destruct HB as [[[v [[HV Hmax] Hbest]] Hnonneg]|[Hmax Hbest]].
    - specialize (Hmax candidate Hcandidate). simpl in *. lia.
    - specialize (Hmax candidate Hcandidate). simpl in *. lia. }
  unfold ExactSegmentsValue.
  destruct HB as [[[v [[HV Hmax] Hbest]] Hnonneg]|[Hmax Hbest]].
  - destruct (recurrence_attain__dp_commit text words lengths ending i p v HE HP HI HV)
      as [cuts [HC HS]]. simpl in Hbest. subst v.
    left. split; [|exact Hnonneg]. exists (cuts,best). split; [|reflexivity].
    split; [split; assumption|]. intros [c s] [HC' HS']. simpl in *. eapply Hupper; eauto.
  - right. split; [|exact Hbest]. intros [cuts score] [HC HS]. simpl in *.
    specialize (Hupper cuts score HC HS). lia.
Qed.
Lemma unit_bounds_general__dp_commit (P : Z -> Prop) (F : Finite P) lo hi :
  lo<=hi -> (forall x, P x -> lo<=x<hi) ->
  0<=@SumLib.Sum.sum Z P F (fun _=>1)<=hi-lo.
Proof.
  intros HR HS.
  assert (HL : forall n start, length (Zrange_aux start n)=n).
  { induction n; intros; simpl; auto. }
  assert (Hincl : incl (@enum Z P F) (Zrange lo hi)).
  { intros x HX. apply In_Zrange, HS, enum_ok. exact HX. }
  pose proof (NoDup_incl_length (@enum_nodup Z P F) Hincl) as HB.
  unfold Zrange in HB. rewrite HL in HB.
  unfold SumLib.Sum.sum.
  assert (HF : forall xs:list Z, fold_right (fun _ acc=>1+acc) 0 xs=Z.of_nat(length xs)).
  { induction xs; [reflexivity|]. cbn [fold_right length]. rewrite Nat2Z.inj_succ, IHxs. lia. }
  rewrite HF. lia.
Qed.
Lemma score_bound_general__dp_commit text words lengths p cuts score :
  PartitionScore text words lengths p cuts score -> 0<=score<=Zlength text.
Proof.
  unfold PartitionScore. intro HS. subst score.
  match goal with |- 0<=@SumLib.Sum.sum Z ?P ?F _<=_ =>
    pose proof (unit_bounds_general__dp_commit P F 0 (Zlength text)
      (Zlength_nonneg text) ltac:(intros x HX; exact (proj1 HX))) as HB
  end. lia.
Qed.
Lemma bounded_maximum__dp_commit (R : Z -> Prop) (n:nat) :
  (exists v, R v) -> (forall v, R v -> 0<=v<=Z.of_nat n) ->
  exists v, R v /\ forall w, R w -> w<=v.
Proof.
  induction n as [|n IH]; intros Hsome HB.
  - destruct Hsome as [v HV]. exists v. split; [exact HV|].
    intros w HW. pose proof (HB v HV). pose proof (HB w HW). lia.
  - destruct (classic (R (Z.of_nat (S n)))) as [HT|HT].
    + exists (Z.of_nat (S n)). split; [exact HT|]. intros w HW. apply HB in HW. lia.
    + apply IH; [exact Hsome|]. intros v HV. specialize (HB v HV).
      rewrite Nat2Z.inj_succ in *. assert (v<>Z.succ(Z.of_nat n)) by (intro E; apply HT; now rewrite <- E). lia.
Qed.
Lemma value_exists_general__dp_commit text words lengths i p :
  1<=p<=i -> exists v, ExactSegmentsValue text words lengths i p v.
Proof.
  intro HP. destruct (partition_exists__dp_commit i p HP) as [cuts HC].
  set (R:=fun v=>exists cuts, ExactPartition i p cuts /\ PartitionScore text words lengths p cuts v).
  assert (Hsome : exists v, R v).
  { eexists. exists cuts. split; [exact HC|reflexivity]. }
  assert (HB : forall v, R v -> 0<=v<=Z.of_nat (Z.to_nat (Zlength text))).
  { intros v [c [Hc Hs]]. rewrite Z2Nat.id by apply Zlength_nonneg.
    eapply score_bound_general__dp_commit; eauto. }
  destruct (bounded_maximum__dp_commit R (Z.to_nat(Zlength text)) Hsome HB) as [v [[c [Hc Hs]] Hmax]].
  exists v. left. split.
  - exists (c,v). split; [|reflexivity]. split; [split; assumption|].
    intros [c' s'] [Hc' Hs']. simpl. apply Hmax. exists c'. auto.
  - eapply score_nonneg__dp_commit; eauto.
Qed.
Lemma interval_outside_zero__dp_commit text words lengths ending lo hi value :
  Zlength text<=hi -> IntervalCount text words lengths ending lo hi value -> value=0.
Proof.
  intros HH HV. unfold IntervalCount in HV. rewrite HV.
  match goal with |- @SumLib.Sum.sum Z ?P ?F _=0 =>
    transitivity (@SumLib.Sum.sum Z P F (fun _=>0)) end; [|apply sum_zero].
  apply sum_ext. intros x [_ [_ [Hbad _]]]. lia.
Qed.
Lemma partition_merge_tail__dp_commit i p cuts :
  2<=p -> ExactPartition i p cuts ->
  ExactPartition (i-1) (p-1) (sublist 0 (p-1) cuts ++ [i-1]).
Proof.
  intros HP HC. pose proof HC as [HL [H0 [HE HS]]].
  assert (Hlen : Zlength (sublist 0 (p-1) cuts)=p-1) by (rewrite Zlength_sublist0; lia).
  unfold ExactPartition. rewrite Zlength_app, Hlen. change (Zlength [i-1]) with 1.
  split; [lia|]. split.
  - rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia. exact H0.
  - split.
    + rewrite app_Znth2 by lia. rewrite Hlen. replace (p-1-(p-1)) with 0 by lia. reflexivity.
    + intros j HJ. destruct (Z.eq_dec j (p-2)) as [->|HN].
      * rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia.
        replace (p-2+1) with (p-1) by lia. rewrite app_Znth2 by lia. rewrite Hlen.
        replace (p-1-(p-1)) with 0 by lia. change (Znth (p-2) cuts 0 < i-1).
        pose proof (partition_bounds__dp_commit i p cuts (p-2) HC ltac:(lia)). lia.
      * rewrite !app_Znth1 by lia. rewrite !Znth_sublist0 by lia. apply HS. lia.
Qed.
Lemma merged_score_ge__dp_commit text words lengths i p cuts score merged_score :
  2<=p -> Zlength text<=i-1 -> ExactPartition i p cuts ->
  PartitionScore text words lengths p cuts score ->
  PartitionScore text words lengths (p-1) (sublist 0 (p-1) cuts++[i-1]) merged_score ->
  score<=merged_score.
Proof.
  intros HP HT HC HS HM. pose proof HC as [HL [H0 [HE Hstrict]]].
  assert (Hlen : Zlength(sublist 0 (p-1) cuts)=p-1) by (rewrite Zlength_sublist0; lia).
  unfold PartitionScore in HS,HM. rewrite HS, HM. apply sum_one_bound__dp_commit.
  intros x [HX [j [HJ [HJX [w [HW [HWend HWmatch]]]]]]].
  split; [exact HX|]. destruct (Z_lt_ge_dec j (p-2)) as [HJold|HJlast].
  - exists j. split; [lia|]. rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia.
    split; [exact HJX|]. exists w. split; [exact HW|].
    rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia. auto.
  - exists (p-2). split; [lia|]. rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia.
    split.
    + pose proof (partition_distance__dp_commit i p cuts (p-2) j HC ltac:(lia) ltac:(lia)). lia.
    + exists w. split; [exact HW|]. replace (p-2+1) with (p-1) by lia.
      rewrite app_Znth2 by lia. rewrite Hlen. replace (p-1-(p-1)) with 0 by lia.
      change (x+Znth w lengths 0<=i-1 /\ WordMatches text words lengths x w).
      split; [unfold WordMatches in HWmatch; lia|exact HWmatch].
Qed.
Lemma appended_score_ge__dp_commit text words lengths q p prefix i score appended_score :
  1<=p -> ExactPartition q p prefix -> q<i ->
  PartitionScore text words lengths p prefix score ->
  PartitionScore text words lengths (p+1) (prefix++[i]) appended_score ->
  score<=appended_score.
Proof.
  intros HP HC HQ HS HA. pose proof HC as [HL _].
  unfold PartitionScore in HS,HA. rewrite HS,HA. apply sum_one_bound__dp_commit.
  intros x [HX [j [HJ [HJX [w [HW [Hend Hmatch]]]]]]].
  split; [exact HX|]. exists j. split; [lia|]. rewrite app_Znth1 by lia.
  split; [exact HJX|]. exists w. rewrite app_Znth1 by lia. auto.
Qed.
Lemma recurrence_upper_outside__dp_commit text words lengths ending i p cuts score :
  2<=p<=i -> Zlength text<i -> ExactPartition i p cuts ->
  PartitionScore text words lengths p cuts score ->
  exists candidate, ExactSegmentsCandidate text words lengths ending i p i candidate /\ score<=candidate.
Proof.
  intros HP HT HC HS.
  destruct (value_exists_general__dp_commit text words lengths (i-1) (p-1) ltac:(lia)) as [v HV].
  assert (HM : ExactPartition (i-1) (p-1) (sublist 0 (p-1) cuts++[i-1]))
    by (apply partition_merge_tail__dp_commit; auto; lia).
  assert (exists s, PartitionScore text words lengths (p-1) (sublist 0 (p-1) cuts++[i-1]) s)
    as [s Hs] by (eexists; reflexivity).
  pose proof (merged_score_ge__dp_commit text words lengths i p cuts score s ltac:(lia) ltac:(lia) HC HS Hs).
  pose proof (value_dominates__dp_commit text words lengths (i-1) (p-1) v _ s HV HM Hs).
  assert (HCzero : IntervalCount text words lengths ending (i-1) (i-1) 0).
  { unfold IntervalCount. symmetry.
    match goal with |- @SumLib.Sum.sum Z ?P ?F _=0 =>
      transitivity (@SumLib.Sum.sum Z P F (fun _=>0)) end; [|apply sum_zero].
    apply sum_ext. intros x [_ [_ [Hbad _]]]. lia. }
  exists v. split; [|lia]. right. split; [lia|]. exists (i-1). split; [lia|]. exists v,0.
  split; [exact HV|]. split; [exact HCzero|lia].
Qed.
Lemma recurrence_lower_outside__dp_commit text words lengths ending i p candidate :
  2<=p -> Zlength text<i ->
  ExactSegmentsCandidate text words lengths ending i p i candidate ->
  exists cuts score, ExactPartition i p cuts /\
    PartitionScore text words lengths p cuts score /\ candidate<=score.
Proof.
  intros HP HT [[Hone _]|[_ [q [HQ [v [b [HV [HB Hcand]]]]]]]]; [lia|].
  assert (b=0) by (eapply interval_outside_zero__dp_commit; eauto; lia). subst b.
  destruct (value_attained__dp_commit text words lengths q (p-1) v ltac:(lia) HV) as [prefix [HC HS]].
  assert (HA : ExactPartition i p (prefix++[i])).
  { replace p with ((p-1)+1) by lia. eapply partition_append__dp_commit; eauto; lia. }
  assert (exists score, PartitionScore text words lengths p (prefix++[i]) score) as [s Hs]
    by (eexists; reflexivity).
  exists (prefix++[i]),s. split; [exact HA|]. split; [exact Hs|].
  replace p with ((p-1)+1) in Hs by lia.
  pose proof (appended_score_ge__dp_commit text words lengths q (p-1) prefix i v s ltac:(lia) HC ltac:(lia) HS Hs). lia.
Qed.
Lemma partition_recurrence_general__dp_commit text words lengths ending table i p best :
  EarliestEnd text words lengths ending -> 2<=p<=i ->
  DPBestPrefix text words lengths ending i p i table best ->
  ExactSegmentsValue text words lengths i p best.
Proof.
  intros HE HP HB. destruct (Z_le_gt_dec i (Zlength text)) as [HI|HI].
  - eapply partition_recurrence__dp_commit; eauto; try lia.
    intros q HQ. apply value_exists_general__dp_commit. lia.
  - assert (Hupper : forall cuts score, ExactPartition i p cuts ->
      PartitionScore text words lengths p cuts score -> score<=best).
    { intros cuts score HC HS.
      destruct (recurrence_upper_outside__dp_commit text words lengths ending i p cuts score HP ltac:(lia) HC HS)
        as [candidate [Hcandidate Hle]].
      destruct HB as [[[v [[HV Hmax] Hbest]] Hnonneg]|[Hmax Hbest]].
      - specialize (Hmax candidate Hcandidate). simpl in *. lia.
      - specialize (Hmax candidate Hcandidate). simpl in *. lia. }
    unfold ExactSegmentsValue.
    destruct HB as [[[v [[HV Hmax] Hbest]] Hnonneg]|[Hmax Hbest]].
    + destruct (recurrence_lower_outside__dp_commit text words lengths ending i p v ltac:(lia) ltac:(lia) HV)
        as [cuts [score [HC [HS Hle]]]].
      specialize (Hupper cuts score HC HS) as Hge. simpl in Hbest.
      assert (score=best) by lia. subst score.
      left. split; [|exact Hnonneg]. exists (cuts,best). split; [|reflexivity].
      split; [split; assumption|]. intros [c s] [Hc Hs]. simpl. eapply Hupper; eauto.
    + right. split; [|exact Hbest]. intros [cuts score] [HC HS]. simpl in *.
      specialize (Hupper cuts score HC HS). lia.
Qed.
Lemma earliest_text_upper__dp_commit text words lengths ending n :
  1<=n -> Zlength ending=n -> EarliestEnd text words lengths ending -> Zlength text<=n.
Proof.
  intros HN HL HE. destruct (Z_le_gt_dec (Zlength text) n) as [H|H]; [exact H|].
  assert (HZ : Znth n ending 0=0).
  { unfold Znth. apply nth_overflow. rewrite Zlength_correct in HL. lia. }
  destruct (HE n ltac:(lia)) as [[Hsent _]|[w [HW [HM [Hend _]]]]].
  - lia.
  - unfold WordMatches in HM. lia.
Qed.
Lemma table_update_prefix_general__dp_commit text words lengths table n p i value :
  Zlength text<=n -> Zlength table=201*41 ->
  1<=p<=40 -> p<=i<=n -> n<=200 ->
  DPTablePrefix text words lengths table p i ->
  ExactSegmentsValue text words lengths i p value ->
  DPTablePrefix text words lengths (replace_Znth (i*41+p) value table) p (i+1).
Proof.
  intros HT HL HP HI HN [HD [HZ HC]] HV. split.
  - intros row col HR Hcol. specialize (HD row col HR Hcol).
    destruct HD as [Hval Hzero]. split; intro HB.
    + rewrite table_update_other__dp_commit by lia. auto.
    + rewrite table_update_other__dp_commit by lia. auto.
  - split.
    + intros row HR. rewrite table_update_other__dp_commit by lia. auto.
    + intros row HR. destruct (Z.eq_dec row i) as [->|HE].
      * rewrite Znth_replace_Znth_Same by lia. exact HV.
      * rewrite table_update_other__dp_commit by lia. apply HC. lia.
Qed.
Lemma partition_length_bound__outer_dp_boundary : forall n k cuts,
  0 <= k -> ExactPartition n k cuts -> k <= n.
Proof.
  intros n k cuts Hk [Hl [Hz [Hn Hstep]]].
  assert (Hwalk : forall j : nat, Z.of_nat j <= k ->
      Z.of_nat j <= Znth (Z.of_nat j) cuts 0).
  { induction j as [|j IH]; intros Hj.
    - simpl. rewrite Hz. lia.
    - pose proof (IH ltac:(lia)).
      pose proof (Hstep (Z.of_nat j) ltac:(lia)).
      replace (Z.of_nat (S j)) with (Z.of_nat j + 1) by lia. lia. }
  pose proof (Hwalk (Z.to_nat k) ltac:(lia)).
  rewrite Z2Nat.id in H by lia. lia.
Qed.
Lemma impossible_value__outer_dp_boundary : forall text words lengths prefix segments,
  0 <= prefix < segments ->
  ExactSegmentsValue text words lengths prefix segments 0.
Proof.
  intros text words lengths prefix segments Hbounds.
  unfold ExactSegmentsValue. right. split; [|reflexivity].
  intros [cuts score] [Hp Hs]. simpl in *.
  pose proof (partition_length_bound__outer_dp_boundary prefix segments cuts ltac:(lia) Hp).
  lia.
Qed.
Lemma zero_score__outer_dp_boundary : forall text words lengths cuts score,
  PartitionScore text words lengths 0 cuts score -> score = 0.
Proof.
  intros text words lengths cuts score H. unfold PartitionScore in H.
  rewrite H. transitivity (@SumLib.Sum.sum Z _
    (finite_starts_in_partition text words lengths 0 cuts) (fun _ => 0)).
  - apply sum_ext. intros x [_ [j [Hj _]]]. lia.
  - apply sum_zero.
Qed.
Lemma zero_segment_value__outer_dp_boundary : forall text words lengths prefix,
  0 <= prefix -> ExactSegmentsValue text words lengths prefix 0 0.
Proof.
  intros text words lengths prefix Hp.
  unfold ExactSegmentsValue. right. split; [|reflexivity].
  intros [cuts score] [Hpart Hscore]. simpl in *.
  pose proof (zero_score__outer_dp_boundary text words lengths cuts score Hscore). lia.
Qed.
Lemma complete_column__outer_dp_boundary : forall text words lengths table n k p,
  Zlength text = n -> 1 <= p <= k -> k <= n ->
  DPTablePrefix text words lengths table p (n+1) ->
  DPTableFutureZero table n k p ->
  DPTableDone text words lengths table (p+1) n /\
  (p+1 <= k -> DPTablePrefix text words lengths table (p+1) (p+1)).
Proof.
  intros text words lengths table n k p Hn Hp Hkn [Hdone [Hz Hcur]] Hfuture.
  assert (Hnew : DPTableDone text words lengths table (p+1) n).
  { intros i j Hi Hj. destruct (Z_lt_dec j p).
    - specialize (Hdone i j Hi ltac:(lia)). rewrite Hn in Hdone. exact Hdone.
    - assert (j=p) by lia. subst j. split.
      + intros Hin. destruct (Z_lt_dec i p).
        * rewrite Hz by lia. apply impossible_value__outer_dp_boundary. lia.
        * apply Hcur. lia.
      + intros. apply Hz. lia. }
  split; [exact Hnew|]. intros Hnext.
  split; [rewrite Hn; exact Hnew|]. split.
  - intros i Hi. apply Hfuture; lia.
  - intros i Hi. lia.
Qed.
Lemma zero_table__outer_dp_boundary : forall text words lengths n k,
  Zlength text = n -> 0 <= n <= 200 -> 1 <= k <= 40 ->
  let table := repeat 0 8241 in
  DPTableDone text words lengths table 1 n /\
  DPTablePrefix text words lengths table 1 1 /\
  DPTableFutureZero table n k 1.
Proof.
  intros text words lengths n k Hn Hnb Hkb table.
  assert (Hz : forall i, Znth i table 0 = 0) by (intros; apply Znth_repeat).
  assert (Hd : DPTableDone text words lengths table 1 n).
  { intros i j Hi Hj. assert (j=0) by lia. subst j.
    rewrite Hz. split; intros; [apply zero_segment_value__outer_dp_boundary; lia|lia]. }
  split; [exact Hd|]. split.
  - split; [rewrite Hn; exact Hd|]. split; intros; [apply Hz|lia].
  - intros i j Hi Hj. apply Hz.
Qed.
Lemma initialized_cells__outer_dp_boundary : forall cells,
  Zlength cells = 8241 -> DPZeroInit cells 201 0 ->
  cells = map (@Some Z) (repeat 0 8241).
Proof.
  intros cells Hlen Hzero.
  rewrite map_repeat.
  apply nth_ext with (d:=None) (d':=None).
  - rewrite repeat_length. apply Nat2Z.inj. rewrite <- Zlength_correct. exact Hlen.
  - intros i Hi.
    assert (Hii : 0 <= Z.of_nat i < 8241) by (rewrite Zlength_correct in Hlen; lia).
    assert (Hrow : 0 <= Z.of_nat i / 41 < 201) by
      (pose proof (Z.div_mod (Z.of_nat i) 41 ltac:(lia));
       pose proof (Z.mod_pos_bound (Z.of_nat i) 41 ltac:(lia)); nia).
    pose proof (Z.mod_pos_bound (Z.of_nat i) 41 ltac:(lia)) as Hcol.
    pose proof (proj1 (Hzero (Z.of_nat i / 41) (Z.of_nat i mod 41) Hrow Hcol)
      ltac:(left; lia)) as Hv.
    replace (Z.of_nat i / 41 * 41 + Z.of_nat i mod 41) with (Z.of_nat i) in Hv
      by (pose proof (Z.div_mod (Z.of_nat i) 41 ltac:(lia)); nia).
    unfold Znth in Hv. rewrite Nat2Z.id in Hv.
    rewrite nth_repeat_lt; [exact Hv|].
    change (i < 8241)%nat.
    assert (length cells = 8241%nat) as Hnat.
    { apply Nat2Z.inj. rewrite <- Zlength_correct. exact Hlen. }
    rewrite <- Hnat. exact Hi.
Qed.
Lemma max_char__dp_candidates (P : Z -> Prop) b :
 max_value_of_subset_with_default Z.le P (fun x => x) 0 b <->
 0 <= b /\ (forall x, P x -> x <= b) /\ (b = 0 \/ P b).
Proof.
 unfold max_value_of_subset_with_default, max_value_of_subset, max_object_of_subset.
 split.
 - intros [[ [a [[Ha Hbound] Heq]] Hb] | [Hbound Heq]].
   + subst b. repeat split; auto.
   + subst b. repeat split; auto; lia.
 - intros [Hb [Hbound [Hz | Hp]]].
   + right. subst. auto.
   + left. split; auto. exists b. auto.
Qed.
Lemma exact_unique__dp_candidates t w l i p a b :
 ExactSegmentsValue t w l i p a -> ExactSegmentsValue t w l i p b -> a=b.
Proof.
 unfold ExactSegmentsValue, max_value_of_subset_with_default,
 max_value_of_subset, max_object_of_subset.
 intros [[ [u [[Hu Hbu] Eu]] Ha] | [Hba Ea]]
        [[ [v [[Hv Hbv] Ev]] Hb] | [Hbb Eb]].
 - specialize (Hbu v Hv). specialize (Hbv u Hu). lia.
 - specialize (Hbb u Hu). lia.
 - specialize (Hba v Hv). lia.
 - lia.
Qed.
Lemma candidate_step__dp_candidates t w l e dp cnt i p q :
 2 <= p -> p-1 <= q -> q < i -> i <= Zlength t ->
 DPTablePrefix t w l dp p i -> IntervalTableDone t w l e cnt (-1) ->
 forall x, ExactSegmentsCandidate t w l e i p (q+1) x <->
 ExactSegmentsCandidate t w l e i p q x \/
 x = Znth (q*41+p-1) dp 0 + Znth (q*201+i-1) cnt 0.
Proof.
 intros Hp Hq Hqi Hi [Hdone Hrest] Hcnt.
 assert (Hd : ExactSegmentsValue t w l q (p-1) (Znth (q*41+p-1) dp 0)).
 { replace (q*41+p-1) with (q*41+(p-1)) by lia.
   apply (proj1 (Hdone q (p-1) ltac:(lia) ltac:(lia))). lia. }
 assert (Hc : IntervalCount t w l e q (i-1) (Znth (q*201+i-1) cnt 0)).
 { replace (q*201+i-1) with (q*201+(i-1)) by lia.
   apply Hcnt; lia. }
 intro x. unfold ExactSegmentsCandidate. split.
 - intros [[Hone Hbad] | [Htwo [r [Hr [v [c [Hv [Hic Heq]]]]]]]]; [lia|].
   destruct (Z_lt_ge_dec r q) as [Hlt|Hge].
   + left. right. split; [assumption|]. exists r. split; [lia|]. eauto 10.
   + right. assert (r=q) by lia. subst r.
     assert (v=Znth (q*41+p-1) dp 0) by (eapply exact_unique__dp_candidates; eauto).
     unfold IntervalCount in Hic,Hc. congruence.
 - intros [Hold | Heq].
   + destruct Hold as [[Hone Hbad] | [Htwo [r [Hr Hvals]]]]; [lia|].
     right. split; [assumption|]. exists r. split; [lia|assumption].
   + right. split; [assumption|]. exists q. split; [lia|].
     exists (Znth (q*41+p-1) dp 0), (Znth (q*201+i-1) cnt 0). auto.
Qed.
Lemma best_step__dp_candidates t w l e dp cnt i p q b :
 2 <= p -> p-1 <= q -> q < i -> i <= Zlength t ->
 DPTablePrefix t w l dp p i -> IntervalTableDone t w l e cnt (-1) ->
 DPBestPrefix t w l e i p q dp b ->
 DPBestPrefix t w l e i p (q+1) dp
 (Z.max b (Znth (q*41+p-1) dp 0 + Znth (q*201+i-1) cnt 0)).
Proof.
 intros Hp Hq Hqi Hi Hd Hc Hb. unfold DPBestPrefix in *.
 apply max_char__dp_candidates in Hb. destruct Hb as [Hb [Hbound Hatt]].
 apply max_char__dp_candidates.
 pose proof (candidate_step__dp_candidates t w l e dp cnt i p q Hp Hq Hqi Hi Hd Hc) as Hstep.
 set (a := Znth (q*41+p-1) dp 0 + Znth (q*201+i-1) cnt 0) in *.
 split; [pose proof (Z.le_max_l b a); lia|]. split.
 - intros x Hx. apply Hstep in Hx. destruct Hx as [Hx|Hx].
   + eapply Z.le_trans; [apply Hbound; exact Hx|apply Z.le_max_l].
   + subst x. apply Z.le_max_r.
 - destruct (Z_le_gt_dec a b) as [Hab|Hab].
   + rewrite Z.max_l by lia. destruct Hatt as [Hz|Hatt]; [auto|].
     right. apply Hstep. auto.
   + rewrite Z.max_r by lia. right. apply Hstep. auto.
Qed.
Lemma checked_match__earliest_minimum : forall text words lengths i w len,
  0 <= i -> 0 <= w < Zlength lengths ->
  len = Znth w lengths 0 -> 1 <= len -> i + len <= Zlength text ->
  w * 201 + len <= Zlength words ->
  PrefixMatchChecked text words lengths i w len ->
  WordMatches text words lengths i w.
Proof.
  intros text words lengths i w len Hi Hw He Hl Ht Hd Hc.
  unfold WordMatches. rewrite <- He. repeat split; try lia.
  assert (Htlen : Zlength (sublist i (i+len) text) = len)
    by (rewrite Zlength_sublist by lia; lia).
  assert (Hdlen : Zlength (sublist (w*201) (w*201+len) words) = len)
    by (rewrite Zlength_sublist by lia; lia).
  apply (list_eq_nth Z _ _ 0).
  - rewrite Zlength_correct in Htlen, Hdlen. lia.
  - intros n Hn.
    replace n with (Z.to_nat (Z.of_nat n)) by lia.
    change (Znth (Z.of_nat n) (sublist i (i+len) text) 0 =
            Znth (Z.of_nat n) (sublist (w*201) (w*201+len) words) 0).
    rewrite !Znth_sublist by (rewrite Zlength_correct in Htlen; lia).
    replace (Z.of_nat n+i) with (i+Z.of_nat n) by lia.
    replace (Z.of_nat n+w*201) with (w*201+Z.of_nat n) by lia.
    apply Hc. rewrite Zlength_correct in Htlen. lia.
Qed.
Lemma mismatch__earliest_minimum : forall text words lengths i w j,
  0 <= j < Znth w lengths 0 ->
  Znth (i+j) text 0 <> Znth (w*201+j) words 0 ->
  ~ WordMatches text words lengths i w.
Proof.
  intros text words lengths i w j Hj Hneq [Hi [Hw [Hl [Ht Heq]]]].
  apply Hneq.
  pose proof (f_equal (fun l => Znth j l 0) Heq) as H.
  cbn beta in H.
  rewrite !Znth_sublist in H by lia.
  replace (j+i) with (i+j) in H by lia.
  replace (j+w*201) with (w*201+j) in H by lia. exact H.
Qed.
Lemma scan_nonmatch__earliest_minimum : forall text words lengths ending i w current,
  EarliestEndScan text words lengths ending i w current ->
  ~ WordMatches text words lengths i w ->
  EarliestEndScan text words lengths ending i (w+1) current.
Proof.
  intros text words lengths ending i w current [Hp [He Hs]] Hno.
  split; [exact Hp|]. split; [exact He|].
  destruct Hs as [[Hsent Hnone]|[c [Hc [Hm [Hv Hmin]]]]].
  - left. split; [exact Hsent|]. intros x Hx Hm.
    destruct (Z.eq_dec x w); subst; [contradiction|].
    eapply (Hnone x); [lia|exact Hm].
  - right. exists c. split; [lia|]. split; [exact Hm|]. split; [exact Hv|].
    intros x Hx Hmatch. destruct (Z.eq_dec x w); subst.
    + contradiction.
    + apply (Hmin x); [lia|exact Hmatch].
Qed.
Lemma scan_keep_match__earliest_minimum : forall text words lengths ending i w current,
  EarliestEndScan text words lengths ending i w current ->
  WordMatches text words lengths i w ->
  current <= i + Znth w lengths 0 - 1 ->
  EarliestEndScan text words lengths ending i (w+1) current.
Proof.
  intros text words lengths ending i w current [Hp [He Hs]] Hmatch Hle.
  split; [exact Hp|]. split; [exact He|].
  destruct Hs as [[Hsent Hnone]|[c [Hc [Hm [Hv Hmin]]]]].
  - destruct Hmatch as [_ [_ [_ [Hfit _]]]]. lia.
  - right. exists c. split; [lia|]. split; [exact Hm|]. split; [exact Hv|].
    intros x Hx Hmx. destruct (Z.eq_dec x w); subst; [exact Hle|].
    apply (Hmin x); [lia|exact Hmx].
Qed.
Lemma last__earliest_minimum : forall (l:list Z) v,
  Znth (Zlength l) (l++[v]) 0 = v.
Proof.
  intros. rewrite app_Znth2 by lia. replace (Zlength l-Zlength l) with 0 by lia.
  reflexivity.
Qed.
Lemma scan_improve__earliest_minimum : forall text words lengths ending i w current,
  Zlength ending = i -> 0 <= w ->
  EarliestEndScan text words lengths (ending++[current]) i w current ->
  WordMatches text words lengths i w ->
  i + Znth w lengths 0 - 1 < current ->
  EarliestEndScan text words lengths (ending++[i+Znth w lengths 0-1])
    i (w+1) (i+Znth w lengths 0-1).
Proof.
  intros text words lengths ending i w current Hlen Hw [Hp [He Hs]] Hmatch Hlt.
  split.
  - intros s Hs0. specialize (Hp s Hs0).
    rewrite app_Znth1 in Hp by lia. rewrite app_Znth1 by lia. exact Hp.
  - split.
    + rewrite <- Hlen. apply last__earliest_minimum.
    + right. exists w. split; [lia|]. split; [exact Hmatch|].
      split; [reflexivity|]. intros x Hx Hmx.
      destruct (Z.eq_dec x w); subst; [lia|].
      destruct Hs as [[Hsent Hnone]|[c [Hc [Hm [Hv Hmin]]]]].
      * exfalso. eapply (Hnone x); [lia|exact Hmx].
      * specialize (Hmin x ltac:(lia) Hmx). lia.
Qed.
Lemma cells_improve__earliest_minimum : forall cells ending current value i,
  Zlength ending = i -> 0 <= i < Zlength cells ->
  MixedPrefixCells cells (ending++[current]) (i+1) ->
  MixedPrefixCells (replace_Znth i (Some value) cells) (ending++[value]) (i+1).
Proof.
  intros cells ending current value i Hl Hi Hcells x Hx.
  rewrite Zlength_replace_Znth in Hx.
  destruct (Z.eq_dec x i) as [->|Hne].
  - rewrite Znth_replace_Znth_Same by lia. split; [|lia].
    intros _. rewrite <- Hl. rewrite last__earliest_minimum. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (Hcells x Hx). destruct Hcells as [Ha Hb]. split; [|exact Hb].
    intros Hxi. rewrite app_Znth1 by lia.
    rewrite Ha by lia. rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma mixed_extend__earliest_setup : forall cells vals i v,
  Zlength vals = i -> 0 <= i < Zlength cells ->
  MixedPrefixCells cells vals i ->
  MixedPrefixCells (replace_Znth i (Some v) cells) (vals ++ [v]) (i+1).
Proof.
  intros cells vals i v Hlen Hi Hmix j Hj.
  rewrite Zlength_replace_Znth in Hj.
  split; intros Hpos.
  - destruct (Z.eq_dec i j) as [Heq|Hne].
    + subst j. rewrite Znth_replace_Znth_Same by lia.
      rewrite app_Znth2 by lia. rewrite Hlen.
      replace (i-i) with 0 by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      rewrite app_Znth1 by lia. apply (proj1 (Hmix j Hj)); lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply (proj2 (Hmix j Hj)); lia.
Qed.
Lemma scan_init__earliest_setup : forall text words lengths vals i n,
  Zlength vals = i -> 0 <= i -> Zlength text = n ->
  EarliestEndPrefix text words lengths vals i ->
  EarliestEndScan text words lengths (vals ++ [n]) i 0 n.
Proof.
  intros text words lengths vals i n Hlen Hi Htext Hpref.
  unfold EarliestEndScan. split.
  - unfold EarliestEndPrefix in *. intros j Hj.
    specialize (Hpref j Hj).
    rewrite app_Znth1 by lia. exact Hpref.
  - split.
    + rewrite app_Znth2 by lia. rewrite Hlen.
      replace (i-i) with 0 by lia. reflexivity.
    + left. split; [lia|]. intros; lia.
Qed.
Lemma scan_finish__earliest_exit : forall t w l e i v,
  EarliestEndScan t w l e i (Zlength l) v ->
  EarliestEndPrefix t w l e (i+1).
Proof.
  intros t w l e i v [Hp [He Hs]] j Hj.
  destruct (Z_lt_dec j i) as [Hlt|Hge].
  - apply Hp; lia.
  - assert (j=i) by lia. subst j. rewrite He.
    exact Hs.
Qed.
Lemma mixed_prefix_map__earliest_exit : forall cells vals n,
  0 <= n <= Zlength cells -> Zlength vals = n ->
  MixedPrefixCells cells vals n ->
  sublist 0 n cells = map (@Some Z) vals.
Proof.
  intros cells vals n Hb Hl Hp.
  apply (proj2 (list_eq_ext _ _ None)).
  split.
  - rewrite Zlength_sublist by lia. rewrite Zlength_map. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist0 by lia.
    rewrite (Znth_map (@Some Z) vals j 0 None) by lia.
    apply (proj1 (Hp j ltac:(lia))); lia.
Qed.
Lemma count_none__earliest_exit : forall cells,
  Forall (eq None) cells -> CountZeroInit cells 0 0.
Proof.
  intros cells H row col Hr Hc. split; [intros; lia|].
  intros _. unfold Znth.
  assert (Hnth : forall k, nth k cells None = None).
  { induction H as [|x xs Hx Hxs IH]; intros k; destruct k; simpl; auto. }
  apply Hnth.
Qed.
Lemma none_nth__dp_initialization (cells : list (option Z)) :
  Forall (eq None) cells -> forall i, Znth i cells None = None.
Proof.
  intro H. assert (Hn : forall n, nth n cells None = None).
  { induction H; intros [|n]; simpl; auto. }
  intro i. apply Hn.
Qed.
Lemma zero_step__dp_initialization cells i j :
  Zlength cells = 8241 -> 0 <= i < 201 -> 0 <= j < 41 ->
  DPZeroInit cells i j ->
  DPZeroInit (replace_Znth (i*41+j) (Some 0) cells) i (j+1).
Proof.
  intros Hlen Hi Hj Hinit. unfold DPZeroInit in *.
  intros row col Hr Hc. specialize (Hinit row col Hr Hc).
  destruct Hinit as [Hz Hnone]. split; intro Hfront.
  - destruct (Z.eq_dec (row*41+col) (i*41+j)) as [Heq|Hneq].
    + rewrite Heq. apply Znth_replace_Znth_Same. lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hz. destruct Hfront as [Hlt|[Heq Hlt]]; [auto|].
      right. split; [assumption|]. assert (col <> j) by nia. lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply Hnone. destruct Hfront as [Hgt|[Heq Hge]]; [auto|].
    right. split; [assumption|lia].
Qed.
Lemma unit_sum_bounds__numeric_safety (P : Z -> Prop) (F : Finite P) lo hi :
  lo <= hi -> (forall x, P x -> lo <= x < hi) ->
  0 <= @SumLib.Sum.sum Z P F (fun _ => 1) <= hi - lo.
Proof.
  intros Hrange Hsub.
  assert (Hfold : forall xs : list Z,
    fold_right (fun _ acc => 1 + acc) 0 xs = Z.of_nat (length xs)).
  { induction xs; [reflexivity |].
    cbn [fold_right length]. rewrite Nat2Z.inj_succ, IHxs. lia. }
  assert (Hlength : forall n start, length (Zrange_aux start n) = n).
  { induction n; intros; simpl; auto. }
  assert (Hincl : incl (@enum Z P F) (Zrange lo hi)).
  { intros x Hx. apply In_Zrange. apply Hsub. apply (proj2 (@enum_ok Z P F x)); auto. }
  pose proof (NoDup_incl_length (@enum_nodup Z P F) Hincl) as Hlen.
  unfold Zrange in Hlen. rewrite Hlength in Hlen.
  unfold SumLib.Sum.sum. rewrite Hfold. lia.
Qed.
Lemma interval_bounds__numeric_safety text words lengths ending low high value :
  0 <= low -> low <= high + 1 -> high < Zlength text ->
  IntervalCount text words lengths ending low high value ->
  0 <= value <= high + 1 - low.
Proof.
  intros Hlow Hrange Hhigh Hvalue. unfold IntervalCount in Hvalue. subst value.
  apply unit_sum_bounds__numeric_safety; [lia |].
  intros x Hx. exact (proj1 Hx).
Qed.
Lemma partition_score_bounds__numeric_safety text words lengths segments cuts value :
  PartitionScore text words lengths segments cuts value ->
  0 <= value <= Zlength text.
Proof.
  unfold PartitionScore. intros Hvalue. subst value.
  match goal with
  | |- 0 <= @SumLib.Sum.sum Z ?P ?F _ <= _ =>
    pose proof (unit_sum_bounds__numeric_safety P F 0 (Zlength text)
      (Zlength_nonneg text) ltac:(intros x Hx; exact (proj1 Hx))) as Hbound
  end.
  lia.
Qed.
Lemma value_bounds__numeric_safety text words lengths prefix segments value :
  ExactSegmentsValue text words lengths prefix segments value ->
  0 <= value <= Zlength text.
Proof.
  unfold ExactSegmentsValue, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset.
  intros [[ [scored [[Hmember Hmax] Heq]] Hnonneg] | [Hmax Heq]].
  - destruct Hmember as [Hpart Hscore].
    pose proof (partition_score_bounds__numeric_safety _ _ _ _ _ _ Hscore). lia.
  - pose proof (Zlength_nonneg text). lia.
Qed.
Lemma table_map__final_result (values : list Z) :
  TableCells (map (@Some Z) values) values.
Proof.
  unfold TableCells. intros index Hindex.
  rewrite Zlength_map in Hindex.
  apply Znth_map; exact Hindex.
Qed.
Lemma dp_map__final_result (values : list Z) n k :
  Zlength values = 201 * 41 ->
  0 <= n <= 200 -> 0 <= k <= 40 ->
  DPCells (map (@Some Z) values) values (n+1) (k+1).
Proof.
  intros Hlen Hn Hk. unfold DPCells. intros prefix segments Hp Hs.
  apply Znth_map. rewrite Hlen. nia.
Qed.
Lemma prefix_padding__final_result (values : list Z) n :
  Zlength values = n -> 0 <= n <= 200 ->
  MixedPrefixCells
    (map (@Some Z) values ++ repeat None (Z.to_nat (200-n))) values n.
Proof.
  intros Hlen Hn. unfold MixedPrefixCells. intros index Hindex. split.
  - intros Hi. rewrite app_Znth1 by (rewrite Zlength_map,Hlen; lia).
    apply Znth_map. lia.
  - intros Hi. rewrite app_Znth2 by (rewrite Zlength_map,Hlen; lia).
    apply Znth_repeat.
Qed.

(* Compatibility between native matrix rows and the existing mathematical
   scan and table predicates. The rows have one common physical width. *)
Lemma p1026_concat_length {A : Type} (rows : list (list A)) width :
  Forall (fun row => Zlength row = width) rows ->
  Zlength (concat rows) = Zlength rows * width.
Proof.
  intro Hshape. induction Hshape as [|row rows Hrow Hshape IH].
  - change (0 = 0 * width). lia.
  - change (Zlength (row ++ concat rows) = Zlength (row :: rows) * width).
    rewrite Zlength_app, Zlength_cons, Hrow, IH. ring.
Qed.

Lemma p1026_concat_nth {A : Type} (rows : list (list A)) width i j (d : A) :
  Forall (fun row => Zlength row = width) rows ->
  0 <= i < Zlength rows -> 0 <= j < width ->
  Znth (i * width + j) (concat rows) d =
  Znth j (Znth i rows nil) d.
Proof.
  intros Hshape. revert i j.
  induction Hshape as [|row rows Hrow Hshape IH]; intros i j Hi Hj.
  - change (0 <= i < 0) in Hi. lia.
  - rewrite Zlength_cons in Hi.
    change (Znth (i * width + j) (row ++ concat rows) d =
            Znth j (Znth i (row :: rows) nil) d).
    destruct (Z.eq_dec i 0) as [->|Hnonzero].
    + rewrite Znth0_cons.
      replace (0 * width + j) with j by ring.
      apply app_Znth1. lia.
    + rewrite app_Znth2 by nia. rewrite Hrow.
      rewrite Znth_cons by lia.
      replace (i * width + j - width) with ((i - 1) * width + j) by ring.
      apply IH; lia.
Qed.

Lemma p1026_concat_replace {A : Type}
    (rows : list (list A)) width i j value :
  Forall (fun row => Zlength row = width) rows ->
  0 <= i < Zlength rows -> 0 <= j < width ->
  concat (replace_Znth i (replace_Znth j value (Znth i rows nil)) rows) =
  replace_Znth (i * width + j) value (concat rows).
Proof.
  intros Hshape. revert i j.
  induction Hshape as [|row rows Hrow Hshape IH]; intros i j Hi Hj.
  - change (0 <= i < 0) in Hi. lia.
  - rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hnonzero].
    + rewrite Znth0_cons. simpl (concat (replace_Znth 0 _ _)).
      change (replace_Znth j value row ++ concat rows =
              replace_Znth (0 * width + j) value (row ++ concat rows)).
      replace (0 * width + j) with j by ring.
      symmetry. apply replace_Znth_app_l; lia.
    + rewrite Znth_cons by lia. rewrite replace_Znth_cons by lia.
      change (row ++ concat (replace_Znth (i - 1)
                 (replace_Znth j value (Znth (i - 1) rows nil)) rows) =
              replace_Znth (i * width + j) value (row ++ concat rows)).
      rewrite replace_Znth_app_r by nia.
      rewrite (replace_Znth_nothing (i * width + j) row value) by nia.
      rewrite Hrow, IH by lia.
      replace (i * width + j - width) with ((i - 1) * width + j) by ring.
      reflexivity.
Qed.

Lemma p1026_Forall_concat {A : Type} (P : A -> Prop) (rows : list (list A)) :
  Forall (Forall P) rows -> Forall P (concat rows).
Proof.
  intro H. induction H as [|row rows Hrow Hrows IH]; simpl.
  - constructor.
  - apply Forall_app. split; assumption.
Qed.


Lemma p1026_concat_injective {A : Type}
    (left right : list (list A)) width :
  Zlength left = Zlength right ->
  Forall (fun row => Zlength row = width) left ->
  Forall (fun row => Zlength row = width) right ->
  concat left = concat right -> left = right.
Proof.
  intros Hcount Hleft. revert right Hcount.
  induction Hleft as [|row left Hrow Hleft IH];
    intros [|other right] Hcount Hright Hconcat.
  - reflexivity.
  - change (0 = Zlength (other :: right)) in Hcount.
    rewrite Zlength_cons in Hcount. pose proof (Zlength_nonneg right). lia.
  - change (Zlength (row :: left) = 0) in Hcount.
    rewrite Zlength_cons in Hcount. pose proof (Zlength_nonneg left). lia.
  - pose proof (Forall_inv Hright) as Hother.
    pose proof (Forall_inv_tail Hright) as Htail.
    change (row ++ concat left = other ++ concat right) in Hconcat.
    assert (Hwidth : length row = length other).
    { cbn beta in Hrow, Hother. rewrite Zlength_correct in Hrow, Hother. lia. }
    assert (Hheads : row = other).
    { pose proof (f_equal (firstn (length row)) Hconcat) as Hfirst.
      rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Hfirst.
      rewrite Hwidth, firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Hfirst.
      exact Hfirst. }
    subst other. apply app_inv_head in Hconcat.
    rewrite !Zlength_cons in Hcount.
    f_equal. apply IH; auto; lia.
Qed.

From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Local Open Scope sac.

(* A matrix's spatial predicate records the width of each physical row.
   Expose that fact once for the pure compatibility lemmas above. *)
Lemma p1026_store_array_rows_width {A : Type}
    (store_row : Z -> list A -> Assertion) width
    (Hwidth : forall i row, store_row i row |-- “ Zlength row = width ”)
    (rows : list (list A)) :
  forall lo hi,
    indexed_seg store_row lo hi rows
    |-- “ Forall (fun row => Zlength row = width) rows ”.
Proof.
  induction rows as [|row rows IH]; intros lo hi; simpl.
  - apply dump_spatial_left. constructor.
  - prop_apply (Hwidth lo row).
    Intros_p Hhead.
    prop_apply (IH (lo + 1) hi).
    Intros_p Htail.
    apply dump_spatial_left. constructor; assumption.
Qed.

Lemma p1026_full_row_width p n width rows :
  IntArray2.full p n width rows
  |-- “ Forall (fun row => Zlength row = width) rows ”.
Proof.
  unfold IntArray2.full, indexed_full.
  apply p1026_store_array_rows_width.
  intros i row. unfold IntArray2.row_at.
  apply IntArray.full_Zlength.
Qed.

Lemma p1026_mixed_row_width p n width rows :
  IntArray2.mixed_full p n width rows
  |-- “ Forall (fun row => Zlength row = width) rows ”.
Proof.
  unfold IntArray2.mixed_full, indexed_full.
  apply p1026_store_array_rows_width.
  intros i row. unfold IntArray2.mixed_row_at.
  apply IntArray.mixed_full_Zlength.
Qed.


Lemma matrix_shape_before_write__count_initialization {A : Type}
    (rows : list (list A)) (default : list A) i j (v : A) width :
  0 <= i < Zlength rows ->
  Forall (fun row => Zlength row = width)
    (replace_Znth i (replace_Znth j v (Znth i rows default)) rows) ->
  Forall (fun row => Zlength row = width) rows.
Proof.
  intros Hi Hupdated.
  assert (Hnth : forall k, 0 <= k < Zlength rows ->
    Zlength (Znth k rows default) = width).
  { intros k Hk.
    pose proof (Forall_Znth_Zlength _ _ default k Hupdated
      ltac:(rewrite Zlength_replace_Znth; exact Hk)) as Hupdated_k.
    destruct (Z.eq_dec i k) as [<- | Hneq].
    - rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hupdated_k by exact Hi.
      exact Hupdated_k.
    - rewrite Znth_replace_Znth_Diff in Hupdated_k by assumption.
      exact Hupdated_k. }
  apply Forall_forall. intros row Hin.
  apply In_nth with (d := default) in Hin.
  destruct Hin as [k [Hk Heq]].
  rewrite <- Heq.
  specialize (Hnth (Z.of_nat k)).
  unfold Znth in Hnth. rewrite Nat2Z.id in Hnth.
  apply Hnth. rewrite Zlength_correct. lia.
Qed.
Lemma repeat_rows_concat__count_initialization {A : Type}
    (v : A) (rows columns : nat) :
  concat (repeat (repeat v columns) rows) = repeat v (rows * columns).
Proof.
  induction rows as [|rows IH].
  - reflexivity.
  - change (repeat v columns ++ concat (repeat (repeat v columns) rows) =
      repeat v (columns + rows * columns)).
    rewrite IH, repeat_app. reflexivity.
Qed.
