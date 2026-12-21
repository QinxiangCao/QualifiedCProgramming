Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.ZArith.Zquot.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1966 Require Import p1966_c_program p1966_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1966.p1966_lib.
Local Open Scope sac.


(* Fast path for generated conjunctions. Leaf solver is supplied by the proof.
   No normalization or unbounded search; use ordinary tactics for other shapes. *)
Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?A && ?B => apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | _ => solve [cancel | entailer! | apply derivable1_andp_elim2 | apply derivable1_andp_elim1]
  end.

(* Bound exploratory solvers locally; timeout leaves the obligation unproved. *)
Ltac qcp_try_arith := first [assumption | reflexivity | timeout 2 lia | timeout 3 nia].

Lemma midpoint_bounds :
  forall begin finish count : Z,
    finish - begin > 1 ->
    1 <= count ->
    count <= 100000 ->
    0 <= begin ->
    begin <= finish ->
    finish <= count ->
    -2147483648 <= begin + (finish - begin) ÷ 2 /\ begin + (finish - begin) ÷ 2 <= 2147483647.
Proof.
  intros begin finish count Hgap Hcount_pos Hcount_max Hbegin_nonneg Hbegin_le Hfinish_le.
  assert (Hdiff_nonneg : 0 <= finish - begin) by lia.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hquot_nonneg : 0 <= (finish - begin) / 2) by (apply Z.div_pos; lia).
  assert (Hquot_le : (finish - begin) / 2 <= finish - begin) by (apply Z.div_le_upper_bound; lia).
  split; lia.
Qed.

Lemma middle_split_bounds :
  forall begin finish count : Z,
    finish - begin > 1 ->
    0 <= begin -> begin <= finish -> finish <= count ->
    begin <= begin + (finish - begin) ÷ 2 /\
    begin + (finish - begin) ÷ 2 <= count.
Proof.
  intros begin finish count gap begin_nonneg begin_finish finish_count.
  assert (diff_nonneg : 0 <= finish - begin) by lia.
  rewrite Z.quot_div_nonneg by lia.
  assert (quot_nonneg : 0 <= (finish - begin) / 2) by (apply Z.div_pos; lia).
  assert (quot_le : (finish - begin) / 2 <= finish - begin) by (apply Z.div_le_upper_bound; lia).
  split; lia.
Qed.

Lemma middle_finish_bounds :
  forall begin finish : Z,
    finish - begin > 1 ->
    0 <= begin -> begin <= finish ->
    0 <= begin + (finish - begin) ÷ 2 /\
    begin + (finish - begin) ÷ 2 <= finish.
Proof.
  intros begin finish gap begin_nonneg begin_finish.
  assert (diff_nonneg : 0 <= finish - begin) by lia.
  rewrite Z.quot_div_nonneg by lia.
  assert (quot_nonneg : 0 <= (finish - begin) / 2) by (apply Z.div_pos; lia).
  assert (quot_le : (finish - begin) / 2 <= finish - begin) by (apply Z.div_le_upper_bound; lia).
  split; lia.
Qed.

Lemma sublist_eq_by_Znth {A : Type} (default : A) (xs ys : list A) (lo hi : Z) :
  Zlength xs = Zlength ys ->
  0 <= lo -> lo <= hi -> hi <= Zlength xs ->
  (forall i, lo <= i < hi -> Znth i xs default = Znth i ys default) ->
  sublist lo hi xs = sublist lo hi ys.
Proof.
  intros length_eq lo_nonneg lo_le hi_le pointwise.
  assert (xs_bounds : 0 <= lo <= hi /\ hi <= Zlength xs) by lia.
  assert (ys_bounds : 0 <= lo <= hi /\ hi <= Zlength ys) by lia.
  pose proof (Zlength_sublist lo hi xs xs_bounds) as xs_length.
  pose proof (Zlength_sublist lo hi ys ys_bounds) as ys_length.
  apply (proj2 (list_eq_ext (sublist lo hi xs) (sublist lo hi ys) default)).
  split; [lia |].
  intros index index_range.
  assert (slice_range : 0 <= index < hi - lo) by lia.
  rewrite (Znth_sublist default lo index hi xs lo_nonneg slice_range).
  rewrite (Znth_sublist default lo index hi ys lo_nonneg slice_range).
  apply pointwise; lia.
Qed.

Lemma SortedSlice_eq_slice :
  forall keys xs ys lo hi,
    Zlength xs = Zlength ys ->
    0 <= lo -> lo <= hi -> hi <= Zlength xs ->
    (forall i, lo <= i < hi -> Znth i xs 0 = Znth i ys 0) ->
    SortedSlice keys xs lo hi -> SortedSlice keys ys lo hi.
Proof.
  intros keys xs ys lo hi length_eq lo_nonneg lo_le hi_le pointwise sorted.
  unfold SortedSlice in *.
  intros earlier later earlier_later later_bound.
  assert (earlier_eq := pointwise earlier ltac:(lia)).
  assert (later_eq := pointwise later ltac:(lia)).
  rewrite <- earlier_eq, <- later_eq.
  apply sorted; lia.
Qed.

Lemma SliceInversions_eq_slice :
  forall keys xs ys lo hi,
    Zlength xs = Zlength ys ->
    0 <= lo -> lo <= hi -> hi <= Zlength xs ->
    (forall i, lo <= i < hi -> Znth i xs 0 = Znth i ys 0) ->
    SliceInversions keys xs lo hi = SliceInversions keys ys lo hi.
Proof.
  intros keys xs ys lo hi length_eq lo_nonneg lo_le hi_le pointwise.
  unfold SliceInversions.
  rewrite (sublist_eq_by_Znth 0 xs ys lo hi length_eq lo_nonneg lo_le hi_le pointwise).
  reflexivity.
Qed.

Lemma sort_results_to_sorted_halves :
  forall keys original interim current begin middle finish count,
    Zlength original = count -> Zlength interim = count -> Zlength current = count ->
    0 <= begin -> begin <= middle -> middle <= finish -> finish <= count ->
    SortResult keys original interim begin middle ->
    SortResult keys interim current middle finish ->
    SortedHalves keys original current begin middle finish.
Proof.
  intros keys original interim current begin middle finish count
    original_length interim_length current_length begin_nonneg begin_middle middle_finish finish_count
    left_result right_result.
  unfold SortResult in left_result, right_result.
  destruct left_result as [left_sorted [left_perm left_outside]].
  destruct right_result as [right_sorted [right_perm right_outside]].
  unfold OutsideUnchanged in left_outside, right_outside.
  unfold SortedHalves; repeat split.
  - unfold SortedSlice in *.
    intros earlier later earlier_later later_middle.
    assert (earlier_current_interim : Znth earlier current 0 = Znth earlier interim 0)
      by (apply right_outside; [lia | left; lia]).
    assert (later_current_interim : Znth later current 0 = Znth later interim 0)
      by (apply right_outside; [lia | left; lia]).
    rewrite earlier_current_interim, later_current_interim.
    apply left_sorted; lia.
  - exact right_sorted.
  - unfold SlicePermutation in *.
    assert (interim_current_slice : sublist begin middle interim = sublist begin middle current).
    { apply sublist_eq_by_Znth with (default := 0); try lia.
      intros position position_range.
      symmetry; apply right_outside; [lia | left; lia]. }
    rewrite interim_current_slice in left_perm.
    exact left_perm.
  - unfold SlicePermutation in *.
    assert (interim_original_slice : sublist middle finish interim = sublist middle finish original).
    { apply sublist_eq_by_Znth with (default := 0); try lia.
      intros position position_range.
      apply left_outside; [lia | right; lia]. }
    rewrite interim_original_slice in right_perm.
    exact right_perm.
  - unfold OutsideUnchanged in *.
    intros position position_valid position_outside.
    destruct position_outside as [position_before | position_after].
    + assert (current_interim : Znth position current 0 = Znth position interim 0)
        by (apply right_outside; [lia | left; lia]).
      assert (interim_original : Znth position interim 0 = Znth position original 0)
        by (apply left_outside; [lia | left; lia]).
      lia.
    + assert (current_interim : Znth position current 0 = Znth position interim 0)
        by (apply right_outside; [lia | right; lia]).
      assert (interim_original : Znth position interim 0 = Znth position original 0)
        by (apply left_outside; [lia | right; lia]).
      lia.
Qed.

Lemma CrossPrefix_right_empty :
  forall keys order begin middle,
    CrossPrefix keys order begin middle middle = 0.
Proof.
  intros keys order begin middle.
  unfold CrossPrefix.
  replace (middle - middle) with 0 by lia.
  simpl.
  induction (map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))) as [|value values induction_step].
  - reflexivity.
  - simpl; rewrite induction_step; reflexivity.
Qed.

Lemma merge_prefix_initial :
  forall keys order scratch begin middle finish,
    0 <= begin -> begin <= middle -> middle <= finish ->
    MergePrefix keys order scratch begin middle finish begin middle begin.
Proof.
  intros keys order scratch begin middle finish begin_nonneg begin_middle middle_finish.
  unfold MergePrefix; split; [lia |]; split.
  - unfold SortedSlice; intros; lia.
  - split.
    + rewrite (Zsublist_nil order begin begin) by lia.
    rewrite (Zsublist_nil order middle middle) by lia.
    rewrite (Zsublist_nil scratch begin begin) by lia.
    simpl; apply Permutation_refl.
    + intros position pending position_range pending_range; lia.
Qed.

Lemma midpoint_strict :
  forall begin finish,
    finish - begin > 1 ->
    begin < begin + (finish - begin) ÷ 2 /\ begin + (finish - begin) ÷ 2 < finish.
Proof.
  intros begin finish gap.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z_div_mod_eq_full (finish - begin) 2) as decomposition.
  pose proof (Z.mod_pos_bound (finish - begin) 2) as remainder; lia.
Qed.

Lemma InversionCount_nonneg :
  forall values : list Z, 0 <= InversionCount values.
Proof.
  induction values as [|value values induction_step]; simpl; lia.
Qed.

Lemma SliceInversions_nonneg :
  forall keys order : list Z, forall begin finish : Z,
    0 <= SliceInversions keys order begin finish.
Proof.
  intros keys order begin finish.
  unfold SliceInversions, KeySequence.
  apply InversionCount_nonneg.
Qed.

Lemma IndexValues_at :
  forall order count position,
    IndexValues order count ->
    Zlength order = count ->
    0 <= position -> position < count ->
    0 <= Znth position order 0 < count.
Proof.
  unfold IndexValues; intros order count position values length_eq position_nonneg position_lt.
  apply values; lia.
Qed.

Lemma IndexValues_height :
  forall order count,
    count <= 100000 -> IndexValues order count -> HeightValues order.
Proof.
  intros order count count_bound index_values.
  unfold HeightValues; intros position position_range.
  unfold IndexValues in index_values.
  specialize (index_values position position_range).
  split; lia.
Qed.

Lemma IndexValues_replace_Znth :
  forall order count position value,
    IndexValues order count ->
    Zlength order = count ->
    0 <= position < count ->
    0 <= value < count ->
    IndexValues (replace_Znth position value order) count.
Proof.
  unfold IndexValues.
  intros order count position value values length_eq position_range value_range.
  intros other other_range.
  destruct (Z.eq_dec other position) as [same | different].
  - subst other. rewrite (Znth_replace_Znth_Same 0 order position value) by lia; exact value_range.
  - rewrite Zlength_replace_Znth in other_range.
    assert (other_in_order : 0 <= other < Zlength order) by lia.
    assert (position_in_order : 0 <= position < Zlength order) by lia.
    pose proof (Znth_replace_Znth_Diff 0 order position other value position_in_order other_in_order ltac:(lia)) as unchanged.
    rewrite unchanged.
    apply values; lia.
Qed.

Lemma Zlength_replace_Znth_value :
  forall (order : list Z) (count position value : Z),
    Zlength order = count ->
    Zlength (replace_Znth position value order) = count.
Proof.
  intros order count position value length_eq.
  rewrite Zlength_replace_Znth; exact length_eq.
Qed.

Lemma sublist_replace_Znth_after :
  forall (xs : list Z) (position value lo hi : Z),
    0 <= lo -> lo <= hi -> hi <= position -> position < Zlength xs ->
    sublist lo hi (replace_Znth position value xs) = sublist lo hi xs.
Proof.
  intros xs position value lo hi lo_nonneg lo_hi hi_position position_length.
  apply sublist_eq_by_Znth with (default := 0).
  - rewrite Zlength_replace_Znth; lia.
  - lia.
  - lia.
  - rewrite Zlength_replace_Znth; lia.
  - intros index index_range.
    apply (Znth_replace_Znth_Diff 0 xs position index value); lia.
Qed.

Lemma sublist_snoc :
  forall (xs : list Z) (lo hi : Z),
    0 <= lo -> lo <= hi -> hi < Zlength xs ->
    sublist lo (hi + 1) xs = sublist lo hi xs ++ Znth hi xs 0 :: nil.
Proof.
  intros xs lo hi lo_nonneg lo_hi hi_length.
  assert (old_length : Zlength (sublist lo hi xs) = hi - lo)
    by (apply Zlength_sublist; lia).
  assert (new_length : Zlength (sublist lo (hi + 1) xs) = hi + 1 - lo)
    by (apply Zlength_sublist; lia).
  apply (proj2 (list_eq_ext
    (sublist lo (hi + 1) xs)
    (sublist lo hi xs ++ Znth hi xs 0 :: nil) 0)).
  split.
  - rewrite Zlength_app, old_length, new_length, Zlength_cons, Zlength_nil; lia.
  - intros index index_range.
    rewrite new_length in index_range.
    destruct (Z.lt_trichotomy index (hi - lo)) as [before | [at_end | after]].
    + rewrite (app_Znth1 0 (sublist lo hi xs) (Znth hi xs 0 :: nil) index) by (rewrite old_length; lia).
      repeat rewrite Znth_sublist by lia.
      reflexivity.
    + replace index with (hi - lo) by lia.
      rewrite (app_Znth2 0 (sublist lo hi xs) (Znth hi xs 0 :: nil) (hi - lo)) by (rewrite old_length; lia).
      rewrite old_length.
      replace (hi - lo - (hi - lo)) with 0 by lia.
      rewrite Znth0_cons.
      rewrite Znth_sublist by lia.
      replace ((hi - lo) + lo) with hi by lia.
      reflexivity.
    + lia.
Qed.

Lemma sublist_replace_Znth_at_output_append :
  forall (xs : list Z) (lo hi value : Z),
    0 <= lo -> lo <= hi -> hi < Zlength xs ->
    sublist lo (hi + 1) (replace_Znth hi value xs) =
      sublist lo hi xs ++ value :: nil.
Proof.
  intros xs lo hi value lo_nonneg lo_hi hi_length.
  assert (old_length : Zlength (sublist lo hi xs) = hi - lo)
    by (apply Zlength_sublist; lia).
  assert (replaced_length : Zlength (replace_Znth hi value xs) = Zlength xs)
    by apply Zlength_replace_Znth.
  assert (new_length : Zlength (sublist lo (hi + 1) (replace_Znth hi value xs)) = hi + 1 - lo)
    by (apply Zlength_sublist; rewrite replaced_length; lia).
  apply (proj2 (list_eq_ext
    (sublist lo (hi + 1) (replace_Znth hi value xs))
    (sublist lo hi xs ++ value :: nil) 0)).
  split.
  - rewrite Zlength_app, old_length, new_length, Zlength_cons, Zlength_nil; lia.
  - intros index index_range.
    rewrite new_length in index_range.
    destruct (Z.lt_trichotomy index (hi - lo)) as [before | [at_end | after]].
    + rewrite (app_Znth1 0 (sublist lo hi xs) (value :: nil) index) by (rewrite old_length; lia).
      rewrite (Znth_sublist 0 lo index (hi + 1) (replace_Znth hi value xs) lo_nonneg) by lia.
      rewrite (Znth_sublist 0 lo index hi xs lo_nonneg) by lia.
      rewrite (Znth_replace_Znth_Diff 0 xs hi (index + lo) value) by lia.
      reflexivity.
    + replace index with (hi - lo) by lia.
      rewrite (app_Znth2 0 (sublist lo hi xs) (value :: nil) (hi - lo)) by (rewrite old_length; lia).
      rewrite old_length.
      replace (hi - lo - (hi - lo)) with 0 by lia.
      rewrite Znth0_cons.
      rewrite (Znth_sublist 0 lo (hi - lo) (hi + 1) (replace_Znth hi value xs) lo_nonneg) by lia.
      replace ((hi - lo) + lo) with hi by lia.
      rewrite (Znth_replace_Znth_Same 0 xs hi value) by lia.
      reflexivity.
    + lia.
Qed.


Lemma map_Z_seq_succ :
  forall start length : Z,
    0 <= start -> 0 <= length ->
    map Z.of_nat (seq (Z.to_nat start) (Z.to_nat (length + 1))) =
      map Z.of_nat (seq (Z.to_nat start) (Z.to_nat length)) ++ start + length :: nil.
Proof.
  intros start length start_nonneg length_nonneg.
  assert (succ_length : Z.to_nat (length + 1) = (Z.to_nat length + Z.to_nat 1)%nat)
    by (apply Z2Nat.inj_add; lia).
  rewrite succ_length.
  change (Z.to_nat 1) with 1%nat.
  rewrite seq_app, map_app.
  assert (start_length : (Z.to_nat start + Z.to_nat length)%nat = Z.to_nat (start + length))
    by (symmetry; apply Z2Nat.inj_add; lia).
  rewrite start_length.
  simpl.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma MergePrefix_take_right_left_done :
  forall keys original order scratch begin middle finish left right output,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength order -> finish <= Zlength scratch ->
    begin <= left -> left <= middle -> middle <= right -> right <= finish ->
    begin <= output -> output < finish ->
    output = left + right - middle -> left >= middle -> right < finish ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish left right output ->
    MergePrefix keys order (replace_Znth output (Znth right order 0) scratch)
      begin middle finish left (right + 1) (output + 1).
Proof.
  intros keys original order scratch begin middle finish left right output
    begin_nonneg begin_middle middle_finish finish_order finish_scratch begin_left left_middle middle_right
    right_finish begin_output output_lt output_eq left_done right_lt sorted_halves merge.
  assert (left_eq : left = middle) by lia.
  subst left.
  assert (output_right : output = right) by lia.
  unfold SortedHalves in sorted_halves.
  destruct sorted_halves as [_ [right_sorted _]].
  unfold SortedSlice in right_sorted.
  unfold MergePrefix in merge.
  destruct merge as [_ [output_sorted [output_perm pending]]].
  unfold SortedSlice in output_sorted.
  unfold SlicePermutation in output_perm.
  unfold MergePrefix.
  split; [lia |].
  split.
  - unfold SortedSlice.
    intros earlier later earlier_later later_bound.
    destruct (Z.lt_trichotomy later output) as [later_lt | [later_eq | later_gt]].
    + rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth right order 0)) by lia.
      rewrite (Znth_replace_Znth_Diff 0 scratch output later (Znth right order 0)) by lia.
      exact (output_sorted earlier later ltac:(lia) ltac:(lia)).
    + subst later.
      rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth right order 0)) by lia.
      rewrite (Znth_replace_Znth_Same 0 scratch output (Znth right order 0)) by lia.
      assert (pending_case : middle <= right < middle \/ right <= right < finish) by (right; lia).
      exact (pending earlier right ltac:(lia) pending_case).
    + lia.
  - split.
    + unfold SlicePermutation.
    rewrite (sublist_replace_Znth_at_output_append scratch begin output (Znth right order 0)) by lia.
    rewrite (sublist_snoc order middle right) by lia.
    rewrite app_assoc.
    apply Permutation_app_tail.
    exact output_perm.
    + intros position point position_range point_range.
      destruct (Z.lt_trichotomy position output) as [position_lt | [position_eq | position_gt]].
      * rewrite (Znth_replace_Znth_Diff 0 scratch output position (Znth right order 0)) by lia.
        destruct point_range as [point_left | point_right].
        -- lia.
        -- assert (pending_case : middle <= point < middle \/ right <= point < finish) by (right; lia).
           exact (pending position point ltac:(lia) pending_case).
      * subst position.
        rewrite (Znth_replace_Znth_Same 0 scratch output (Znth right order 0)) by lia.
        destruct point_range as [point_left | point_right].
        -- lia.
        -- exact (right_sorted right point ltac:(lia) ltac:(lia)).
      * lia.
Qed.

Lemma proof_of_sort_count_safety_wit_4 : sort_count_safety_wit_4.
Proof.
  unfold sort_count_safety_wit_4.
  left.
  intros.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    pose proof (midpoint_bounds begin finish count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6) as Hmid.
    lia.
  - apply dump_spatial_left.
    pose proof (midpoint_bounds begin finish count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6) as Hmid.
    lia.
Qed.

Lemma proof_of_sort_count_entail_wit_1 : sort_count_entail_wit_1.
Proof.
  unfold sort_count_entail_wit_1.
  right.
  intros.
  assert (mid_strict := midpoint_strict begin finish PreH17).
  assert (mid_bounds := midpoint_bounds begin finish count PreH17 PreH18 PreH19 PreH20 PreH21 PreH22).
  assert (left_slice_eq : forall i, begin <= i < begin + (finish - begin) ÷ 2 ->
      Znth i order_values 0 = Znth i order_values_2 0).
  { destruct PreH5 as [_ [_ outside_right]]; unfold OutsideUnchanged in outside_right.
    intros i range.
    symmetry; apply outside_right; [lia | left; lia]. }
  assert (right_slice_eq : forall i, begin + (finish - begin) ÷ 2 <= i < finish ->
      Znth i order_values 0 = Znth i original_order 0).
  { destruct PreH13 as [_ [_ outside_left]]; unfold OutsideUnchanged in outside_left.
    intros i range.
    apply outside_left; [lia | right; lia]. }
  assert (sorted_halves : SortedHalves key_values original_order order_values_2 begin
      (begin + (finish - begin) ÷ 2) finish).
  { apply sort_results_to_sorted_halves with (interim := order_values) (count := count);
      try assumption; try lia. }
  assert (right_inversions : SliceInversions key_values order_values
      (begin + (finish - begin) ÷ 2) finish =
      SliceInversions key_values original_order
      (begin + (finish - begin) ÷ 2) finish).
  { apply SliceInversions_eq_slice; try lia; intros i range; apply right_slice_eq; lia. }
  assert (cross_zero : CrossPrefix key_values order_values_2 begin
      (begin + (finish - begin) ÷ 2) (begin + (finish - begin) ÷ 2) = 0)
    by apply CrossPrefix_right_empty.
  assert (merge_initial : MergePrefix key_values order_values_2 scratch_values_2 begin
      (begin + (finish - begin) ÷ 2) finish begin
      (begin + (finish - begin) ÷ 2) begin)
    by (apply merge_prefix_initial; lia).
  qcp_fast_parts ltac:(first
    [ assumption
    | destruct mid_strict; lia
    | rewrite Zquot.Zrem_Zmod_pos by lia; apply Z.mod_pos_bound; lia
    | rewrite PreH16, PreH8, right_inversions, cross_zero;
      assert (left_inv_nonneg : 0 <= SliceInversions key_values original_order begin
          (begin + (finish - begin) ÷ 2)) by apply SliceInversions_nonneg;
      assert (right_inv_nonneg : 0 <= SliceInversions key_values original_order
          (begin + (finish - begin) ÷ 2) finish) by apply SliceInversions_nonneg;
      assert (left_rem_nonneg : 0 <= SliceInversions key_values original_order begin
          (begin + (finish - begin) ÷ 2) % 99999997) by lia;
      assert (right_rem_nonneg : 0 <= SliceInversions key_values original_order
          (begin + (finish - begin) ÷ 2) finish % 99999997)
        by (rewrite <- right_inversions; lia);
      repeat rewrite Zquot.Zrem_Zmod_pos by (first [assumption | apply SliceInversions_nonneg | lia]);
      rewrite <- Zplus_mod; rewrite Z.add_0_r; reflexivity
    | qcp_try_arith ]).
Qed.

Lemma proof_of_sort_count_entail_wit_2 : sort_count_entail_wit_2.
Proof.
  unfold sort_count_entail_wit_2.
  right.
  intros.
  qcp_fast_parts ltac:(first
    [ exact (proj1 (IndexValues_at order_values count right PreH14 PreH12 ltac:(lia) ltac:(lia)))
    | exact (proj2 (IndexValues_at order_values count right PreH14 PreH12 ltac:(lia) ltac:(lia)))
    | exact (proj1 (IndexValues_at order_values count left PreH14 PreH12 ltac:(lia) ltac:(lia)))
    | exact (proj2 (IndexValues_at order_values count left PreH14 PreH12 ltac:(lia) ltac:(lia))) ]).
Qed.

Lemma In_position {A : Type} (default : A) :
  forall xs value, In value xs -> exists position, 0 <= position < Zlength xs /\ Znth position xs default = value.
Proof.
  intros xs value in_xs.
  induction xs as [|head tail IH].
  - contradiction.
  - destruct in_xs as [head_eq | tail_in].
    + subst value.
      pose proof (Zlength_nonneg tail) as tail_len_nonneg.
      exists 0.
      rewrite Zlength_cons; unfold Z.succ.
      split; [lia | apply Znth0_cons].
    + destruct (IH tail_in) as [tail_position [tail_range tail_value]].
      exists (tail_position + 1).
      rewrite Zlength_cons; unfold Z.succ.
      rewrite (Znth_cons default (tail_position + 1) head tail) by lia.
      replace (tail_position + 1 - 1) with tail_position by lia.
      split; [lia | exact tail_value].
Qed.

Lemma Znth_position_In {A : Type} (default : A) :
  forall xs index, 0 <= index < Zlength xs -> In (Znth index xs default) xs.
Proof.
  intros xs.
  induction xs as [|head tail IH].
  - intros index index_range.
    rewrite Zlength_nil in index_range; lia.
  - intros index index_range.
    rewrite Zlength_cons in index_range; unfold Z.succ in index_range.
    destruct (Z.lt_trichotomy index 0) as [negative | [zero | positive]].
    + lia.
    + subst index.
      rewrite Znth0_cons.
      left; reflexivity.
    + right.
      rewrite (Znth_cons default index head tail) by lia.
      apply IH; lia.
Qed.

Lemma Znth_in_sublist {A : Type} (default : A) :
  forall xs lo hi index,
    0 <= lo -> lo <= hi -> hi <= Zlength xs ->
    lo <= index < hi ->
    In (Znth index xs default) (sublist lo hi xs).
Proof.
  intros xs lo hi index lo_nonneg lo_hi hi_le index_range.
  assert (slice_length : Zlength (sublist lo hi xs) = hi - lo) by (apply Zlength_sublist; lia).
  pose proof (Znth_position_In default (sublist lo hi xs) (index - lo) ltac:(lia)) as in_slice.
  rewrite (Znth_sublist default lo (index - lo) hi xs lo_nonneg) in in_slice by lia.
  replace (index - lo + lo) with index in in_slice by lia.
  exact in_slice.
Qed.

Lemma In_sublist_bounds {A : Type} (default : A) :
  forall xs lo hi value,
    0 <= lo -> lo <= hi -> hi <= Zlength xs ->
    In value (sublist lo hi xs) -> exists position, lo <= position < hi /\ Znth position xs default = value.
Proof.
  intros xs lo hi value lo_nonneg lo_hi hi_le in_slice.
  destruct (In_position default (sublist lo hi xs) value in_slice) as [index [index_range index_value]].
  assert (slice_length : Zlength (sublist lo hi xs) = hi - lo) by (apply Zlength_sublist; lia).
  exists (lo + index).
  split; [rewrite Zlength_sublist in index_range by lia; lia |].
  rewrite <- index_value.
  replace (lo + index) with (index + lo) by lia.
  symmetry.
  apply (Znth_sublist default lo index hi xs lo_nonneg); lia.
Qed.

Lemma In_map_seq_Z_bounds :
  forall start length index : Z,
    0 <= start -> 0 <= length ->
    In index (map Z.of_nat (seq (Z.to_nat start) (Z.to_nat length))) ->
    start <= index < start + length.
Proof.
  intros start length index start_nonneg length_nonneg in_sequence.
  destruct (proj1 (in_map_iff Z.of_nat (seq (Z.to_nat start) (Z.to_nat length)) index) in_sequence)
    as [nat_index [nat_eq nat_in]].
  subst index.
  apply in_seq in nat_in.
  destruct nat_in as [nat_lower nat_upper].
  assert (of_nat_nonneg : 0 <= Z.of_nat nat_index).
  { induction nat_index as [|predecessor IH]; simpl; lia. }
  assert (sum_to_nat : Z.to_nat (start + length) = (Z.to_nat start + Z.to_nat length)%nat)
    by (apply Z2Nat.inj_add; lia).
  split.
  - apply (proj2 (Z2Nat.inj_le start (Z.of_nat nat_index) start_nonneg of_nat_nonneg)).
    rewrite Nat2Z.id.
    exact nat_lower.
  - apply (proj2 (Z2Nat.inj_lt (Z.of_nat nat_index) (start + length) of_nat_nonneg ltac:(lia))).
    rewrite Nat2Z.id.
    rewrite sum_to_nat.
    exact nat_upper.
Qed.

Lemma CrossPrefix_right_step :
  forall keys order begin middle right,
    0 <= middle -> middle <= right ->
    CrossPrefix keys order begin middle (right + 1) =
      CrossPrefix keys order begin middle right +
      fold_right (fun left_index total => total +
        if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
        then 1 else 0) 0
        (map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))).
Proof.
  intros keys order begin middle right middle_nonneg middle_right.
  unfold CrossPrefix.
  set (left_indices := map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))).
  set (right_indices := map Z.of_nat (seq (Z.to_nat middle) (Z.to_nat (right - middle)))).
  set (next_right_indices := map Z.of_nat (seq (Z.to_nat middle) (Z.to_nat (right + 1 - middle)))).
  assert (next_right_eq : next_right_indices = right_indices ++ right :: nil).
  { subst next_right_indices right_indices.
    assert (right_succ : Z.to_nat (right + 1 - middle) = (Z.to_nat (right - middle) + Z.to_nat 1)%nat)
      by (replace (right + 1 - middle) with ((right - middle) + 1) by lia; apply Z2Nat.inj_add; lia).
    rewrite right_succ.
    change (Z.to_nat 1) with 1%nat.
    rewrite seq_app, map_app.
    assert (index_start : (Z.to_nat middle + Z.to_nat (right - middle))%nat = Z.to_nat right)
      by (symmetry; transitivity (Z.to_nat (middle + (right - middle)));
          [apply f_equal; lia | apply Z2Nat.inj_add; lia]).
    rewrite index_start.
    simpl.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  rewrite next_right_eq.
  induction left_indices as [|left_index rest IH].
  - reflexivity.
  - simpl.
    repeat rewrite filter_app.
    repeat rewrite length_app.
    destruct (Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)) eqn:inversion_case.
    + simpl.
      rewrite inversion_case.
      simpl.
      rewrite Nat2Z.inj_add.
      rewrite IH.
      simpl.
      lia.
    + simpl.
      rewrite inversion_case.
      simpl.
      rewrite Nat2Z.inj_add.
      rewrite IH.
      simpl.
      lia.
Qed.

Lemma CrossPrefix_take_right_left_done :
  forall keys original order scratch begin middle finish right output,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength order -> finish <= Zlength scratch ->
    begin <= output -> output < finish ->
    output = middle + right - middle -> middle <= right -> right < finish ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish middle right output ->
    CrossPrefix keys order begin middle (right + 1) = CrossPrefix keys order begin middle right.
Proof.
  intros keys original order scratch begin middle finish right output
    begin_nonneg begin_middle middle_finish finish_order finish_scratch begin_output output_lt
    output_eq middle_right right_lt sorted_halves merge.
  replace output with right in * by lia.
  unfold MergePrefix in merge.
  destruct merge as [_ [output_sorted [output_perm pending]]].
  rewrite CrossPrefix_right_step by lia.
  assert (cross_zero : fold_right (fun left_index total => total +
        if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
        then 1 else 0) 0
        (map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))) = 0).
  { assert (general_zero : forall left_indices : list Z,
        (forall left_index, In left_index left_indices -> begin <= left_index < middle) ->
        fold_right (fun left_index total => total +
          if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
          then 1 else 0) 0 left_indices = 0).
    { intros left_indices.
      induction left_indices as [|left_index rest IH].
      - intros in_bounds. reflexivity.
      - intros in_bounds. simpl.
        assert (left_range : begin <= left_index < middle) by (apply in_bounds; left; reflexivity).
        assert (left_in_slice : In (Znth left_index order 0) (sublist begin middle order))
          by (apply Znth_in_sublist; lia).
        assert (perm_in : In (Znth left_index order 0) (sublist begin right scratch))
          by (eapply Permutation_in; [exact output_perm | apply in_or_app; left; exact left_in_slice]).
        destruct (In_sublist_bounds 0 scratch begin right (Znth left_index order 0) begin_nonneg ltac:(lia) ltac:(lia) perm_in)
          as [scratch_position [scratch_range scratch_value]].
        assert (pending_case : (middle <= right < middle) \/ (right <= right < finish)) by (right; lia).
        assert (scratch_le : Znth (Znth scratch_position scratch 0) keys 0 <= Znth (Znth right order 0) keys 0)
          by (apply pending with (position := scratch_position) (pending := right); lia).
        rewrite scratch_value in scratch_le.
        assert (not_lt : Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0) = false)
          by (apply Z.ltb_ge; lia).
        assert (rest_zero := IH (fun index index_in => in_bounds index (or_intror index_in))).
        rewrite not_lt, rest_zero.
        lia. }
    apply general_zero.
    intros left_index left_in.
    assert (length_nonneg : 0 <= middle - begin) by lia.
    pose proof (In_map_seq_Z_bounds begin (middle - begin) left_index begin_nonneg length_nonneg left_in) as bounds.
    lia. }
  rewrite cross_zero.
  lia.
Qed.

Lemma proof_of_sort_count_entail_wit_3_1 : sort_count_entail_wit_3_1.
Proof.
  unfold sort_count_entail_wit_3_1.
  right.
  intros.
  assert (right_lt : right < finish) by lia.
  assert (output_range : 0 <= output < count) by lia.
  assert (right_range : 0 <= right < count) by lia.
  assert (value_range : 0 <= Znth right order_values 0 < count)
    by (apply IndexValues_at with (order := order_values) (count := count); assumption || lia).
  assert (left_eq : left = middle) by lia.
  assert (merge_left_done : MergePrefix key_values order_values scratch_values begin middle finish middle right output)
    by (subst left; exact PreH29).
  assert (output_left_done : output = middle + right - middle) by lia.
  assert (cross_eq : CrossPrefix key_values order_values begin middle (right + 1) =
      CrossPrefix key_values order_values begin middle right)
    by (exact (CrossPrefix_take_right_left_done key_values original_order order_values scratch_values
        begin middle finish right output PreH5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        PreH26 PreH2 output_left_done PreH24 right_lt PreH18 merge_left_done)).
  assert (merge_post : MergePrefix key_values order_values
      (replace_Znth output (Znth right order_values 0) scratch_values)
      begin middle finish left (right + 1) (output + 1))
    by (exact (MergePrefix_take_right_left_done key_values original_order order_values scratch_values
        begin middle finish left right output PreH5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        PreH22 PreH23 PreH24 PreH25 PreH26 PreH2 PreH28 PreH1 right_lt PreH18 PreH29)).
  assert (index_post : IndexValues (replace_Znth output (Znth right order_values 0) scratch_values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  assert (length_post : Zlength (replace_Znth output (Znth right order_values 0) scratch_values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption).
  rewrite <- PreH17.
  rewrite <- PreH28.
  qcp_fast_parts ltac:(first
    [ exact merge_post
    | rewrite cross_eq; exact PreH21
    | exact index_post
    | exact length_post ]).
Qed.

Lemma MergePrefix_take_left_right_done :
  forall keys original order scratch begin middle finish left right output,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength order -> finish <= Zlength scratch ->
    begin <= left -> left <= middle -> middle <= right -> right <= finish ->
    begin <= output -> output < finish ->
    output = left + right - middle -> left < middle -> right >= finish ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish left right output ->
    MergePrefix keys order (replace_Znth output (Znth left order 0) scratch)
      begin middle finish (left + 1) right (output + 1).
Proof.
  intros keys original order scratch begin middle finish left right output
    begin_nonneg begin_middle middle_finish finish_order finish_scratch begin_left left_middle middle_right
    right_finish begin_output output_lt output_eq left_lt right_done sorted_halves merge.
  assert (right_eq : right = finish) by lia.
  subst right.
  unfold SortedHalves in sorted_halves.
  destruct sorted_halves as [left_sorted [_ _]].
  unfold SortedSlice in left_sorted.
  unfold MergePrefix in merge.
  destruct merge as [_ [output_sorted [output_perm pending]]].
  unfold SortedSlice in output_sorted.
  unfold SlicePermutation in output_perm.
  unfold MergePrefix.
  split; [lia |].
  split.
  - unfold SortedSlice.
    intros earlier later earlier_later later_bound.
    destruct (Z.lt_trichotomy later output) as [later_lt | [later_eq | later_gt]].
    + rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth left order 0)) by lia.
      rewrite (Znth_replace_Znth_Diff 0 scratch output later (Znth left order 0)) by lia.
      exact (output_sorted earlier later ltac:(lia) ltac:(lia)).
    + subst later.
      rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth left order 0)) by lia.
      rewrite (Znth_replace_Znth_Same 0 scratch output (Znth left order 0)) by lia.
      assert (pending_case : (left <= left < middle) \/ (finish <= left < finish)) by (left; lia).
      exact (pending earlier left ltac:(lia) pending_case).
    + lia.
  - split.
    + unfold SlicePermutation.
      rewrite (sublist_replace_Znth_at_output_append scratch begin output (Znth left order 0)) by lia.
      rewrite (sublist_snoc order begin left) by lia.
      eapply Permutation_trans.
      * rewrite <- app_assoc.
        apply Permutation_app_head.
        apply Permutation_app_comm.
      * rewrite app_assoc.
        apply Permutation_app_tail.
        exact output_perm.
    + intros position point position_range point_range.
      destruct (Z.lt_trichotomy position output) as [position_lt | [position_eq | position_gt]].
      * rewrite (Znth_replace_Znth_Diff 0 scratch output position (Znth left order 0)) by lia.
        destruct point_range as [point_left | point_right].
        -- assert (pending_case : (left <= point < middle) \/ (finish <= point < finish)) by (left; lia).
           exact (pending position point ltac:(lia) pending_case).
        -- lia.
      * subst position.
        rewrite (Znth_replace_Znth_Same 0 scratch output (Znth left order 0)) by lia.
        destruct point_range as [point_left | point_right].
        -- exact (left_sorted left point ltac:(lia) ltac:(lia)).
        -- lia.
      * lia.
Qed.

Lemma proof_of_sort_count_entail_wit_3_2 : sort_count_entail_wit_3_2.
Proof.
  unfold sort_count_entail_wit_3_2.
  right.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  assert (left_range : 0 <= left < count) by lia.
  assert (left_value_range : 0 <= Znth left order_values 0 < count)
    by (apply IndexValues_at with (order := order_values) (count := count); assumption || lia).
  assert (merge_post : MergePrefix key_values order_values
      (replace_Znth output (Znth left order_values 0) scratch_values)
      begin middle finish (left + 1) right (output + 1))
    by (exact (MergePrefix_take_left_right_done key_values original_order order_values scratch_values
        begin middle finish left right output PreH6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        PreH23 PreH24 PreH25 PreH26 PreH27 PreH3 PreH29 PreH2 PreH1 PreH19 PreH30)).
  assert (index_post : IndexValues (replace_Znth output (Znth left order_values 0) scratch_values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  assert (length_post : Zlength (replace_Znth output (Znth left order_values 0) scratch_values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption).
  rewrite <- PreH18.
  rewrite <- PreH29.
  qcp_fast_parts ltac:(first
    [ exact merge_post
    | exact index_post
    | exact length_post ]).
Qed.

Lemma MergePrefix_take_left :
  forall keys original order scratch begin middle finish left right output,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength order -> finish <= Zlength scratch ->
    begin <= left -> left <= middle -> middle <= right -> right <= finish ->
    begin <= output -> output < finish ->
    output = left + right - middle -> left < middle -> right < finish ->
    Znth (Znth left order 0) keys 0 <= Znth (Znth right order 0) keys 0 ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish left right output ->
    MergePrefix keys order (replace_Znth output (Znth left order 0) scratch)
      begin middle finish (left + 1) right (output + 1).
Proof.
  intros keys original order scratch begin middle finish left right output
    begin_nonneg begin_middle middle_finish finish_order finish_scratch begin_left left_middle middle_right
    right_finish begin_output output_lt output_eq left_lt right_lt compare sorted_halves merge.
  unfold SortedHalves in sorted_halves.
  destruct sorted_halves as [left_sorted [right_sorted _]].
  unfold SortedSlice in left_sorted, right_sorted.
  unfold MergePrefix in merge.
  destruct merge as [_ [output_sorted [output_perm pending]]].
  unfold SortedSlice in output_sorted.
  unfold SlicePermutation in output_perm.
  unfold MergePrefix.
  split; [lia |].
  split.
  - unfold SortedSlice.
    intros earlier later earlier_later later_bound.
    destruct (Z.lt_trichotomy later output) as [later_lt | [later_eq | later_gt]].
    + rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth left order 0)) by lia.
      rewrite (Znth_replace_Znth_Diff 0 scratch output later (Znth left order 0)) by lia.
      exact (output_sorted earlier later ltac:(lia) ltac:(lia)).
    + subst later.
      rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth left order 0)) by lia.
      rewrite (Znth_replace_Znth_Same 0 scratch output (Znth left order 0)) by lia.
      assert (pending_case : (left <= left < middle) \/ (right <= left < finish)) by (left; lia).
      exact (pending earlier left ltac:(lia) pending_case).
    + lia.
  - split.
    + unfold SlicePermutation.
      rewrite (sublist_replace_Znth_at_output_append scratch begin output (Znth left order 0)) by lia.
      rewrite (sublist_snoc order begin left) by lia.
      eapply Permutation_trans.
      * rewrite <- app_assoc.
        apply Permutation_app_head.
        apply Permutation_app_comm.
      * rewrite app_assoc.
        apply Permutation_app_tail.
        exact output_perm.
    + intros position point position_range point_range_pending.
      destruct (Z.lt_trichotomy position output) as [position_lt | [position_eq | position_gt]].
      * rewrite (Znth_replace_Znth_Diff 0 scratch output position (Znth left order 0)) by lia.
        destruct point_range_pending as [point_left | point_right].
        -- assert (pending_case : (left <= point < middle) \/ (right <= point < finish)) by (left; lia).
           exact (pending position point ltac:(lia) pending_case).
        -- assert (pending_case : (left <= point < middle) \/ (right <= point < finish)) by (right; exact point_right).
           exact (pending position point ltac:(lia) pending_case).
      * subst position.
        rewrite (Znth_replace_Znth_Same 0 scratch output (Znth left order 0)) by lia.
        destruct point_range_pending as [point_left | point_right].
        -- exact (left_sorted left point ltac:(lia) ltac:(lia)).
        -- destruct (Z.lt_trichotomy right point) as [right_point_lt | [right_point_eq | right_point_gt]].
           ++ assert (right_to_point := right_sorted right point ltac:(lia) ltac:(lia)); lia.
           ++ subst point; exact compare.
           ++ lia.
      * lia.
Qed.

Lemma proof_of_sort_count_entail_wit_3_3 : sort_count_entail_wit_3_3.
Proof.
  unfold sort_count_entail_wit_3_3.
  right.
  intros.
  rewrite PreH33, PreH34 in PreH1.
  assert (output_range : 0 <= output < count) by lia.
  assert (left_range : 0 <= left < count) by lia.
  assert (left_value_range : 0 <= Znth left order_values 0 < count)
    by (apply IndexValues_at with (order := order_values) (count := count); assumption || lia).
  assert (merge_post : MergePrefix key_values order_values
      (replace_Znth output (Znth left order_values 0) scratch_values)
      begin middle finish (left + 1) right (output + 1))
    by (exact (MergePrefix_take_left key_values original_order order_values scratch_values
        begin middle finish left right output PreH4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        PreH21 ltac:(lia) PreH23 ltac:(lia) PreH25 PreH26 PreH27 PreH22 PreH24 PreH1 PreH17 PreH28)).
  assert (index_post : IndexValues (replace_Znth output (Znth left order_values 0) scratch_values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  assert (length_post : Zlength (replace_Znth output (Znth left order_values 0) scratch_values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption).
  rewrite PreH33.
  rewrite <- PreH16.
  rewrite <- PreH27.
  qcp_fast_parts ltac:(first
    [ exact merge_post
    | exact index_post
    | exact length_post ]).
Qed.

Lemma MergePrefix_take_right :
  forall keys original order scratch begin middle finish left right output,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength order -> finish <= Zlength scratch ->
    begin <= left -> left <= middle -> middle <= right -> right <= finish ->
    begin <= output -> output < finish ->
    output = left + right - middle -> left < middle -> right < finish ->
    Znth (Znth left order 0) keys 0 > Znth (Znth right order 0) keys 0 ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish left right output ->
    MergePrefix keys order (replace_Znth output (Znth right order 0) scratch)
      begin middle finish left (right + 1) (output + 1).
Proof.
  intros keys original order scratch begin middle finish left right output
    begin_nonneg begin_middle middle_finish finish_order finish_scratch begin_left left_middle middle_right
    right_finish begin_output output_lt output_eq left_lt right_lt compare sorted_halves merge.
  unfold SortedHalves in sorted_halves.
  destruct sorted_halves as [left_sorted [right_sorted _]].
  unfold SortedSlice in left_sorted, right_sorted.
  unfold MergePrefix in merge.
  destruct merge as [_ [output_sorted [output_perm pending]]].
  unfold SortedSlice in output_sorted.
  unfold SlicePermutation in output_perm.
  unfold MergePrefix.
  split; [lia |].
  split.
  - unfold SortedSlice.
    intros earlier later earlier_later later_bound.
    destruct (Z.lt_trichotomy later output) as [later_lt | [later_eq | later_gt]].
    + rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth right order 0)) by lia.
      rewrite (Znth_replace_Znth_Diff 0 scratch output later (Znth right order 0)) by lia.
      exact (output_sorted earlier later ltac:(lia) ltac:(lia)).
    + subst later.
      rewrite (Znth_replace_Znth_Diff 0 scratch output earlier (Znth right order 0)) by lia.
      rewrite (Znth_replace_Znth_Same 0 scratch output (Znth right order 0)) by lia.
      assert (pending_case : (left <= right < middle) \/ (right <= right < finish)) by (right; lia).
      exact (pending earlier right ltac:(lia) pending_case).
    + lia.
  - split.
    + unfold SlicePermutation.
      rewrite (sublist_replace_Znth_at_output_append scratch begin output (Znth right order 0)) by lia.
      rewrite (sublist_snoc order middle right) by lia.
      rewrite app_assoc.
      apply Permutation_app_tail.
      exact output_perm.
    + intros position point position_range point_range_pending.
      destruct (Z.lt_trichotomy position output) as [position_lt | [position_eq | position_gt]].
      * rewrite (Znth_replace_Znth_Diff 0 scratch output position (Znth right order 0)) by lia.
        destruct point_range_pending as [point_left | point_right].
        -- assert (pending_case : (left <= point < middle) \/ (right <= point < finish)) by (left; exact point_left).
           exact (pending position point ltac:(lia) pending_case).
        -- assert (pending_case : (left <= point < middle) \/ (right <= point < finish)) by (right; lia).
           exact (pending position point ltac:(lia) pending_case).
      * subst position.
        rewrite (Znth_replace_Znth_Same 0 scratch output (Znth right order 0)) by lia.
        destruct point_range_pending as [point_left | point_right].
        -- destruct (Z.lt_trichotomy left point) as [left_point_lt | [left_point_eq | left_point_gt]].
           ++ assert (left_to_point := left_sorted left point ltac:(lia) ltac:(lia)); lia.
           ++ subst point; lia.
           ++ lia.
        -- exact (right_sorted right point ltac:(lia) ltac:(lia)).
      * lia.
Qed.

Lemma fold_ones_Zlength :
  forall indices : list Z,
    fold_right (fun _ total => total + 1) 0 indices = Zlength indices.
Proof.
  induction indices as [|index rest IH].
  - rewrite Zlength_nil; reflexivity.
  - simpl.
    rewrite IH, Zlength_cons; unfold Z.succ; lia.
Qed.

Lemma CrossPrefix_take_right :
  forall keys original order scratch begin middle finish left right output,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength order -> finish <= Zlength scratch ->
    begin <= left -> left <= middle -> middle <= right -> right <= finish ->
    begin <= output -> output < finish ->
    output = left + right - middle -> left < middle -> right < finish ->
    Znth (Znth left order 0) keys 0 > Znth (Znth right order 0) keys 0 ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish left right output ->
    CrossPrefix keys order begin middle (right + 1) = CrossPrefix keys order begin middle right + (middle - left).
Proof.
  intros keys original order scratch begin middle finish left right output
    begin_nonneg begin_middle middle_finish finish_order finish_scratch begin_left left_middle middle_right
    right_finish begin_output output_lt output_eq left_lt right_lt compare sorted_halves merge.
  unfold SortedHalves in sorted_halves.
  destruct sorted_halves as [left_sorted [_ _]].
  unfold SortedSlice in left_sorted.
  unfold MergePrefix in merge.
  destruct merge as [_ [output_sorted [output_perm pending]]].
  rewrite CrossPrefix_right_step by lia.
  set (all_indices := map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))).
  set (done_indices := map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (left - begin)))).
  set (pending_indices := map Z.of_nat (seq (Z.to_nat left) (Z.to_nat (middle - left)))).
  assert (indices_split : all_indices = done_indices ++ pending_indices).
  { subst all_indices done_indices pending_indices.
    assert (length_split : Z.to_nat (middle - begin) = (Z.to_nat (left - begin) + Z.to_nat (middle - left))%nat)
      by (replace (middle - begin) with ((left - begin) + (middle - left)) by lia; apply Z2Nat.inj_add; lia).
    rewrite length_split, seq_app, map_app.
    assert (start_split : (Z.to_nat begin + Z.to_nat (left - begin))%nat = Z.to_nat left)
      by (symmetry; transitivity (Z.to_nat (begin + (left - begin)));
          [apply f_equal; lia | apply Z2Nat.inj_add; lia]).
    rewrite start_split.
    reflexivity. }
  assert (fold_total : fold_right (fun left_index total => total +
        if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
        then 1 else 0) 0 all_indices = middle - left).
  { rewrite indices_split, fold_right_app.
    assert (done_zero_general : forall (indices : list Z) (accumulator : Z),
        (forall index, In index indices -> begin <= index < left) ->
        fold_right (fun left_index total => total +
          if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
          then 1 else 0) accumulator indices = accumulator).
    { intros indices.
      induction indices as [|index rest IH].
      - intros accumulator in_bounds; reflexivity.
      - intros accumulator in_bounds; simpl.
        assert (index_range : begin <= index < left) by (apply in_bounds; left; reflexivity).
        assert (index_in_done : In (Znth index order 0) (sublist begin left order))
          by (apply Znth_in_sublist; lia).
        assert (index_in_merged : In (Znth index order 0)
            (sublist begin left order ++ sublist middle right order))
          by (apply in_or_app; left; exact index_in_done).
        assert (perm_in : In (Znth index order 0) (sublist begin output scratch))
          by (eapply Permutation_in; [exact output_perm | exact index_in_merged]).
        destruct (In_sublist_bounds 0 scratch begin output (Znth index order 0) begin_nonneg ltac:(lia) ltac:(lia) perm_in)
          as [scratch_position [scratch_range scratch_value]].
        assert (pending_case : (left <= right < middle) \/ (right <= right < finish)) by (right; lia).
        assert (scratch_le : Znth (Znth scratch_position scratch 0) keys 0 <= Znth (Znth right order 0) keys 0)
          by (apply pending with (position := scratch_position) (pending := right); lia).
        rewrite scratch_value in scratch_le.
        assert (not_lt : Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth index order 0) keys 0) = false)
          by (apply Z.ltb_ge; lia).
        rewrite not_lt.
        assert (rest_bounds : forall other, In other rest -> begin <= other < left)
          by (intros other other_in; apply in_bounds; right; exact other_in).
        rewrite (IH accumulator rest_bounds).
        lia. }
    assert (done_bounds : forall index, In index done_indices -> begin <= index < left).
    { intros index index_in.
      subst done_indices.
      assert (length_nonneg : 0 <= left - begin) by lia.
      pose proof (In_map_seq_Z_bounds begin (left - begin) index begin_nonneg length_nonneg index_in) as bounds.
      lia. }
    assert (pending_condition : forall index, In index pending_indices ->
        Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth index order 0) keys 0) = true).
    { intros index index_in.
      subst pending_indices.
      assert (length_nonneg : 0 <= middle - left) by lia.
      pose proof (In_map_seq_Z_bounds left (middle - left) index ltac:(lia) length_nonneg index_in) as bounds.
      destruct (Z.lt_trichotomy left index) as [left_index_lt | [left_index_eq | left_index_gt]].
      - assert (left_to_index := left_sorted left index ltac:(lia) ltac:(lia)).
        apply Z.ltb_lt; lia.
      - subst index; apply Z.ltb_lt; lia.
      - lia. }
    assert (pending_ones_general : forall indices : list Z,
        (forall index, In index indices ->
          Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth index order 0) keys 0) = true) ->
        fold_right (fun left_index total => total +
          if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
          then 1 else 0) 0 indices = fold_right (fun _ total => total + 1) 0 indices).
    { intros indices.
      induction indices as [|index rest IH].
      - intros in_true; reflexivity.
      - intros in_true; simpl.
        assert (condition : Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth index order 0) keys 0) = true)
          by (apply in_true; left; reflexivity).
        rewrite condition.
        assert (rest_condition := IH (fun other other_in => in_true other (or_intror other_in))).
        rewrite rest_condition.
        lia. }
    assert (pending_fold_ones : fold_right (fun left_index total => total +
          if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
          then 1 else 0) 0 pending_indices = fold_right (fun _ total => total + 1) 0 pending_indices)
      by (apply pending_ones_general; exact pending_condition).
    assert (pending_length : Zlength pending_indices = middle - left).
    { subst pending_indices.
      rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq.
      apply Z2Nat.id; lia. }
    rewrite (done_zero_general done_indices
      (fold_right (fun left_index total => total +
        if Z.ltb (Znth (Znth right order 0) keys 0) (Znth (Znth left_index order 0) keys 0)
        then 1 else 0) 0 pending_indices) done_bounds).
    rewrite pending_fold_ones, fold_ones_Zlength, pending_length.
    lia. }
  rewrite fold_total.
  reflexivity.
Qed.

Lemma CrossPrefix_nonneg :
  forall keys order begin middle right, 0 <= CrossPrefix keys order begin middle right.
Proof.
  intros keys order begin middle right.
  unfold CrossPrefix.
  induction (map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))) as [|index rest IH_rest].
  - simpl; lia.
  - simpl.
    assert (count_nonneg : 0 <= Z.of_nat (length (filter
      (fun right_index => Z.ltb (Znth (Znth right_index order 0) keys 0)
        (Znth (Znth index order 0) keys 0))
      (map Z.of_nat (seq (Z.to_nat middle) (Z.to_nat (right - middle))))))).
    { apply Nat2Z.is_nonneg. }
    lia.
Qed.

Lemma proof_of_sort_count_entail_wit_3_4 : sort_count_entail_wit_3_4.
Proof.
  unfold sort_count_entail_wit_3_4.
  right.
  intros.
  rewrite PreH33, PreH34 in PreH1.
  assert (output_range : 0 <= output < count) by lia.
  assert (right_range : 0 <= right < count) by lia.
  assert (right_value_range : 0 <= Znth right order_values 0 < count)
    by (apply IndexValues_at with (order := order_values) (count := count); assumption || lia).
  assert (cross_eq : CrossPrefix key_values order_values begin middle (right + 1) =
      CrossPrefix key_values order_values begin middle right + (middle - left))
    by (exact (CrossPrefix_take_right key_values original_order order_values scratch_values
        begin middle finish left right output PreH4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        PreH21 ltac:(lia) PreH23 ltac:(lia) PreH25 PreH26 PreH27 PreH22 PreH24 PreH1 PreH17 PreH28)).
  assert (merge_post : MergePrefix key_values order_values
      (replace_Znth output (Znth right order_values 0) scratch_values)
      begin middle finish left (right + 1) (output + 1))
    by (exact (MergePrefix_take_right key_values original_order order_values scratch_values
        begin middle finish left right output PreH4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        PreH21 ltac:(lia) PreH23 ltac:(lia) PreH25 PreH26 PreH27 PreH22 PreH24 PreH1 PreH17 PreH28)).
  assert (index_post : IndexValues (replace_Znth output (Znth right order_values 0) scratch_values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  assert (length_post : Zlength (replace_Znth output (Znth right order_values 0) scratch_values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption).
  assert (left_inv_nonneg : 0 <= SliceInversions key_values original_order begin middle) by apply SliceInversions_nonneg.
  assert (right_inv_nonneg : 0 <= SliceInversions key_values original_order middle finish) by apply SliceInversions_nonneg.
  assert (cross_old_nonneg : 0 <= CrossPrefix key_values order_values begin middle right) by apply CrossPrefix_nonneg.
  assert (cross_new_nonneg : 0 <= CrossPrefix key_values order_values begin middle (right + 1)) by apply CrossPrefix_nonneg.
  assert (old_expr_nonneg : 0 <= SliceInversions key_values original_order begin middle +
      SliceInversions key_values original_order middle finish +
      CrossPrefix key_values order_values begin middle right) by lia.
  assert (new_expr_nonneg : 0 <= SliceInversions key_values original_order begin middle +
      SliceInversions key_values original_order middle finish +
      CrossPrefix key_values order_values begin middle (right + 1)) by lia.
  assert (old_rem_nonneg : 0 <= (SliceInversions key_values original_order begin middle +
      SliceInversions key_values original_order middle finish +
      CrossPrefix key_values order_values begin middle right) % 99999997)
    by (rewrite Zquot.Zrem_Zmod_pos by lia;
        pose proof (Z.mod_pos_bound (SliceInversions key_values original_order begin middle +
          SliceInversions key_values original_order middle finish +
          CrossPrefix key_values order_values begin middle right) 99999997 ltac:(lia)) as bounds; lia).
  assert (delta_nonneg : 0 <= middle - left) by lia.
  assert (delta_lt_mod : middle - left < 99999997) by lia.
  assert (delta_mod : (middle - left) mod 99999997 = middle - left) by (apply Z.mod_small; lia).
  assert (answer_step_nonneg : 0 <= answer + middle - left) by lia.
  rewrite PreH34.
  rewrite <- PreH16.
  rewrite <- PreH27.
  qcp_fast_parts ltac:(first
    [ exact merge_post
    | replace (answer + middle - left) with (answer + (middle - left)) by lia;
      rewrite PreH20;
      repeat rewrite Zquot.Zrem_Zmod_pos by first [exact old_expr_nonneg | exact new_expr_nonneg | exact old_rem_nonneg | lia];
      rewrite <- delta_mod;
      rewrite <- Zplus_mod;
      rewrite cross_eq;
      f_equal; lia
    | rewrite Zquot.Zrem_Zmod_pos by lia;
      pose proof (Z.mod_pos_bound (answer + middle - left) 99999997 ltac:(lia)) as bounds; lia
    | rewrite Zquot.Zrem_Zmod_pos by lia;
      pose proof (Z.mod_pos_bound (answer + middle - left) 99999997 ltac:(lia)) as bounds; lia
    | exact index_post
    | exact length_post ]).
Qed.

Lemma CopyPrefix_empty :
  forall before scratch begin, CopyPrefix before scratch before begin begin.
Proof.
  unfold CopyPrefix.
  intros before scratch begin position position_range.
  destruct (Z.leb begin position && Z.ltb position begin)%bool eqn:condition.
  - apply andb_true_iff in condition.
    destruct condition as [lower_bound upper_bound].
    apply Z.leb_le in lower_bound; apply Z.ltb_lt in upper_bound; lia.
  - reflexivity.
Qed.

Lemma proof_of_sort_count_entail_wit_4 : sort_count_entail_wit_4.
Proof.
  unfold sort_count_entail_wit_4.
  left.
  intros.
  assert (output_finish : output = finish) by lia.
  assert (left_eq : left = middle) by lia.
  assert (right_eq : right = finish) by lia.
  clear PreH27.
  subst output.
  subst left.
  subst right.
  rewrite <- PreH16.
  sep_apply (store_int_undef_store_int (&("left")) middle).
  sep_apply (store_int_undef_store_int (&("right")) finish).
  Exists order_values scratch_values order_values.
  qcp_fast_parts ltac:(first
    [ lia
    | rewrite PreH7; exact PreH12
    | exact PreH17
    | exact PreH28
    | apply CopyPrefix_empty
    | reflexivity
    | qcp_try_arith ]).
Qed.

Lemma Znth_map {A B : Type} :
  forall (f : A -> B) (xs : list A) (index : Z) (default_map : B) (default_list : A),
    0 <= index < Zlength xs ->
    Znth index (map f xs) default_map = f (Znth index xs default_list).
Proof.
  intros f xs index default_map default_list index_range.
  assert (nat_range : (Z.to_nat index < Z.to_nat (Zlength xs))%nat).
  { apply (proj1 (Z2Nat.inj_lt index (Zlength xs) ltac:(lia) ltac:(apply Zlength_nonneg)) ). exact (proj2 index_range). }
  rewrite Zlength_correct in nat_range.
  rewrite Nat2Z.id in nat_range.
  unfold Znth.
  apply map_nth_len.
  exact nat_range.
Qed.

Lemma Znth_map_Z_seq :
  forall start length index : Z,
    0 <= start -> 0 <= length -> 0 <= index < length ->
    Znth index (map Z.of_nat (seq (Z.to_nat start) (Z.to_nat length))) 0 = start + index.
Proof.
  intros start length index start_nonneg length_nonneg index_range.
  assert (nat_length : (Z.to_nat index < Z.to_nat length)%nat).
  { apply (proj1 (Z2Nat.inj_lt index length ltac:(lia) ltac:(lia))). exact (proj2 index_range). }
  unfold Znth.
  rewrite (map_nth_len nat Z Z.of_nat (seq (Z.to_nat start) (Z.to_nat length)) (Z.to_nat index) 0 0%nat)
    by (rewrite length_seq; exact nat_length).
  rewrite seq_nth by exact nat_length.
  rewrite Nat2Z.inj_add.
  rewrite Z2Nat.id by lia.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma sublist_eq_map_seq_Znth {A : Type} (default : A) :
  forall (xs : list A) lo hi,
    0 <= lo -> lo <= hi -> hi <= Zlength xs ->
    sublist lo hi xs =
      map (fun index => Znth index xs default)
        (map Z.of_nat (seq (Z.to_nat lo) (Z.to_nat (hi - lo)))).
Proof.
  intros xs lo hi lo_nonneg lo_hi hi_length.
  apply (proj2 (list_eq_ext (sublist lo hi xs)
    (map (fun index => Znth index xs default)
      (map Z.of_nat (seq (Z.to_nat lo) (Z.to_nat (hi - lo))))) default)).
  split.
  - rewrite Zlength_sublist by lia.
    rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq.
    rewrite Z2Nat.id by lia.
    lia.
  - intros index index_range.
    assert (slice_length : Zlength (sublist lo hi xs) = hi - lo) by (apply Zlength_sublist; lia).
    assert (indices_length : Zlength (map Z.of_nat (seq (Z.to_nat lo) (Z.to_nat (hi - lo)))) = hi - lo).
    { rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq;
      rewrite Z2Nat.id by lia; lia. }
    assert (index_bound : 0 <= index < hi - lo) by (rewrite slice_length in index_range; exact index_range).
    rewrite (Znth_sublist default lo index hi xs lo_nonneg) by lia.
    rewrite (Znth_map (fun position : Z => Znth position xs default)
      (map Z.of_nat (seq (Z.to_nat lo) (Z.to_nat (hi - lo)))) index default 0)
      by (rewrite indices_length; exact index_bound).
    rewrite (Znth_map_Z_seq lo (hi - lo) index) by lia.
    replace (index + lo) with (lo + index) by lia.
    reflexivity.
Qed.

Lemma sublist_split {A : Type} (default : A) :
  forall (xs : list A) lo mid hi,
    0 <= lo -> lo <= mid -> mid <= hi -> hi <= Zlength xs ->
    sublist lo hi xs = sublist lo mid xs ++ sublist mid hi xs.
Proof.
  intros xs lo mid hi lo_nonneg lo_mid mid_hi hi_length.
  apply (proj2 (list_eq_ext (sublist lo hi xs) (sublist lo mid xs ++ sublist mid hi xs) default)).
  split.
  - rewrite Zlength_app.
    repeat rewrite Zlength_sublist by lia.
    lia.
  - intros index index_range.
    assert (full_length : Zlength (sublist lo hi xs) = hi - lo) by (apply Zlength_sublist; lia).
    assert (left_length : Zlength (sublist lo mid xs) = mid - lo) by (apply Zlength_sublist; lia).
    assert (index_bound : 0 <= index < hi - lo) by (rewrite full_length in index_range; exact index_range).
    destruct (Z.lt_trichotomy index (mid - lo)) as [before | [at_mid | after]].
    + rewrite (app_Znth1 default (sublist lo mid xs) (sublist mid hi xs) index) by (rewrite left_length; lia).
      rewrite (Znth_sublist default lo index hi xs lo_nonneg) by lia.
      rewrite (Znth_sublist default lo index mid xs lo_nonneg) by lia.
      reflexivity.
    + replace index with (mid - lo) by lia.
      rewrite (app_Znth2 default (sublist lo mid xs) (sublist mid hi xs) (mid - lo)) by (rewrite left_length; lia).
      rewrite left_length.
      replace (mid - lo - (mid - lo)) with 0 by lia.
      rewrite (Znth_sublist default lo (mid - lo) hi xs lo_nonneg) by lia.
      rewrite (Znth_sublist default mid 0 hi xs ltac:(lia)) by lia.
      replace ((mid - lo) + lo) with mid by lia.
      replace (0 + mid) with mid by lia.
      reflexivity.
    + rewrite (app_Znth2 default (sublist lo mid xs) (sublist mid hi xs) index) by (rewrite left_length; lia).
      rewrite left_length.
      rewrite (Znth_sublist default lo index hi xs lo_nonneg) by lia.
      rewrite (Znth_sublist default mid (index - (mid - lo)) hi xs ltac:(lia)) by lia.
      replace (index - (mid - lo) + mid) with (index + lo) by lia.
      reflexivity.
Qed.

Lemma fold_right_add_perm {A : Type} :
  forall (weight : A -> Z) (xs ys : list A),
    Permutation xs ys ->
    fold_right (fun value total => total + weight value) 0 xs =
    fold_right (fun value total => total + weight value) 0 ys.
Proof.
  intros weight xs ys perm.
  induction perm as [| value xs ys perm ih | value₁ value₂ xs | xs ys zs perm_xy ih_xy perm_yz ih_yz].
  - reflexivity.
  - simpl. rewrite ih. reflexivity.
  - simpl. lia.
  - rewrite ih_xy, ih_yz. reflexivity.
Qed.

Lemma filter_count_add_perm :
  forall (pivot : Z) (second second' : list Z),
    Permutation second second' ->
    Z.of_nat (length (filter (fun value => Z.ltb value pivot) second)) =
    Z.of_nat (length (filter (fun value => Z.ltb value pivot) second')).
Proof.
  intros pivot second second' perm.
  induction perm as [| value xs ys perm ih | value₁ value₂ xs | xs ys zs perm_xy ih_xy perm_yz ih_yz].
  - reflexivity.
  - simpl. destruct (Z.ltb value pivot); simpl; lia.
  - simpl. destruct (Z.ltb value₁ pivot), (Z.ltb value₂ pivot); simpl; lia.
  - lia.
Qed.

Lemma InversionCount_app_cross :
  forall (first second : list Z),
    InversionCount (first ++ second) =
    InversionCount first + InversionCount second +
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value) second)))
      0 first.
Proof.
  induction first as [| head tail ih]; intros second.
  - simpl. lia.
  - simpl.
    rewrite ih.
    rewrite filter_app.
    rewrite length_app.
    rewrite Nat2Z.inj_add.
    lia.
Qed.

Lemma CrossFold_left_perm :
  forall (first first' second : list Z),
    Permutation first first' ->
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value) second)))
      0 first =
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value) second)))
      0 first'.
Proof.
  intros first first' second perm.
  apply fold_right_add_perm.
  exact perm.
Qed.

Lemma CrossFold_right_perm :
  forall (first second second' : list Z),
    Permutation second second' ->
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value) second)))
      0 first =
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value) second')))
      0 first.
Proof.
  intros first second second' perm.
  induction first as [| head tail ih].
  - reflexivity.
  - simpl.
    rewrite ih.
    rewrite (filter_count_add_perm head second second' perm).
    reflexivity.
Qed.

Lemma filter_map_compose {A B : Type} :
  forall (f : A -> B) (p : B -> bool) (xs : list A),
    map f (filter (fun x => p (f x)) xs) = filter p (map f xs).
Proof.
  intros f p xs.
  induction xs as [| item rest ih].
  - reflexivity.
  - simpl. destruct (p (f item)); simpl.
    + rewrite ih; reflexivity.
    + exact ih.
Qed.

Lemma fold_right_map_same {A B : Type} :
  forall (outer : A -> Z) (inner : B -> Z) (xs : list A) (ys : list B),
    fold_right
      (fun left_item total => total +
        Z.of_nat (length (filter (fun right_item => Z.ltb (inner right_item) (outer left_item)) ys)))
      0 xs =
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value) (map inner ys))))
      0 (map outer xs).
Proof.
  intros outer inner xs ys.
  induction xs as [| item rest ih].
  - reflexivity.
  - rewrite map_cons.
    simpl.
    assert (filter_count :
      length (filter (fun right_item : B => Z.ltb (inner right_item) (outer item)) ys) =
      length (filter (fun right_value : Z => Z.ltb right_value (outer item)) (map inner ys))).
    { pose proof (filter_map_compose inner
        (fun right_value : Z => Z.ltb right_value (outer item)) ys) as h.
      assert (h_length := f_equal (@length Z) h).
      rewrite length_map in h_length.
      exact h_length. }
    rewrite filter_count.
    rewrite ih.
    reflexivity.
Qed.

Lemma CrossPrefix_eq_value_cross :
  forall keys order begin middle right,
    0 <= begin -> begin <= middle -> middle <= right -> right <= Zlength order ->
    CrossPrefix keys order begin middle right =
    fold_right
      (fun left_value total => total +
        Z.of_nat (length (filter (fun right_value => Z.ltb right_value left_value)
          (KeySequence keys (sublist middle right order)))))
      0 (KeySequence keys (sublist begin middle order)).
Proof.
  intros keys order begin middle right begin_nonneg begin_middle middle_right right_length.
  unfold CrossPrefix, KeySequence.
  set (left_indices := map Z.of_nat (seq (Z.to_nat begin) (Z.to_nat (middle - begin)))).
  set (right_indices := map Z.of_nat (seq (Z.to_nat middle) (Z.to_nat (right - middle)))).
  set (key_of_position := fun position : Z => Znth (Znth position order 0) keys 0).
  assert (left_seq : sublist begin middle order =
      map (fun index : Z => Znth index order 0) left_indices).
  { subst left_indices. apply sublist_eq_map_seq_Znth; lia. }
  assert (right_seq : sublist middle right order =
      map (fun index : Z => Znth index order 0) right_indices).
  { subst right_indices. apply sublist_eq_map_seq_Znth; lia. }
  rewrite left_seq, right_seq.
  unfold key_of_position.
  rewrite (fold_right_map_same
    (fun position : Z => Znth (Znth position order 0) keys 0)
    (fun position : Z => Znth (Znth position order 0) keys 0)
    left_indices right_indices).
  repeat rewrite map_map.
  reflexivity.
Qed.

Lemma SliceInversions_split :
  forall keys order begin middle finish,
    0 <= begin -> begin <= middle -> middle <= finish -> finish <= Zlength order ->
    SliceInversions keys order begin finish =
    SliceInversions keys order begin middle +
    SliceInversions keys order middle finish +
    CrossPrefix keys order begin middle finish.
Proof.
  intros keys order begin middle finish begin_nonneg begin_middle middle_finish finish_length.
  unfold SliceInversions, KeySequence.
  assert (sublist_split_order := sublist_split 0 order begin middle finish
    begin_nonneg begin_middle middle_finish finish_length).
  rewrite sublist_split_order.
  rewrite map_app.
  rewrite InversionCount_app_cross.
  rewrite (CrossPrefix_eq_value_cross keys order begin middle finish
    begin_nonneg begin_middle middle_finish finish_length).
  reflexivity.
Qed.

Lemma CrossPrefix_same_permuted_halves :
  forall keys original current begin middle finish,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength original -> finish <= Zlength current ->
    SortedHalves keys original current begin middle finish ->
    CrossPrefix keys current begin middle finish =
    CrossPrefix keys original begin middle finish.
Proof.
  intros keys original current begin middle finish begin_nonneg begin_middle middle_finish
    original_length current_length sorted.
  unfold SortedHalves in sorted.
  destruct sorted as [left_sorted [right_sorted [left_perm [right_perm outside]]]].
  rewrite (CrossPrefix_eq_value_cross keys current begin middle finish
    begin_nonneg begin_middle middle_finish current_length).
  rewrite (CrossPrefix_eq_value_cross keys original begin middle finish
    begin_nonneg begin_middle middle_finish original_length).
  unfold SlicePermutation in left_perm, right_perm.
  apply Permutation_map with (f := fun index : Z => Znth index keys 0) in left_perm.
  apply Permutation_map with (f := fun index : Z => Znth index keys 0) in right_perm.
  set (left_current := KeySequence keys (sublist begin middle current)).
  set (right_current := KeySequence keys (sublist middle finish current)).
  set (left_original := KeySequence keys (sublist begin middle original)).
  set (right_original := KeySequence keys (sublist middle finish original)).
  assert (left_value_perm : Permutation left_current left_original)
    by (subst left_current left_original; apply Permutation_sym; exact left_perm).
  assert (right_value_perm : Permutation right_current right_original)
    by (subst right_current right_original; apply Permutation_sym; exact right_perm).
  etransitivity.
  - apply CrossFold_left_perm; exact left_value_perm.
  - apply CrossFold_right_perm; exact right_value_perm.
Qed.

Lemma CopyPrefix_complete_slice :
  forall before scratch current begin finish,
    0 <= begin -> begin <= finish ->
    finish <= Zlength before -> Zlength scratch = Zlength before ->
    Zlength current = Zlength before ->
    CopyPrefix before scratch current begin finish ->
    sublist begin finish current = sublist begin finish scratch.
Proof.
  intros before scratch current begin finish begin_nonneg begin_finish finish_length
    scratch_length current_length copy.
  apply (proj2 (list_eq_ext (sublist begin finish current) (sublist begin finish scratch) 0)).
  split.
  - repeat rewrite Zlength_sublist by lia.
    reflexivity.
  - intros index index_range.
    assert (slice_length : Zlength (sublist begin finish current) = finish - begin)
      by (apply Zlength_sublist; lia).
    assert (index_bound : 0 <= index < finish - begin)
      by (rewrite slice_length in index_range; exact index_range).
    assert (position_bound : 0 <= index + begin < Zlength before) by lia.
    rewrite (Znth_sublist 0 begin index finish current begin_nonneg) by lia.
    rewrite (Znth_sublist 0 begin index finish scratch begin_nonneg) by lia.
    assert (copy_case := copy (index + begin) position_bound).
    assert (lower : Z.leb begin (index + begin) = true) by (apply Z.leb_le; lia).
    assert (upper : Z.ltb (index + begin) finish = true) by (apply Z.ltb_lt; lia).
    rewrite lower, upper in copy_case.
    exact copy_case.
Qed.

Lemma SortResult_after_complete_merge_copy :
  forall keys original order scratch current begin middle finish,
    0 <= begin -> begin <= middle -> middle <= finish ->
    finish <= Zlength original -> Zlength order = Zlength original ->
    Zlength scratch = Zlength original -> Zlength current = Zlength original ->
    SortedHalves keys original order begin middle finish ->
    MergePrefix keys order scratch begin middle finish middle finish finish ->
    CopyPrefix order scratch current begin finish ->
    SortResult keys original current begin finish.
Proof.
  intros keys original order scratch current begin middle finish begin_nonneg begin_middle middle_finish
    original_length order_length scratch_length current_length sorted merge copy.
  unfold MergePrefix in merge.
  destruct merge as [output_eq [sorted_slice [merged_perm pending]]].
  unfold SortedHalves in sorted.
  destruct sorted as [left_sorted [right_sorted [left_perm [right_perm outside_order]]]].
  assert (current_copy_slice := CopyPrefix_complete_slice order scratch current begin finish
    begin_nonneg ltac:(lia) ltac:(rewrite order_length; lia)
    ltac:(rewrite scratch_length, order_length; reflexivity)
    ltac:(rewrite current_length, order_length; reflexivity) copy).
  unfold SortResult.
  split.
  - unfold SortedSlice in sorted_slice |- *.
    intros earlier later earlier_later later_finish.
    assert (earlier_copy := copy earlier ltac:(lia)).
    assert (later_copy := copy later ltac:(lia)).
    assert (earlier_lower : Z.leb begin earlier = true) by (apply Z.leb_le; lia).
    assert (earlier_upper : Z.ltb earlier finish = true) by (apply Z.ltb_lt; lia).
    assert (later_lower : Z.leb begin later = true) by (apply Z.leb_le; lia).
    assert (later_upper : Z.ltb later finish = true) by (apply Z.ltb_lt; lia).
    rewrite earlier_lower, earlier_upper in earlier_copy.
    rewrite later_lower, later_upper in later_copy.
    rewrite earlier_copy, later_copy.
    apply sorted_slice; lia.
  - split.
    + unfold SlicePermutation.
      assert (original_split := sublist_split 0 original begin middle finish
        begin_nonneg begin_middle middle_finish original_length).
      rewrite original_split.
      rewrite current_copy_slice.
      rewrite <- merged_perm.
      unfold SlicePermutation in left_perm, right_perm.
      rewrite left_perm, right_perm.
      apply Permutation_refl.
    + unfold OutsideUnchanged.
      intros position position_range outside_position.
      assert (copy_position_range : 0 <= position < Zlength order)
        by (rewrite order_length; exact position_range).
      assert (copy_case := copy position copy_position_range).
      destruct outside_position as [before_begin | after_finish].
      * assert (outside_case := outside_order position position_range (or_introl before_begin)).
        assert (not_range : (Z.leb begin position && Z.ltb position finish)%bool = false)
          by (destruct (Z.leb begin position) eqn:lower; simpl; try reflexivity;
              apply Z.leb_le in lower; lia).
        rewrite not_range in copy_case.
        rewrite outside_case in copy_case.
        exact copy_case.
      * assert (outside_case := outside_order position position_range (or_intror after_finish)).
        assert (not_range : (Z.leb begin position && Z.ltb position finish)%bool = false)
          by (destruct (Z.leb begin position) eqn:lower; simpl; try reflexivity;
              assert (upper_false : Z.ltb position finish = false) by (apply Z.ltb_ge; lia);
              rewrite upper_false; reflexivity).
        rewrite not_range in copy_case.
        rewrite outside_case in copy_case.
        exact copy_case.
Qed.

Lemma sublist_len_le_one_cases {A : Type} (default : A) :
  forall xs begin finish,
    0 <= begin -> begin <= finish -> finish <= Zlength xs -> finish - begin <= 1 ->
    sublist begin finish xs = nil \/
    sublist begin finish xs = Znth begin xs default :: nil.
Proof.
  intros xs begin finish begin_nonneg begin_finish finish_length small.
  destruct (Z.eq_dec begin finish) as [same | different].
  - left.
    subst finish.
    apply (proj2 (list_eq_ext (sublist begin begin xs) nil default)).
    split.
    + rewrite Zlength_sublist by lia; rewrite Zlength_nil; lia.
    + intros index index_range.
      rewrite Zlength_sublist in index_range by lia.
      lia.
  - right.
    assert (finish_eq : finish = begin + 1) by lia.
    subst finish.
    apply (proj2 (list_eq_ext (sublist begin (begin + 1) xs) (Znth begin xs default :: nil) default)).
    split.
    + rewrite Zlength_sublist by lia.
      rewrite Zlength_cons, Zlength_nil.
      lia.
    + intros index index_range.
      assert (slice_length' : Zlength (sublist begin (begin + 1) xs) = (begin + 1) - begin)
        by (apply Zlength_sublist; lia).
      assert (slice_length : Zlength (sublist begin (begin + 1) xs) = 1) by lia.
      assert (index_bound : 0 <= index < 1) by (rewrite slice_length in index_range; exact index_range).
      assert (index_zero : index = 0) by lia.
      subst index.
      rewrite (Znth_sublist default begin 0 (begin + 1) xs begin_nonneg) by lia.
      replace (0 + begin) with begin by lia.
      simpl.
      reflexivity.
Qed.

Lemma SliceInversions_len_le_one :
  forall keys order begin finish,
    0 <= begin -> begin <= finish -> finish <= Zlength order -> finish - begin <= 1 ->
    SliceInversions keys order begin finish = 0.
Proof.
  intros keys order begin finish begin_nonneg begin_finish finish_length small.
  unfold SliceInversions, KeySequence.
  destruct (sublist_len_le_one_cases 0 order begin finish
    begin_nonneg begin_finish finish_length small) as [empty | single].
  - rewrite empty; reflexivity.
  - rewrite single; reflexivity.
Qed.

Lemma SortResult_self_len_le_one :
  forall keys order begin finish,
    0 <= begin -> begin <= finish -> finish <= Zlength order -> finish - begin <= 1 ->
    SortResult keys order order begin finish.
Proof.
  intros keys order begin finish begin_nonneg begin_finish finish_length small.
  unfold SortResult.
  split.
  - unfold SortedSlice.
    intros earlier later earlier_later later_finish.
    lia.
  - split.
    + unfold SlicePermutation; apply Permutation_refl.
    + unfold OutsideUnchanged.
      intros position position_range outside_position.
      reflexivity.
Qed.

Lemma CopyPrefix_replace_at_output_succ :
  forall before scratch current begin output,
    0 <= begin -> begin <= output ->
    output < Zlength before ->
    Zlength current = Zlength before ->
    CopyPrefix before scratch current begin output ->
    CopyPrefix before scratch (replace_Znth output (Znth output scratch 0) current) begin (output + 1).
Proof.
  unfold CopyPrefix.
  intros before scratch current begin output begin_nonneg begin_output output_before current_length old_copy position position_range.
  destruct (Z.lt_trichotomy position output) as [before_output | [at_output | after_output]].
  - rewrite (Znth_replace_Znth_Diff 0 current output position (Znth output scratch 0)) by lia.
    assert (old_lt : Z.ltb position output = true) by (apply Z.ltb_lt; lia).
    assert (new_lt : Z.ltb position (output + 1) = true) by (apply Z.ltb_lt; lia).
    assert (old_case := old_copy position position_range).
    rewrite old_lt in old_case.
    rewrite new_lt.
    exact old_case.
  - subst position.
    rewrite (Znth_replace_Znth_Same 0 current output (Znth output scratch 0)) by lia.
    assert (lower : Z.leb begin output = true) by (apply Z.leb_le; lia).
    assert (upper : Z.ltb output (output + 1) = true) by (apply Z.ltb_lt; lia).
    rewrite lower, upper; reflexivity.
  - rewrite (Znth_replace_Znth_Diff 0 current output position (Znth output scratch 0)) by lia.
    assert (old_lt : Z.ltb position output = false) by (apply Z.ltb_ge; lia).
    assert (new_lt : Z.ltb position (output + 1) = false) by (apply Z.ltb_ge; lia).
    assert (old_case := old_copy position position_range).
    rewrite old_lt in old_case.
    rewrite new_lt.
    exact old_case.
Qed.

Lemma proof_of_sort_count_entail_wit_5 : sort_count_entail_wit_5.
Proof.
  unfold sort_count_entail_wit_5.
  left.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  assert (value_range : 0 <= Znth output scratch_values 0 < count)
    by (apply IndexValues_at with (order := scratch_values) (count := count); assumption || lia).
  assert (copy_post : CopyPrefix merged_order scratch_values
      (replace_Znth output (Znth output scratch_values 0) order_values) begin (output + 1))
    by (exact (CopyPrefix_replace_at_output_succ merged_order scratch_values order_values begin output
        PreH4 PreH22 ltac:(lia) ltac:(lia) PreH21)).
  assert (updated_length : Zlength (replace_Znth output (Znth output scratch_values 0) order_values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption).
  assert (updated_index : IndexValues (replace_Znth output (Znth output scratch_values 0) order_values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  rewrite <- PreH18.
  Exists (replace_Znth output (Znth output scratch_values 0) order_values) scratch_values merged_order.
  qcp_fast_parts ltac:(first
    [ lia
    | rewrite PreH7; exact updated_index
    | rewrite PreH7; exact PreH14
    | exact PreH19
    | exact PreH20
    | exact copy_post
    | reflexivity
    | qcp_try_arith ]).
Qed.

Lemma proof_of_sort_count_return_wit_1 : sort_count_return_wit_1.
Proof.
  unfold sort_count_return_wit_1.
  right.
  intros.
  assert (output_finish : output = finish) by lia.
  subst output.
  assert (cross_eq : CrossPrefix key_values merged_order begin middle finish =
      CrossPrefix key_values original_order begin middle finish)
    by (apply CrossPrefix_same_permuted_halves with (original := original_order) (current := merged_order);
        assumption || lia).
  assert (full_split_original := SliceInversions_split key_values original_order
    begin middle finish ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite PreH8; lia)).
  assert (answer_eq : answer = SliceInversions key_values original_order begin finish % 99999997).
  { rewrite PreH26.
    rewrite cross_eq.
    rewrite full_split_original.
    reflexivity. }
  assert (sort_result : SortResult key_values original_order order_values begin finish).
  { apply SortResult_after_complete_merge_copy with
      (order := merged_order) (scratch := scratch_values)
      (middle := middle);
      assumption || lia. }
  qcp_fast_parts ltac:(first
    [ exact answer_eq
    | exact sort_result
    | reflexivity ]).
Qed.

Lemma proof_of_sort_count_return_wit_2 : sort_count_return_wit_2.
Proof.
  unfold sort_count_return_wit_2.
  right.
  intros.
  assert (inv_zero : SliceInversions key_values original_order begin finish = 0)
    by (apply SliceInversions_len_le_one; assumption || lia).
  assert (sort_result : SortResult key_values original_order original_order begin finish)
    by (apply SortResult_self_len_le_one; assumption || lia).
  assert (answer_eq : 0 = SliceInversions key_values original_order begin finish % 99999997).
  { rewrite inv_zero; reflexivity. }
  qcp_fast_parts ltac:(first
    [ exact answer_eq
    | exact sort_result
    | reflexivity ]).
Qed.

Lemma proof_of_sort_count_partial_solve_wit_1_pure : sort_count_partial_solve_wit_1_pure.
Proof.
  unfold sort_count_partial_solve_wit_1_pure.
  right.
  intros.
  assert (middle_bounds := middle_split_bounds begin finish count
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  qcp_fast_parts ltac:(first [lia | qcp_try_arith]).
Qed.

Lemma proof_of_sort_count_partial_solve_wit_2_pure : sort_count_partial_solve_wit_2_pure.
Proof.
  unfold sort_count_partial_solve_wit_2_pure.
  right.
  intros.
  assert (middle_bounds := middle_finish_bounds begin finish
    ltac:(lia) ltac:(lia) ltac:(lia)).
  qcp_fast_parts ltac:(first [lia | qcp_try_arith]).
Qed.

Lemma IdentityPrefix_replace_at_succ :
  forall values index,
    0 <= index -> index < Zlength values ->
    IdentityPrefix values index ->
    IdentityPrefix (replace_Znth index index values) (index + 1).
Proof.
  unfold IdentityPrefix.
  intros values index index_nonneg index_length old_prefix position position_range.
  destruct (Z.lt_trichotomy position index) as [before | [at_index | after]].
  - rewrite (Znth_replace_Znth_Diff 0 values index position index) by lia.
    apply old_prefix; lia.
  - subst position.
    rewrite (Znth_replace_Znth_Same 0 values index index) by lia.
    reflexivity.
  - lia.
Qed.

Lemma proof_of_build_identity_entail_wit_1 : build_identity_entail_wit_1.
Proof.
  unfold build_identity_entail_wit_1.
  right.
  intros.
  qcp_fast_parts ltac:(unfold IdentityPrefix; intros; lia).
Qed.

Lemma proof_of_build_identity_entail_wit_2 : build_identity_entail_wit_2.
Proof.
  unfold build_identity_entail_wit_2.
  right.
  intros.
  assert (identity_post : IdentityPrefix (replace_Znth index index values) (index + 1))
    by (apply IdentityPrefix_replace_at_succ; assumption || lia).
  assert (values_post : IndexValues (replace_Znth index index values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  assert (length_post : Zlength (replace_Znth index index values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption || lia).
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply _derivable1_andp_intros.
      * apply dump_spatial_left. exact identity_post.
      * apply dump_spatial_left. exact values_post.
    + apply dump_spatial_left. exact length_post.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_build_identity_return_wit_1 : build_identity_return_wit_1.
Proof.
  unfold build_identity_return_wit_1.
  right.
  intros.
  assert (index_count : index = count) by lia.
  subst index.
  qcp_fast_parts ltac:(exact PreH8).
Qed.

Lemma sublist_full {A : Type} (default : A) :
  forall xs : list A, sublist 0 (Zlength xs) xs = xs.
Proof.
  intros xs.
  pose proof (Zlength_nonneg xs) as length_nonneg.
  assert (full_bounds : 0 <= 0 <= Zlength xs /\ Zlength xs <= Zlength xs) by lia.
  pose proof (Zlength_sublist 0 (Zlength xs) xs full_bounds) as slice_length_raw.
  apply (proj2 (list_eq_ext (sublist 0 (Zlength xs) xs) xs default)).
  split.
  - lia.
  - intros index index_range.
    assert (slice_length : Zlength (sublist 0 (Zlength xs) xs) = Zlength xs) by lia.
    assert (index_bound : 0 <= index < Zlength xs)
      by (rewrite slice_length in index_range; exact index_range).
    rewrite (Znth_sublist default 0 index (Zlength xs) xs ltac:(lia)) by lia.
    replace (index + 0) with index by lia.
    reflexivity.
Qed.

Lemma IdentityPrefix_eq_IdentityOrder :
  forall values count,
    0 <= count -> Zlength values = count -> IdentityPrefix values count ->
    values = IdentityOrder count.
Proof.
  intros values count count_nonneg values_length identity_prefix.
  unfold IdentityOrder.
  apply (proj2 (list_eq_ext values (map Z.of_nat (seq 0 (Z.to_nat count))) 0)).
  split.
  - rewrite values_length.
    rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq.
    rewrite Z2Nat.id by lia.
    reflexivity.
  - intros index index_range.
    assert (map_length : Zlength (map Z.of_nat (seq 0 (Z.to_nat count))) = count).
    { rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq.
      rewrite Z2Nat.id by lia; reflexivity. }
    assert (index_bound : 0 <= index < count)
      by (rewrite values_length in index_range; exact index_range).
    assert (seq_start : seq (Z.to_nat 0) (Z.to_nat count) = seq 0 (Z.to_nat count)) by reflexivity.
    rewrite <- seq_start.
    rewrite (Znth_map_Z_seq 0 count index) by lia.
    rewrite (identity_prefix index index_bound).
    lia.
Qed.

Lemma SortedRanking_from_SortResult_identity :
  forall keys original current count,
    0 <= count -> Zlength keys = count ->
    Zlength original = count -> Zlength current = count ->
    IdentityPrefix original count ->
    SortResult keys original current 0 count ->
    SortedRanking keys current.
Proof.
  intros keys original current count count_nonneg keys_length original_length current_length
    identity_prefix sort_result.
  unfold SortResult in sort_result.
  destruct sort_result as [sorted [slice_perm outside]].
  unfold SlicePermutation in slice_perm.
  assert (original_slice : sublist 0 count original = original)
    by (rewrite <- original_length; exact (sublist_full 0 original)).
  assert (current_slice : sublist 0 count current = current)
    by (rewrite <- current_length; exact (sublist_full 0 current)).
  rewrite original_slice, current_slice in slice_perm.
  assert (original_eq := IdentityPrefix_eq_IdentityOrder original count
    count_nonneg original_length identity_prefix).
  unfold SortedRanking.
  split.
  - rewrite keys_length.
    rewrite <- original_eq.
    apply Permutation_sym; exact slice_perm.
  - rewrite keys_length; exact sorted.
Qed.

Lemma Permutation_Zlength :
  forall {A : Type} (xs ys : list A), Permutation xs ys -> Zlength xs = Zlength ys.
Proof.
  intros A xs ys perm.
  induction perm as [| value xs ys perm ih | value₁ value₂ xs | xs ys zs perm_xy ih_xy perm_yz ih_yz].
  - reflexivity.
  - repeat rewrite Zlength_cons; unfold Z.succ; lia.
  - repeat rewrite Zlength_cons; unfold Z.succ; lia.
  - lia.
Qed.

Lemma Zlength_IdentityOrder_nonneg :
  forall count, 0 <= count -> Zlength (IdentityOrder count) = count.
Proof.
  intros count count_nonneg.
  unfold IdentityOrder.
  rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq.
  apply Z2Nat.id; exact count_nonneg.
Qed.

Lemma IdentityOrder_NoDup :
  forall count : Z, NoDup (IdentityOrder count).
Proof.
  intros count.
  unfold IdentityOrder.
  apply (proj2 (NoDup_nth (A := Z) (map Z.of_nat (seq 0 (Z.to_nat count))) 0)).
  intros i j i_bound j_bound equal_values.
  assert (map_length : length (map Z.of_nat (seq 0 (Z.to_nat count))) = Z.to_nat count)
    by (rewrite length_map, length_seq; reflexivity).
  rewrite map_length in i_bound, j_bound.
  rewrite (map_nth_len nat Z Z.of_nat (seq 0 (Z.to_nat count)) i 0 0%nat) in equal_values
    by (rewrite length_seq; exact i_bound).
  rewrite (map_nth_len nat Z Z.of_nat (seq 0 (Z.to_nat count)) j 0 0%nat) in equal_values
    by (rewrite length_seq; exact j_bound).
  rewrite seq_nth in equal_values by exact i_bound.
  rewrite seq_nth in equal_values by exact j_bound.
  simpl in equal_values.
  exact (Nat2Z.inj i j equal_values).
Qed.

Lemma NoDup_Znth_injective :
  forall values i j,
    NoDup values -> 0 <= i < Zlength values -> 0 <= j < Zlength values ->
    Znth i values 0 = Znth j values 0 -> i = j.
Proof.
  intros values i j no_duplicates i_range j_range equal_values.
  assert (i_nat_raw : (Z.to_nat i < Z.to_nat (Zlength values))%nat).
  { apply (proj1 (Z2Nat.inj_lt i (Zlength values) ltac:(lia) ltac:(apply Zlength_nonneg))).
    exact (proj2 i_range). }
  assert (j_nat_raw : (Z.to_nat j < Z.to_nat (Zlength values))%nat).
  { apply (proj1 (Z2Nat.inj_lt j (Zlength values) ltac:(lia) ltac:(apply Zlength_nonneg))).
    exact (proj2 j_range). }
  assert (i_nat : (Z.to_nat i < length values)%nat).
  { rewrite Zlength_correct in i_nat_raw; rewrite Nat2Z.id in i_nat_raw; exact i_nat_raw. }
  assert (j_nat : (Z.to_nat j < length values)%nat).
  { rewrite Zlength_correct in j_nat_raw; rewrite Nat2Z.id in j_nat_raw; exact j_nat_raw. }
  unfold Znth in equal_values.
  assert (nat_equal := (proj1 (NoDup_nth (A := Z) values 0) no_duplicates
    (Z.to_nat i) (Z.to_nat j) i_nat j_nat equal_values)).
  apply f_equal with (f := Z.of_nat) in nat_equal.
  rewrite Z2Nat.id in nat_equal by lia.
  rewrite Z2Nat.id in nat_equal by lia.
  exact nat_equal.
Qed.

Lemma SortedRanking_index_injective :
  forall keys order i j,
    SortedRanking keys order ->
    0 <= i < Zlength order -> 0 <= j < Zlength order ->
    Znth i order 0 = Znth j order 0 -> i = j.
Proof.
  intros keys order i j ranking i_range j_range equal_values.
  unfold SortedRanking in ranking.
  destruct ranking as [order_perm sorted].
  assert (identity_no_dup := IdentityOrder_NoDup (Zlength keys)).
  assert (order_no_dup : NoDup order)
    by (eapply Permutation_NoDup; [apply Permutation_sym; exact order_perm | exact identity_no_dup]).
  exact (NoDup_Znth_injective order i j order_no_dup i_range j_range equal_values).
Qed.

Lemma Znth_in_full {A : Type} (default : A) :
  forall xs i, 0 <= i < Zlength xs -> In (Znth i xs default) xs.
Proof.
  intros xs i i_range.
  assert (i_nat_raw : (Z.to_nat i < Z.to_nat (Zlength xs))%nat).
  { apply (proj1 (Z2Nat.inj_lt i (Zlength xs) ltac:(lia) ltac:(apply Zlength_nonneg))).
    exact (proj2 i_range). }
  assert (i_nat : (Z.to_nat i < length xs)%nat).
  { rewrite Zlength_correct in i_nat_raw; rewrite Nat2Z.id in i_nat_raw; exact i_nat_raw. }
  unfold Znth.
  apply nth_In.
  exact i_nat.
Qed.

Lemma SortedRanking_value_bounds :
  forall keys order position,
    SortedRanking keys order -> 0 <= position < Zlength order ->
    0 <= Znth position order 0 < Zlength keys.
Proof.
  intros keys order position ranking position_range.
  unfold SortedRanking in ranking.
  destruct ranking as [order_perm sorted].
  assert (value_in_order : In (Znth position order 0) order)
    by (apply Znth_in_full; exact position_range).
  assert (value_in_identity : In (Znth position order 0) (IdentityOrder (Zlength keys)))
    by (eapply Permutation_in; [exact order_perm | exact value_in_order]).
  unfold IdentityOrder in value_in_identity.
  assert (seq_start : seq (Z.to_nat 0) (Z.to_nat (Zlength keys)) =
      seq 0 (Z.to_nat (Zlength keys))) by reflexivity.
  rewrite <- seq_start in value_in_identity.
  pose proof (In_map_seq_Z_bounds 0 (Zlength keys) (Znth position order 0)
    ltac:(lia) ltac:(apply Zlength_nonneg) value_in_identity) as value_bounds.
  lia.
Qed.

Lemma RankPrefix_replace_at_succ :
  forall keys first_order second_order paired rank first_position second_position count,
    0 <= count -> Zlength keys = count -> Zlength first_order = count ->
    Zlength second_order = count -> Zlength paired = count ->
    0 <= rank -> rank < count ->
    SortedRanking keys first_order ->
    RankPrefix first_order second_order paired rank ->
    0 <= first_position -> first_position < count ->
    first_position = Znth rank first_order 0 ->
    second_position = Znth rank second_order 0 ->
    RankPrefix first_order second_order
      (replace_Znth first_position second_position paired) (rank + 1).
Proof.
  intros keys first_order second_order paired rank first_position second_position count
    count_nonneg keys_length first_length second_length paired_length rank_nonneg rank_count
    first_ranking old_prefix first_position_nonneg first_position_count
    first_position_eq second_position_eq.
  unfold RankPrefix in old_prefix |- *.
  intros position position_range.
  destruct (Z.lt_trichotomy position rank) as [before | [at_rank | after]].
  - assert (position_first_range : 0 <= position < Zlength first_order)
      by (rewrite first_length; lia).
    assert (rank_first_range : 0 <= rank < Zlength first_order)
      by (rewrite first_length; lia).
    assert (read_distinct : Znth position first_order 0 <> first_position).
    { intro same_position.
      assert (position_eq_rank : position = rank)
        by (apply SortedRanking_index_injective with (keys := keys) (order := first_order);
          [ exact first_ranking | exact position_first_range | exact rank_first_range
          | rewrite first_position_eq in same_position; exact same_position ]).
      lia. }
    assert (replace_diff :
        Znth (Znth position first_order 0)
          (replace_Znth first_position second_position paired) 0 =
        Znth (Znth position first_order 0) paired 0).
    { assert (read_value_bounds := SortedRanking_value_bounds keys first_order position
          first_ranking position_first_range).
      assert (read_paired_bound : 0 <= Znth position first_order 0 < Zlength paired)
        by (rewrite keys_length in read_value_bounds; lia).
      apply Znth_replace_Znth_Diff.
      - lia.
      - exact read_paired_bound.
      - first
        [ exact read_distinct
        | intro equal_indices; apply read_distinct; exact (eq_sym equal_indices) ]. }
    rewrite replace_diff.
    exact (old_prefix position ltac:(lia)).
  - subst position.
    rewrite <- first_position_eq.
    rewrite <- second_position_eq.
    rewrite (Znth_replace_Znth_Same 0 paired first_position second_position) by lia.
    reflexivity.
  - lia.
Qed.

Lemma proof_of_matchsticks_entail_wit_1 : matchsticks_entail_wit_1.
Proof.
  unfold matchsticks_entail_wit_1.
  right.
  intros.
  assert (rank_empty : RankPrefix order_values order_values_2 initial_paired 0)
    by (unfold RankPrefix; intros rank rank_range; lia).
  assert (second_ranking : SortedRanking second_values order_values_2)
    by (apply SortedRanking_from_SortResult_identity with
      (original := after_2) (count := count);
      assumption || lia).
  assert (first_ranking : SortedRanking first_values order_values)
    by (apply SortedRanking_from_SortResult_identity with
      (original := after) (count := count);
      assumption || lia).
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply _derivable1_andp_intros.
      * apply dump_spatial_left; exact rank_empty.
      * apply dump_spatial_left; exact second_ranking.
    + apply dump_spatial_left; exact first_ranking.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_matchsticks_entail_wit_2 : matchsticks_entail_wit_2.
Proof.
  unfold matchsticks_entail_wit_2.
  right.
  intros.
  assert (second_bounds := PreH15 rank ltac:(rewrite PreH11; lia)).
  assert (first_bounds := PreH14 rank ltac:(rewrite PreH10; lia)).
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply _derivable1_andp_intros.
      * apply _derivable1_andp_intros.
        -- apply dump_spatial_left; exact (proj2 second_bounds).
        -- apply dump_spatial_left; exact (proj1 second_bounds).
      * apply dump_spatial_left; exact (proj2 first_bounds).
    + apply dump_spatial_left; exact (proj1 first_bounds).
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_matchsticks_entail_wit_3 : matchsticks_entail_wit_3.
Proof.
  unfold matchsticks_entail_wit_3.
  right.
  intros.
  assert (rank_post : RankPrefix first_indices second_indices
      (replace_Znth first_position second_position paired_values) (rank + 1))
    by (apply RankPrefix_replace_at_succ with
      (keys := first_values) (count := count);
      assumption || lia).
  assert (values_post : IndexValues
      (replace_Znth first_position second_position paired_values) count)
    by (apply IndexValues_replace_Znth; assumption || lia).
  assert (length_post : Zlength
      (replace_Znth first_position second_position paired_values) = count)
    by (apply Zlength_replace_Znth_value with (count := count); assumption || lia).
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply _derivable1_andp_intros.
      * apply dump_spatial_left; exact rank_post.
      * apply dump_spatial_left; exact values_post.
    + apply dump_spatial_left; exact length_post.
  - apply derivable1_andp_elim2.
Qed.

Lemma IdentityOrder_value_in :
  forall count value, 0 <= value < count -> In value (IdentityOrder count).
Proof.
  intros count value value_range.
  assert (identity_length : Zlength (IdentityOrder count) = count).
  { unfold IdentityOrder.
    rewrite Zlength_correct; repeat rewrite length_map; rewrite length_seq.
    apply Z2Nat.id; lia. }
  assert (membership : In (Znth value (IdentityOrder count) 0) (IdentityOrder count))
    by (apply Znth_in_full; rewrite identity_length; exact value_range).
  unfold IdentityOrder in membership.
  assert (seq_start : seq (Z.to_nat 0) (Z.to_nat count) = seq 0 (Z.to_nat count)) by reflexivity.
  rewrite <- seq_start in membership.
  rewrite (Znth_map_Z_seq 0 count value) in membership by lia.
  replace (0 + value) with value in membership by lia.
  exact membership.
Qed.

Lemma Permutation_identity_preimage :
  forall order count value,
    Zlength order = count ->
    Permutation order (IdentityOrder count) ->
    0 <= value < count ->
    exists position, 0 <= position < count /\ Znth position order 0 = value.
Proof.
  intros order count value order_length order_perm value_range.
  assert (value_in_identity : In value (IdentityOrder count))
    by (apply IdentityOrder_value_in; exact value_range).
  assert (value_in_order : In value order)
    by (eapply Permutation_in; [apply Permutation_sym; exact order_perm | exact value_in_identity]).
  destruct (In_nth (A := Z) order value 0 value_in_order) as [position [position_bound position_value]].
  exists (Z.of_nat position).
  assert (position_length : 0 <= Z.of_nat position < Zlength order).
  { split.
    - apply Nat2Z.is_nonneg.
    - rewrite Zlength_correct.
      apply Nat2Z.inj_lt.
      exact position_bound. }
  split.
  - rewrite order_length in position_length; exact position_length.
  - unfold Znth.
    rewrite Nat2Z.id.
    exact position_value.
Qed.

Lemma SortedRanking_height_lt_iff :
  forall keys order i j,
    DistinctHeights keys -> SortedRanking keys order ->
    0 <= i < Zlength order -> 0 <= j < Zlength order ->
    (Znth (Znth i order 0) keys 0 < Znth (Znth j order 0) keys 0 <-> i < j).
Proof.
  intros keys order i j distinct ranking i_range j_range.
  unfold DistinctHeights in distinct.
  assert (key_i_range := SortedRanking_value_bounds keys order i ranking i_range).
  assert (key_j_range := SortedRanking_value_bounds keys order j ranking j_range).
  unfold SortedRanking in ranking.
  destruct ranking as [order_perm sorted].
  assert (ranking_restored : SortedRanking keys order)
    by (unfold SortedRanking; split; [exact order_perm | exact sorted]).
  assert (identity_length : Zlength (IdentityOrder (Zlength keys)) = Zlength keys)
    by (apply Zlength_IdentityOrder_nonneg; apply Zlength_nonneg).
  assert (order_perm_length := Permutation_Zlength order (IdentityOrder (Zlength keys)) order_perm).
  assert (order_keys_length : Zlength order = Zlength keys) by lia.
  unfold SortedSlice in sorted.
  split.
  - intro value_lt.
    destruct (Z.lt_trichotomy i j) as [i_j | [i_eq_j | j_i]].
    + exact i_j.
    + subst j; lia.
    + assert (reverse_le := sorted j i ltac:(lia) ltac:(rewrite <- order_keys_length; lia)).
      lia.
  - intro i_j.
    assert (value_le := sorted i j ltac:(lia) ltac:(rewrite <- order_keys_length; lia)).
    assert (value_ne : Znth (Znth i order 0) keys 0 <> Znth (Znth j order 0) keys 0).
    { intro value_eq.
      assert (index_eq : Znth i order 0 = Znth j order 0)
        by (apply NoDup_Znth_injective with (values := keys)
          (i := Znth i order 0) (j := Znth j order 0);
          [exact distinct | exact key_i_range | exact key_j_range | exact value_eq]).
      assert (ij_eq : i = j)
        by (apply SortedRanking_index_injective with (keys := keys) (order := order);
          [exact ranking_restored | exact i_range | exact j_range | exact index_eq]).
      lia. }
    lia.
Qed.

Lemma RankPairing_from_full_rank_prefix :
  forall first_values second_values first_order second_order paired count,
    0 <= count -> Zlength first_values = count -> Zlength second_values = count ->
    Zlength first_order = count -> Zlength second_order = count -> Zlength paired = count ->
    DistinctHeights first_values -> DistinctHeights second_values ->
    SortedRanking first_values first_order -> SortedRanking second_values second_order ->
    RankPrefix first_order second_order paired count ->
    RankPairing first_values second_values paired.
Proof.
  intros first_values second_values first_order second_order paired count
    count_nonneg first_length second_length first_order_length second_order_length paired_length
    first_distinct second_distinct first_ranking second_ranking full_prefix.
  assert (first_order_length_nat : Z.of_nat (length first_order) = count)
    by (rewrite <- Zlength_correct; exact first_order_length).
  assert (second_order_length_nat : Z.of_nat (length second_order) = count)
    by (rewrite <- Zlength_correct; exact second_order_length).
  unfold RankPrefix in full_prefix.
  assert (pair_map_eq : map (fun position : Z => Znth position paired 0) first_order = second_order).
  { assert (pair_map_length : Zlength (map (fun position : Z => Znth position paired 0) first_order) = count).
    { repeat rewrite Zlength_correct; rewrite length_map; lia. }
    apply (proj2 (list_eq_ext
      (map (fun position : Z => Znth position paired 0) first_order) second_order 0)).
    split.
    - rewrite pair_map_length, second_order_length; reflexivity.
    - intros index index_range.
      assert (index_count : 0 <= index < count)
        by (rewrite pair_map_length in index_range; exact index_range).
      rewrite (Znth_map (fun position : Z => Znth position paired 0) first_order index 0 0)
        by (rewrite first_order_length; exact index_count).
      exact (full_prefix index index_count). }
  assert (pair_map_identity_eq :
      map (fun position : Z => Znth position paired 0) (IdentityOrder count) = paired).
  { assert (sublist_full_paired : sublist 0 count paired = paired)
      by (rewrite <- paired_length; exact (sublist_full 0 paired)).
    assert (seq_equality := sublist_eq_map_seq_Znth 0 paired 0 count
      ltac:(lia) ltac:(lia) ltac:(lia)).
    replace (count - 0) with count in seq_equality by lia.
    unfold IdentityOrder.
    assert (seq_start : seq (Z.to_nat 0) (Z.to_nat count) = seq 0 (Z.to_nat count)) by reflexivity.
    rewrite <- seq_start.
    rewrite <- seq_equality.
    exact sublist_full_paired. }
  unfold SortedRanking in first_ranking, second_ranking.
  destruct first_ranking as [first_perm first_sorted].
  destruct second_ranking as [second_perm second_sorted].
  assert (first_perm_count : Permutation first_order (IdentityOrder count))
    by (rewrite <- first_length; exact first_perm).
  assert (second_perm_count : Permutation second_order (IdentityOrder count))
    by (rewrite <- second_length; exact second_perm).
  assert (map_perm : Permutation
      (map (fun position : Z => Znth position paired 0) first_order)
      (map (fun position : Z => Znth position paired 0) (IdentityOrder count)))
    by (apply Permutation_map; exact first_perm_count).
  rewrite pair_map_eq, pair_map_identity_eq in map_perm.
  assert (paired_second : Permutation paired second_order)
    by (apply Permutation_sym; exact map_perm).
  assert (paired_identity : Permutation paired (IdentityOrder count))
    by (apply Permutation_trans with (l' := second_order); [exact paired_second | exact second_perm_count]).
  unfold RankPairing.
  split.
  - rewrite first_length, paired_length; reflexivity.
  - split.
    + rewrite first_length; exact paired_identity.
    + intros left right left_range right_range.
      assert (first_ranking_restored : SortedRanking first_values first_order)
        by (unfold SortedRanking; split; [exact first_perm | exact first_sorted]).
      assert (second_ranking_restored : SortedRanking second_values second_order)
        by (unfold SortedRanking; split; [exact second_perm | exact second_sorted]).
      assert (left_count : 0 <= left < count)
        by (rewrite first_length in left_range; exact left_range).
      assert (right_count : 0 <= right < count)
        by (rewrite first_length in right_range; exact right_range).
      destruct (Permutation_identity_preimage first_order count left
        first_order_length first_perm_count left_count) as [left_rank [left_rank_range left_index_eq]].
      destruct (Permutation_identity_preimage first_order count right
        first_order_length first_perm_count right_count) as [right_rank [right_rank_range right_index_eq]].
      assert (left_paired := full_prefix left_rank left_rank_range).
      assert (right_paired := full_prefix right_rank right_rank_range).
      rewrite left_index_eq in left_paired.
      rewrite right_index_eq in right_paired.
      assert (first_iff :
          (Znth left first_values 0 < Znth right first_values 0 <-> left_rank < right_rank)).
      { rewrite <- left_index_eq, <- right_index_eq.
        apply SortedRanking_height_lt_iff;
          [exact first_distinct | exact first_ranking_restored | ..];
          rewrite first_order_length; assumption. }
      assert (second_iff :
          (Znth (Znth left paired 0) second_values 0 <
           Znth (Znth right paired 0) second_values 0 <-> left_rank < right_rank)).
      { rewrite left_paired, right_paired.
        apply SortedRanking_height_lt_iff;
          [exact second_distinct | exact second_ranking_restored | ..];
          rewrite second_order_length; assumption. }
      rewrite first_iff, second_iff.
      reflexivity.
Qed.

Lemma SliceInversions_identity_full :
  forall keys order count,
    0 <= count -> Zlength keys = count -> Zlength order = count ->
    IdentityPrefix order count ->
    SliceInversions keys order 0 count = InversionCount keys.
Proof.
  intros keys order count count_nonneg keys_length order_length order_identity.
  unfold SliceInversions, KeySequence.
  assert (order_full : sublist 0 count order = order)
    by (rewrite <- order_length; exact (sublist_full 0 order)).
  rewrite order_full.
  assert (order_identity_eq := IdentityPrefix_eq_IdentityOrder order count
    count_nonneg order_length order_identity).
  rewrite order_identity_eq.
  assert (keys_full : sublist 0 count keys = keys)
    by (rewrite <- keys_length; exact (sublist_full 0 keys)).
  assert (seq_equality := sublist_eq_map_seq_Znth 0 keys 0 count
    ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (count - 0) with count in seq_equality by lia.
  unfold IdentityOrder.
  assert (seq_start : seq (Z.to_nat 0) (Z.to_nat count) = seq 0 (Z.to_nat count)) by reflexivity.
  rewrite <- seq_start.
  rewrite <- seq_equality.
  rewrite keys_full.
  reflexivity.
Qed.

Lemma KeySequence_identity_full :
  forall keys count,
    Zlength keys = count ->
    KeySequence keys (IdentityOrder count) = keys.
Proof.
  intros keys count keys_length.
  assert (count_nonneg : 0 <= count) by (pose proof (Zlength_nonneg keys); lia).
  assert (keys_full : sublist 0 count keys = keys)
    by (rewrite <- keys_length; exact (sublist_full 0 keys)).
  assert (seq_equality := sublist_eq_map_seq_Znth 0 keys 0 count
    ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (count - 0) with count in seq_equality by lia.
  unfold KeySequence, IdentityOrder.
  assert (seq_start : seq (Z.to_nat 0) (Z.to_nat count) = seq 0 (Z.to_nat count)) by reflexivity.
  rewrite <- seq_start.
  rewrite <- seq_equality.
  exact keys_full.
Qed.

Lemma KeySequence_app :
  forall keys left right,
    KeySequence keys (left ++ right) =
    KeySequence keys left ++ KeySequence keys right.
Proof.
  intros keys left right.
  unfold KeySequence.
  rewrite map_app.
  reflexivity.
Qed.

Lemma KeySequence_cons :
  forall keys index rest,
    KeySequence keys (index :: rest) = Znth index keys 0 :: KeySequence keys rest.
Proof.
  intros keys index rest; reflexivity.
Qed.

Lemma Permutation_KeySequence :
  forall keys order count,
    Zlength keys = count ->
    Permutation order (IdentityOrder count) ->
    Permutation (KeySequence keys order) keys.
Proof.
  intros keys order count keys_length order_perm.
  assert (mapped : Permutation (KeySequence keys order) (KeySequence keys (IdentityOrder count)))
    by (unfold KeySequence; apply Permutation_map; exact order_perm).
  rewrite (KeySequence_identity_full keys count keys_length) in mapped.
  exact mapped.
Qed.

Fixpoint PairInversionCount (values : list Z) : Z :=
  match values with
  | nil => 0
  | cons head tail =>
      fold_right (fun value total => total + if Z.ltb value head then 1 else 0) 0 tail +
      PairInversionCount tail
  end.

Lemma fold_predicate_direct_filter :
  forall (predicate : Z -> bool) (values : list Z),
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 values =
    fold_right (fun _ total => total + 1) 0 (filter predicate values).
Proof.
  intros predicate values.
  induction values as [| value rest induction_step].
  - reflexivity.
  - simpl.
    destruct (predicate value).
    + simpl.
      lia.
    + assert (zero_removed :
          fold_right (fun value total => total + if predicate value then 1 else 0) 0 rest + 0 =
          fold_right (fun _ total => total + 1) 0 (filter predicate rest)).
      { lia. }
      exact zero_removed.
Qed.

Lemma fold_predicate_order_perm :
  forall (predicate : Z -> bool) (xs ys : list Z),
    Permutation xs ys ->
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 xs =
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 ys.
Proof.
  intros predicate xs ys permutation.
  induction permutation as
    [| value xs ys permutation induction_step
    | left_value right_value xs
    | xs ys zs permutation_xy induction_xy permutation_yz induction_yz].
  - reflexivity.
  - simpl.
    rewrite induction_step.
    destruct (predicate value); simpl; lia.
  - simpl.
    destruct (predicate left_value), (predicate right_value); simpl; lia.
  - lia.
Qed.

Lemma fold_predicate_count :
  forall (predicate : Z -> bool) (values : list Z),
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 values =
    Z.of_nat (length (filter predicate values)).
Proof.
  intros predicate values.
  rewrite fold_predicate_direct_filter.
  rewrite fold_ones_Zlength.
  rewrite Zlength_correct.
  reflexivity.
Qed.

Lemma PairInversionCount_eq :
  forall values, PairInversionCount values = InversionCount values.
Proof.
  induction values as [| head tail induction_step].
  - reflexivity.
  - simpl.
    rewrite fold_predicate_count.
    rewrite induction_step.
    reflexivity.
Qed.

Lemma fold_predicate_add_acc :
  forall (predicate : Z -> bool) (values : list Z) (accumulator : Z),
    fold_right (fun value total => total + if predicate value then 1 else 0) accumulator values =
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 values + accumulator.
Proof.
  intros predicate values.
  induction values as [| value rest induction_step].
  - intro accumulator; simpl; lia.
  - intro accumulator; simpl.
    rewrite induction_step.
    destruct (predicate value); simpl; lia.
Qed.

Lemma PairInversionCount_app_snoc :
  forall values last_value,
    PairInversionCount (values ++ cons last_value nil) =
    PairInversionCount values +
    fold_right (fun value total => total + if Z.ltb last_value value then 1 else 0) 0 values.
Proof.
  induction values as [| head tail induction_step].
  - intros last_value; simpl; lia.
  - intros last_value; simpl.
    rewrite fold_right_app.
    rewrite fold_predicate_add_acc.
    simpl.
    rewrite induction_step.
    destruct (Z.ltb last_value head); simpl; lia.
Qed.

Lemma fold_predicate_adjacent :
  forall (predicate : Z -> bool) prefix left_value right_value suffix,
    fold_right (fun value total => total + if predicate value then 1 else 0) 0
      (prefix ++ left_value :: right_value :: suffix) =
    fold_right (fun value total => total + if predicate value then 1 else 0) 0
      (prefix ++ right_value :: left_value :: suffix).
Proof.
  intros predicate prefix.
  induction prefix as [| front prefix induction_step].
  - intros left_value right_value suffix; simpl.
    destruct (predicate left_value), (predicate right_value); simpl; lia.
  - intros left_value right_value suffix; simpl.
    rewrite induction_step.
    destruct (predicate front); simpl; lia.
Qed.

Lemma PairInversionCount_adjacent :
  forall prefix left_value right_value suffix,
    PairInversionCount (prefix ++ left_value :: right_value :: suffix) =
    PairInversionCount (prefix ++ right_value :: left_value :: suffix) +
    if Z.ltb right_value left_value then 1 else
    if Z.ltb left_value right_value then -1 else 0.
Proof.
  induction prefix as [| front prefix induction_step].
  - intros left_value right_value suffix.
    simpl.
    destruct (Z.ltb right_value left_value) eqn:right_left.
    + destruct (Z.ltb left_value right_value) eqn:left_right.
      * rewrite Z.ltb_lt in right_left, left_right; lia.
      * lia.
    + destruct (Z.ltb left_value right_value) eqn:left_right.
      * lia.
      * assert (values_eq : left_value = right_value)
          by (apply Z.le_antisymm; apply Z.ltb_ge; assumption).
        subst right_value.
        lia.
  - intros left_value right_value suffix.
    simpl.
    rewrite fold_predicate_adjacent.
    rewrite induction_step.
    lia.
Qed.

Lemma InversionCount_adjacent :
  forall prefix left_value right_value suffix,
    InversionCount (prefix ++ left_value :: right_value :: suffix) =
    InversionCount (prefix ++ right_value :: left_value :: suffix) +
    if Z.ltb right_value left_value then 1 else
    if Z.ltb left_value right_value then -1 else 0.
Proof.
  intros prefix left_value right_value suffix.
  repeat rewrite <- PairInversionCount_eq.
  apply PairInversionCount_adjacent.
Qed.

Lemma AdjacentSwap_inversion_bound :
  forall before after,
    AdjacentSwap before after ->
    InversionCount after <= InversionCount before + 1 /\
    InversionCount before <= InversionCount after + 1.
Proof.
  intros before after [prefix [suffix [left_value [right_value [before_eq after_eq]]]]].
  subst before; subst after.
  pose proof (InversionCount_adjacent prefix left_value right_value suffix) as step_eq.
  destruct (Z.ltb right_value left_value) eqn:right_left.
  - destruct (Z.ltb left_value right_value) eqn:left_right.
    + apply Z.ltb_lt in right_left, left_right; lia.
    + split; lia.
  - destruct (Z.ltb left_value right_value) eqn:left_right.
    + split; lia.
    + split; lia.
Qed.

Lemma AdjacentSwap_perm :
  forall before after, AdjacentSwap before after -> Permutation before after.
Proof.
  intros before after [prefix [suffix [left_value [right_value [before_eq after_eq]]]]].
  subst before; subst after.
  apply Permutation_app_head.
  apply perm_swap.
Qed.

Lemma SwapReach_perm :
  forall steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    Permutation first current_first /\ Permutation second current_second.
Proof.
  intros steps first second current_first current_second reach.
  induction reach as
    [ first second
    | steps first second current_first current_second next_first reach induction_step adjacent
    | steps first second current_first current_second next_second reach induction_step adjacent].
  - split; apply Permutation_refl.
  - destruct induction_step as [first_perm second_perm].
    split.
    + eapply Permutation_trans; [exact first_perm | apply AdjacentSwap_perm; exact adjacent].
    + exact second_perm.
  - destruct induction_step as [first_perm second_perm].
    split.
    + exact first_perm.
    + eapply Permutation_trans; [exact second_perm | apply AdjacentSwap_perm; exact adjacent].
Qed.

Lemma SwapReach_append :
  forall steps steps' first second middle_first middle_second final_first final_second,
    SwapReach steps first second middle_first middle_second ->
    SwapReach steps' middle_first middle_second final_first final_second ->
    SwapReach (steps + steps') first second final_first final_second.
Proof.
  intros steps steps' first second middle_first middle_second final_first final_second first_reach second_reach.
  revert middle_first middle_second final_first final_second first_reach second_reach.
  induction steps' as [| steps' induction_step].
  - intros middle_first middle_second final_first final_second first_reach second_reach.
    inversion second_reach; subst.
    rewrite Nat.add_0_r; exact first_reach.
  - intros middle_first middle_second final_first final_second first_reach second_reach.
    inversion second_reach as
      [| steps0 start_first start_second current_first current_second next_first previous adjacent
      | steps0 start_first start_second current_first current_second next_second previous adjacent].
    + subst steps0; subst start_first; subst start_second; subst next_first; subst current_second.
      replace (steps + S steps')%nat with (S (steps + steps')%nat) by lia.
      apply SwapReach_first with (current_first := current_first).
      * apply induction_step with (middle_first := middle_first) (middle_second := middle_second)
          (final_first := current_first) (final_second := final_second);
          assumption.
      * exact adjacent.
    + subst steps0; subst start_first; subst start_second; subst current_first; subst next_second.
      replace (steps + S steps')%nat with (S (steps + steps')%nat) by lia.
      apply SwapReach_second with (current_second := current_second).
      * apply induction_step with (middle_first := middle_first) (middle_second := middle_second)
          (final_first := final_first) (final_second := current_second);
          assumption.
      * exact adjacent.
Qed.

Lemma SwapReach_inversion_bound :
  forall steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    InversionCount first <= Z.of_nat steps + InversionCount current_first /\
    InversionCount second <= Z.of_nat steps + InversionCount current_second.
Proof.
  intros steps first second current_first current_second reach.
  induction reach as
    [ first second
    | steps first second current_first current_second next_first reach induction_step adjacent
    | steps first second current_first current_second next_second reach induction_step adjacent].
  - simpl; split; lia.
  - rewrite Nat2Z.inj_succ.
    destruct induction_step as [first_bound second_bound].
    destruct (AdjacentSwap_inversion_bound current_first next_first adjacent) as [forward backward].
    split; lia.
  - rewrite Nat2Z.inj_succ.
    destruct induction_step as [first_bound second_bound].
    destruct (AdjacentSwap_inversion_bound current_second next_second adjacent) as [forward backward].
    split; lia.
Qed.

Fixpoint SortedByZ (values : list Z) : Prop :=
  match values with
  | nil => True
  | cons head tail => (forall value, In value tail -> head <= value) /\ SortedByZ tail
  end.

Fixpoint StableInsert (pivot : Z) (values : list Z) : list Z :=
  match values with
  | nil => cons pivot nil
  | cons head tail =>
      if Z.ltb pivot head then cons pivot (cons head tail)
      else cons head (StableInsert pivot tail)
  end.

Fixpoint StableSort (values : list Z) : list Z :=
  match values with
  | nil => nil
  | cons head tail => StableInsert head (StableSort tail)
  end.

Fixpoint StableInsertSwaps (pivot : Z) (values : list Z) : nat :=
  match values with
  | nil => O
  | cons head tail =>
      if Z.ltb pivot head then O else S (StableInsertSwaps pivot tail)
  end.

Fixpoint StableSortSwaps (values : list Z) : nat :=
  match values with
  | nil => O
  | cons head tail => (StableSortSwaps tail + StableInsertSwaps head (StableSort tail))%nat
  end.

Lemma StableInsert_perm :
  forall pivot values, Permutation (StableInsert pivot values) (cons pivot values).
Proof.
  intros pivot values.
  induction values as [| head tail induction_step].
  - simpl; apply Permutation_refl.
  - simpl.
    destruct (Z.ltb pivot head).
    + apply Permutation_refl.
    + apply Permutation_trans with (l' := cons head (cons pivot tail)).
      * apply perm_skip; exact induction_step.
      * apply perm_swap.
Qed.

Lemma StableSort_perm :
  forall values, Permutation (StableSort values) values.
Proof.
  induction values as [| head tail induction_step].
  - simpl; apply Permutation_refl.
  - simpl.
    eapply Permutation_trans.
    + apply StableInsert_perm.
    + apply perm_skip; exact induction_step.
Qed.

Lemma StableInsert_sorted :
  forall pivot values, SortedByZ values -> SortedByZ (StableInsert pivot values).
Proof.
  intros pivot values.
  induction values as [| head tail induction_step].
  - intro sorted; simpl.
    split; [intros item item_in; contradiction | exact I].
  - intro sorted; simpl in sorted.
    destruct sorted as [head_bound sorted_tail].
    simpl.
    destruct (Z.ltb pivot head) eqn:pivot_head.
    + split.
      * intros item item_in.
        destruct item_in as [item_head | item_tail].
        -- subst item; apply Z.ltb_lt in pivot_head; lia.
        -- assert (head_le_item := head_bound item item_tail); lia.
      * split; [exact head_bound | exact sorted_tail].
    + split.
      * intros item item_in.
        assert (item_in_original : In item (cons pivot tail))
          by (eapply Permutation_in; [apply StableInsert_perm | exact item_in]).
        destruct item_in_original as [item_pivot | item_tail].
        -- subst item; apply Z.ltb_ge in pivot_head; exact pivot_head.
        -- exact (head_bound item item_tail).
      * apply induction_step; exact sorted_tail.
Qed.

Lemma StableSort_sorted :
  forall values, SortedByZ (StableSort values).
Proof.
  induction values as [| head tail induction_step].
  - simpl; exact I.
  - simpl.
    apply StableInsert_sorted; exact induction_step.
Qed.

Lemma StableInsert_sorted_eq :
  forall pivot values,
    SortedByZ (cons pivot values) -> StableInsert pivot values = cons pivot values.
Proof.
  intros pivot values.
  induction values as [| head tail induction_step].
  - intro sorted; simpl; reflexivity.
  - intro sorted.
    simpl in sorted.
    destruct sorted as [pivot_bound tail_sorted].
    simpl.
    destruct (Z.ltb pivot head) eqn:pivot_head.
    + reflexivity.
    + assert (pivot_ge_head : head <= pivot)
        by (apply Z.ltb_ge in pivot_head; exact pivot_head).
      assert (head_le_pivot : pivot <= head) by (apply pivot_bound; left; reflexivity).
      assert (head_eq : head = pivot) by lia.
      subst head.
      assert (recursive := induction_step tail_sorted).
      rewrite recursive.
      reflexivity.
Qed.

Lemma StableSort_sorted_eq :
  forall values, SortedByZ values -> StableSort values = values.
Proof.
  intros values.
  induction values as [| head tail induction_step].
  - intro sorted; simpl; reflexivity.
  - intro sorted.
    simpl in sorted.
    destruct sorted as [head_bound tail_sorted].
    assert (recursive := induction_step tail_sorted).
    simpl.
    rewrite recursive.
    apply StableInsert_sorted_eq.
    simpl.
    exact (conj head_bound tail_sorted).
Qed.

Lemma AdjacentSwap_prefix :
  forall prefix before after,
    AdjacentSwap before after -> AdjacentSwap (prefix ++ before) (prefix ++ after).
Proof.
  intros prefix before after [subprefix [suffix [left_value [right_value [before_eq after_eq]]]]].
  subst before; subst after.
  exists (prefix ++ subprefix), suffix, left_value, right_value.
  split; rewrite app_assoc; reflexivity.
Qed.

Lemma SwapReach_prefix_first :
  forall prefix steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    SwapReach steps (prefix ++ first) second (prefix ++ current_first) current_second.
Proof.
  intros prefix steps first second current_first current_second reach.
  induction reach as
    [ start_first start_second
    | steps start_first start_second current_first current_second next_first reach induction_step adjacent
    | steps start_first start_second current_first current_second next_second reach induction_step adjacent].
  - apply SwapReach_zero.
  - apply SwapReach_first with (current_first := prefix ++ current_first).
    + exact induction_step.
    + apply AdjacentSwap_prefix; exact adjacent.
  - apply SwapReach_second with (current_second := current_second).
    + exact induction_step.
    + exact adjacent.
Qed.

Lemma SwapReach_prefix_second :
  forall prefix steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    SwapReach steps first (prefix ++ second) current_first (prefix ++ current_second).
Proof.
  intros prefix steps first second current_first current_second reach.
  induction reach as
    [ start_first start_second
    | steps start_first start_second current_first current_second next_first reach induction_step adjacent
    | steps start_first start_second current_first current_second next_second reach induction_step adjacent].
  - apply SwapReach_zero.
  - apply SwapReach_first with (current_first := current_first).
    + exact induction_step.
    + exact adjacent.
  - apply SwapReach_second with (current_second := prefix ++ current_second).
    + exact induction_step.
    + apply AdjacentSwap_prefix; exact adjacent.
Qed.

Lemma AdjacentSwap_sym :
  forall before after, AdjacentSwap before after -> AdjacentSwap after before.
Proof.
  intros before after [prefix [suffix [left_value [right_value [before_eq after_eq]]]]].
  subst before; subst after.
  exists prefix, suffix, right_value, left_value.
  split; reflexivity.
Qed.

Lemma SwapReach_reverse :
  forall steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    SwapReach steps current_first current_second first second.
Proof.
  intros steps first second current_first current_second reach.
  induction reach as
    [ start_first start_second
    | steps start_first start_second current_first current_second next_first reach induction_step adjacent
    | steps start_first start_second current_first current_second next_second reach induction_step adjacent].
  - apply SwapReach_zero.
  - assert (one : SwapReach 1%nat next_first current_second current_first current_second).
    { apply SwapReach_first with (current_first := next_first).
      - apply SwapReach_zero.
      - apply AdjacentSwap_sym; exact adjacent. }
    replace (S steps) with (1 + steps)%nat by lia.
    eapply SwapReach_append; [exact one | exact induction_step].
  - assert (one : SwapReach 1%nat current_first next_second current_first current_second).
    { apply SwapReach_second with (current_second := next_second).
      - apply SwapReach_zero.
      - apply AdjacentSwap_sym; exact adjacent. }
    replace (S steps) with (1 + steps)%nat by lia.
    eapply SwapReach_append; [exact one | exact induction_step].
Qed.

Lemma SwapReach_swap_rows :
  forall steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    SwapReach steps second first current_second current_first.
Proof.
  intros steps first second current_first current_second reach.
  induction reach as
    [ start_first start_second
    | steps start_first start_second current_first current_second next_first reach induction_step adjacent
    | steps start_first start_second current_first current_second next_second reach induction_step adjacent].
  - apply SwapReach_zero.
  - apply SwapReach_second with (current_second := current_first).
    + exact induction_step.
    + exact adjacent.
  - apply SwapReach_first with (current_first := current_second).
    + exact induction_step.
    + exact adjacent.
Qed.

Lemma AdjacentSwap_map_key :
  forall keys before after,
    AdjacentSwap before after ->
    AdjacentSwap (KeySequence keys before) (KeySequence keys after).
Proof.
  intros keys before after [prefix [suffix [left_value [right_value [before_eq after_eq]]]]].
  subst before; subst after.
  exists (KeySequence keys prefix), (KeySequence keys suffix),
    (Znth left_value keys 0), (Znth right_value keys 0).
  unfold KeySequence.
  repeat rewrite map_app.
  split; reflexivity.
Qed.

Lemma SwapReach_map_key :
  forall steps keys first_order second_order current_order current_second,
    SwapReach steps first_order second_order current_order current_second ->
    SwapReach steps (KeySequence keys first_order) second_order
      (KeySequence keys current_order) current_second.
Proof.
  intros steps keys first_order second_order current_order current_second reach.
  induction reach as
    [ start_first start_second
    | steps start_first start_second current_first current_second next_first reach induction_step adjacent
    | steps start_first start_second current_first current_second next_second reach induction_step adjacent].
  - apply SwapReach_zero.
  - apply SwapReach_first with (current_first := KeySequence keys current_first).
    + exact induction_step.
    + apply AdjacentSwap_map_key; exact adjacent.
  - apply SwapReach_second with (current_second := current_second).
    + exact induction_step.
    + exact adjacent.
Qed.

Lemma StableInsert_second_reach :
  forall fixed pivot values,
    SwapReach (StableInsertSwaps pivot values) fixed (cons pivot values) fixed (StableInsert pivot values).
Proof.
  intros fixed pivot values.
  revert fixed.
  induction values as [| head tail induction_step].
  - intro fixed; simpl; apply SwapReach_zero.
  - intro fixed; simpl.
    destruct (Z.ltb pivot head) eqn:pivot_head.
    + apply SwapReach_zero.
    + assert (first_step : SwapReach 1%nat fixed (cons pivot (cons head tail))
          fixed (cons head (cons pivot tail))).
      { apply SwapReach_second with (current_second := cons pivot (cons head tail)).
        - apply SwapReach_zero.
        - exists nil, tail, pivot, head; split; reflexivity. }
      assert (rest_step : SwapReach (StableInsertSwaps pivot tail)
          fixed (cons head (cons pivot tail)) fixed (cons head (StableInsert pivot tail))).
      { pose proof (SwapReach_prefix_second (cons head nil)
          (StableInsertSwaps pivot tail) fixed (cons pivot tail)
          fixed (StableInsert pivot tail) (induction_step fixed)) as lifted.
        cbn in lifted.
        exact lifted. }
      replace (S (StableInsertSwaps pivot tail)) with
        (1 + StableInsertSwaps pivot tail)%nat by lia.
      eapply SwapReach_append; [exact first_step | exact rest_step].
Qed.

Lemma StableSort_second_reach :
  forall fixed values,
    SwapReach (StableSortSwaps values) fixed values fixed (StableSort values).
Proof.
  intros fixed values.
  revert fixed.
  induction values as [| head tail induction_step].
  - intro fixed; simpl; apply SwapReach_zero.
  - intro fixed; simpl.
    assert (tail_step : SwapReach (StableSortSwaps tail)
        fixed (cons head tail) fixed (cons head (StableSort tail))).
    { pose proof (SwapReach_prefix_second (cons head nil)
        (StableSortSwaps tail) fixed tail fixed (StableSort tail) (induction_step fixed)) as lifted.
      cbn in lifted.
      exact lifted. }
    assert (insert_step := StableInsert_second_reach fixed head (StableSort tail)).
    eapply SwapReach_append; [exact tail_step | exact insert_step].
Qed.

Lemma KeySequence_adjacent_decompose :
  forall keys order prefix left_value right_value suffix,
    KeySequence keys order = prefix ++ left_value :: right_value :: suffix ->
    exists order_prefix left_index right_index order_suffix,
      order = order_prefix ++ left_index :: right_index :: order_suffix /\
      KeySequence keys order_prefix = prefix /\
      Znth left_index keys 0 = left_value /\
      Znth right_index keys 0 = right_value /\
      KeySequence keys order_suffix = suffix.
Proof.
  intros keys order prefix.
  revert order.
  induction prefix as [| prefix_head prefix_tail induction_step].
  - intros order left_value right_value suffix equality.
    unfold KeySequence in equality.
    destruct order as [| first_index rest]; simpl in equality; [discriminate |].
    destruct rest as [| second_index rest_tail]; simpl in equality; [discriminate |].
    injection equality as first_eq second_eq suffix_eq.
    exists nil, first_index, second_index, rest_tail.
    split; [reflexivity |].
    split; [unfold KeySequence; reflexivity |].
    split; [exact first_eq |].
    split; [exact second_eq |].
    unfold KeySequence; exact suffix_eq.
  - intros order left_value right_value suffix equality.
    unfold KeySequence in equality.
    destruct order as [| first_index rest]; simpl in equality; [discriminate |].
    injection equality as head_eq tail_eq.
    assert (rest_key : KeySequence keys rest = prefix_tail ++ left_value :: right_value :: suffix)
      by (unfold KeySequence; exact tail_eq).
    destruct (induction_step rest left_value right_value suffix rest_key) as
      [order_prefix [left_index [right_index [order_suffix rest_parts]]]].
    destruct rest_parts as [order_eq [prefix_eq [left_eq [right_eq suffix_eq]]]].
    exists (cons first_index order_prefix), left_index, right_index, order_suffix.
    split; [rewrite order_eq; reflexivity |].
    split.
    + rewrite KeySequence_cons, prefix_eq, head_eq.
      reflexivity.
    + split; [exact left_eq |].
      split; [exact right_eq | exact suffix_eq].
Qed.

Lemma KeySequence_adjacent_lift :
  forall keys order current next,
    KeySequence keys order = current ->
    AdjacentSwap current next ->
    exists next_order,
      AdjacentSwap order next_order /\ KeySequence keys next_order = next.
Proof.
  intros keys order current next key_eq adjacent.
  destruct adjacent as [prefix [suffix [left_value [right_value [before_eq after_eq]]]]].
  assert (decomposable : KeySequence keys order = prefix ++ left_value :: right_value :: suffix)
    by (rewrite key_eq; exact before_eq).
  destruct (KeySequence_adjacent_decompose keys order prefix left_value right_value suffix decomposable) as
    [order_prefix [left_index [right_index [order_suffix rest_parts]]]].
  destruct rest_parts as [order_eq [prefix_eq [left_eq [right_eq suffix_eq]]]].
  exists (order_prefix ++ right_index :: left_index :: order_suffix).
  split.
  - exists order_prefix, order_suffix, left_index, right_index.
    split; [exact order_eq | reflexivity].
  - rewrite KeySequence_app, KeySequence_cons, KeySequence_cons.
    rewrite prefix_eq, right_eq, left_eq, suffix_eq, after_eq.
    reflexivity.
Qed.

Lemma fold_pair_zero :
  forall (predicate : Z -> bool) values,
    (forall value, In value values -> predicate value = false) ->
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 values = 0.
Proof.
  intros predicate values.
  induction values as [| value rest induction_step].
  - intro all_false; reflexivity.
  - intro all_false; simpl.
    rewrite (all_false value ltac:(left; reflexivity)).
    assert (rest_false : forall item, In item rest -> predicate item = false)
      by (intros item item_in; apply all_false; right; exact item_in).
    rewrite (induction_step rest_false).
    lia.
Qed.

Lemma PairInversionCount_identity_zero :
  forall count, PairInversionCount (IdentityOrder count) = 0.
Proof.
  intro count.
  destruct count as [| positive | negative].
  - unfold IdentityOrder; cbn; reflexivity.
  - assert (count_nonneg : 0 <= Z.pos positive) by lia.
    remember (Z.to_nat (Z.pos positive)) as length_nat.
    assert (count_eq : Z.pos positive = Z.of_nat length_nat).
    { subst length_nat; symmetry; apply Z2Nat.id; exact count_nonneg. }
    rewrite count_eq.
    clear count_eq count_nonneg Heqlength_nat positive.
    induction length_nat as [| length_nat induction_step].
    + unfold IdentityOrder; cbn; reflexivity.
    + replace (Z.of_nat (S length_nat)) with (Z.of_nat length_nat + 1)
        by (rewrite Nat2Z.inj_succ; lia).
      unfold IdentityOrder.
      change (PairInversionCount
        (map Z.of_nat (seq (Z.to_nat 0) (Z.to_nat (Z.of_nat length_nat + 1)))) = 0).
      rewrite (map_Z_seq_succ 0 (Z.of_nat length_nat) ltac:(lia) ltac:(lia)).
      replace (map Z.of_nat (seq (Z.to_nat 0) (Z.to_nat (Z.of_nat length_nat))))
        with (IdentityOrder (Z.of_nat length_nat)) by reflexivity.
      replace (0 + Z.of_nat length_nat) with (Z.of_nat length_nat) by lia.
      rewrite PairInversionCount_app_snoc.
      rewrite induction_step.
      assert (all_false : forall value,
          In value (IdentityOrder (Z.of_nat length_nat)) ->
          Z.ltb (Z.of_nat length_nat) value = false).
      { intros value value_in.
        unfold IdentityOrder in value_in.
        apply Z.ltb_ge.
        pose proof (In_map_seq_Z_bounds 0 (Z.of_nat length_nat) value
          ltac:(lia) ltac:(lia) value_in) as bounds.
        lia. }
      rewrite (fold_pair_zero (fun value : Z => Z.ltb (Z.of_nat length_nat) value)
        (IdentityOrder (Z.of_nat length_nat)) all_false).
      lia.
  - unfold IdentityOrder; cbn; reflexivity.
Qed.

Lemma InversionCount_identity_zero :
  forall count, InversionCount (IdentityOrder count) = 0.
Proof.
  intro count.
  rewrite <- PairInversionCount_eq.
  apply PairInversionCount_identity_zero.
Qed.

Lemma SwapReach_orders :
  forall steps first second current_first current_second,
    SwapReach steps first second current_first current_second ->
    exists first_steps second_steps first_order second_order,
      steps = (first_steps + second_steps)%nat /\
      current_first = KeySequence first first_order /\
      current_second = KeySequence second second_order /\
      Permutation first_order (IdentityOrder (Zlength first)) /\
      Permutation second_order (IdentityOrder (Zlength second)) /\
      InversionCount first_order <= Z.of_nat first_steps /\
      InversionCount second_order <= Z.of_nat second_steps.
Proof.
  intros steps first second current_first current_second reach.
  induction reach as
    [ start_first start_second
    | steps start_first start_second current_first current_second next_first reach induction_step adjacent
    | steps start_first start_second current_first current_second next_second reach induction_step adjacent].
  - exists O, O, (IdentityOrder (Zlength start_first)), (IdentityOrder (Zlength start_second)).
    split; [reflexivity |].
    split; [symmetry; apply KeySequence_identity_full; reflexivity |].
    split; [symmetry; apply KeySequence_identity_full; reflexivity |].
    split; [apply Permutation_refl |].
    split; [apply Permutation_refl |].
    rewrite InversionCount_identity_zero, InversionCount_identity_zero.
    split; lia.
  - destruct induction_step as [first_steps [second_steps [first_order [second_order rest]]]].
    destruct rest as [steps_eq rest]; destruct rest as [first_repr rest];
      destruct rest as [second_repr rest]; destruct rest as [first_perm rest];
      destruct rest as [second_perm rest]; destruct rest as [first_bound second_bound].
    destruct (KeySequence_adjacent_lift start_first first_order current_first next_first
      ltac:(symmetry; exact first_repr) adjacent) as [next_order [order_adjacent next_repr]].
    exists (S first_steps), second_steps, next_order, second_order.
    split; [lia |].
    split; [symmetry; exact next_repr |].
    split; [exact second_repr |].
    assert (adjacent_perm : Permutation first_order next_order)
      by (apply AdjacentSwap_perm; exact order_adjacent).
    split.
    + eapply Permutation_trans; [apply Permutation_sym; exact adjacent_perm | exact first_perm].
    + split; [exact second_perm |].
      destruct (AdjacentSwap_inversion_bound first_order next_order order_adjacent) as [forward backward].
      split; [rewrite Nat2Z.inj_succ; lia | exact second_bound].
  - destruct induction_step as [first_steps [second_steps [first_order [second_order rest]]]].
    destruct rest as [steps_eq rest]; destruct rest as [first_repr rest];
      destruct rest as [second_repr rest]; destruct rest as [first_perm rest];
      destruct rest as [second_perm rest]; destruct rest as [first_bound second_bound].
    destruct (KeySequence_adjacent_lift start_second second_order current_second next_second
      ltac:(symmetry; exact second_repr) adjacent) as [next_order [order_adjacent next_repr]].
    exists first_steps, (S second_steps), first_order, next_order.
    split; [lia |].
    split; [exact first_repr |].
    split; [symmetry; exact next_repr |].
    assert (adjacent_perm : Permutation second_order next_order)
      by (apply AdjacentSwap_perm; exact order_adjacent).
    split; [exact first_perm |].
    split.
    + eapply Permutation_trans; [apply Permutation_sym; exact adjacent_perm | exact second_perm].
    + destruct (AdjacentSwap_inversion_bound second_order next_order order_adjacent) as [forward backward].
      split; [exact first_bound | rewrite Nat2Z.inj_succ; lia].
Qed.

Lemma StableInsert_reach :
  forall pivot values,
    SwapReach (StableInsertSwaps pivot values) (cons pivot values) nil (StableInsert pivot values) nil.
Proof.
  intros pivot values.
  induction values as [| head tail induction_step].
  - simpl; apply SwapReach_zero.
  -
    destruct (Z.ltb pivot head) eqn:pivot_head.
    + simpl.
      rewrite pivot_head.
      apply SwapReach_zero.
    + simpl.
      rewrite pivot_head.
      assert (first_step : SwapReach 1%nat (cons pivot (cons head tail)) nil (cons head (cons pivot tail)) nil).
      { apply SwapReach_first with (current_first := cons pivot (cons head tail)).
        - apply SwapReach_zero.
        - exists nil, tail, pivot, head; split; reflexivity. }
      assert (rest_step : SwapReach (StableInsertSwaps pivot tail)
          (cons head (cons pivot tail)) nil (cons head (StableInsert pivot tail)) nil).
      { pose proof (SwapReach_prefix_first (cons head nil)
          (StableInsertSwaps pivot tail) (cons pivot tail) nil
          (StableInsert pivot tail) nil induction_step) as lifted.
        cbn in lifted.
        exact lifted. }
      replace (S (StableInsertSwaps pivot tail)) with
        (1 + StableInsertSwaps pivot tail)%nat by lia.
      eapply SwapReach_append; [exact first_step | exact rest_step].
Qed.

Lemma StableSort_reach :
  forall values,
    SwapReach (StableSortSwaps values) values nil (StableSort values) nil.
Proof.
  induction values as [| head tail induction_step].
  - simpl; apply SwapReach_zero.
  - simpl.
    assert (tail_step : SwapReach (StableSortSwaps tail)
        (cons head tail) nil (cons head (StableSort tail)) nil).
    { pose proof (SwapReach_prefix_first (cons head nil)
        (StableSortSwaps tail) tail nil (StableSort tail) nil induction_step) as lifted.
      cbn in lifted.
      exact lifted. }
    assert (insert_step := StableInsert_reach head (StableSort tail)).
    eapply SwapReach_append; [exact tail_step | exact insert_step].
Qed.

Lemma SortedByZ_tail :
  forall head tail, SortedByZ (cons head tail) -> SortedByZ tail.
Proof.
  intros head tail sorted.
  simpl in sorted.
  exact (proj2 sorted).
Qed.

Lemma fold_predicate_zero :
  forall (predicate : Z -> bool) (values : list Z),
    (forall value, In value values -> predicate value = false) ->
    fold_right (fun value total => total + if predicate value then 1 else 0) 0 values = 0.
Proof.
  intros predicate values.
  induction values as [| value rest induction_step].
  - intro all_false; reflexivity.
  - intro all_false.
    simpl.
    rewrite (all_false value ltac:(left; reflexivity)).
    assert (rest_false : forall item, In item rest -> predicate item = false)
      by (intros item item_in; apply all_false; right; exact item_in).
    rewrite (induction_step rest_false).
    lia.
Qed.

Lemma StableInsertSwaps_count :
  forall pivot values,
    NoDup (cons pivot values) -> SortedByZ values ->
    Z.of_nat (StableInsertSwaps pivot values) =
    fold_right (fun value total => total + if Z.ltb value pivot then 1 else 0) 0 values.
Proof.
  intros pivot values.
  induction values as [| head tail induction_step].
  - intros no_duplicates sorted.
    cbn [StableInsertSwaps].
    reflexivity.
  - intros no_duplicates sorted.
    inversion no_duplicates as [| pivot' rest' pivot_not_in rest_no_duplicates].
    subst pivot'; subst rest'.
    inversion rest_no_duplicates as [| head' tail' head_not_in tail_no_duplicates].
    subst head'; subst tail'.
    simpl in sorted.
    destruct sorted as [head_bound tail_sorted].
    destruct (Z.ltb pivot head) eqn:pivot_head.
    + cbn [StableInsertSwaps].
      rewrite pivot_head.
      assert (all_false : forall value, In value (cons head tail) -> Z.ltb value pivot = false).
      { intros value value_in.
        destruct value_in as [value_head | value_tail].
        - subst value; apply Z.ltb_ge; apply Z.ltb_lt in pivot_head; lia.
        - apply Z.ltb_ge; assert (head_le_value := head_bound value value_tail);
            apply Z.ltb_lt in pivot_head; lia. }
      rewrite (fold_predicate_zero (fun value : Z => Z.ltb value pivot) (cons head tail) all_false).
      reflexivity.
    + cbn [StableInsertSwaps].
      rewrite pivot_head.
      assert (head_le_pivot : head <= pivot) by (apply Z.ltb_ge; exact pivot_head).
      assert (head_ne_pivot : head <> pivot).
      { intro equality; subst pivot; apply pivot_not_in; left; reflexivity. }
      assert (head_lt_pivot : head < pivot) by lia.
      assert (head_flag : Z.ltb head pivot = true) by (apply Z.ltb_lt; exact head_lt_pivot).
      assert (tail_no_duplicates_with_pivot : NoDup (cons pivot tail)).
      { constructor.
        - intro pivot_in_tail; apply pivot_not_in; right; exact pivot_in_tail.
        - exact tail_no_duplicates. }
      assert (recursive_count := induction_step tail_no_duplicates_with_pivot tail_sorted).
      rewrite Nat2Z.inj_succ.
      cbn [fold_right].
      rewrite recursive_count, head_flag.
      lia.
Qed.

Lemma StableSortSwaps_count :
  forall values,
    NoDup values -> Z.of_nat (StableSortSwaps values) = PairInversionCount values.
Proof.
  induction values as [| head tail induction_step].
  - intro no_duplicates; reflexivity.
  - intro no_duplicates.
    inversion no_duplicates as [| head' tail' head_not_in tail_no_duplicates].
    subst head'; subst tail'.
    cbn [StableSortSwaps].
    rewrite Nat2Z.inj_add.
    assert (sorted_tail : SortedByZ (StableSort tail)) by apply StableSort_sorted.
    assert (no_duplicates_sorted_tail : NoDup (StableSort tail)).
    { eapply Permutation_NoDup.
      - apply Permutation_sym; apply StableSort_perm.
      - exact tail_no_duplicates. }
    assert (head_not_in_sorted_tail : ~ In head (StableSort tail)).
    { intro head_in; apply head_not_in.
      eapply Permutation_in; [apply StableSort_perm | exact head_in]. }
    assert (insert_input_no_duplicates : NoDup (cons head (StableSort tail))).
    { constructor; [exact head_not_in_sorted_tail | exact no_duplicates_sorted_tail]. }
    assert (insert_count := StableInsertSwaps_count head (StableSort tail)
      insert_input_no_duplicates sorted_tail).
    assert (tail_count := induction_step tail_no_duplicates).
    rewrite tail_count, insert_count.
    cbn [PairInversionCount].
    assert (fold_perm := fold_predicate_order_perm
      (fun value : Z => Z.ltb value head) tail (StableSort tail)
      ltac:(apply Permutation_sym; apply StableSort_perm)).
    rewrite <- fold_perm.
    lia.
Qed.

Lemma Znth_IdentityOrder :
  forall count index,
    0 <= index < count -> Znth index (IdentityOrder count) 0 = index.
Proof.
  intros count index index_range.
  unfold IdentityOrder.
  assert (seq_start : seq (Z.to_nat 0) (Z.to_nat count) = seq 0 (Z.to_nat count)) by reflexivity.
  rewrite <- seq_start.
  rewrite (Znth_map_Z_seq 0 count index) by lia.
  lia.
Qed.

Lemma IdentityOrder_In_bounds :
  forall count value,
    In value (IdentityOrder count) -> 0 <= value < count.
Proof.
  intros count value value_in.
  destruct count as [| positive | negative].
  - simpl in value_in; contradiction.
  - unfold IdentityOrder in value_in.
    pose proof (In_map_seq_Z_bounds 0 (Z.pos positive) value ltac:(lia) ltac:(lia) value_in) as bounds.
    lia.
  - simpl in value_in; contradiction.
Qed.

Lemma Zlength_map_same {A B : Type} :
  forall (mapping : A -> B) (values : list A),
    Zlength (map mapping values) = Zlength values.
Proof.
  intros mapping values.
  rewrite Zlength_correct.
  rewrite length_map.
  rewrite <- Zlength_correct.
  reflexivity.
Qed.

Lemma IdentityOrder_succ :
  forall count, 0 < count ->
    IdentityOrder count = cons 0 (map (fun value : Z => value + 1) (IdentityOrder (count - 1))).
Proof.
  intros count count_positive.
  apply (proj2 (list_eq_ext (IdentityOrder count)
    (cons 0 (map (fun value : Z => value + 1) (IdentityOrder (count - 1)))) 0)).
  split.
  - rewrite Zlength_cons, Zlength_map_same.
    rewrite Zlength_IdentityOrder_nonneg by lia.
    rewrite Zlength_IdentityOrder_nonneg by lia.
    lia.
  - intros index index_range.
    assert (left_range : 0 <= index < count)
      by (rewrite Zlength_IdentityOrder_nonneg in index_range by lia; exact index_range).
    assert (right_length : Zlength (cons 0 (map (fun value : Z => value + 1) (IdentityOrder (count - 1)))) = count).
    { rewrite Zlength_cons, Zlength_map_same.
      rewrite Zlength_IdentityOrder_nonneg by lia.
      lia. }
    destruct (Z.eq_dec index 0) as [index_zero | index_nonzero].
    + subst index.
      rewrite (Znth_IdentityOrder count 0) by lia.
      rewrite Znth0_cons.
      lia.
    + assert (index_positive : 0 < index) by lia.
      rewrite (Znth_IdentityOrder count index) by lia.
      rewrite (Znth_cons 0 index 0 (map (fun value : Z => value + 1) (IdentityOrder (count - 1)))) by lia.
      assert (shifted_range : 0 <= index - 1 < Zlength (IdentityOrder (count - 1))).
      { rewrite Zlength_IdentityOrder_nonneg by lia; lia. }
      rewrite (Znth_map (fun value : Z => value + 1) (IdentityOrder (count - 1)) (index - 1) 0 0)
        by exact shifted_range.
      rewrite (Znth_IdentityOrder (count - 1) (index - 1)) by lia.
      lia.
Qed.

Lemma map_succ_pred_id :
  forall values,
    (forall value, In value values -> 0 < value) ->
    map (fun value : Z => value + 1) (map (fun value : Z => value - 1) values) = values.
Proof.
  induction values as [| head tail induction_step].
  - intro positive; reflexivity.
  - intro positive.
    simpl.
    assert (head_positive : 0 < head) by (apply positive; left; reflexivity).
    assert (tail_positive : forall value, In value tail -> 0 < value)
      by (intros value value_in; apply positive; right; exact value_in).
    rewrite (induction_step tail_positive).
    f_equal; lia.
Qed.

Lemma map_pred_succ_id :
  forall values,
    map (fun value : Z => value - 1) (map (fun value : Z => value + 1) values) = values.
Proof.
  induction values as [| head tail induction_step].
  - reflexivity.
  - simpl.
    rewrite induction_step.
    f_equal; lia.
Qed.

Lemma SortedByZ_map_pred :
  forall values,
    SortedByZ values ->
    (forall value, In value values -> 0 < value) ->
    SortedByZ (map (fun value : Z => value - 1) values).
Proof.
  induction values as [| head tail induction_step].
  - intros sorted positive; simpl; exact I.
  - intros sorted positive.
    simpl in sorted.
    destruct sorted as [head_bound tail_sorted].
    simpl.
    split.
    + intros value value_in.
      apply in_map_iff in value_in.
      destruct value_in as [original [value_eq original_in]].
      subst value.
      assert (head_le_original := head_bound original original_in).
      lia.
    + apply induction_step.
      * exact tail_sorted.
      * intros value value_in; apply positive; right; exact value_in.
Qed.

Lemma map_shift_succ :
  forall values start,
    map (fun value : Z => value + start)
      (map (fun value : Z => value + 1) values) =
    map (fun value : Z => value + (start + 1)) values.
Proof.
  induction values as [| head tail induction_step].
  - intro start; reflexivity.
  - intro start; simpl.
    rewrite induction_step.
    f_equal; lia.
Qed.

Lemma SortedByZ_perm_shifted_identity_eq :
  forall values start count,
    Zlength values = count ->
    (forall position, 0 <= position < Zlength values ->
      start <= Znth position values 0 < start + count) ->
    Permutation values (map (fun value : Z => value + start) (IdentityOrder count)) ->
    SortedByZ values ->
    values = map (fun value : Z => value + start) (IdentityOrder count).
Proof.
  induction values as [| head tail induction_step].
  - intros start count length_eq bounds permutation sorted.
    assert (count_zero : count = 0) by (rewrite Zlength_nil in length_eq; lia).
    subst count.
    unfold IdentityOrder; cbn; reflexivity.
  - intros start count length_eq bounds permutation sorted.
    assert (count_positive : 0 < count)
      by (rewrite Zlength_cons in length_eq; pose proof (Zlength_nonneg tail); lia).
    assert (head_bounds := bounds 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg tail); lia)).
    rewrite Znth0_cons in head_bounds.
    assert (start_in_values : In start (cons head tail)).
    { eapply Permutation_in.
      - apply Permutation_sym; exact permutation.
      - apply in_map_iff; exists 0; split.
        + lia.
        + apply IdentityOrder_value_in; lia. }
    assert (head_start : head = start).
    { destruct start_in_values as [start_head | start_tail].
      - lia.
      - simpl in sorted.
        assert (head_le_start := proj1 sorted start start_tail).
        lia. }
    subst head.
    simpl in sorted.
    destruct sorted as [start_bound tail_sorted].
    assert (tail_length : Zlength tail = count - 1)
      by (rewrite Zlength_cons in length_eq; lia).
    rewrite (IdentityOrder_succ count count_positive) in permutation.
    change (Permutation (cons start tail)
      (cons start
        (map (fun value : Z => value + start)
          (map (fun value : Z => value + 1) (IdentityOrder (count - 1)))))) in permutation.
    assert (tail_perm_nested : Permutation tail
        (map (fun value : Z => value + start)
          (map (fun value : Z => value + 1) (IdentityOrder (count - 1)))))
      by (exact (Permutation_cons_inv (a := start) permutation)).
    assert (tail_perm_shift : Permutation tail
        (map (fun value : Z => value + (start + 1)) (IdentityOrder (count - 1)))).
    { rewrite <- (map_shift_succ (IdentityOrder (count - 1)) start).
      exact tail_perm_nested. }
    assert (tail_bounds : forall position, 0 <= position < Zlength tail ->
        start + 1 <= Znth position tail 0 < start + 1 + (count - 1)).
    { intros position position_range.
      assert (current_range : 0 <= position + 1 < Zlength (cons start tail))
        by (rewrite Zlength_cons; pose proof (Zlength_nonneg tail); lia).
      assert (current_bounds := bounds (position + 1) current_range).
      rewrite (Znth_cons 0 (position + 1) start tail) in current_bounds by lia.
      replace (position + 1 - 1) with position in current_bounds by lia.
      assert (value_not_start : Znth position tail 0 <> start).
      { intro value_start.
        assert (start_in_tail : In start tail).
        { rewrite <- value_start.
          exact (Znth_in_full 0 tail position position_range). }
        assert (start_in_shifted : In start
            (map (fun value : Z => value + (start + 1)) (IdentityOrder (count - 1))))
          by (eapply Permutation_in; [exact tail_perm_shift | exact start_in_tail]).
        apply in_map_iff in start_in_shifted.
        destruct start_in_shifted as [previous [previous_eq previous_in]].
        assert (previous_bounds := IdentityOrder_In_bounds (count - 1) previous previous_in).
        lia. }
      split; lia. }
    assert (tail_eq := induction_step (start + 1) (count - 1)
      tail_length tail_bounds tail_perm_shift tail_sorted).
    rewrite (IdentityOrder_succ count count_positive).
    change (cons start tail =
      cons start
        (map (fun value : Z => value + start)
          (map (fun value : Z => value + 1) (IdentityOrder (count - 1))))).
    f_equal.
    rewrite tail_eq.
    rewrite <- (map_shift_succ (IdentityOrder (count - 1)) start).
    reflexivity.
Qed.

Lemma map_add_zero :
  forall values, map (fun value : Z => value + 0) values = values.
Proof.
  induction values as [| head tail induction_step].
  - reflexivity.
  - simpl; rewrite induction_step; f_equal; lia.
Qed.

Lemma SortedByZ_perm_identity_eq :
  forall values count,
    Zlength values = count ->
    IndexValues values count ->
    Permutation values (IdentityOrder count) ->
    SortedByZ values ->
    values = IdentityOrder count.
Proof.
  intros values count length_eq index_values permutation sorted.
  assert (shifted := SortedByZ_perm_shifted_identity_eq values 0 count
    length_eq ltac:(intros position position_range;
      pose proof (IndexValues_at values count position index_values length_eq
        ltac:(lia) ltac:(lia)); lia) ltac:(rewrite map_add_zero; exact permutation) sorted).
  rewrite map_add_zero in shifted.
  exact shifted.
Qed.

Lemma IndexValues_of_identity_perm :
  forall values count,
    Zlength values = count ->
    Permutation values (IdentityOrder count) ->
    IndexValues values count.
Proof.
  intros values count length_eq perm.
  unfold IndexValues; intros position position_range.
  assert (value_in : In (Znth position values 0) values)
    by (apply Znth_in_full; exact position_range).
  assert (value_identity : In (Znth position values 0) (IdentityOrder count))
    by (eapply Permutation_in; [exact perm | exact value_in]).
  exact (IdentityOrder_In_bounds count (Znth position values 0) value_identity).
Qed.

Lemma StableSort_eq_identity :
  forall values count,
    Zlength values = count ->
    IndexValues values count ->
    Permutation values (IdentityOrder count) ->
    StableSort values = IdentityOrder count.
Proof.
  intros values count length_eq index_values perm.
  assert (count_nonneg : 0 <= count) by (pose proof (Zlength_nonneg values); lia).
  assert (sort_perm := StableSort_perm values).
  assert (sort_identity : Permutation (StableSort values) (IdentityOrder count))
    by (eapply Permutation_trans; [exact sort_perm | exact perm]).
  assert (sort_length : Zlength (StableSort values) = count).
  { assert (perm_length := Permutation_Zlength (StableSort values) (IdentityOrder count) sort_identity).
    rewrite Zlength_IdentityOrder_nonneg in perm_length by lia.
    exact perm_length. }
  assert (sort_index : IndexValues (StableSort values) count)
    by (apply IndexValues_of_identity_perm; [exact sort_length | exact sort_identity]).
  exact (SortedByZ_perm_identity_eq (StableSort values) count sort_length sort_index
    sort_identity (StableSort_sorted values)).
Qed.

Lemma split_at_length {A : Type} :
  forall values position,
    0 <= position -> position <= Zlength values ->
    exists (before : list A) (after : list A),
      values = before ++ after /\ Zlength before = position.
Proof.
  intros values.
  induction values as [| head tail induction_step].
  - intros position position_nonneg position_bound.
    assert (position_zero : position = 0)
      by (rewrite (@Zlength_nil A) in position_bound; lia).
    subst position.
    exists (@nil A), (@nil A); split; [reflexivity | rewrite (@Zlength_nil A); lia].
  - intros position position_nonneg position_bound.
    destruct (Z.eq_dec position 0) as [position_zero | position_nonzero].
    + subst position.
      exists (@nil A), (cons head tail).
      split; [reflexivity | rewrite (@Zlength_nil A); reflexivity].
    + assert (position_positive : 0 < position) by lia.
      assert (tail_bound : position - 1 <= Zlength tail)
        by (rewrite Zlength_cons in position_bound; lia).
      destruct (induction_step (position - 1) ltac:(lia) tail_bound) as
        [before [after [tail_eq before_length]]].
      exists (cons head before), after.
      split.
      * rewrite tail_eq; reflexivity.
      * rewrite Zlength_cons, before_length; lia.
Qed.

Lemma split_at_singleton {A : Type} :
  forall values position,
    0 <= position -> position < Zlength values ->
    exists (before : list A) (value : A) (after : list A),
      values = before ++ value :: after /\ Zlength before = position /\
      Zlength after = Zlength values - position - 1.
Proof.
  intros values position position_nonneg position_bound.
  destruct (split_at_length values position position_nonneg ltac:(lia)) as
    [before [after [values_eq before_length]]].
  assert (values_length : Zlength values = Zlength before + Zlength after).
  { rewrite values_eq, Zlength_app; reflexivity. }
  destruct after as [| value after_tail].
  - rewrite (@Zlength_nil A) in values_length.
    rewrite before_length in values_length.
    lia.
  - exists before, value, after_tail.
    split; [exact values_eq |].
    split; [exact before_length |].
    rewrite before_length in values_length.
    rewrite Zlength_cons in values_length.
    lia.
Qed.

Lemma split_at_two {A : Type} :
  forall values left_position right_position,
    0 <= left_position -> left_position < right_position ->
    right_position < Zlength values ->
    exists (before : list A) (left_value : A) (middle : list A) (right_value : A) (after : list A),
      values = before ++ left_value :: middle ++ right_value :: after /\
      Zlength before = left_position /\
      Zlength middle = right_position - left_position - 1.
Proof.
  intros values left_position right_position left_nonneg left_right right_bound.
  destruct (split_at_singleton values left_position left_nonneg ltac:(lia)) as
    [before [left_value [rest [values_eq [before_length rest_length]]]]].
  destruct (split_at_singleton rest (right_position - left_position - 1)
    ltac:(lia) ltac:(rewrite rest_length; lia)) as
    [middle [right_value [after [rest_eq [middle_length after_length]]]]].
  exists before, left_value, middle, right_value, after.
  split.
  - rewrite values_eq, rest_eq; reflexivity.
  - split; [exact before_length | exact middle_length].
Qed.

Lemma SquaredDistance_app :
  forall first_left first_right second_left second_right,
    Zlength first_left = Zlength second_left ->
    SquaredDistance (first_left ++ first_right) (second_left ++ second_right) =
    SquaredDistance first_left second_left + SquaredDistance first_right second_right.
Proof.
  intros first_left.
  induction first_left as [| head_first tail_first induction_step].
  - intros first_right second_left second_right length_eq.
    destruct second_left as [| head_second tail_second].
    + simpl; reflexivity.
    + rewrite Zlength_nil in length_eq.
      rewrite Zlength_cons in length_eq.
      pose proof (Zlength_nonneg tail_second); lia.
  - intros first_right second_left second_right length_eq.
    destruct second_left as [| head_second tail_second].
    + rewrite Zlength_nil in length_eq.
      rewrite Zlength_cons in length_eq.
      pose proof (Zlength_nonneg tail_first); lia.
    + simpl.
      assert (tail_length : Zlength tail_first = Zlength tail_second).
      { repeat rewrite Zlength_cons in length_eq; lia. }
      rewrite (induction_step first_right tail_second second_right tail_length).
      lia.
Qed.

Lemma AdjacentSwap_second_distance_prefix_le :
  forall first_prefix first_tail second_prefix second_tail
    fixed_left fixed_right second_left second_right,
    Zlength first_prefix = Zlength second_prefix ->
    Zlength first_tail = Zlength second_tail ->
    fixed_left <= fixed_right -> second_right <= second_left ->
    SquaredDistance (first_prefix ++ fixed_left :: fixed_right :: first_tail)
      (second_prefix ++ second_right :: second_left :: second_tail) <=
    SquaredDistance (first_prefix ++ fixed_left :: fixed_right :: first_tail)
      (second_prefix ++ second_left :: second_right :: second_tail).
Proof.
  intros first_prefix first_tail second_prefix second_tail
    fixed_left fixed_right second_left second_right
    prefix_length tail_length fixed_order second_order.
  assert (swapped_split := SquaredDistance_app first_prefix
    (fixed_left :: fixed_right :: first_tail) second_prefix
    (second_right :: second_left :: second_tail) prefix_length).
  assert (original_split := SquaredDistance_app first_prefix
    (fixed_left :: fixed_right :: first_tail) second_prefix
    (second_left :: second_right :: second_tail) prefix_length).
  rewrite swapped_split, original_split.
  simpl.
  nia.
Qed.

Lemma StableInsert_second_distance_le_prefix :
  forall fixed_prefix second_prefix fixed_head fixed_tail pivot second_values,
    Zlength fixed_prefix = Zlength second_prefix ->
    Zlength fixed_tail = Zlength second_values ->
    SortedByZ (fixed_head :: fixed_tail) ->
    SquaredDistance (fixed_prefix ++ fixed_head :: fixed_tail)
      (second_prefix ++ StableInsert pivot second_values) <=
    SquaredDistance (fixed_prefix ++ fixed_head :: fixed_tail)
      (second_prefix ++ pivot :: second_values).
Proof.
  intros fixed_prefix second_prefix fixed_head fixed_tail pivot second_values.
  revert fixed_prefix second_prefix fixed_head fixed_tail pivot.
  induction second_values as [| second_head second_tail induction_step].
  - intros fixed_prefix second_prefix fixed_head fixed_tail pivot
      prefix_length tail_length fixed_sorted.
    destruct fixed_tail as [| fixed_value fixed_rest].
    + simpl. apply Z.le_refl.
    + rewrite (@Zlength_nil Z) in tail_length.
      rewrite Zlength_cons in tail_length.
      pose proof (Zlength_nonneg fixed_rest); lia.
  - intros fixed_prefix second_prefix fixed_head fixed_tail pivot
      prefix_length tail_length fixed_sorted.
    destruct fixed_tail as [| fixed_next fixed_rest].
    + rewrite (@Zlength_nil Z) in tail_length.
      rewrite Zlength_cons in tail_length.
      pose proof (Zlength_nonneg second_tail); lia.
    + assert (fixed_rest_length : Zlength fixed_rest = Zlength second_tail).
      { repeat rewrite Zlength_cons in tail_length; lia. }
      simpl in fixed_sorted.
      destruct fixed_sorted as [fixed_bound fixed_tail_sorted].
      change (SquaredDistance (fixed_prefix ++ fixed_head :: fixed_next :: fixed_rest)
          (second_prefix ++
            (if Z.ltb pivot second_head then cons pivot (cons second_head second_tail)
             else cons second_head (StableInsert pivot second_tail))) <=
        SquaredDistance (fixed_prefix ++ fixed_head :: fixed_next :: fixed_rest)
          (second_prefix ++ pivot :: second_head :: second_tail)).
      destruct (Z.ltb pivot second_head) eqn:pivot_second_head.
      * apply Z.le_refl.
      * change (SquaredDistance (fixed_prefix ++ fixed_head :: fixed_next :: fixed_rest)
            (second_prefix ++ second_head :: StableInsert pivot second_tail) <=
          SquaredDistance (fixed_prefix ++ fixed_head :: fixed_next :: fixed_rest)
            (second_prefix ++ pivot :: second_head :: second_tail)).
        assert (fixed_head_le_next : fixed_head <= fixed_next)
          by (apply fixed_bound; left; reflexivity).
        assert (second_head_le_pivot : second_head <= pivot)
          by (apply Z.ltb_ge in pivot_second_head; exact pivot_second_head).
        assert (swap_le := AdjacentSwap_second_distance_prefix_le
          fixed_prefix fixed_rest second_prefix second_tail
          fixed_head fixed_next pivot second_head
          prefix_length fixed_rest_length fixed_head_le_next second_head_le_pivot).
        assert (extended_prefix_length :
          Zlength (fixed_prefix ++ cons fixed_head nil) =
          Zlength (second_prefix ++ cons second_head nil)).
        { repeat rewrite Zlength_app.
          repeat rewrite Zlength_cons.
          repeat rewrite (@Zlength_nil Z).
          rewrite prefix_length.
          reflexivity. }
        assert (recursive_le := induction_step
          (fixed_prefix ++ cons fixed_head nil) (second_prefix ++ cons second_head nil)
          fixed_next fixed_rest pivot extended_prefix_length fixed_rest_length fixed_tail_sorted).
        replace ((fixed_prefix ++ cons fixed_head nil) ++ fixed_next :: fixed_rest) with
          (fixed_prefix ++ fixed_head :: fixed_next :: fixed_rest) in recursive_le
          by (rewrite <- app_assoc; reflexivity).
        replace ((second_prefix ++ cons second_head nil) ++ StableInsert pivot second_tail) with
          (second_prefix ++ second_head :: StableInsert pivot second_tail) in recursive_le
          by (rewrite <- app_assoc; reflexivity).
        replace ((second_prefix ++ cons second_head nil) ++ pivot :: second_tail) with
          (second_prefix ++ second_head :: pivot :: second_tail) in recursive_le
          by (rewrite <- app_assoc; reflexivity).
        lia.
Qed.

Lemma StableSort_second_distance_le :
  forall fixed_prefix second_prefix fixed_values second_values,
    Zlength fixed_prefix = Zlength second_prefix ->
    Zlength fixed_values = Zlength second_values ->
    SortedByZ fixed_values ->
    SquaredDistance (fixed_prefix ++ fixed_values)
      (second_prefix ++ StableSort second_values) <=
    SquaredDistance (fixed_prefix ++ fixed_values)
      (second_prefix ++ second_values).
Proof.
  intros fixed_prefix second_prefix fixed_values second_values.
  revert fixed_prefix second_prefix fixed_values.
  induction second_values as [| second_head second_tail induction_step].
  - intros fixed_prefix second_prefix fixed_values prefix_length values_length fixed_sorted.
    destruct fixed_values as [| fixed_head fixed_tail].
    + simpl. apply Z.le_refl.
    + rewrite (@Zlength_nil Z) in values_length.
      rewrite Zlength_cons in values_length.
      pose proof (Zlength_nonneg fixed_tail); lia.
  - intros fixed_prefix second_prefix fixed_values prefix_length values_length fixed_sorted.
    destruct fixed_values as [| fixed_head fixed_tail].
    + rewrite (@Zlength_nil Z) in values_length.
      rewrite Zlength_cons in values_length.
      pose proof (Zlength_nonneg second_tail); lia.
    + assert (fixed_tail_length : Zlength fixed_tail = Zlength second_tail).
      { repeat rewrite Zlength_cons in values_length; lia. }
      simpl in fixed_sorted.
      destruct fixed_sorted as [fixed_bound fixed_tail_sorted].
      assert (stable_tail_length : Zlength fixed_tail = Zlength (StableSort second_tail)).
      { assert (stable_perm := StableSort_perm second_tail).
        assert (stable_zlength : Zlength (StableSort second_tail) = Zlength second_tail)
          by (apply Permutation_Zlength; exact stable_perm).
        lia. }
      assert (insert_le := StableInsert_second_distance_le_prefix
        fixed_prefix second_prefix fixed_head fixed_tail second_head (StableSort second_tail)
        prefix_length stable_tail_length (conj fixed_bound fixed_tail_sorted)).
      assert (extended_prefix_length :
        Zlength (fixed_prefix ++ cons fixed_head nil) =
        Zlength (second_prefix ++ cons second_head nil)).
      { repeat rewrite Zlength_app.
        repeat rewrite Zlength_cons.
        repeat rewrite (@Zlength_nil Z).
        rewrite prefix_length.
        reflexivity. }
      assert (recursive_le := induction_step
        (fixed_prefix ++ cons fixed_head nil) (second_prefix ++ cons second_head nil)
        fixed_tail extended_prefix_length fixed_tail_length fixed_tail_sorted).
      change (SquaredDistance (fixed_prefix ++ fixed_head :: fixed_tail)
          (second_prefix ++ StableInsert second_head (StableSort second_tail)) <=
        SquaredDistance (fixed_prefix ++ fixed_head :: fixed_tail)
          (second_prefix ++ second_head :: second_tail)).
      replace ((fixed_prefix ++ cons fixed_head nil) ++ fixed_tail) with
        (fixed_prefix ++ fixed_head :: fixed_tail) in recursive_le
        by (rewrite <- app_assoc; reflexivity).
      replace ((second_prefix ++ cons second_head nil) ++ StableSort second_tail) with
        (second_prefix ++ second_head :: StableSort second_tail) in recursive_le
        by (rewrite <- app_assoc; reflexivity).
      replace ((second_prefix ++ cons second_head nil) ++ second_tail) with
        (second_prefix ++ second_head :: second_tail) in recursive_le
        by (rewrite <- app_assoc; reflexivity).
      lia.
Qed.

Lemma Permutation_pull_middle {A : Type} :
  forall (value : A) (middle suffix : list A),
    Permutation (middle ++ value :: suffix) (value :: middle ++ suffix).
Proof.
  intros value middle.
  induction middle as [| head tail induction_step].
  - intro suffix; simpl; apply Permutation_refl.
  - intro suffix; simpl.
    eapply Permutation_trans.
    + apply perm_skip; exact (induction_step suffix).
    + apply perm_swap.
Qed.

Lemma Permutation_insert_middle {A : Type} :
  forall (value : A) (middle suffix : list A),
    Permutation (value :: middle ++ suffix) (middle ++ value :: suffix).
Proof.
  intros value middle.
  induction middle as [| head tail induction_step].
  - intro suffix; simpl; apply Permutation_refl.
  - intro suffix; simpl.
    eapply Permutation_trans.
    + apply perm_swap.
    + apply perm_skip; exact (induction_step suffix).
Qed.

Lemma Permutation_swap_two {A : Type} :
  forall (before : list A) (left_value : A) (middle : list A)
    (right_value : A) (after : list A),
    Permutation (before ++ left_value :: middle ++ right_value :: after)
      (before ++ right_value :: middle ++ left_value :: after).
Proof.
  intros before left_value middle right_value after.
  apply Permutation_app_head.
  eapply Permutation_trans.
  - apply perm_skip.
    apply Permutation_pull_middle.
  - eapply Permutation_trans.
    + apply perm_swap.
    + apply perm_skip.
      apply Permutation_insert_middle.
Qed.

Lemma SquaredDistance_swap_second_strict :
  forall first second left_position right_position,
    Zlength first = Zlength second ->
    0 <= left_position -> left_position < right_position ->
    right_position < Zlength first ->
    Znth left_position first 0 < Znth right_position first 0 ->
    Znth right_position second 0 < Znth left_position second 0 ->
    exists other_second,
      Permutation second other_second /\
      SquaredDistance first other_second < SquaredDistance first second.
Proof.
  intros first second left_position right_position length_eq left_nonneg left_right right_bound
    first_order second_order.
  destruct (split_at_two first left_position right_position left_nonneg left_right right_bound) as
    [first_before [first_left [first_middle [first_right [first_after rest]]]]].
  destruct rest as [first_eq rest]; destruct rest as [first_before_length first_middle_length].
  destruct (split_at_two second left_position right_position left_nonneg left_right ltac:(lia)) as
    [second_before [second_left [second_middle [second_right [second_after rest2]]]]].
  destruct rest2 as [second_eq rest2]; destruct rest2 as [second_before_length second_middle_length].
  exists (second_before ++ second_right :: second_middle ++ second_left :: second_after).
  split.
  - rewrite second_eq.
    apply Permutation_swap_two.
  - assert (prefix_length : Zlength first_before = Zlength second_before) by lia.
    assert (middle_length : Zlength first_middle = Zlength second_middle) by lia.
    rewrite first_eq, second_eq.
    rewrite (SquaredDistance_app first_before
      (first_left :: first_middle ++ first_right :: first_after)
      second_before
      (second_left :: second_middle ++ second_right :: second_after) prefix_length).
    rewrite (SquaredDistance_app first_before
      (first_left :: first_middle ++ first_right :: first_after)
      second_before
      (second_right :: second_middle ++ second_left :: second_after) prefix_length).
    simpl.
    rewrite (SquaredDistance_app first_middle (first_right :: first_after)
      second_middle (second_right :: second_after) middle_length).
    rewrite (SquaredDistance_app first_middle (first_right :: first_after)
      second_middle (second_left :: second_after) middle_length).
    simpl.
    assert (value_order : Znth left_position first 0 = first_left).
    { rewrite first_eq.
      rewrite (app_Znth2 0 first_before (first_left :: first_middle ++ first_right :: first_after)
        left_position) by lia.
      replace (left_position - Zlength first_before) with 0 by lia.
      reflexivity. }
    assert (value_order_right : Znth right_position first 0 = first_right).
    { rewrite first_eq.
      rewrite (app_Znth2 0 first_before (first_left :: first_middle ++ first_right :: first_after)
        right_position) by lia.
      replace (right_position - Zlength first_before) with (1 + Zlength first_middle) by lia.
      rewrite (Znth_cons 0 (1 + Zlength first_middle) first_left
        (first_middle ++ first_right :: first_after)) by lia.
      replace (1 + Zlength first_middle - 1) with (Zlength first_middle) by lia.
      rewrite (app_Znth2 0 first_middle (first_right :: first_after) (Zlength first_middle)) by lia.
      replace (Zlength first_middle - Zlength first_middle) with 0 by lia.
      reflexivity. }
    assert (second_value_order : Znth left_position second 0 = second_left).
    { rewrite second_eq.
      rewrite (app_Znth2 0 second_before (second_left :: second_middle ++ second_right :: second_after)
        left_position) by lia.
      replace (left_position - Zlength second_before) with 0 by lia.
      reflexivity. }
    assert (second_value_order_right : Znth right_position second 0 = second_right).
    { rewrite second_eq.
      rewrite (app_Znth2 0 second_before (second_left :: second_middle ++ second_right :: second_after)
        right_position) by lia.
      replace (right_position - Zlength second_before) with (1 + Zlength second_middle) by lia.
      rewrite (Znth_cons 0 (1 + Zlength second_middle) second_left
        (second_middle ++ second_right :: second_after)) by lia.
      replace (1 + Zlength second_middle - 1) with (Zlength second_middle) by lia.
      rewrite (app_Znth2 0 second_middle (second_right :: second_after) (Zlength second_middle)) by lia.
      replace (Zlength second_middle - Zlength second_middle) with 0 by lia.
      reflexivity. }
    rewrite value_order, value_order_right, second_value_order, second_value_order_right in *.
    nia.
Qed.

Lemma SquaredDistance_sym :
  forall first second, SquaredDistance first second = SquaredDistance second first.
Proof.
  induction first as [| head_first tail_first induction_step].
  - intro second; destruct second; simpl; reflexivity.
  - intro second; destruct second as [| head_second tail_second].
    + simpl; reflexivity.
    + simpl.
      rewrite induction_step.
      nia.
Qed.

Lemma MinimumDistance_sym :
  forall first second arranged_first arranged_second,
    MinimumDistance first second arranged_first arranged_second ->
    MinimumDistance second first arranged_second arranged_first.
Proof.
  intros first second arranged_first arranged_second minimum.
  unfold MinimumDistance in minimum.
  destruct minimum as [perm_first [perm_second minimal]].
  unfold MinimumDistance.
  split; [exact perm_second |].
  split; [exact perm_first |].
  intros other_second other_first perm_other_second perm_other_first.
  assert (candidate := minimal other_first other_second perm_other_first perm_other_second).
  rewrite (SquaredDistance_sym arranged_second arranged_first).
  rewrite (SquaredDistance_sym other_second other_first).
  exact candidate.
Qed.

Lemma MinimumDistance_order_preserving_ordered :
  forall first second arranged_first arranged_second,
    NoDup first -> NoDup second ->
    Zlength first = Zlength second ->
    MinimumDistance first second arranged_first arranged_second ->
    forall left right,
      0 <= left -> left < right -> right < Zlength arranged_first ->
      (Znth left arranged_first 0 < Znth right arranged_first 0 <->
       Znth left arranged_second 0 < Znth right arranged_second 0).
Proof.
  intros first second arranged_first arranged_second no_dup_first no_dup_second
    original_length minimum.
  unfold MinimumDistance in minimum.
  destruct minimum as [perm_first [perm_second minimal]].
  assert (no_dup_first_arranged : NoDup arranged_first)
    by (eapply Permutation_NoDup; [exact perm_first | exact no_dup_first]).
  assert (no_dup_second_arranged : NoDup arranged_second)
    by (eapply Permutation_NoDup; [exact perm_second | exact no_dup_second]).
  assert (first_length : Zlength first = Zlength arranged_first)
    by (apply Permutation_Zlength; exact perm_first).
  assert (second_length : Zlength second = Zlength arranged_second)
    by (apply Permutation_Zlength; exact perm_second).
  assert (arranged_length : Zlength arranged_first = Zlength arranged_second) by lia.
  intros left_position right_position left_nonneg left_right right_bound.
  split.
  - intro first_less.
    assert (left_range_first : 0 <= left_position < Zlength arranged_first) by lia.
    assert (right_range_first : 0 <= right_position < Zlength arranged_first) by lia.
    assert (left_range_second : 0 <= left_position < Zlength arranged_second) by lia.
    assert (right_range_second : 0 <= right_position < Zlength arranged_second) by lia.
    destruct (Z.lt_trichotomy (Znth left_position arranged_second 0)
      (Znth right_position arranged_second 0)) as [second_less | [second_equal | second_greater]].
    + exact second_less.
    + assert (positions_equal : left_position = right_position)
        by (exact (NoDup_Znth_injective arranged_second left_position right_position
          no_dup_second_arranged left_range_second right_range_second second_equal)).
      lia.
    + destruct (SquaredDistance_swap_second_strict arranged_first arranged_second
        left_position right_position arranged_length left_nonneg left_right right_bound
        first_less second_greater) as [other_second [swap_perm strict]].
      assert (other_perm : Permutation second other_second)
        by (eapply Permutation_trans; [exact perm_second | exact swap_perm]).
      assert (not_minimal := minimal arranged_first other_second perm_first other_perm).
      lia.
  - intro second_less.
    assert (left_range_first : 0 <= left_position < Zlength arranged_first) by lia.
    assert (right_range_first : 0 <= right_position < Zlength arranged_first) by lia.
    assert (left_range_second : 0 <= left_position < Zlength arranged_second) by lia.
    assert (right_range_second : 0 <= right_position < Zlength arranged_second) by lia.
    destruct (Z.lt_trichotomy (Znth left_position arranged_first 0)
      (Znth right_position arranged_first 0)) as [first_less | [first_equal | first_greater]].
    + exact first_less.
    + assert (positions_equal : left_position = right_position)
        by (exact (NoDup_Znth_injective arranged_first left_position right_position
          no_dup_first_arranged left_range_first right_range_first first_equal)).
      lia.
    + destruct (SquaredDistance_swap_second_strict arranged_second arranged_first
        left_position right_position ltac:(lia) left_nonneg left_right ltac:(lia)
        second_less first_greater) as [other_first [swap_perm strict_swap]].
      assert (strict_original : SquaredDistance other_first arranged_second <
          SquaredDistance arranged_first arranged_second).
      { rewrite (SquaredDistance_sym other_first arranged_second).
        rewrite (SquaredDistance_sym arranged_first arranged_second).
        exact strict_swap. }
      assert (other_perm : Permutation first other_first)
        by (eapply Permutation_trans; [exact perm_first | exact swap_perm]).
      assert (not_minimal := minimal other_first arranged_second other_perm perm_second).
      lia.
Qed.

Lemma OrderAgreement_extend :
  forall left_values right_values,
    Zlength left_values = Zlength right_values ->
    NoDup left_values -> NoDup right_values ->
    (forall left right, 0 <= left -> left < right -> right < Zlength left_values ->
      (Znth left left_values 0 < Znth right left_values 0 <->
       Znth left right_values 0 < Znth right right_values 0)) ->
    forall left right,
      0 <= left < Zlength left_values -> 0 <= right < Zlength left_values ->
      (Znth left left_values 0 < Znth right left_values 0 <->
       Znth left right_values 0 < Znth right right_values 0).
Proof.
  intros left_values right_values length_eq left_no_dup right_no_dup ordered
    left_position right_position left_range right_range.
  destruct (Z.lt_trichotomy left_position right_position) as [left_right | [equal | right_left]].
  - apply ordered; lia.
  - subst right_position.
    split; intro impossible; lia.
  - assert (left_right_values : Znth left_position left_values 0 <> Znth right_position left_values 0).
    { intro value_eq.
      assert (position_eq : left_position = right_position)
        by (exact (NoDup_Znth_injective left_values left_position right_position
          left_no_dup left_range right_range value_eq)).
      lia. }
    assert (left_range_right : 0 <= left_position < Zlength right_values) by lia.
    assert (right_range_right : 0 <= right_position < Zlength right_values) by lia.
    assert (right_values_ne : Znth left_position right_values 0 <> Znth right_position right_values 0).
    { intro value_eq.
      assert (position_eq : left_position = right_position)
        by (exact (NoDup_Znth_injective right_values left_position right_position
          right_no_dup left_range_right right_range_right value_eq)).
      lia. }
    assert (reversed := ordered right_position left_position ltac:(lia) ltac:(lia) ltac:(lia)).
    split.
    + intro left_less.
      destruct (Z.lt_trichotomy (Znth left_position right_values 0)
        (Znth right_position right_values 0)) as [desired | [equal | opposite]].
      * exact desired.
      * contradiction.
      * assert (left_reversed : Znth right_position left_values 0 < Znth left_position left_values 0)
          by (apply (proj2 reversed); exact opposite).
        lia.
    + intro right_less.
      destruct (Z.lt_trichotomy (Znth left_position left_values 0)
        (Znth right_position left_values 0)) as [desired | [equal | opposite]].
      * exact desired.
      * contradiction.
      * assert (right_reversed : Znth right_position right_values 0 < Znth left_position right_values 0)
          by (apply (proj1 reversed); exact opposite).
        lia.
Qed.

Lemma MinimumDistance_order_preserving :
  forall first second arranged_first arranged_second,
    NoDup first -> NoDup second ->
    Zlength first = Zlength second ->
    MinimumDistance first second arranged_first arranged_second ->
    forall left right,
      0 <= left < Zlength arranged_first -> 0 <= right < Zlength arranged_first ->
      (Znth left arranged_first 0 < Znth right arranged_first 0 <->
       Znth left arranged_second 0 < Znth right arranged_second 0).
Proof.
  intros first second arranged_first arranged_second no_dup_first no_dup_second
    original_length minimum.
  unfold MinimumDistance in minimum.
  destruct minimum as [perm_first [perm_second minimal]].
  assert (no_dup_first_arranged : NoDup arranged_first)
    by (eapply Permutation_NoDup; [exact perm_first | exact no_dup_first]).
  assert (no_dup_second_arranged : NoDup arranged_second)
    by (eapply Permutation_NoDup; [exact perm_second | exact no_dup_second]).
  assert (first_length : Zlength first = Zlength arranged_first)
    by (apply Permutation_Zlength; exact perm_first).
  assert (second_length : Zlength second = Zlength arranged_second)
    by (apply Permutation_Zlength; exact perm_second).
  assert (arranged_length : Zlength arranged_first = Zlength arranged_second) by lia.
  apply OrderAgreement_extend; [exact arranged_length | exact no_dup_first_arranged | exact no_dup_second_arranged |].
  intros left right left_nonneg left_right right_bound.
  apply MinimumDistance_order_preserving_ordered with
    (first := first) (second := second)
    (arranged_first := arranged_first) (arranged_second := arranged_second).
  - exact no_dup_first.
  - exact no_dup_second.
  - lia.
  - unfold MinimumDistance; split; [exact perm_first | split; [exact perm_second | exact minimal]].
  - exact left_nonneg.
  - exact left_right.
  - exact right_bound.
Qed.

Lemma Znth_KeySequence :
  forall keys order position,
    0 <= position < Zlength order ->
    Znth position (KeySequence keys order) 0 = Znth (Znth position order 0) keys 0.
Proof.
  intros keys order position position_range.
  unfold KeySequence.
  rewrite (Znth_map (fun index => Znth index keys 0) order position 0 0) by exact position_range.
  reflexivity.
Qed.

Lemma Zlength_KeySequence :
  forall keys order, Zlength (KeySequence keys order) = Zlength order.
Proof.
  intros keys order.
  unfold KeySequence.
  rewrite Zlength_map_same.
  reflexivity.
Qed.

Lemma fold_positionwise :
  forall left_values right_values left_target right_target,
    Zlength left_values = Zlength right_values ->
    (forall position, 0 <= position < Zlength left_values ->
      (Znth position left_values 0 < left_target <->
       Znth position right_values 0 < right_target)) ->
    fold_right (fun value total => total + if Z.ltb value left_target then 1 else 0)
      0 left_values =
    fold_right (fun value total => total + if Z.ltb value right_target then 1 else 0)
      0 right_values.
Proof.
  intros left_values.
  induction left_values as [| left_head left_tail induction_step].
  - intros right_values left_target right_target length_eq pattern.
    destruct right_values as [| right_head right_tail].
    + reflexivity.
    + rewrite Zlength_nil in length_eq.
      rewrite Zlength_cons in length_eq.
      pose proof (Zlength_nonneg right_tail); lia.
  - intros right_values left_target right_target length_eq pattern.
    destruct right_values as [| right_head right_tail].
    + rewrite Zlength_nil in length_eq.
      rewrite Zlength_cons in length_eq.
      pose proof (Zlength_nonneg left_tail); lia.
    + assert (head_pattern := pattern 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg left_tail); lia)).
      rewrite Znth0_cons, Znth0_cons in head_pattern.
      assert (tail_length : Zlength left_tail = Zlength right_tail).
      { repeat rewrite Zlength_cons in length_eq; lia. }
      assert (tail_pattern : forall position, 0 <= position < Zlength left_tail ->
          (Znth position left_tail 0 < left_target <->
           Znth position right_tail 0 < right_target)).
      { intros position position_range.
        assert (current_range : 0 <= position + 1 < Zlength (cons left_head left_tail))
          by (rewrite Zlength_cons; pose proof (Zlength_nonneg left_tail); lia).
        assert (shifted := pattern (position + 1) current_range).
        rewrite (Znth_cons 0 (position + 1) left_head left_tail) in shifted by lia.
        rewrite (Znth_cons 0 (position + 1) right_head right_tail) in shifted by lia.
        replace (position + 1 - 1) with position in shifted by lia.
        exact shifted. }
      assert (flag_eq :
        (if Z.ltb left_head left_target then 1 else 0) =
        (if Z.ltb right_head right_target then 1 else 0)).
      { destruct (Z.ltb left_head left_target) eqn:left_flag;
          destruct (Z.ltb right_head right_target) eqn:right_flag.
        - reflexivity.
        - apply Z.ltb_lt in left_flag.
          apply Z.ltb_ge in right_flag.
          destruct head_pattern as [forward backward].
          assert (contradiction := forward left_flag).
          lia.
        - apply Z.ltb_ge in left_flag.
          apply Z.ltb_lt in right_flag.
          destruct head_pattern as [forward backward].
          assert (contradiction := backward right_flag).
          lia.
        - reflexivity. }
      simpl.
      rewrite (induction_step right_tail left_target right_target tail_length tail_pattern).
      rewrite flag_eq.
      lia.
Qed.

Lemma filter_subset_length :
  forall (left_predicate right_predicate : Z -> bool) values,
    (forall value, In value values ->
      left_predicate value = true -> right_predicate value = true) ->
    (length (filter left_predicate values) <= length (filter right_predicate values))%nat.
Proof.
  intros left_predicate right_predicate values.
  induction values as [| value rest induction_step].
  - intro implication; simpl; apply Nat.le_refl.
  - intro implication.
    assert (rest_implication : forall item, In item rest ->
        left_predicate item = true -> right_predicate item = true)
      by (intros item item_in; apply implication; right; exact item_in).
    assert (recursive := induction_step rest_implication).
    destruct (left_predicate value) eqn:left_flag.
    + assert (right_flag : right_predicate value = true)
        by (apply implication; [left; reflexivity | exact left_flag]).
      simpl; rewrite left_flag, right_flag.
      exact (le_n_S _ _ recursive).
    + destruct (right_predicate value) eqn:right_flag.
      * simpl; rewrite left_flag, right_flag.
        exact (le_S _ _ recursive).
      * simpl; rewrite left_flag, right_flag; exact recursive.
Qed.

Lemma count_lt_strict :
  forall values left_value right_value,
    In left_value values -> left_value < right_value ->
    fold_right (fun value total => total + if Z.ltb value left_value then 1 else 0) 0 values <
    fold_right (fun value total => total + if Z.ltb value right_value then 1 else 0) 0 values.
Proof.
  intros values left_value right_value left_membership left_right.
  destruct (in_split left_value values left_membership) as [before [after values_eq]].
  subst values.
  repeat rewrite fold_predicate_count.
  apply Nat2Z.inj_lt.
  assert (before_subset :
    (length (filter (fun value => Z.ltb value left_value) before) <=
     length (filter (fun value => Z.ltb value right_value) before))%nat).
  { apply filter_subset_length.
    intros value value_in value_lt.
    apply Z.ltb_lt in value_lt.
    apply Z.ltb_lt; lia. }
  assert (after_subset :
    (length (filter (fun value => Z.ltb value left_value) after) <=
     length (filter (fun value => Z.ltb value right_value) after))%nat).
  { apply filter_subset_length.
    intros value value_in value_lt.
    apply Z.ltb_lt in value_lt.
    apply Z.ltb_lt; lia. }
  assert (left_false : Z.ltb left_value left_value = false) by (apply Z.ltb_ge; lia).
  assert (right_true : Z.ltb left_value right_value = true) by (apply Z.ltb_lt; lia).
  repeat rewrite filter_app.
  simpl.
  rewrite left_false, right_true.
  repeat rewrite app_length.
  simpl.
  lia.
Qed.

Lemma same_count_same_value :
  forall values left_value right_value,
    In left_value values -> In right_value values ->
    fold_right (fun value total => total + if Z.ltb value left_value then 1 else 0) 0 values =
    fold_right (fun value total => total + if Z.ltb value right_value then 1 else 0) 0 values ->
    left_value = right_value.
Proof.
  intros values left_value right_value left_in right_in counts.
  destruct (Z.lt_trichotomy left_value right_value) as [left_right | [equal | right_left]].
  - assert (strict := count_lt_strict values left_value right_value left_in left_right).
    lia.
  - exact equal.
  - assert (strict := count_lt_strict values right_value left_value right_in right_left).
    lia.
Qed.

Lemma SameOrderPattern_eq :
  forall left_values right_values,
    Zlength left_values = Zlength right_values ->
    Permutation left_values right_values ->
    (forall left right,
      0 <= left < Zlength left_values -> 0 <= right < Zlength left_values ->
      (Znth left left_values 0 < Znth right left_values 0 <->
       Znth left right_values 0 < Znth right right_values 0)) ->
    left_values = right_values.
Proof.
  intros left_values right_values length_eq perm pattern.
  apply (proj2 (list_eq_ext left_values right_values 0)).
  split; [exact length_eq |].
  intros position position_range.
  assert (right_range : 0 <= position < Zlength right_values) by lia.
  assert (left_membership : In (Znth position left_values 0) left_values)
    by (apply Znth_in_full; exact position_range).
  assert (right_membership : In (Znth position right_values 0) right_values)
    by (apply Znth_in_full; exact right_range).
  assert (right_target_membership : In (Znth position right_values 0) right_values)
    by (apply Znth_in_full; exact right_range).
  assert (left_target_membership_right : In (Znth position left_values 0) right_values)
    by (eapply Permutation_in; [exact perm | exact left_membership]).
  assert (pointwise_counts :
    fold_right (fun value total => total + if Z.ltb value (Znth position left_values 0) then 1 else 0)
      0 left_values =
    fold_right (fun value total => total + if Z.ltb value (Znth position right_values 0) then 1 else 0)
      0 right_values).
  { apply fold_positionwise; [exact length_eq |].
    intros other other_range.
    exact (pattern other position other_range position_range). }
  assert (permuted_counts :
    fold_right (fun value total => total + if Z.ltb value (Znth position left_values 0) then 1 else 0)
      0 left_values =
    fold_right (fun value total => total + if Z.ltb value (Znth position left_values 0) then 1 else 0)
      0 right_values)
    by (apply fold_predicate_order_perm; exact perm).
  assert (same_counts_right :
    fold_right (fun value total => total + if Z.ltb value (Znth position left_values 0) then 1 else 0)
      0 right_values =
    fold_right (fun value total => total + if Z.ltb value (Znth position right_values 0) then 1 else 0)
      0 right_values) by lia.
  exact (same_count_same_value right_values (Znth position left_values 0)
    (Znth position right_values 0) left_target_membership_right right_target_membership
    same_counts_right).
Qed.

Lemma InversionCount_triangle :
  forall paired first_order second_order count,
    Zlength first_order = count ->
    Zlength paired = count ->
    Permutation first_order (IdentityOrder count) ->
    Permutation paired (IdentityOrder count) ->
    second_order = KeySequence paired first_order ->
    InversionCount paired <= InversionCount first_order + InversionCount second_order.
Proof.
  intros paired first_order second_order count first_length paired_length
    first_perm paired_perm second_eq.
  assert (count_nonneg : 0 <= count) by (pose proof (Zlength_nonneg first_order); lia).
  assert (first_index : IndexValues first_order count)
    by (apply IndexValues_of_identity_perm; [exact first_length | exact first_perm]).
  assert (first_no_dup : NoDup first_order)
    by (eapply Permutation_NoDup; [apply Permutation_sym; exact first_perm | apply IdentityOrder_NoDup]).
  assert (sorted_eq := StableSort_eq_identity first_order count first_length first_index first_perm).
  assert (sort_reach := StableSort_reach first_order).
  assert (reverse_reach := SwapReach_reverse (StableSortSwaps first_order) first_order nil
    (StableSort first_order) nil sort_reach).
  assert (mapped := SwapReach_map_key (StableSortSwaps first_order) paired
    (StableSort first_order) nil first_order nil reverse_reach).
  rewrite sorted_eq in mapped.
  rewrite (KeySequence_identity_full paired count paired_length) in mapped.
  rewrite <- second_eq in mapped.
  assert (steps_count : Z.of_nat (StableSortSwaps first_order) = InversionCount first_order).
  { rewrite (StableSortSwaps_count first_order first_no_dup).
    apply PairInversionCount_eq. }
  destruct (SwapReach_inversion_bound (StableSortSwaps first_order) paired nil second_order nil mapped)
    as [paired_bound _].
  rewrite steps_count in paired_bound.
  exact paired_bound.
Qed.

Lemma RankPairing_MinimumAdjacentSwaps_lower :
  forall first second paired steps arranged_first arranged_second,
    Zlength first = Zlength second ->
    NoDup first -> NoDup second ->
    RankPairing first second paired ->
    SwapReach steps first second arranged_first arranged_second ->
    MinimumDistance first second arranged_first arranged_second ->
    InversionCount paired <= Z.of_nat steps.
Proof.
  intros first second paired steps arranged_first arranged_second original_length
    first_no_dup second_no_dup ranking reach endpoint_minimum.
  unfold RankPairing in ranking.
  destruct ranking as [paired_length [paired_perm rank_compare]].
  assert (minimum_order := MinimumDistance_order_preserving first second
    arranged_first arranged_second first_no_dup second_no_dup original_length endpoint_minimum).
  unfold MinimumDistance in endpoint_minimum.
  destruct endpoint_minimum as [first_perm [second_perm minimal]].
  destruct (SwapReach_orders steps first second arranged_first arranged_second reach) as
    [first_steps [second_steps [first_order [second_order rest]]]].
  destruct rest as [steps_eq rest]; destruct rest as [first_repr rest];
    destruct rest as [second_repr rest]; destruct rest as [first_order_perm rest];
    destruct rest as [second_order_perm rest]; destruct rest as [first_inversion_bound second_inversion_bound].
  assert (first_order_length : Zlength first_order = Zlength first).
  { assert (perm_length := Permutation_Zlength first_order (IdentityOrder (Zlength first)) first_order_perm).
    rewrite Zlength_IdentityOrder_nonneg in perm_length by (apply Zlength_nonneg).
    exact perm_length. }
  assert (second_order_length : Zlength second_order = Zlength second).
  { assert (perm_length := Permutation_Zlength second_order (IdentityOrder (Zlength second)) second_order_perm).
    rewrite Zlength_IdentityOrder_nonneg in perm_length by (apply Zlength_nonneg).
    exact perm_length. }
  assert (arranged_first_length : Zlength arranged_first = Zlength first).
  { assert (perm_length := Permutation_Zlength first arranged_first first_perm); lia. }
  assert (arranged_second_length : Zlength arranged_second = Zlength second).
  { assert (perm_length := Permutation_Zlength second arranged_second second_perm); lia. }
  assert (first_order_index : IndexValues first_order (Zlength first))
    by (apply IndexValues_of_identity_perm; [exact first_order_length | exact first_order_perm]).
  assert (second_order_index : IndexValues second_order (Zlength second))
    by (apply IndexValues_of_identity_perm; [exact second_order_length | exact second_order_perm]).
  remember (KeySequence paired first_order) as desired_order.
  remember (KeySequence second desired_order) as desired_second.
  assert (desired_order_length : Zlength desired_order = Zlength first).
  { rewrite Heqdesired_order.
    unfold KeySequence; rewrite Zlength_map_same; exact first_order_length. }
  assert (desired_order_paired_perm : Permutation desired_order paired).
  { rewrite Heqdesired_order.
    apply Permutation_KeySequence with (count := Zlength first);
      [exact paired_length | exact first_order_perm]. }
  assert (desired_order_perm_first : Permutation desired_order (IdentityOrder (Zlength first)))
    by (eapply Permutation_trans; [exact desired_order_paired_perm | exact paired_perm]).
  assert (desired_order_perm_second : Permutation desired_order (IdentityOrder (Zlength second))).
  { rewrite <- original_length; exact desired_order_perm_first. }
  assert (desired_order_index : IndexValues desired_order (Zlength second))
    by (apply IndexValues_of_identity_perm;
      [lia | exact desired_order_perm_second]).
  assert (desired_second_length : Zlength desired_second = Zlength second).
  { rewrite Heqdesired_second.
    unfold KeySequence; rewrite Zlength_map_same; lia. }
  assert (desired_second_perm : Permutation desired_second second)
    by (rewrite Heqdesired_second; apply Permutation_KeySequence with (count := Zlength second);
      [reflexivity | exact desired_order_perm_second]).
  assert (as_desired_perm : Permutation arranged_second desired_second).
  { eapply Permutation_trans.
    - apply Permutation_sym; exact second_perm.
    - apply Permutation_sym; exact desired_second_perm. }
  assert (rank_pattern : forall left right,
      0 <= left < Zlength arranged_first -> 0 <= right < Zlength arranged_first ->
      (Znth left arranged_first 0 < Znth right arranged_first 0 <->
       Znth left desired_second 0 < Znth right desired_second 0)).
  { intros left right left_range right_range.
    assert (first_left_value : Znth left arranged_first 0 =
        Znth (Znth left first_order 0) first 0).
    { rewrite first_repr.
      apply Znth_KeySequence; lia. }
    assert (first_right_value : Znth right arranged_first 0 =
        Znth (Znth right first_order 0) first 0).
    { rewrite first_repr.
      apply Znth_KeySequence; lia. }
    assert (left_order_range : 0 <= Znth left first_order 0 < Zlength first)
      by (apply IndexValues_at with (order := first_order) (count := Zlength first);
        assumption || lia).
    assert (right_order_range : 0 <= Znth right first_order 0 < Zlength first)
      by (apply IndexValues_at with (order := first_order) (count := Zlength first);
        assumption || lia).
    assert (desired_left_order : Znth left desired_order 0 =
        Znth (Znth left first_order 0) paired 0).
    { rewrite Heqdesired_order.
      apply Znth_KeySequence; lia. }
    assert (desired_right_order : Znth right desired_order 0 =
        Znth (Znth right first_order 0) paired 0).
    { rewrite Heqdesired_order.
      apply Znth_KeySequence; lia. }
    assert (desired_left_value : Znth left desired_second 0 =
        Znth (Znth (Znth left first_order 0) paired 0) second 0).
    { rewrite Heqdesired_second.
      rewrite (Znth_KeySequence second desired_order left ltac:(lia)).
      rewrite desired_left_order.
      reflexivity. }
    assert (desired_right_value : Znth right desired_second 0 =
        Znth (Znth (Znth right first_order 0) paired 0) second 0).
    { rewrite Heqdesired_second.
      rewrite (Znth_KeySequence second desired_order right ltac:(lia)).
      rewrite desired_right_order.
      reflexivity. }
    rewrite first_left_value, first_right_value, desired_left_value, desired_right_value.
    exact (rank_compare (Znth left first_order 0) (Znth right first_order 0)
      left_order_range right_order_range). }
  assert (as_desired_pattern : forall left right,
      0 <= left < Zlength arranged_second -> 0 <= right < Zlength arranged_second ->
      (Znth left arranged_second 0 < Znth right arranged_second 0 <->
       Znth left desired_second 0 < Znth right desired_second 0)).
  { intros left right left_range right_range.
    assert (left_arranged_first : 0 <= left < Zlength arranged_first) by lia.
    assert (right_arranged_first : 0 <= right < Zlength arranged_first) by lia.
    assert (minimum_iff := minimum_order left right left_arranged_first right_arranged_first).
    assert (rank_iff := rank_pattern left right left_arranged_first right_arranged_first).
    split.
    + intro as_less.
      apply (proj1 rank_iff).
      apply (proj2 minimum_iff).
      exact as_less.
    + intro desired_less.
      apply (proj1 minimum_iff).
      apply (proj2 rank_iff).
      exact desired_less. }
  assert (as_desired_eq : arranged_second = desired_second).
  { apply SameOrderPattern_eq.
    - exact arranged_second_length || lia.
    - exact as_desired_perm.
    - exact as_desired_pattern. }
  assert (second_desired_order_eq : second_order = desired_order).
  { apply (proj2 (list_eq_ext second_order desired_order 0)).
    split; [lia |].
    intros position position_range.
    assert (values_eq :
        Znth position (KeySequence second second_order) 0 =
        Znth position (KeySequence second desired_order) 0).
    { rewrite <- second_repr, <- Heqdesired_second.
      exact (f_equal (fun values => Znth position values 0) as_desired_eq). }
    rewrite (Znth_KeySequence second second_order position ltac:(lia)) in values_eq.
    rewrite (Znth_KeySequence second desired_order position ltac:(lia)) in values_eq.
    apply (NoDup_Znth_injective second (Znth position second_order 0)
      (Znth position desired_order 0) second_no_dup
      ltac:(apply IndexValues_at with (order := second_order) (count := Zlength second); assumption || lia)
      ltac:(apply IndexValues_at with (order := desired_order) (count := Zlength second); assumption || lia)
      values_eq). }
  assert (second_desired : second_order = KeySequence paired first_order).
  { rewrite second_desired_order_eq; exact Heqdesired_order. }
  assert (triangle := InversionCount_triangle paired first_order second_order (Zlength first)
    first_order_length paired_length first_order_perm paired_perm second_desired).
  rewrite steps_eq.
  rewrite Nat2Z.inj_add.
  lia.
Qed.

Lemma SortedByZ_Permutation_eq :
  forall left_values right_values,
    SortedByZ left_values -> SortedByZ right_values ->
    Permutation left_values right_values -> left_values = right_values.
Proof.
  intros left_values.
  induction left_values as [| left_head left_tail induction_step].
  - intros right_values left_sorted right_sorted perm.
    apply Permutation_nil in perm.
    rewrite perm.
    reflexivity.
  - intros right_values left_sorted right_sorted perm.
    destruct right_values as [| right_head right_tail].
    + apply Permutation_sym in perm; apply Permutation_nil in perm; discriminate.
    + simpl in left_sorted, right_sorted.
      destruct left_sorted as [left_bound left_tail_sorted].
      destruct right_sorted as [right_bound right_tail_sorted].
      assert (left_in_right : In left_head (right_head :: right_tail))
        by (eapply Permutation_in; [exact perm | left; reflexivity]).
      assert (right_in_left : In right_head (left_head :: left_tail))
        by (eapply Permutation_in; [apply Permutation_sym; exact perm | left; reflexivity]).
      assert (left_le_right : left_head <= right_head).
      { destruct right_in_left as [same | in_tail].
        - lia.
        - exact (left_bound right_head in_tail). }
      assert (right_le_left : right_head <= left_head).
      { destruct left_in_right as [same | in_tail].
        - lia.
        - exact (right_bound left_head in_tail). }
      assert (heads_equal : left_head = right_head) by lia.
      subst right_head.
      assert (tail_perm : Permutation left_tail right_tail)
        by (exact (Permutation_cons_inv (a := left_head) perm)).
      assert (tail_eq := induction_step right_tail left_tail_sorted right_tail_sorted tail_perm).
      rewrite tail_eq.
      reflexivity.
Qed.

Lemma SortedByZ_Znth_le :
  forall values left right,
    SortedByZ values ->
    0 <= left -> left < Zlength values -> left <= right -> right < Zlength values ->
    Znth left values 0 <= Znth right values 0.
Proof.
  intros values.
  induction values as [| head tail induction_step].
  - intros left right sorted left_nonneg left_bound left_right right_bound.
    rewrite (@Zlength_nil Z) in left_bound.
    lia.
  - intros left right sorted left_nonneg left_bound left_right right_bound.
    simpl in sorted.
    destruct sorted as [head_bound tail_sorted].
    destruct (Z.eq_dec left 0) as [left_zero | left_nonzero].
    + subst left.
      rewrite Znth0_cons.
      destruct (Z.eq_dec right 0) as [right_zero | right_nonzero].
      * subst right; rewrite Znth0_cons; lia.
      * assert (right_positive : 0 < right) by lia.
        rewrite (Znth_cons 0 right head tail) by lia.
        assert (tail_range : 0 <= right - 1 < Zlength tail)
          by (rewrite Zlength_cons in right_bound; lia).
        assert (value_in : In (Znth (right - 1) tail 0) tail)
          by (apply Znth_in_full with (default := 0); exact tail_range).
        exact (head_bound (Znth (right - 1) tail 0) value_in).
    + assert (left_positive : 0 < left) by lia.
      assert (right_positive : 0 < right) by lia.
      rewrite (Znth_cons 0 left head tail) by lia.
      rewrite (Znth_cons 0 right head tail) by lia.
      apply induction_step.
      * exact tail_sorted.
      * lia.
      * rewrite Zlength_cons in left_bound; lia.
      * lia.
      * rewrite Zlength_cons in right_bound; lia.
Qed.

Lemma SortedByZ_Znth_lt :
  forall values left right,
    NoDup values -> SortedByZ values ->
    0 <= left -> left < right -> right < Zlength values ->
    Znth left values 0 < Znth right values 0.
Proof.
  intros values left right no_dup sorted left_nonneg left_right right_bound.
  assert (left_bound : left < Zlength values) by lia.
  assert (right_nonneg : 0 <= right) by lia.
  assert (le_value := SortedByZ_Znth_le values left right sorted left_nonneg left_bound ltac:(lia) right_bound).
  assert (ne_value : Znth left values 0 <> Znth right values 0).
  { intro equal.
    assert (equal_position : left = right)
      by (exact (NoDup_Znth_injective values left right no_dup
        (conj left_nonneg left_bound) (conj right_nonneg right_bound) equal)).
    lia. }
  lia.
Qed.

Lemma SortedByZ_of_Znth_lt :
  forall values,
    (forall left right, 0 <= left -> left < right -> right < Zlength values ->
      Znth left values 0 < Znth right values 0) ->
    SortedByZ values.
Proof.
  intros values.
  induction values as [| head tail induction_step].
  - intro ordered; simpl; exact I.
  - intro ordered.
    simpl.
    split.
    + intros value value_in.
      destruct (In_position 0 tail value value_in) as [position [position_range position_value]].
      assert (ordered_pair := ordered 0 (position + 1) ltac:(lia) ltac:(lia)
        ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg tail); lia)).
      rewrite Znth0_cons in ordered_pair.
      rewrite (Znth_cons 0 (position + 1) head tail) in ordered_pair by lia.
      replace (position + 1 - 1) with position in ordered_pair by lia.
      rewrite position_value in ordered_pair.
      lia.
    + apply induction_step.
      intros left right left_nonneg left_right right_bound.
      assert (ordered_pair := ordered (left + 1) (right + 1) ltac:(lia) ltac:(lia)
        ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg tail); lia)).
      rewrite (Znth_cons 0 (left + 1) head tail) in ordered_pair by lia.
      rewrite (Znth_cons 0 (right + 1) head tail) in ordered_pair by lia.
      replace (left + 1 - 1) with left in ordered_pair by lia.
      replace (right + 1 - 1) with right in ordered_pair by lia.
      exact ordered_pair.
Qed.

Fixpoint StableInsertIndexBy (keys : list Z) (pivot : Z) (order : list Z) : list Z :=
  match order with
  | nil => cons pivot nil
  | cons head tail =>
      if Z.ltb (Znth pivot keys 0) (Znth head keys 0) then cons pivot (cons head tail)
      else cons head (StableInsertIndexBy keys pivot tail)
  end.

Fixpoint StableSortIndexBy (keys : list Z) (order : list Z) : list Z :=
  match order with
  | nil => nil
  | cons head tail => StableInsertIndexBy keys head (StableSortIndexBy keys tail)
  end.

Lemma StableInsertIndexBy_perm :
  forall keys pivot order,
    Permutation (StableInsertIndexBy keys pivot order) (cons pivot order).
Proof.
  intros keys pivot order.
  induction order as [| head tail induction_step].
  - simpl; apply Permutation_refl.
  - simpl.
    destruct (Z.ltb (Znth pivot keys 0) (Znth head keys 0)).
    + apply Permutation_refl.
    + apply Permutation_trans with (l' := cons head (cons pivot tail)).
      * apply perm_skip; exact induction_step.
      * apply perm_swap.
Qed.

Lemma StableSortIndexBy_perm :
  forall keys order, Permutation (StableSortIndexBy keys order) order.
Proof.
  intros keys order.
  induction order as [| head tail induction_step].
  - simpl; apply Permutation_refl.
  - simpl.
    eapply Permutation_trans.
    + apply StableInsertIndexBy_perm.
    + apply perm_skip; exact induction_step.
Qed.

Lemma Permutation_KeySequence_orders :
  forall keys left_order right_order,
    Permutation left_order right_order ->
    Permutation (KeySequence keys left_order) (KeySequence keys right_order).
Proof.
  intros keys left_order right_order order_perm.
  unfold KeySequence.
  apply Permutation_map.
  exact order_perm.
Qed.

Lemma StableInsertIndexBy_sorted :
  forall keys pivot order,
    SortedByZ (KeySequence keys order) ->
    SortedByZ (KeySequence keys (StableInsertIndexBy keys pivot order)).
Proof.
  intros keys pivot order.
  induction order as [| head tail induction_step].
  - intro sorted.
    change (SortedByZ (cons (Znth pivot keys 0) nil)).
    split; [intros value value_in; contradiction | exact I].
  - intro sorted.
    change (SortedByZ (KeySequence keys
      (if Z.ltb (Znth pivot keys 0) (Znth head keys 0) then cons pivot (cons head tail)
       else cons head (StableInsertIndexBy keys pivot tail)))).
    destruct (Z.ltb (Znth pivot keys 0) (Znth head keys 0)) eqn:pivot_head.
    + change (SortedByZ (cons (Znth pivot keys 0) (cons (Znth head keys 0) (KeySequence keys tail)))).
      destruct sorted as [head_bound tail_sorted].
      split.
      * intros value value_in.
        destruct value_in as [value_head | value_tail].
        -- subst value; apply Z.ltb_lt in pivot_head; lia.
        -- assert (head_le_value := head_bound value value_tail); lia.
      * split; [exact head_bound | exact tail_sorted].
    + change (SortedByZ (cons (Znth head keys 0) (KeySequence keys (StableInsertIndexBy keys pivot tail)))).
      destruct sorted as [head_bound tail_sorted].
      split.
      * intros value value_in.
        assert (original_in : In value (KeySequence keys (cons pivot tail))).
        { assert (perm := StableInsertIndexBy_perm keys pivot tail).
          assert (seq_perm := Permutation_KeySequence_orders keys
            (StableInsertIndexBy keys pivot tail) (cons pivot tail) perm).
          eapply Permutation_in; [exact seq_perm | exact value_in]. }
        change (In value (cons (Znth pivot keys 0) (KeySequence keys tail))) in original_in.
        destruct original_in as [value_pivot | value_tail].
        -- subst value; apply Z.ltb_ge in pivot_head; exact pivot_head.
        -- exact (head_bound value value_tail).
      * apply induction_step.
        exact tail_sorted.
Qed.

Lemma StableSortIndexBy_sorted :
  forall keys order, SortedByZ (KeySequence keys (StableSortIndexBy keys order)).
Proof.
  intros keys order.
  induction order as [| head tail induction_step].
  - simpl; exact I.
  - simpl.
    apply StableInsertIndexBy_sorted; exact induction_step.
Qed.

Lemma OrderAgreement_sorted_second :
  forall first second order,
    Zlength first = Zlength second ->
    Zlength order = Zlength first ->
    IndexValues order (Zlength first) ->
    NoDup (KeySequence first order) ->
    SortedByZ (KeySequence first order) ->
    (forall left right,
      0 <= left < Zlength first -> 0 <= right < Zlength first ->
      (Znth left first 0 < Znth right first 0 <->
       Znth left second 0 < Znth right second 0)) ->
    SortedByZ (KeySequence second order).
Proof.
  intros first second order first_second_length order_length
    order_index first_no_dup first_sorted agreement.
  apply SortedByZ_of_Znth_lt.
  intros left right left_nonneg left_right right_bound.
  assert (second_key_length : Zlength (KeySequence second order) = Zlength order)
    by (apply Zlength_KeySequence).
  assert (order_right_bound : right < Zlength order)
    by (rewrite <- second_key_length; exact right_bound).
  assert (order_left_bound : 0 <= left < Zlength order) by lia.
  assert (order_right_range : 0 <= right < Zlength order) by lia.
  assert (order_left_count : left < Zlength first) by lia.
  assert (order_right_count : right < Zlength first) by lia.
  assert (first_key_length : Zlength (KeySequence first order) = Zlength order)
    by (apply Zlength_KeySequence).
  assert (first_right_bound : right < Zlength (KeySequence first order))
    by (rewrite first_key_length; exact order_right_bound).
  assert (first_strict := SortedByZ_Znth_lt (KeySequence first order) left right
    first_no_dup first_sorted left_nonneg left_right first_right_bound).
  assert (index_left_range := IndexValues_at order (Zlength first) left
    order_index order_length left_nonneg order_left_count).
  assert (index_right_range := IndexValues_at order (Zlength first) right
    order_index order_length (proj1 order_right_range) order_right_count).
  assert (left_first_eq := Znth_KeySequence first order left order_left_bound).
  assert (right_first_eq := Znth_KeySequence first order right
    order_right_range).
  assert (first_original_lt :
    Znth (Znth left order 0) first 0 < Znth (Znth right order 0) first 0).
  { rewrite <- left_first_eq, <- right_first_eq.
    exact first_strict. }
  assert (second_original_lt :=
    (proj1 (agreement (Znth left order 0) (Znth right order 0)
      index_left_range index_right_range)) first_original_lt).
  assert (left_second_eq := Znth_KeySequence second order left order_left_bound).
  assert (right_second_eq := Znth_KeySequence second order right
    order_right_range).
  rewrite left_second_eq, right_second_eq.
  exact second_original_lt.
Qed.

Lemma SquaredDistance_KeySequence_fold :
  forall first second order,
    Zlength first = Zlength second ->
    SquaredDistance (KeySequence first order) (KeySequence second order) =
    fold_right
      (fun index total => total +
        (Znth index first 0 - Znth index second 0) *
        (Znth index first 0 - Znth index second 0)) 0 order.
Proof.
  intros first second order length_eq.
  induction order as [| index rest induction_step].
  - simpl; reflexivity.
  - rewrite KeySequence_cons, KeySequence_cons.
    simpl.
    rewrite induction_step.
    lia.
Qed.

Lemma SquaredDistance_KeySequence_perm :
  forall first second order count,
    Zlength first = count -> Zlength second = count ->
    Permutation order (IdentityOrder count) ->
    SquaredDistance (KeySequence first order) (KeySequence second order) =
    SquaredDistance first second.
Proof.
  intros first second order count first_length second_length order_perm.
  assert (keys_length : Zlength first = Zlength second) by lia.
  assert (fold_order := SquaredDistance_KeySequence_fold first second order keys_length).
  assert (fold_identity := SquaredDistance_KeySequence_fold first second (IdentityOrder count) keys_length).
  assert (fold_perm := fold_right_add_perm
    (fun index => (Znth index first 0 - Znth index second 0) *
      (Znth index first 0 - Znth index second 0)) order (IdentityOrder count) order_perm).
  assert (identity_first : KeySequence first (IdentityOrder count) = first)
    by (apply KeySequence_identity_full; exact first_length).
  assert (identity_second : KeySequence second (IdentityOrder count) = second)
    by (apply KeySequence_identity_full; exact second_length).
  rewrite identity_first, identity_second in fold_identity.
  rewrite fold_order, fold_identity.
  exact fold_perm.
Qed.

Lemma OrderAgreement_implies_MinimumDistance :
  forall first second arranged_first arranged_second,
    NoDup first -> NoDup second ->
    Zlength first = Zlength second ->
    Permutation first arranged_first -> Permutation second arranged_second ->
    (forall left right,
      0 <= left < Zlength arranged_first -> 0 <= right < Zlength arranged_first ->
      (Znth left arranged_first 0 < Znth right arranged_first 0 <->
       Znth left arranged_second 0 < Znth right arranged_second 0)) ->
    MinimumDistance first second arranged_first arranged_second.
Proof.
  intros first second arranged_first arranged_second
    first_no_dup second_no_dup original_length
    arranged_first_perm arranged_second_perm agreement.
  unfold MinimumDistance.
  split; [exact arranged_first_perm |].
  split; [exact arranged_second_perm |].
  intros other_first other_second other_first_perm other_second_perm.
  assert (arranged_first_length : Zlength first = Zlength arranged_first)
    by (apply Permutation_Zlength; exact arranged_first_perm).
  assert (arranged_second_length : Zlength second = Zlength arranged_second)
    by (apply Permutation_Zlength; exact arranged_second_perm).
  assert (arranged_length : Zlength arranged_first = Zlength arranged_second)
    by (rewrite <- arranged_first_length, <- arranged_second_length; exact original_length).
  assert (other_first_length : Zlength first = Zlength other_first)
    by (apply Permutation_Zlength; exact other_first_perm).
  assert (other_second_length : Zlength second = Zlength other_second)
    by (apply Permutation_Zlength; exact other_second_perm).
  assert (other_length : Zlength other_first = Zlength other_second)
    by (rewrite <- other_first_length, <- other_second_length; exact original_length).
  remember (StableSortIndexBy arranged_first (IdentityOrder (Zlength arranged_first))) as arranged_order
    eqn:arranged_order_def.
  remember (StableSortIndexBy other_first (IdentityOrder (Zlength other_first))) as other_order
    eqn:other_order_def.
  assert (arranged_order_perm :
      Permutation arranged_order (IdentityOrder (Zlength arranged_first)))
    by (rewrite arranged_order_def; apply StableSortIndexBy_perm).
  assert (other_order_perm :
      Permutation other_order (IdentityOrder (Zlength other_first)))
    by (rewrite other_order_def; apply StableSortIndexBy_perm).
  assert (arranged_order_identity_length :
      Zlength arranged_order = Zlength (IdentityOrder (Zlength arranged_first)))
    by (apply Permutation_Zlength; exact arranged_order_perm).
  assert (other_order_identity_length :
      Zlength other_order = Zlength (IdentityOrder (Zlength other_first)))
    by (apply Permutation_Zlength; exact other_order_perm).
  assert (arranged_order_length : Zlength arranged_order = Zlength arranged_first).
  { rewrite arranged_order_identity_length.
    apply Zlength_IdentityOrder_nonneg.
    apply Zlength_nonneg. }
  assert (other_order_length : Zlength other_order = Zlength other_first).
  { rewrite other_order_identity_length.
    apply Zlength_IdentityOrder_nonneg.
    apply Zlength_nonneg. }
  assert (arranged_order_index : IndexValues arranged_order (Zlength arranged_first))
    by (apply IndexValues_of_identity_perm;
      [exact arranged_order_length | exact arranged_order_perm]).
  assert (arranged_first_sorted :
      SortedByZ (KeySequence arranged_first arranged_order))
    by (rewrite arranged_order_def; apply StableSortIndexBy_sorted).
  assert (other_first_sorted :
      SortedByZ (KeySequence other_first other_order))
    by (rewrite other_order_def; apply StableSortIndexBy_sorted).
  assert (arranged_first_key_perm :
      Permutation (KeySequence arranged_first arranged_order) arranged_first)
    by (apply Permutation_KeySequence with (count := Zlength arranged_first);
      [reflexivity | exact arranged_order_perm]).
  assert (arranged_second_key_perm :
      Permutation (KeySequence arranged_second arranged_order) arranged_second)
    by (apply Permutation_KeySequence with (count := Zlength arranged_first);
      [exact (eq_sym arranged_length) | exact arranged_order_perm]).
  assert (other_first_key_perm :
      Permutation (KeySequence other_first other_order) other_first)
    by (apply Permutation_KeySequence with (count := Zlength other_first);
      [reflexivity | exact other_order_perm]).
  assert (other_second_key_perm :
      Permutation (KeySequence other_second other_order) other_second)
    by (apply Permutation_KeySequence with (count := Zlength other_first);
      [exact (eq_sym other_length) | exact other_order_perm]).
  assert (canonical_first_perm :
      Permutation (KeySequence arranged_first arranged_order)
        (KeySequence other_first other_order)).
  { eapply Permutation_trans.
    - exact arranged_first_key_perm.
    - eapply Permutation_trans.
      + apply Permutation_sym; exact arranged_first_perm.
      + eapply Permutation_trans.
        * exact other_first_perm.
        * apply Permutation_sym; exact other_first_key_perm. }
  assert (canonical_first_eq :
      KeySequence arranged_first arranged_order = KeySequence other_first other_order)
    by (apply SortedByZ_Permutation_eq;
      [exact arranged_first_sorted | exact other_first_sorted | exact canonical_first_perm]).
  assert (arranged_first_no_dup : NoDup arranged_first)
    by (eapply Permutation_NoDup; [exact arranged_first_perm | exact first_no_dup]).
  assert (arranged_first_key_no_dup : NoDup (KeySequence arranged_first arranged_order))
    by (eapply Permutation_NoDup;
      [apply Permutation_sym; exact arranged_first_key_perm | exact arranged_first_no_dup]).
  assert (arranged_second_sorted :
      SortedByZ (KeySequence arranged_second arranged_order))
    by (apply OrderAgreement_sorted_second with
      (first := arranged_first) (second := arranged_second) (order := arranged_order);
      [exact arranged_length | exact arranged_order_length | exact arranged_order_index |
       exact arranged_first_key_no_dup | exact arranged_first_sorted | exact agreement]).
  assert (arranged_second_stable_same :
      StableSort (KeySequence arranged_second arranged_order) =
      KeySequence arranged_second arranged_order)
    by (apply StableSort_sorted_eq; exact arranged_second_sorted).
  assert (other_canonical_length :
      Zlength (KeySequence other_first other_order) =
      Zlength (KeySequence other_second other_order)).
  { rewrite Zlength_KeySequence, Zlength_KeySequence.
    reflexivity. }
  assert (other_sort_le := StableSort_second_distance_le
    (@nil Z) (@nil Z)
    (KeySequence other_first other_order) (KeySequence other_second other_order)
    (eq_refl (Zlength (@nil Z))) other_canonical_length other_first_sorted).
  assert (arranged_sorted_second_to_original :
      Permutation (StableSort (KeySequence arranged_second arranged_order)) second).
  { eapply Permutation_trans.
    - apply StableSort_perm.
    - eapply Permutation_trans.
      + exact arranged_second_key_perm.
      + apply Permutation_sym; exact arranged_second_perm. }
  assert (other_sorted_second_to_original :
      Permutation (StableSort (KeySequence other_second other_order)) second).
  { eapply Permutation_trans.
    - apply StableSort_perm.
    - eapply Permutation_trans.
      + exact other_second_key_perm.
      + apply Permutation_sym; exact other_second_perm. }
  assert (stable_second_perm :
      Permutation (StableSort (KeySequence arranged_second arranged_order))
        (StableSort (KeySequence other_second other_order))).
  { eapply Permutation_trans.
    - exact arranged_sorted_second_to_original.
    - apply Permutation_sym; exact other_sorted_second_to_original. }
  assert (stable_second_eq :
      StableSort (KeySequence arranged_second arranged_order) =
      StableSort (KeySequence other_second other_order))
    by (apply SortedByZ_Permutation_eq;
      [apply StableSort_sorted | apply StableSort_sorted | exact stable_second_perm]).
  rewrite <- canonical_first_eq in other_sort_le.
  rewrite <- stable_second_eq in other_sort_le.
  rewrite arranged_second_stable_same in other_sort_le.
  assert (arranged_distance := SquaredDistance_KeySequence_perm
    arranged_first arranged_second arranged_order (Zlength arranged_first)
    (eq_refl (Zlength arranged_first)) (eq_sym arranged_length) arranged_order_perm).
  assert (other_distance := SquaredDistance_KeySequence_perm
    other_first other_second other_order (Zlength other_first)
    (eq_refl (Zlength other_first)) (eq_sym other_length) other_order_perm).
  assert (other_distance_common :
      SquaredDistance (KeySequence arranged_first arranged_order)
        (KeySequence other_second other_order) =
      SquaredDistance other_first other_second).
  { rewrite canonical_first_eq.
    exact other_distance. }
  rewrite <- arranged_distance.
  rewrite <- other_distance_common.
  exact other_sort_le.
Qed.

Lemma RankPairing_MinimumAdjacentSwaps_upper :
  forall first second paired,
    Zlength first = Zlength second ->
    NoDup first -> NoDup second ->
    RankPairing first second paired ->
    exists arranged_first arranged_second steps,
      InversionCount paired = Z.of_nat steps /\
      SwapReach steps first second arranged_first arranged_second /\
      MinimumDistance first second arranged_first arranged_second.
Proof.
  intros first second paired original_length first_no_dup second_no_dup ranking.
  unfold RankPairing in ranking.
  destruct ranking as [paired_length [paired_perm rank_compare]].
  assert (paired_no_dup : NoDup paired)
    by (eapply Permutation_NoDup;
      [apply Permutation_sym; exact paired_perm | apply IdentityOrder_NoDup]).
  assert (paired_index : IndexValues paired (Zlength first))
    by (apply IndexValues_of_identity_perm;
      [exact paired_length | exact paired_perm]).
  assert (paired_perm_second :
      Permutation paired (IdentityOrder (Zlength second))).
  { rewrite <- original_length.
    exact paired_perm. }
  assert (second_key_perm :
      Permutation (KeySequence second paired) second)
    by (apply Permutation_KeySequence with (count := Zlength second);
      [reflexivity | exact paired_perm_second]).
  assert (steps_nat : Z.of_nat (StableSortSwaps paired) = PairInversionCount paired)
    by (apply StableSortSwaps_count; exact paired_no_dup).
  assert (pair_inversion_eq := PairInversionCount_eq paired).
  assert (steps_count :
      InversionCount paired = Z.of_nat (StableSortSwaps paired)).
  { rewrite <- pair_inversion_eq.
    exact (eq_sym steps_nat). }
  assert (sort_identity : StableSort paired = IdentityOrder (Zlength first))
    by (apply StableSort_eq_identity with (count := Zlength first);
      [exact paired_length | exact paired_index | exact paired_perm]).
  assert (sort_reach := StableSort_second_reach first paired).
  assert (reverse_reach := SwapReach_reverse
    (StableSortSwaps paired) first paired first (StableSort paired) sort_reach).
  assert (reverse_identity :
      SwapReach (StableSortSwaps paired) first (IdentityOrder (Zlength first)) first paired).
  { rewrite <- sort_identity.
    exact reverse_reach. }
  assert (swapped_reach := SwapReach_swap_rows
    (StableSortSwaps paired) first (IdentityOrder (Zlength first)) first paired reverse_identity).
  assert (mapped_reach := SwapReach_map_key
    (StableSortSwaps paired) second (IdentityOrder (Zlength first)) first paired first swapped_reach).
  assert (identity_second :
      KeySequence second (IdentityOrder (Zlength first)) = second)
    by (apply KeySequence_identity_full; exact (eq_sym original_length)).
  assert (mapped_start :
      SwapReach (StableSortSwaps paired) second first (KeySequence second paired) first).
  { replace second with (KeySequence second (IdentityOrder (Zlength first))) at 1
      by exact identity_second.
    exact mapped_reach. }
  assert (arranged_reach :
      SwapReach (StableSortSwaps paired) first second first (KeySequence second paired))
    by (apply SwapReach_swap_rows with
      (steps := StableSortSwaps paired) (first := second) (second := first)
      (current_first := KeySequence second paired) (current_second := first);
      exact mapped_start).
  assert (arranged_minimum :
      MinimumDistance first second first (KeySequence second paired)).
  { apply OrderAgreement_implies_MinimumDistance with
      (first := first) (second := second)
      (arranged_first := first) (arranged_second := KeySequence second paired).
    - exact first_no_dup.
    - exact second_no_dup.
    - exact original_length.
    - apply Permutation_refl.
    - apply Permutation_sym; exact second_key_perm.
    - intros left right left_range right_range.
      assert (left_paired_range : 0 <= left < Zlength paired)
        by (rewrite paired_length; exact left_range).
      assert (right_paired_range : 0 <= right < Zlength paired)
        by (rewrite paired_length; exact right_range).
      rewrite (Znth_KeySequence second paired left left_paired_range).
      rewrite (Znth_KeySequence second paired right right_paired_range).
      exact (rank_compare left right left_range right_range). }
  exists first, (KeySequence second paired), (StableSortSwaps paired).
  split; [exact steps_count |].
  split; [exact arranged_reach | exact arranged_minimum].
Qed.

Lemma RankPairing_to_MinimumAdjacentSwaps :
  forall first second paired,
    Zlength first = Zlength second ->
    NoDup first -> NoDup second ->
    RankPairing first second paired ->
    MinimumAdjacentSwaps first second (InversionCount paired).
Proof.
  intros first second paired original_length first_no_dup second_no_dup ranking.
  unfold MinimumAdjacentSwaps.
  split.
  - exact (RankPairing_MinimumAdjacentSwaps_upper first second paired
      original_length first_no_dup second_no_dup ranking).
  - intros arranged_first arranged_second steps reach minimum.
    exact (RankPairing_MinimumAdjacentSwaps_lower first second paired steps
      arranged_first arranged_second original_length first_no_dup second_no_dup
      ranking reach minimum).
Qed.

Lemma proof_of_matchsticks_return_wit_1 : matchsticks_return_wit_1.
Proof.
  unfold matchsticks_return_wit_1.
  right.
  intros.
  assert (rank_count : rank = count) by lia.
  subst rank.
  assert (rank_pairing : RankPairing first_values second_values paired_values)
    by (apply RankPairing_from_full_rank_prefix with
      (first_order := first_indices) (second_order := second_indices)
      (count := count);
      assumption || lia).
  assert (retval_c : retval = InversionCount paired_values % (Modulus)).
  { unfold Modulus.
    rewrite PreH8.
    rewrite (SliceInversions_identity_full paired_values after count
      ltac:(lia) ltac:(lia) ltac:(lia) PreH11).
    reflexivity. }
  assert (modulo_same :
      InversionCount paired_values % (Modulus) = InversionCount paired_values mod Modulus)
    by (apply Zrem_Zmod_pos; [apply InversionCount_nonneg | unfold Modulus; lia]).
  assert (retval_inversions : retval = InversionCount paired_values mod Modulus)
    by (rewrite retval_c; exact modulo_same).
  assert (length_equal : Zlength first_values = Zlength second_values)
    by (rewrite PreH15, PreH16; reflexivity).
  assert (minimum_swaps :
      MinimumAdjacentSwaps first_values second_values (InversionCount paired_values))
    by (apply RankPairing_to_MinimumAdjacentSwaps;
      [exact length_equal | exact PreH19 | exact PreH20 | exact rank_pairing]).
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply dump_spatial_left.
      unfold MinimumMatchstickSwapsModulo.
      exists paired_values, (InversionCount paired_values).
      split; [exact rank_pairing |].
      split; [reflexivity |].
      split; [exact minimum_swaps |].
      split; [exact retval_inversions |].
      split; [exact PreH6 | exact PreH7].
    + apply dump_spatial_left; exact rank_pairing.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_9_pure : matchsticks_partial_solve_wit_9_pure.
Proof.
  unfold matchsticks_partial_solve_wit_9_pure.
  left.
  intros.
  qcp_fast_parts ltac:(first
    [ assumption
    | lia
    | apply IndexValues_height with (count := count); first [assumption | lia] ]).
Qed.

Module CheckedAutomaticObligations.

Ltac qcp_auto_height :=
  apply IndexValues_height;
  [first [eassumption | lia] | first [eassumption | lia]].

Ltac qcp_auto_leaf :=
  first [ assumption
        | reflexivity
        | lia
        | qcp_auto_height ].

Lemma proof_of_sort_count_safety_wit_1 : sort_count_safety_wit_1.
Proof.
  unfold sort_count_safety_wit_1.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_2 : sort_count_safety_wit_2.
Proof.
  unfold sort_count_safety_wit_2.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_3 : sort_count_safety_wit_3.
Proof.
  unfold sort_count_safety_wit_3.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_5 : sort_count_safety_wit_5.
Proof.
  unfold sort_count_safety_wit_5.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_6 : sort_count_safety_wit_6.
Proof.
  unfold sort_count_safety_wit_6.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_7 : sort_count_safety_wit_7.
Proof.
  unfold sort_count_safety_wit_7.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_8 : sort_count_safety_wit_8.
Proof.
  unfold sort_count_safety_wit_8.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_9 : sort_count_safety_wit_9.
Proof.
  unfold sort_count_safety_wit_9.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_10 : sort_count_safety_wit_10.
Proof.
  unfold sort_count_safety_wit_10.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_11 : sort_count_safety_wit_11.
Proof.
  unfold sort_count_safety_wit_11.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_13 : sort_count_safety_wit_13.
Proof.
  unfold sort_count_safety_wit_13.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_15 : sort_count_safety_wit_15.
Proof.
  unfold sort_count_safety_wit_15.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_17 : sort_count_safety_wit_17.
Proof.
  unfold sort_count_safety_wit_17.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_19 : sort_count_safety_wit_19.
Proof.
  unfold sort_count_safety_wit_19.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_20 : sort_count_safety_wit_20.
Proof.
  unfold sort_count_safety_wit_20.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_21 : sort_count_safety_wit_21.
Proof.
  unfold sort_count_safety_wit_21.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_22 : sort_count_safety_wit_22.
Proof.
  unfold sort_count_safety_wit_22.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_23 : sort_count_safety_wit_23.
Proof.
  unfold sort_count_safety_wit_23.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_25 : sort_count_safety_wit_25.
Proof.
  unfold sort_count_safety_wit_25.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_27 : sort_count_safety_wit_27.
Proof.
  unfold sort_count_safety_wit_27.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_29 : sort_count_safety_wit_29.
Proof.
  unfold sort_count_safety_wit_29.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_safety_wit_31 : sort_count_safety_wit_31.
Proof.
  unfold sort_count_safety_wit_31.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_sort_count_partial_solve_wit_1 : sort_count_partial_solve_wit_1.
Proof.
  unfold sort_count_partial_solve_wit_1.
  intros _.
  unfold sort_count_partial_solve_wit_1_aux.
  intros.
  assert (mid_bounds := middle_split_bounds begin finish count
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_2 : sort_count_partial_solve_wit_2.
Proof.
  unfold sort_count_partial_solve_wit_2.
  intros _.
  unfold sort_count_partial_solve_wit_2_aux.
  intros.
  assert (mid_bounds := middle_finish_bounds begin finish
    ltac:(lia) ltac:(lia) ltac:(lia)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_3 : sort_count_partial_solve_wit_3.
Proof.
  unfold sort_count_partial_solve_wit_3.
  intros.
  assert (right_range : 0 <= right < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i order right count order_values 0 right_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_4 : sort_count_partial_solve_wit_4.
Proof.
  unfold sort_count_partial_solve_wit_4.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i scratch output count scratch_values 0 output_range).
  sep_apply (store_int_undef_store_int (scratch + output * sizeof(INT)) (Znth output scratch_values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_5 : sort_count_partial_solve_wit_5.
Proof.
  unfold sort_count_partial_solve_wit_5.
  intros.
  assert (left_range : 0 <= left < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i order left count order_values 0 left_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_6 : sort_count_partial_solve_wit_6.
Proof.
  unfold sort_count_partial_solve_wit_6.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i scratch output count scratch_values 0 output_range).
  sep_apply (store_int_undef_store_int (scratch + output * sizeof(INT)) (Znth output scratch_values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_7 : sort_count_partial_solve_wit_7.
Proof.
  unfold sort_count_partial_solve_wit_7.
  intros.
  assert (left_range : 0 <= left < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i order left count order_values 0 left_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_8 : sort_count_partial_solve_wit_8.
Proof.
  unfold sort_count_partial_solve_wit_8.
  intros.
  assert (right_range : 0 <= right < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i order right count order_values 0 right_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_9 : sort_count_partial_solve_wit_9.
Proof.
  unfold sort_count_partial_solve_wit_9.
  intros.
  assert (left_range : 0 <= left_position < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i keys left_position count key_values 0 left_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_10 : sort_count_partial_solve_wit_10.
Proof.
  unfold sort_count_partial_solve_wit_10.
  intros.
  assert (right_range : 0 <= right_position < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i keys right_position count key_values 0 right_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_11 : sort_count_partial_solve_wit_11.
Proof.
  unfold sort_count_partial_solve_wit_11.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i scratch output count scratch_values 0 output_range).
  sep_apply (store_int_undef_store_int (scratch + output * sizeof(INT)) (Znth output scratch_values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_12 : sort_count_partial_solve_wit_12.
Proof.
  unfold sort_count_partial_solve_wit_12.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i scratch output count scratch_values 0 output_range).
  sep_apply (store_int_undef_store_int (scratch + output * sizeof(INT)) (Znth output scratch_values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_13 : sort_count_partial_solve_wit_13.
Proof.
  unfold sort_count_partial_solve_wit_13.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i scratch output count scratch_values 0 output_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_partial_solve_wit_14 : sort_count_partial_solve_wit_14.
Proof.
  unfold sort_count_partial_solve_wit_14.
  intros.
  assert (output_range : 0 <= output < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i order output count order_values 0 output_range).
  sep_apply (store_int_undef_store_int (order + output * sizeof(INT)) (Znth output order_values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_build_identity_safety_wit_1 : build_identity_safety_wit_1.
Proof.
  unfold build_identity_safety_wit_1.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_build_identity_safety_wit_2 : build_identity_safety_wit_2.
Proof.
  unfold build_identity_safety_wit_2.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_build_identity_partial_solve_wit_1 : build_identity_partial_solve_wit_1.
Proof.
  unfold build_identity_partial_solve_wit_1.
  intros.
  assert (index_range : 0 <= index < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i order index count values 0 index_range).
  sep_apply (store_int_undef_store_int (order + index * sizeof(INT)) (Znth index values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_safety_wit_1 : matchsticks_safety_wit_1.
Proof.
  unfold matchsticks_safety_wit_1.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_matchsticks_safety_wit_2 : matchsticks_safety_wit_2.
Proof.
  unfold matchsticks_safety_wit_2.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_matchsticks_safety_wit_3 : matchsticks_safety_wit_3.
Proof.
  unfold matchsticks_safety_wit_3.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_matchsticks_safety_wit_4 : matchsticks_safety_wit_4.
Proof.
  unfold matchsticks_safety_wit_4.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_matchsticks_safety_wit_6 : matchsticks_safety_wit_6.
Proof.
  unfold matchsticks_safety_wit_6.
  intros.
  qcp_fast_parts ltac:(first [assumption | reflexivity | lia | right; lia]).
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_1 : matchsticks_partial_solve_wit_1.
Proof.
  unfold matchsticks_partial_solve_wit_1.
  
  intros.
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_2 : matchsticks_partial_solve_wit_2.
Proof.
  unfold matchsticks_partial_solve_wit_2.
  
  intros.
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_3 : matchsticks_partial_solve_wit_3.
Proof.
  unfold matchsticks_partial_solve_wit_3.
  
  intros.
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_4 : matchsticks_partial_solve_wit_4.
Proof.
  unfold matchsticks_partial_solve_wit_4.
  
  intros.
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_5 : matchsticks_partial_solve_wit_5.
Proof.
  unfold matchsticks_partial_solve_wit_5.
  intros.
  assert (rank_range : 0 <= rank < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i first_order rank count first_indices 0 rank_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_6 : matchsticks_partial_solve_wit_6.
Proof.
  unfold matchsticks_partial_solve_wit_6.
  intros.
  assert (rank_range : 0 <= rank < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i second_order rank count second_indices 0 rank_range).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_7 : matchsticks_partial_solve_wit_7.
Proof.
  unfold matchsticks_partial_solve_wit_7.
  intros.
  assert (first_range : 0 <= first_position < count) by lia.
  sep_apply (IntArray.full_split_to_missing_i paired first_position count paired_values 0 first_range).
  sep_apply (store_int_undef_store_int (paired + first_position * sizeof(INT)) (Znth first_position paired_values 0)).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_8 : matchsticks_partial_solve_wit_8.
Proof.
  unfold matchsticks_partial_solve_wit_8.
  
  intros.
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_matchsticks_partial_solve_wit_9 : matchsticks_partial_solve_wit_9.
Proof.
  unfold matchsticks_partial_solve_wit_9.
  intros _.
  unfold matchsticks_partial_solve_wit_9_aux.
  intros.
  assert (paired_height : HeightValues paired_values)
    by (apply IndexValues_height with (count := count); [assumption | assumption]).
  qcp_fast_parts qcp_auto_leaf.
Qed.

Lemma proof_of_sort_count_safety_wit_12 : sort_count_safety_wit_12.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_14 : sort_count_safety_wit_14.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_16 : sort_count_safety_wit_16.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_18 : sort_count_safety_wit_18.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_24 : sort_count_safety_wit_24.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_26 : sort_count_safety_wit_26.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_28 : sort_count_safety_wit_28.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_30 : sort_count_safety_wit_30.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_count_safety_wit_32 : sort_count_safety_wit_32.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_build_identity_safety_wit_3 : build_identity_safety_wit_3.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_matchsticks_safety_wit_5 : matchsticks_safety_wit_5.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

End CheckedAutomaticObligations.
