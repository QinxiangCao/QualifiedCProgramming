From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(** The sum of the first [count] requests covering zero-based day [day]. *)
Definition ClassroomDemand (demand start finish : list Z) (count day : Z) : Z :=
  sum (fun j => 0 <= j < count)
    (fun j => if andb (Znth j start 0 <=? day) (day <? Znth j finish 0)
              then Znth j demand 0 else 0).

Definition OrdersFit (rooms demand start finish : list Z) (count : Z) : Prop :=
  forall day, 0 <= day < Zlength rooms ->
    ClassroomDemand demand start finish count day <= Znth day rooms 0.

Definition Pre (n m : Z) (rooms demand start finish : list Z) : Prop :=
  1 <= n <= 1000000 /\ 1 <= m <= 1000000 /\
  Zlength rooms = n /\ Zlength demand = m /\
  Zlength start = m /\ Zlength finish = m /\
  (forall day, 0 <= day < n -> 0 <= Znth day rooms 0 <= 1000000000) /\
  (forall j, 0 <= j < m -> 0 <= Znth j demand 0 <= 1000000000 /\
     0 <= Znth j start 0 < Znth j finish 0 /\ Znth j finish 0 <= n).

Definition Spec (rooms demand start finish : list Z) (answer : Z) : Prop :=
  (answer = 0 /\ OrdersFit rooms demand start finish (Zlength demand)) \/
  min_value_of_subset Z.le
    (fun k => 1 <= k <= Zlength demand /\ ~ OrdersFit rooms demand start finish k)
    (fun k => k) answer.

(** Net boundary contribution of a request prefix, independent of storage. *)
Definition ClassroomDifference (demand start finish : list Z) (count day : Z) : Z :=
  sum (fun j => 0 <= j < count)
    (fun j => (if Z.eq_dec (Znth j start 0) day then Znth j demand 0 else 0) -
              (if Z.eq_dec (Znth j finish 0) day then Znth j demand 0 else 0)).

(** The initialized prefix consists of zero boundary contributions. *)
Definition ZeroPrefix (difference : list Z) (upto : Z) : Prop :=
  forall day, 0 <= day < upto -> Znth day difference 0 = 0.

(** Exact boundary contributions of a request prefix, with its natural bound. *)
Definition DifferenceBuilt (demand start finish difference : list Z)
    (count n : Z) : Prop :=
  forall day, 0 <= day <= n ->
    -count * 1000000000 <= Znth day difference 0 <= count * 1000000000 /\
    Znth day difference 0 = ClassroomDifference demand start finish count day.

(** Every date already examined respects its capacity. *)
Definition DaysChecked (rooms demand start finish : list Z) (count upto : Z) : Prop :=
  forall day, 0 <= day < upto ->
    ClassroomDemand demand start finish count day <= Znth day rooms 0.

From Stdlib Require Import Lia.
Lemma classroom_indicator_step__scan_core : forall d s e day,
  0 <= s < e -> 0 <= day ->
  (if andb (s <=? day) (day <? e) then d else 0) =
  (if Z.eq_dec day 0 then 0 else
    if andb (s <=? day-1) (day-1 <? e) then d else 0) +
  ((if Z.eq_dec s day then d else 0) -
   (if Z.eq_dec e day then d else 0)).
Proof.
  intros d s e day Hse Hd.
  destruct (Z.eq_dec day 0);
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y)
  | |- context [?x <=? ?y] => destruct (x <=? y) eqn:?
  | |- context [?x <? ?y] => destruct (x <? y) eqn:?
  end; simpl in *;
  repeat match goal with
  | H : (?x <=? ?y) = true |- _ => apply Z.leb_le in H
  | H : (?x <=? ?y) = false |- _ => apply Z.leb_gt in H
  | H : (?x <? ?y) = true |- _ => apply Z.ltb_lt in H
  | H : (?x <? ?y) = false |- _ => apply Z.ltb_ge in H
  end; lia.
Qed.
Lemma classroom_demand_difference_step__scan_core : forall ds ss es count day,
  0 <= count -> 0 <= day ->
  (forall j, 0 <= j < count -> 0 <= Znth j ss 0 /\ Znth j ss 0 < Znth j es 0) ->
  ClassroomDemand ds ss es count day =
    (if Z.eq_dec day 0 then 0 else ClassroomDemand ds ss es count (day-1)) +
    ClassroomDifference ds ss es count day.
Proof.
  intros ds ss es count day Hc Hd Hvalid.
  unfold ClassroomDemand, ClassroomDifference.
  destruct (Z.eq_dec day 0) as [Hz|Hz].
  - simpl. apply sum_ext. intros j Hj.
    pose proof (classroom_indicator_step__scan_core
      (Znth j ds 0) (Znth j ss 0) (Znth j es 0) day (Hvalid j Hj) Hd) as H.
    destruct (Z.eq_dec day 0); [lia|contradiction].
  - rewrite <- sum_add. apply sum_ext. intros j Hj.
    pose proof (classroom_indicator_step__scan_core
      (Znth j ds 0) (Znth j ss 0) (Znth j es 0) day (Hvalid j Hj) Hd) as H.
    destruct (Z.eq_dec day 0); [contradiction|exact H].
Qed.
Lemma classroom_demand_nonnegative__scan_core : forall ds ss es count day,
  0 <= count ->
  (forall j, 0 <= j < count -> 0 <= Znth j ds 0) ->
  0 <= ClassroomDemand ds ss es count day.
Proof.
  intros ds ss es count day Hc Hnonnegative.
  unfold ClassroomDemand. apply sum_nonneg. intros j Hj.
  destruct (andb (Znth j ss 0 <=? day) (day <? Znth j es 0));
    [apply Hnonnegative; exact Hj|lia].
Qed.
Lemma classroom_demand_prefix_mono__binary_final :
  forall ds ss es a b day,
    0 <= a <= b ->
    (forall j, 0 <= j < b -> 0 <= Znth j ds 0) ->
    ClassroomDemand ds ss es a day <= ClassroomDemand ds ss es b day.
Proof.
  intros ds ss es a b day Hab Hnonneg.
  unfold ClassroomDemand.
  rewrite (sum_Z_range_split 0 a b) by lia.
  assert (Htail : 0 <= sum (fun j => a <= j < b)
    (fun j => if andb (Znth j ss 0 <=? day) (day <? Znth j es 0)
              then Znth j ds 0 else 0)).
  {
    apply sum_nonneg.
    intros j Hj.
    destruct (andb (Znth j ss 0 <=? day) (day <? Znth j es 0)).
    - apply Hnonneg. lia.
    - lia.
  }
  lia.
Qed.
Lemma classroom_difference_empty__scratch_init : forall ds ss es day,
  ClassroomDifference ds ss es 0 day = 0.
Proof.
  intros. unfold ClassroomDifference.
  apply sum_Z_range_empty. apply Z.le_refl.
Qed.

Lemma classroom_difference_build_step__difference_step :
  forall ds ss es diff k n d s t,
  0 <= k -> Zlength diff = n + 1 ->
  DifferenceBuilt ds ss es diff k n ->
  d = Znth k ds 0 -> s = Znth k ss 0 -> t = Znth k es 0 ->
  0 <= d <= 1000000000 -> 0 <= s < t -> t <= n ->
  DifferenceBuilt ds ss es
    (replace_Znth t
      (Znth t (replace_Znth s (Znth s diff 0 + d) diff) 0 - d)
      (replace_Znth s (Znth s diff 0 + d) diff)) (k + 1) n.
Proof.
  intros ds ss es diff k n d s t Hk Hlen Hbuilt Hd Hs Ht HdBound Hst Htn.
  unfold DifferenceBuilt in *.
  intros day Hday.
  destruct (Hbuilt day Hday) as [Hbound Hvalue].
  assert (Hstep : ClassroomDifference ds ss es (k + 1) day =
    ClassroomDifference ds ss es k day +
    ((if Z.eq_dec s day then d else 0) -
     (if Z.eq_dec t day then d else 0))).
  {
    unfold ClassroomDifference.
    rewrite (sum_Z_range_split 0 k (k + 1)) by lia.
    rewrite sum_Z_range_single.
    rewrite <- Hd, <- Hs, <- Ht.
    reflexivity.
  }
  rewrite Hstep.
  destruct (Z.eq_dec s day) as [Hsd|Hsd];
    destruct (Z.eq_dec t day) as [Htd|Htd];
    try subst day; try lia;
    repeat first
      [ rewrite Znth_replace_Znth_Same by
          (repeat rewrite Zlength_replace_Znth; lia)
      | rewrite Znth_replace_Znth_Diff by
          (repeat rewrite Zlength_replace_Znth; lia) ];
    split; lia.
Qed.
Lemma classroom_current_step__scan_transition :
  forall n m rs ds ss es diff count i current,
  Pre n m rs ds ss es ->
  0 <= count -> count <= m -> 0 <= i -> i <= n ->
  DifferenceBuilt ds ss es diff count n ->
  (i = 0 -> current = 0) ->
  (i > 0 -> current = ClassroomDemand ds ss es count (i-1)) ->
  current + Znth i diff 0 = ClassroomDemand ds ss es count i.
Proof.
  intros n m rs ds ss es diff count i current HP Hc Hcm Hi Hin HD Hzero Hprev.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & Hrequests).
  assert (Hinterval : forall j, 0 <= j < count ->
    0 <= Znth j ss 0 /\ Znth j ss 0 < Znth j es 0).
  {
    intros j Hj.
    specialize (Hrequests j ltac:(lia)).
    tauto.
  }
  pose proof (classroom_demand_difference_step__scan_core
    ds ss es count i Hc Hi Hinterval) as Hstep.
  destruct (HD i ltac:(lia)) as [_ Hdiff].
  destruct (Z.eq_dec i 0) as [Hz|Hz].
  - specialize (Hzero Hz). lia.
  - specialize (Hprev ltac:(lia)). lia.
Qed.
Lemma classroom_half_bounds__binary_control : forall d : Z,
  d > 1 -> 1 <= Z.quot d 2 < d.
Proof.
  intros d Hd.
  pose proof (Z.quot_rem d 2 ltac:(lia)) as Hdecompose.
  pose proof (Z.rem_bound_pos d 2 ltac:(lia) ltac:(lia)) as Hrem.
  simpl in Hrem.
  nia.
Qed.
