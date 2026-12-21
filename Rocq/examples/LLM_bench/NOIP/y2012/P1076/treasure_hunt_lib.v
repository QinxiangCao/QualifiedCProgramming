From Stdlib Require Import ZArith List.
Require Import AUXLib.ListLib.
Require Import SumLib.SumLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Static building data shared by the function entry and all loops.
   Dimensions and table ownership remain in IntArray2.full; the selected
   entry and all journey/scan progress remain outside this predicate. *)
Definition TreasureBuilding (n m : Z) (stairs signs : list (list Z)) : Prop :=
  1 <= n /\ n <= 10000 /\ 1 <= m /\ m <= 100 /\
  (forall r c, 0 <= r /\ r < n /\ 0 <= c /\ c < m ->
    0 <= Znth c (Znth r stairs []) 0 /\
    Znth c (Znth r stairs []) 0 <= 1) /\
  (forall r c, 0 <= r /\ r < n /\ 0 <= c /\ c < m ->
    1 <= Znth c (Znth r signs []) 0 /\
    Znth c (Znth r signs []) 0 <= 1000000) /\
  (forall r, 0 <= r /\ r < n -> 1 <= ListLib.sum (Znth r stairs [])).

(* Number of staircases met in the first [distance] rooms of the circular
   ordering starting at [entry].  The starting room is included. *)
Definition CircularStairCount (row : list Z) (m entry distance : Z) : Z :=
  SumLib.Sum.sum (fun k : Z => 0 <= k < distance)
    (fun k => Znth ((entry + k) mod m) row 0).

(* The sign asks for the x-th staircase in the unbounded circular ordering,
   directly as in the problem, without the implementation's rank reduction. *)
Definition StairDestination (row : list Z) (m entry x destination : Z) : Prop :=
  exists distance,
    1 <= distance /\
    destination = (entry + distance - 1) mod m /\
    Znth destination row 0 = 1 /\
    CircularStairCount row m entry distance = x.

(* A journey through [levels] floors: rooms records the entry at each floor
   and the room reached above its last floor.  key is the sum of the signs
   in the entered rooms, modulo 20123. *)
Definition TreasureJourney (stairs signs : list (list Z))
    (m start levels endpoint key : Z) : Prop :=
  exists rooms : list Z,
    Zlength rooms = levels + 1 /\
    Znth 0 rooms 0 = start /\ Znth levels rooms 0 = endpoint /\
    (forall i, 0 <= i <= levels -> 0 <= Znth i rooms 0 < m) /\
    (forall i, 0 <= i < levels ->
      StairDestination (Znth i stairs []) m (Znth i rooms 0)
        (Znth (Znth i rooms 0) (Znth i signs []) 0)
        (Znth (i + 1) rooms 0)) /\
    key = (SumLib.Sum.sum (fun i : Z => 0 <= i < levels)
      (fun i => Znth (Znth i rooms 0) (Znth i signs []) 0)) mod 20123.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia.
Lemma circular_stair_count_step__cyclic_journey : forall row m p d,
  0 <= d ->
  CircularStairCount row m p (d + 1) =
  CircularStairCount row m p d + Znth ((p+d) mod m) row 0.
Proof.
  intros row m p d Hd. unfold CircularStairCount.
  exact (sum_Z_range_extend_right 0 d
    (fun k => Znth ((p+k) mod m) row 0) Hd).
Qed.
Lemma circular_stair_count_full_cycle__cyclic_journey : forall row m p,
  Zlength row = m -> 0 < m -> 0 <= p < m ->
  CircularStairCount row m p m = ListLib.sum row.
Proof.
  intros row m p Hlen Hm Hp.
  unfold CircularStairCount.
  rewrite (sum_Z_range_split 0 (m-p) m) by lia.
  rewrite list_sum_as_Z_range_sum, Hlen.
  assert (Ha : SumLib.Sum.sum (fun k : Z => 0 <= k < m-p)
    (fun k => Znth ((p+k) mod m) row 0) =
    SumLib.Sum.sum (fun k : Z => p <= k < m) (fun k => Znth k row 0)).
  { pose proof (sum_Z_range_shift 0 (m-p) p (fun k => Znth k row 0)) as Hshift.
    replace (0+p) with p in Hshift by lia.
    replace (m-p+p) with m in Hshift by lia.
    rewrite Hshift. apply sum_Z_range_ext. intros k Hk.
    rewrite Z.mod_small by lia. f_equal. lia. }
  assert (Hb : SumLib.Sum.sum (fun k : Z => m-p <= k < m)
    (fun k => Znth ((p+k) mod m) row 0) =
    SumLib.Sum.sum (fun k : Z => 0 <= k < p) (fun k => Znth k row 0)).
  { pose proof (sum_Z_range_shift 0 p (m-p)
      (fun k => Znth ((p+k) mod m) row 0)) as Hshift.
    replace (0+(m-p)) with (m-p) in Hshift by lia.
    replace (p+(m-p)) with m in Hshift by lia.
    rewrite Hshift. apply sum_Z_range_ext. intros k Hk.
    replace (p+(k+(m-p))) with (k+1*m) by ring.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity. }
  rewrite Ha, Hb, (sum_Z_range_split 0 p m) by lia. lia.
Qed.
Lemma circular_stair_count_add_period__cyclic_journey : forall row m p d,
  0 < m -> 0 <= d ->
  CircularStairCount row m p (m+d) =
  CircularStairCount row m p m + CircularStairCount row m p d.
Proof.
  intros row m p d Hm Hd. unfold CircularStairCount.
  rewrite (sum_Z_range_split 0 m (m+d)) by lia. f_equal.
  pose proof (sum_Z_range_shift 0 d m
    (fun k => Znth ((p+k) mod m) row 0)) as Hshift.
  replace (0+m) with m in Hshift by lia.
  replace (d+m) with (m+d) in Hshift by lia.
  rewrite Hshift. apply sum_Z_range_ext. intros k Hk.
  replace (p+(k+m)) with ((p+k)+1*m) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma circular_stair_count_periods__cyclic_journey : forall row m p q d,
  Zlength row = m -> 0 < m -> 0 <= p < m ->
  0 <= q -> 0 <= d <= m ->
  CircularStairCount row m p (q*m+d) =
  q*ListLib.sum row + CircularStairCount row m p d.
Proof.
  intros row m p q d Hlen Hm Hp Hq Hd.
  assert (Hnat : forall t : nat,
    CircularStairCount row m p (Z.of_nat t*m+d) =
    Z.of_nat t*ListLib.sum row + CircularStairCount row m p d).
  { induction t as [|t IH].
    - simpl. reflexivity.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat t)*m+d) with (m+(Z.of_nat t*m+d)) by ring.
      rewrite circular_stair_count_add_period__cyclic_journey by
        (pose proof (Nat2Z.is_nonneg t); nia).
      rewrite circular_stair_count_full_cycle__cyclic_journey by assumption.
      rewrite IH. ring. }
  specialize (Hnat (Z.to_nat q)). rewrite Z2Nat.id in Hnat by lia. exact Hnat.
Qed.
Lemma stair_destination_reduced__cyclic_journey : forall row m p x d,
  Zlength row = m -> 0 < m -> 0 <= p < m ->
  0 < ListLib.sum row -> 1 <= x -> 1 <= d <= m ->
  Znth ((p+d-1) mod m) row 0 = 1 ->
  CircularStairCount row m p d = (x-1) mod (ListLib.sum row) + 1 ->
  StairDestination row m p x ((p+d-1) mod m).
Proof.
  intros row m p x d Hlen Hm Hp Hcount Hx Hd Hstair Hrank.
  unfold StairDestination.
  exists ((x-1)/(ListLib.sum row)*m+d).
  pose proof (Z.div_pos (x-1) (ListLib.sum row) ltac:(lia) Hcount) as Hq.
  repeat split.
  - nia.
  - replace (p+((x-1)/ListLib.sum row*m+d)-1)
      with ((p+d-1)+((x-1)/ListLib.sum row)*m) by ring.
    rewrite Z.mod_add by lia. reflexivity.
  - exact Hstair.
  - rewrite circular_stair_count_periods__cyclic_journey by (try assumption; lia).
    rewrite Hrank.
    pose proof (Z.div_mod (x-1) (ListLib.sum row) ltac:(lia)). lia.
Qed.
Lemma treasure_journey_append__cyclic_journey :
  forall stairs signs m start levels entry oldkey destination,
  0 <= levels ->
  TreasureJourney stairs signs m start levels entry oldkey ->
  0 <= destination < m ->
  StairDestination (Znth levels stairs []) m entry
    (Znth entry (Znth levels signs []) 0) destination ->
  TreasureJourney stairs signs m start (levels+1) destination
    ((oldkey+Znth entry (Znth levels signs []) 0) mod 20123).
Proof.
  intros stairs signs m start levels entry oldkey destination Hlevels
    [rooms [Hlen [Hstart [Hentry [Hbounds [Hsteps Hkey]]]]]] Hdest Hstep.
  assert (Hbefore : forall i, 0 <= i <= levels ->
    Znth i (rooms++[destination]) 0 = Znth i rooms 0).
  { intros i Hi. rewrite app_Znth1 by lia. reflexivity. }
  assert (Hlast : Znth (levels+1) (rooms++[destination]) 0 = destination).
  { rewrite app_Znth2 by lia. rewrite Hlen.
    replace (levels+1-(levels+1)) with 0 by lia. reflexivity. }
  exists (rooms++[destination]).
  split; [rewrite Zlength_app, Zlength_cons, Zlength_nil; lia|].
  split; [rewrite Hbefore by lia; exact Hstart|].
  split; [exact Hlast|].
  split.
  { intros i Hi. destruct (Z_le_gt_dec i levels).
    - rewrite Hbefore by lia. apply Hbounds. lia.
    - assert (i=levels+1) by lia. subst i. rewrite Hlast. exact Hdest. }
  split.
  { intros i Hi. destruct (Z_lt_ge_dec i levels).
    - rewrite Hbefore by lia. rewrite Hbefore by lia. apply Hsteps. lia.
    - assert (i=levels) by lia. subst i.
      rewrite Hbefore by lia. rewrite Hentry, Hlast. exact Hstep. }
  rewrite (sum_Z_range_extend_right 0 levels) by lia.
  rewrite Hbefore by lia. rewrite Hentry.
  assert (Hs : SumLib.Sum.sum (fun i : Z => 0 <= i < levels)
      (fun i => Znth (Znth i (rooms++[destination]) 0) (Znth i signs []) 0) =
    SumLib.Sum.sum (fun i : Z => 0 <= i < levels)
      (fun i => Znth (Znth i rooms 0) (Znth i signs []) 0)).
  { apply sum_Z_range_ext. intros i Hi. rewrite Hbefore by lia. reflexivity. }
  rewrite Hs, Hkey. apply Z.add_mod_idemp_l. lia.
Qed.
Lemma sum_firstn_step__count_statistics : forall (k : nat) (row : list Z),
  ListLib.sum (firstn (S k) row) =
  ListLib.sum (firstn k row) + nth k row 0.
Proof.
  induction k as [|k IH]; intros [|x row].
  - reflexivity.
  - cbn [firstn nth ListLib.sum fold_right]. lia.
  - rewrite !firstn_nil. destruct k; reflexivity.
  - change (x + ListLib.sum (firstn (S k) row) =
      x + ListLib.sum (firstn k row) + nth k row 0).
    rewrite IH. lia.
Qed.
Lemma sum_prefix_step_default__count_statistics : forall (row : list Z) j,
  0 <= j ->
  ListLib.sum (sublist 0 (j + 1) row) =
  ListLib.sum (sublist 0 j row) + Znth j row 0.
Proof.
  intros row j Hj. unfold sublist, Znth.
  cbn [Z.to_nat skipn].
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
  apply sum_firstn_step__count_statistics.
Qed.
