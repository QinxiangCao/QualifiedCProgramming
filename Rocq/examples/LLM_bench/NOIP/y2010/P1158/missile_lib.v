From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Geometric distance squared; no floating-point representation is used. *)
Definition SquaredDistance (x y cx cy : Z) : Z :=
  (x - cx) * (x - cx) + (y - cy) * (y - cy).

(* The complete repeated input condition, with its original index extent.
   List ownership/length and scalar ranges remain in the C contract. *)
Definition MissileInput (xs ys : list Z) (x1 y1 x2 y2 n bound : Z) : Prop :=
  forall i, 0 <= i /\ i < n ->
    ((((-1000 <= Znth i xs 0 /\ Znth i xs 0 <= 1000) /\
       -1000 <= Znth i ys 0) /\ Znth i ys 0 <= 1000) /\
       SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= bound) /\
       SquaredDistance (Znth i xs 0) (Znth i ys 0) x2 y2 <= bound.

(* Two closed disks cover every missile. a and b are the squared radii. *)
Definition MissileCover (xs ys : list Z) (x1 y1 x2 y2 a b : Z) : Prop :=
  0 <= a /\ 0 <= b /\
  forall i, 0 <= i < Zlength xs ->
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= a \/
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x2 y2 <= b.

(* The requested cost is the minimum over all nonnegative squared radii
   covering the input. Neither the workspace nor its construction appears. *)
Definition MissileSpec (xs ys : list Z) (x1 y1 x2 y2 answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun radii : Z * Z =>
      MissileCover xs ys x1 y1 x2 y2 (fst radii) (snd radii))
    (fun radii : Z * Z => fst radii + snd radii) answer.

(* Each radial bucket summarizes the second-center distances of precisely
   those prefix missiles at that first-center distance. Zero is the value
   for an empty group, and all distances are nonnegative. *)
Definition MissileBuckets (xs ys : list Z) (x1 y1 x2 y2 upto bound : Z)
    (buckets : list Z) : Prop :=
  forall radius, 0 <= radius <= bound ->
    max_value_of_subset_with_default Z.le
      (fun i => 0 <= i < upto /\
        SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 = radius)
      (fun i => SquaredDistance (Znth i xs 0) (Znth i ys 0) x2 y2)
      0 (Znth radius buckets 0).

(* Required second squared radius for a fixed first squared radius. *)
Definition MissileRemainingRadius (xs ys : list Z)
    (x1 y1 x2 y2 radius needed : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun i => 0 <= i < Zlength xs /\
      radius < SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1)
    (fun i => SquaredDistance (Znth i xs 0) (Znth i ys 0) x2 y2)
    0 needed.

(* Optimum over the already considered geometric candidates, together with
   the known feasible pair (bound,0). This is a minimum of a mathematical
   subset of disk covers, independent of how candidates were visited. *)
Definition MissilePartialOptimum (xs ys : list Z)
    (x1 y1 x2 y2 lower bound answer : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun radii : Z * Z =>
      lower <= fst radii <= bound /\
      MissileCover xs ys x1 y1 x2 y2 (fst radii) (snd radii))
    (fun radii : Z * Z => fst radii + snd radii) bound answer.

From Stdlib Require Import Lia.
Lemma missile_bound_cover__final_result :
  forall xs ys x1 y1 x2 y2 bound,
  0 <= bound ->
  (forall i, 0 <= i < Zlength xs ->
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= bound) ->
  MissileCover xs ys x1 y1 x2 y2 bound 0.
Proof.
  intros xs ys x1 y1 x2 y2 bound Hbound Hfirst.
  unfold MissileCover.
  split; [exact Hbound |].
  split; [lia |].
  intros i Hi. left. apply Hfirst. exact Hi.
Qed.
Lemma missile_partial_global__final_result :
  forall xs ys x1 y1 x2 y2 bound answer,
  MissilePartialOptimum xs ys x1 y1 x2 y2 0 bound answer ->
  0 <= bound -> answer <= bound ->
  (forall i, 0 <= i < Zlength xs ->
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= bound) ->
  MissileSpec xs ys x1 y1 x2 y2 answer.
Proof.
  intros xs ys x1 y1 x2 y2 bound answer Hpartial Hbound Hanswer Hfirst.
  unfold MissilePartialOptimum, min_value_of_subset_with_default in Hpartial.
  unfold MissileSpec, min_value_of_subset.
  destruct Hpartial as [[Hmin Hdefault] | [Hdefault Heq]].
  - destruct Hmin as [r [Hobj Heq]].
    unfold min_object_of_subset in Hobj.
    destruct Hobj as [[Hrange Hcover] Hsmall].
    exists r. split; [split | exact Heq].
    + exact Hcover.
    + intros [a b] Hab.
      change (MissileCover xs ys x1 y1 x2 y2 a b) in Hab.
      simpl in *.
      destruct (Z_le_gt_dec a bound) as [Ha | Ha].
      * apply (Hsmall (a, b)). split; [| exact Hab].
        unfold MissileCover in Hab. destruct Hab as [Ha0 _].
        simpl. lia.
      * unfold MissileCover in Hab. destruct Hab as [Ha0 [Hb0 _]].
        lia.
  - exists (bound, 0). split; [split | simpl; lia].
    + apply missile_bound_cover__final_result; assumption.
    + intros [a b] Hab.
      change (MissileCover xs ys x1 y1 x2 y2 a b) in Hab.
      simpl in *.
      destruct (Z_le_gt_dec a bound) as [Ha | Ha].
      * rewrite Z.add_0_r. apply (Hdefault (a, b)). split; [| exact Hab].
        unfold MissileCover in Hab. destruct Hab as [Ha0 _].
        simpl. lia.
      * unfold MissileCover in Hab. destruct Hab as [Ha0 [Hb0 _]].
        lia.
Qed.
Lemma missile_remaining_cover__scan_transitions :
  forall xs ys x1 y1 x2 y2 radius needed,
    0 <= radius ->
    MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ->
    MissileCover xs ys x1 y1 x2 y2 radius needed /\
    (forall second, MissileCover xs ys x1 y1 x2 y2 radius second ->
       needed <= second).
Proof.
  intros xs ys x1 y1 x2 y2 radius needed Hr Hrem.
  assert (Hnonneg : 0 <= needed).
  { exact (max_default_ge_default Z.le needed _ _ 0 Hrem). }
  assert (Hupper : forall i, 0 <= i < Zlength xs ->
    radius < SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 ->
    SquaredDistance (Znth i xs 0) (Znth i ys 0) x2 y2 <= needed).
  { intros i Hi Houtside.
    destruct Hrem as [[[j [[Hj Hmax] Heq]] Hge] | [Hmax Heq]].
    - rewrite <- Heq. apply Hmax. split; assumption.
    - rewrite <- Heq. apply Hmax. split; assumption. }
  split.
  - unfold MissileCover. split; [exact Hr|]. split; [exact Hnonneg|].
    intros i Hi.
    destruct (Z_le_dec (SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1) radius).
    + left; assumption.
    + right; apply Hupper; [exact Hi|lia].
  - intros second [Hrad [Hsecond Hcover]].
    destruct Hrem as [[[j [[[Hj Houtside] Hmax] Heq]] Hge] | [Hmax Heq]].
    + specialize (Hcover j Hj). rewrite <- Heq.
      destruct Hcover; [lia|assumption].
    + rewrite <- Heq. exact Hsecond.
Qed.
Lemma missile_remaining_step__scan_transitions :
  forall xs ys x1 y1 x2 y2 n bound buckets radius needed,
    Zlength xs = n -> 0 <= radius <= bound ->
    MissileBuckets xs ys x1 y1 x2 y2 n bound buckets ->
    MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ->
    MissileRemainingRadius xs ys x1 y1 x2 y2 (radius - 1)
      (Z.max needed (Znth radius buckets 0)).
Proof.
  intros xs ys x1 y1 x2 y2 n bound buckets radius needed Hlen Hr Hb Hrem.
  unfold MissileRemainingRadius in *.
  specialize (Hb radius Hr).
  assert (Hmax : le_max Z.le needed (Znth radius buckets 0) =
                 Z.max needed (Znth radius buckets 0)).
  { destruct (Z_le_dec needed (Znth radius buckets 0)).
    - rewrite (max_r Z.le), Z.max_r; auto.
    - rewrite (max_l Z.le), Z.max_l; auto; lia. }
  rewrite <- Hmax.
  eapply (max_default_union Z.le needed (Znth radius buckets 0)
    (fun i => SquaredDistance (Znth i xs 0) (Znth i ys 0) x2 y2)
    (fun i => 0 <= i < Zlength xs /\
      radius < SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1)
    (fun i => 0 <= i < n /\
      SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 = radius)
    (fun i => 0 <= i < Zlength xs /\
      radius - 1 < SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1) 0).
  - exact Hrem.
  - exact Hb.
  - intros i. rewrite Hlen. lia.
Qed.
Lemma missile_partial_step__scan_transitions :
  forall xs ys x1 y1 x2 y2 radius bound needed answer,
    0 <= radius <= bound ->
    MissileRemainingRadius xs ys x1 y1 x2 y2 radius needed ->
    MissilePartialOptimum xs ys x1 y1 x2 y2 (radius + 1) bound answer ->
    MissilePartialOptimum xs ys x1 y1 x2 y2 radius bound
      (Z.min answer (radius + needed)).
Proof.
  intros xs ys x1 y1 x2 y2 radius bound needed answer Hr Hrem Hpartial.
  destruct (missile_remaining_cover__scan_transitions
    xs ys x1 y1 x2 y2 radius needed ltac:(lia) Hrem) as [Hcover Hneed].
  assert (Hbound : answer <= bound).
  { exact (min_default_le_default Z.le answer _ _ bound Hpartial). }
  assert (Hlower : forall radii : Z * Z,
    radius + 1 <= fst radii <= bound /\
    MissileCover xs ys x1 y1 x2 y2 (fst radii) (snd radii) ->
    answer <= fst radii + snd radii).
  { intros radii Hradii.
    destruct Hpartial as [[[p [[Hp Hmin] Heq]] Hle] | [Hmin Heq]].
    - rewrite <- Heq. apply Hmin. exact Hradii.
    - rewrite Heq. apply Hmin. exact Hradii. }
  unfold MissilePartialOptimum.
  destruct (Z_le_dec answer (radius + needed)) as [Hchoose | Hchoose].
  - rewrite Z.min_l by exact Hchoose.
    destruct Hpartial as [[[p [[Hp Hmin] Heq]] Hle] | [Hmin Heq]].
    + left. split; [|exact Hbound]. exists p. split; [|exact Heq].
      split.
      * destruct Hp as [Hrange Hpcover]. split; [lia|exact Hpcover].
      * intros q [Hqrange Hqcover].
        destruct (Z.eq_dec (fst q) radius) as [Hqe | Hqe].
        -- assert (needed <= snd q) by (apply Hneed; rewrite <- Hqe; exact Hqcover).
           rewrite Heq. lia.
        -- apply Hmin. split; [lia|exact Hqcover].
    + right. split; [|exact Heq].
      intros q [Hqrange Hqcover].
      destruct (Z.eq_dec (fst q) radius) as [Hqe | Hqe].
      * assert (needed <= snd q) by (apply Hneed; rewrite <- Hqe; exact Hqcover).
        lia.
      * apply Hmin. split; [lia|exact Hqcover].
  - rewrite Z.min_r by lia.
    left. split; [|lia]. exists (radius, needed). split.
    + split.
      * change (radius <= radius <= bound /\
          MissileCover xs ys x1 y1 x2 y2 radius needed).
        split; [lia|exact Hcover].
      * intros q [Hqrange Hqcover]. simpl.
        destruct (Z.eq_dec (fst q) radius) as [Hqe | Hqe].
        -- assert (needed <= snd q) by (apply Hneed; rewrite <- Hqe; exact Hqcover).
           lia.
        -- specialize (Hlower q ltac:(split; [lia|exact Hqcover])). lia.
    + reflexivity.
Qed.
Lemma missile_buckets_insert__histogram_transition :
  forall xs ys x1 y1 x2 y2 point bound buckets first second,
    0 <= point -> 0 <= first <= bound ->
    first = SquaredDistance (Znth point xs 0) (Znth point ys 0) x1 y1 ->
    second = SquaredDistance (Znth point xs 0) (Znth point ys 0) x2 y2 ->
    0 <= second -> Zlength buckets = bound + 1 ->
    MissileBuckets xs ys x1 y1 x2 y2 point bound buckets ->
    MissileBuckets xs ys x1 y1 x2 y2 (point + 1) bound
      (replace_Znth first (Z.max (Znth first buckets 0) second) buckets).
Proof.
  intros xs ys x1 y1 x2 y2 point bound buckets first second
    Hp Hfirstbd Hfirst Hsecond Hsecondnonneg Hlen Hbuckets.
  unfold MissileBuckets in *.
  intros radius Hrad.
  destruct (Z.eq_dec first radius) as [Heq | Hneq].
  - subst radius.
    rewrite Znth_replace_Znth_Same by lia.
    assert (Hmax : Z.max (Znth first buckets 0) second =
                   le_max Z.le (Znth first buckets 0) second).
    { destruct (Z_le_dec (Znth first buckets 0) second) as [Hle | Hgt].
      - rewrite Z.max_r, max_r by lia. reflexivity.
      - rewrite Z.max_l, max_l by lia. reflexivity. }
    rewrite Hmax.
    eapply max_default_union_1_right.
    + apply Hbuckets. exact Hfirstbd.
    + exact Hsecond.
    + intros i. split.
      * intros [[Hlo Hhi] Hdist].
        destruct (Z.eq_dec i point) as [Heq | Hne].
        -- right. lia.
        -- left. split; [lia | exact Hdist].
      * intros [[[Hlo Hhi] Hdist] | Heq].
        -- split; [lia | exact Hdist].
        -- subst i. split; [lia | symmetry; exact Hfirst].
  - rewrite Znth_replace_Znth_Diff by lia.
    eapply (max_default_eq_forward Z.le).
    + apply Hbuckets. exact Hrad.
    + intros i [[Hlo Hhi] Hdist].
      exists i. split; [split; [lia | exact Hdist] | lia].
    + intros i [[Hlo Hhi] Hdist].
      assert (Hne : i <> point).
      { intro Heq. subst i. apply Hneq. congruence. }
      exists i. split; [split; [lia | exact Hdist] | lia].
Qed.
Lemma missile_empty_buckets__initialization :
  forall xs ys x1 y1 x2 y2 bound buckets,
    0 <= bound ->
    (forall k, 0 <= k <= bound -> Znth k buckets 0 = 0) ->
    MissileBuckets xs ys x1 y1 x2 y2 0 bound buckets.
Proof.
  intros xs ys x1 y1 x2 y2 bound buckets Hbound Hzero.
  unfold MissileBuckets.
  intros radius Hradius.
  rewrite Hzero by exact Hradius.
  apply (max_default_default Z.le).
  intros i [[Hi Hempty] Heq].
  lia.
Qed.
Lemma missile_scan_empty__initialization :
  forall xs ys x1 y1 x2 y2 bound,
    0 <= bound ->
    (forall i, 0 <= i < Zlength xs ->
      SquaredDistance (Znth i xs 0) (Znth i ys 0) x1 y1 <= bound) ->
    MissileRemainingRadius xs ys x1 y1 x2 y2 bound 0 /\
    MissilePartialOptimum xs ys x1 y1 x2 y2 (bound + 1) bound bound.
Proof.
  intros xs ys x1 y1 x2 y2 bound Hbound Hdistance.
  split.
  - unfold MissileRemainingRadius.
    apply (max_default_default Z.le).
    intros i [Hi Houtside].
    pose proof (Hdistance i Hi).
    lia.
  - unfold MissilePartialOptimum.
    apply (min_default_default Z.le).
    intros [a b] [Ha Hcover].
    simpl in Ha.
    lia.
Qed.
