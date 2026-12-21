From Stdlib Require Import ZArith List Lia ClassicalDescription.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

Definition TreeCell (rows : list (list Z)) (u v : Z) : Z :=
  Znth v (Znth u rows []) 0.

(* A weighted undirected tree is represented by its unique simple routes.
   The route data are an abstract distance and the predicate for strictly
   interior vertices. The laws below describe splitting a route at an
   interior vertex and containment in the union of two routes. *)
Definition TreeEdgeTable (n : Z) (edges : list (list Z))
    (dist : Z -> Z -> Z) (interior : Z -> Z -> Z -> Prop) : Prop :=
  (forall u v, 0 <= u < n -> 0 <= v < n ->
    0 <= dist u v <= 1000 * (n - 1) /\
    (TreeCell edges u v =
       (if excluded_middle_informative (exists w, interior u v w)
        then 1000000 else dist u v))) /\
  (forall u v w, interior u v w ->
    0 <= u < n /\ 0 <= v < n /\ 0 <= w < n /\ u <> w /\ v <> w) /\
  (forall u w, ~ interior u u w) /\
  (forall u v k, interior u v k ->
    dist u v = dist u k + dist k v /\
    (forall w, interior u k w \/ interior k v w ->
      interior u v w /\ w <> k)) /\
  (forall u v k w, 0 <= k < n -> interior u v w ->
    w = k \/ interior u k w \/ interior k v w).

(* Metric identities of a weighted tree, allowing zero-weight edges.
   A median is the common vertex of the three pairwise routes. The
   last property is the four-point condition for the tree metric. *)
Definition TreeMetric (n : Z) (dist : Z -> Z -> Z) : Prop :=
  (forall u v, 0 <= u < n -> 0 <= v < n ->
    0 <= dist u v <= 1000000 /\ dist u v = dist v u) /\
  (forall u, 0 <= u < n -> dist u u = 0) /\
  (forall u v w, 0 <= u < n -> 0 <= v < n -> 0 <= w < n ->
    dist u w <= dist u v + dist v w) /\
  (forall u v w, 0 <= u < n -> 0 <= v < n -> 0 <= w < n ->
    exists t, 0 <= t < n /\
      dist u v = dist u t + dist t v /\
      dist u w = dist u t + dist t w /\
      dist v w = dist v t + dist t w) /\
  (forall u v x y, 0 <= u < n -> 0 <= v < n -> 0 <= x < n -> 0 <= y < n ->
    let a := dist u v + dist x y in
    let b := dist u x + dist v y in
    let c := dist u y + dist v x in
    (a = b /\ c <= a) \/ (a = c /\ b <= a) \/ (b = c /\ a <= b)).

(* Weight of the unique route if all its interior vertices are admitted. *)
Definition RestrictedTreeDistance (dist : Z -> Z -> Z)
    (interior : Z -> Z -> Z -> Prop) (k u v : Z) : Z :=
  if excluded_middle_informative (forall w, interior u v w -> w < k)
  then dist u v else 1000000.

(* A partially completed Floyd layer has new distances exactly on the
   lexicographic prefix strictly before (row,column). *)
Definition TreeDistanceProgress (rows : list (list Z))
    (dist : Z -> Z -> Z) (interior : Z -> Z -> Z -> Prop)
    (n k row column : Z) : Prop :=
  forall u v, 0 <= u < n -> 0 <= v < n ->
    TreeCell rows u v =
      RestrictedTreeDistance dist interior
        (if excluded_middle_informative (u < row \/ u = row /\ v < column)
         then k + 1 else k) u v.

Definition TreeDiameterProgress (dist : Z -> Z -> Z)
    (n row column a b diameter : Z) : Prop :=
  dist a b = diameter /\
  forall u v, 0 <= u < n -> 0 <= v < n ->
    u < row \/ u = row /\ v < column -> dist u v <= diameter.

Definition TreeDiameter (dist : Z -> Z -> Z) (n diameter : Z) : Prop :=
  max_value_of_subset Z.le
    (fun uv : Z * Z => 0 <= fst uv < n /\ 0 <= snd uv < n)
    (fun uv => dist (fst uv) (snd uv)) diameter.

(* Additive betweenness also covers zero-length branches. Its represented
   path in the quotient by distance zero has the same vertex distances. *)
Definition TreeSubpath (dist : Z -> Z -> Z)
    (limit x y diameter a b : Z) : Prop :=
  dist a b <= limit /\ dist x a + dist a b + dist b y = diameter.

Definition DistanceToTreePath (dist : Z -> Z -> Z) (w a b : Z) : Z :=
  (dist w a + dist w b - dist a b) / 2.

Definition TreeEccentricityProgress (dist : Z -> Z -> Z)
    (a b processed current : Z) : Prop :=
  max_value_of_subset Z.le
    (fun z => z = 0 \/
       exists w, 0 <= w < processed /\ z = DistanceToTreePath dist w a b)
    (fun z => z) current.

Definition TreeCoreProgress (dist : Z -> Z -> Z)
    (n limit x y diameter row column best : Z) : Prop :=
  min_value_of_subset Z.le
    (fun ecc => ecc = diameter \/ exists a b,
       0 <= a < n /\ 0 <= b < n /\
       (a < row \/ a = row /\ b < column) /\
       TreeSubpath dist limit x y diameter a b /\
       TreeEccentricityProgress dist a b n ecc)
    (fun z => z) best.

(* Distance to the nearest vertex on the segment between a and b. *)
Definition TreePathDistance (dist : Z -> Z -> Z) (n w a b nearest : Z) : Prop :=
  min_value_of_subset Z.le
    (fun t : Z => 0 <= t < n /\ dist a t + dist t b = dist a b)
    (dist w) nearest.
(* The answer minimizes the eccentricity of any short diameter subpath.
   The inner minimum is the distance to its nearest vertex. *)
Definition TreeCoreResult (dist : Z -> Z -> Z) (n limit result : Z) : Prop :=
  min_value_of_subset Z.le
    (fun ecc => exists x y a b,
      0 <= x < n /\ 0 <= y < n /\ 0 <= a < n /\ 0 <= b < n /\
      TreeDiameter dist n (dist x y) /\
      TreeSubpath dist limit x y (dist x y) a b /\
      max_value_of_subset Z.le
        (fun z => exists w, 0 <= w < n /\ TreePathDistance dist n w a b z)
        (fun z => z) ecc)
    (fun z => z) result.

Definition MinimumTreeCoreEccentricity (edges : list (list Z))
    (n limit result : Z) : Prop :=
  exists dist interior, TreeEdgeTable n edges dist interior /\
    TreeMetric n dist /\ TreeCoreResult dist n limit result.


(* Admitting k either leaves the old route available, or permits a
   route split at k. The reverse implication uses route containment. *)
Lemma restricted_tree_distance_step :
  forall n edges d inside k u v,
    2 <= n <= 300 -> 0 <= k < n -> 0 <= u < n -> 0 <= v < n ->
    TreeEdgeTable n edges d inside -> TreeMetric n d ->
    RestrictedTreeDistance d inside (k + 1) u v =
      Z.min (RestrictedTreeDistance d inside k u v)
        (RestrictedTreeDistance d inside k u k +
         RestrictedTreeDistance d inside k k v).
Proof.
  intros n edges d inside k u v Hn Hk Hu Hv Htree Hmetric.
  destruct Htree as [He [Hvalid [Hempty [Hsplit Hcover]]]].
  destruct Hmetric as [Hds [Hdiag [Htri [Hmed Hfour]]]].
  pose proof (Hds u v Hu Hv) as Hd.
  pose proof (Hds u k Hu Hk) as Hleft.
  pose proof (Hds k v Hk Hv) as Hright.
  pose proof (Htri u k v Hu Hk Hv) as Htriangle.
  pose proof (He u v Hu Hv) as [Hbound _].
  unfold RestrictedTreeDistance.
  destruct (excluded_middle_informative (forall w, inside u v w -> w < k+1)) as [Hnew|Hnew];
  destruct (excluded_middle_informative (forall w, inside u v w -> w < k)) as [Hold|Hold];
  destruct (excluded_middle_informative (forall w, inside u k w -> w < k)) as [Hl|Hl];
  destruct (excluded_middle_informative (forall w, inside k v w -> w < k)) as [Hr|Hr].
  all: try (symmetry; apply Z.min_l; lia).
  all: try solve [exfalso; apply Hnew; intros w Hw; specialize (Hold w Hw); lia].
  all: try solve [exfalso; apply Hnew; intros w Hw;
    destruct (Hcover u v k w Hk Hw) as [->|[Hw'|Hw']];
    [lia|specialize (Hl w Hw'); lia|specialize (Hr w Hw'); lia]].
  all: try solve [symmetry; apply Z.min_l; lia].
  all: assert (Hinner : inside u v k).
  all: try (destruct (excluded_middle_informative (inside u v k)) as [H|H]; [exact H|];
    exfalso; apply Hold; intros w Hw; specialize (Hnew w Hw);
    assert (w <> k) by (intros ->; contradiction); lia).
  all: destruct (Hsplit u v k Hinner) as [Hsum Hs].
  all: try solve [exfalso; apply Hl; intros w Hw;
    specialize (Hs w (or_introl Hw)) as [Hin Hneq]; specialize (Hnew w Hin); lia].
  all: try solve [exfalso; apply Hr; intros w Hw;
    specialize (Hs w (or_intror Hw)) as [Hin Hneq]; specialize (Hnew w Hin); lia].
  all: rewrite <- Hsum; symmetry; apply Z.min_r; lia.
Qed.

(* Neither operand read by an in-place Floyd update changes at its layer. *)
Lemma restricted_tree_distance_pivot :
  forall n edges d inside k u,
    0 <= k < n -> TreeEdgeTable n edges d inside ->
    RestrictedTreeDistance d inside (k + 1) u k =
      RestrictedTreeDistance d inside k u k /\
    RestrictedTreeDistance d inside (k + 1) k u =
      RestrictedTreeDistance d inside k k u.
Proof.
  intros n edges d inside k u Hk [_ [Hvalid _]].
  unfold RestrictedTreeDistance.
  split;
    destruct (excluded_middle_informative (forall w, inside _ _ w -> w < k+1)) as [Hnew|Hnew];
    destruct (excluded_middle_informative (forall w, inside _ _ w -> w < k)) as [Hold|Hold];
    try reflexivity.
  all: exfalso.
  all: try solve [apply Hnew; intros w Hw; pose proof (Hold w Hw); lia].
  all: apply Hold; intros w Hw; pose proof (Hnew w Hw);
       pose proof (Hvalid _ _ _ Hw); lia.
Qed.

Lemma restricted_tree_distance_base :
  forall n edges d inside u v,
    0 <= u < n -> 0 <= v < n -> TreeEdgeTable n edges d inside ->
    TreeCell edges u v = RestrictedTreeDistance d inside 0 u v.
Proof.
  intros n edges d inside u v Hu Hv [He [Hvalid _]].
  pose proof (He u v Hu Hv) as [_ Hcell].
  unfold RestrictedTreeDistance.
  rewrite Hcell.
  destruct (excluded_middle_informative (exists w, inside u v w)) as [[w Hw]|Hnone];
    destruct (excluded_middle_informative (forall w, inside u v w -> w < 0)) as [Hallow|Hblock];
    auto.
  - pose proof (Hallow w Hw); pose proof (Hvalid u v w Hw); lia.
  - exfalso; apply Hblock; intros w Hw; exfalso; apply Hnone; eauto.
Qed.

Lemma tree_path_distance_formula :
  forall n d w a b z,
    TreeMetric n d ->
    0 <= w < n -> 0 <= a < n -> 0 <= b < n ->
    TreePathDistance d n w a b z <-> z = DistanceToTreePath d w a b.
Proof.
  intros n d w a b z [Hbound [Hdiag [Htri [Hmed Hfour]]]] Hw Ha Hb.
  destruct (Hmed a b w Ha Hb Hw) as (m & Hm & Hab & Haw & Hbw).
  pose proof (proj2 (Hbound a w Ha Hw)) as Haw'.
  pose proof (proj2 (Hbound b w Hb Hw)) as Hbw'.
  pose proof (proj2 (Hbound a m Ha Hm)) as Ham'.
  pose proof (proj2 (Hbound b m Hb Hm)) as Hbm'.
  pose proof (proj2 (Hbound w m Hw Hm)) as Hwm'.
  assert (Hformula : DistanceToTreePath d w a b = d w m).
  { unfold DistanceToTreePath.
    replace (d w a + d w b - d a b) with (d w m * 2) by lia.
    rewrite Z.div_mul by lia. reflexivity. }
  assert (Hmin : forall t, 0 <= t < n ->
    d a t + d t b = d a b -> d w m <= d w t).
  { intros t Ht Hsegment.
    pose proof (Htri w t a Hw Ht Ha).
    pose proof (Htri w t b Hw Ht Hb).
    pose proof (proj2 (Hbound t a Ht Ha)).
    lia. }
  rewrite Hformula.
  unfold TreePathDistance, min_value_of_subset, min_object_of_subset.
  change ((exists t, ((0 <= t < n /\ d a t + d t b = d a b) /\
                     (forall u, (0 <= u < n /\ d a u + d u b = d a b) ->
                        d w t <= d w u)) /\ d w t = z) <-> z = d w m).
  split.
  - intros (t & [[Ht Hsegment] Hleast] & Hvote).
    specialize (Hleast m (conj Hm (eq_sym Hab))).
    specialize (Hmin t Ht Hsegment). lia.
  - intros ->. exists m. repeat split; try lia.
    intros t [Ht Hsegment]. now apply Hmin.
Qed.

(* Replacing an abstract distance outside the vertex domain has no
   effect on the weighted edge encoding or any metric law. *)
Lemma tree_table_metric_transfer :
  forall n edges d d' inside,
    (forall u v, 0 <= u < n -> 0 <= v < n -> d' u v = d u v) ->
    TreeEdgeTable n edges d inside -> TreeMetric n d ->
    TreeEdgeTable n edges d' inside /\ TreeMetric n d'.
Proof.
  intros n edges d d' inside Heq [Hbase [Hvalid [Hno [Hsplit Hcover]]]]
    [Hbound [Hdiag [Htri [Hmed Hfour]]]].
  split.
  - unfold TreeEdgeTable.
    split.
    + intros u v Hu Hv. rewrite (Heq u v Hu Hv). now apply Hbase.
    + split; [exact Hvalid|].
      split; [exact Hno|].
      split; [|exact Hcover].
      intros u v k Hk.
      destruct (Hvalid u v k Hk) as (Hu & Hv & Hk' & _).
      rewrite !(Heq _ k), !(Heq k _), !(Heq u v) by assumption.
      now apply Hsplit.
  - unfold TreeMetric.
    split.
    + intros u v Hu Hv. rewrite (Heq u v Hu Hv), (Heq v u Hv Hu).
      now apply Hbound.
    + split.
      * intros u Hu. rewrite (Heq u u Hu Hu). now apply Hdiag.
      * split.
        -- intros u v w Hu Hv Hw.
           rewrite (Heq u w Hu Hw), (Heq u v Hu Hv), (Heq v w Hv Hw).
           now apply Htri.
        -- split.
           ++ intros u v w Hu Hv Hw.
              destruct (Hmed u v w Hu Hv Hw) as (t & Ht & Huv & Huw & Hvw).
              exists t. split; [exact Ht|]. repeat split;
                repeat (rewrite Heq by assumption); assumption.
           ++ intros u v x y Hu Hv Hx Hy.
              cbn. repeat (rewrite Heq by assumption). now apply Hfour.
Qed.


Lemma projection_metric__diameter_projection :
  forall n d x y u v p q,
    TreeMetric n d ->
    0 <= x < n -> 0 <= y < n -> 0 <= u < n -> 0 <= v < n ->
    0 <= p < n -> 0 <= q < n ->
    d x y = d x p + d p y ->
    d x y = d x q + d q y ->
    d x u = d x p + d u p -> d u y = d p y + d u p ->
    d x v = d x q + d v q -> d v y = d q y + d v q ->
    d p q = Z.abs (d x q - d x p) /\
    d u v <= d u p + d v q + d p q /\
    (d x p <> d x q -> d u v = d u p + d v q + d p q).
Proof.
  intros n d x y u v p q [Hbounds [Hdiag [Htri [Hmedian Hfour]]]]
    Hx Hy Hu Hv Hp Hq Hxy1 Hxy2 Hxu Huy Hxv Hvy.
  pose proof (Hfour x y p q Hx Hy Hp Hq) as Hpq.
  pose proof (Hfour x y u v Hx Hy Hu Hv) as Huv.
  cbn in Hpq, Huv.
  pose proof (Htri x p q Hx Hp Hq).
  pose proof (Htri x q p Hx Hq Hp).
  pose proof (proj2 (Hbounds q p Hq Hp)).
  pose proof (Htri u p v Hu Hp Hv).
  pose proof (Htri p q v Hp Hq Hv).
  pose proof (proj2 (Hbounds q v Hq Hv)).
  pose proof (proj2 (Hbounds y p Hy Hp)).
  pose proof (proj2 (Hbounds y q Hy Hq)).
  pose proof (proj2 (Hbounds y u Hy Hu)).
  pose proof (proj2 (Hbounds y v Hy Hv)).
  destruct (Z_le_dec (d x p) (d x q)).
  - rewrite Z.abs_eq by lia. split; [lia | split; lia].
  - rewrite Z.abs_neq by lia. split; [lia | split; lia].
Qed.
Lemma ordered_projection__diameter_projection :
  forall n d x y a b p q ecc,
    TreeMetric n d ->
    0 <= x < n -> 0 <= y < n -> 0 <= a < n -> 0 <= b < n ->
    0 <= p < n -> 0 <= q < n ->
    (forall u v, 0 <= u < n -> 0 <= v < n -> d u v <= d x y) ->
    d x y = d x p + d p y -> d x y = d x q + d q y ->
    d x a = d x p + d a p -> d a y = d p y + d a p ->
    d x b = d x q + d b q -> d b y = d q y + d b q ->
    d x p <= d x q ->
    (forall w, 0 <= w < n -> DistanceToTreePath d w a b <= ecc) ->
    d x p + d p q + d q y = d x y /\
    d p q <= d a b /\
    (forall w, 0 <= w < n -> DistanceToTreePath d w p q <= ecc).
Proof.
  intros n d x y a b p q ecc HM Hx Hy Ha Hb Hp Hq Hd
    HdiamP HdiamQ Hxa Hay Hxb Hby Horder Hecc.
  pose proof (projection_metric__diameter_projection n d x y a b p q HM
    Hx Hy Ha Hb Hp Hq HdiamP HdiamQ Hxa Hay Hxb Hby)
    as (Hpq & HabUpper & HabExact).
  rewrite Z.abs_eq in Hpq by lia.
  pose proof HM as HM'.
  destruct HM as [Hbounds [Hdiag [Htri [Hmed Hfour]]]].
  split; [lia|].
  split.
  - destruct (Z.eq_dec (d x p) (d x q)) as [Hequal|Hdistinct].
    + pose proof (proj1 (Hbounds a b Ha Hb)). lia.
    + specialize (HabExact Hdistinct).
      pose proof (proj1 (Hbounds a p Ha Hp)).
      pose proof (proj1 (Hbounds b q Hb Hq)). lia.
  - intros w Hw.
    destruct (Hmed x y w Hx Hy Hw) as (r & Hr & HdiamR & Hxw & Hyw).
    pose proof (proj2 (Hbounds w r Hw Hr)) as Hwr.
    pose proof (proj2 (Hbounds y w Hy Hw)) as Hyw'.
    pose proof (proj2 (Hbounds y r Hy Hr)) as Hyr.
    pose proof (proj2 (Hbounds w p Hw Hp)) as Hwp'.
    pose proof (proj2 (Hbounds w q Hw Hq)) as Hwq'.
    pose proof (proj2 (Hbounds a y Ha Hy)) as Hay'.
    pose proof (proj2 (Hbounds b y Hb Hy)) as Hby'.
    assert (Hh : d w r <= d x r /\ d w r <= d r y)
      by (pose proof (Hd x w Hx Hw); pose proof (Hd w y Hw Hy); lia).
    assert (Hxp : d x p <= ecc).
    { eapply Z.le_trans; [|apply Hecc; exact Hx].
      unfold DistanceToTreePath.
      rewrite <- (Z.div_mul (d x p) 2) at 1 by lia.
      apply Z.div_le_mono; lia. }
    assert (Hqy : d q y <= ecc).
    { eapply Z.le_trans; [|apply Hecc; exact Hy].
      unfold DistanceToTreePath.
      rewrite <- (Z.div_mul (d q y) 2) at 1 by lia.
      apply Z.div_le_mono; lia. }
    assert (Hpy : d p y = d p y + d p p) by (rewrite Hdiag by exact Hp; lia).
    assert (Hqy' : d q y = d q y + d q q) by (rewrite Hdiag by exact Hq; lia).
    assert (Hpx : d x p = d x p + d p p) by (rewrite Hdiag by exact Hp; lia).
    assert (Hqx : d x q = d x q + d q q) by (rewrite Hdiag by exact Hq; lia).
    pose proof (projection_metric__diameter_projection n d x y w p r p HM'
      Hx Hy Hw Hp Hr Hp HdiamR HdiamP ltac:(lia) ltac:(lia) Hpx Hpy)
      as (Hrp & HwpUpper & HwpExact).
    pose proof (projection_metric__diameter_projection n d x y w q r q HM'
      Hx Hy Hw Hq Hr Hq HdiamR HdiamQ ltac:(lia) ltac:(lia) Hqx Hqy')
      as (Hrq & HwqUpper & HwqExact).
    unfold DistanceToTreePath.
    destruct (Z.eq_dec (d x r) (d x p)) as [E|N].
    + assert (d r p = 0) by (rewrite E, Z.sub_diag in Hrp; exact Hrp).
      pose proof (Htri w p q Hw Hp Hq).
      pose proof (Hdiag p Hp).
      eapply Z.le_trans; [|exact Hxp].
      rewrite <- (Z.div_mul (d x p) 2) by lia.
      apply Z.div_le_mono; lia.
    + destruct (Z.eq_dec (d x r) (d x q)) as [E|M].
      * assert (d r q = 0) by (rewrite E, Z.sub_diag in Hrq; exact Hrq).
        pose proof (Htri w q p Hw Hq Hp).
        pose proof (proj2 (Hbounds q p Hq Hp)).
        pose proof (Hdiag q Hq).
        eapply Z.le_trans; [|exact Hqy].
        rewrite <- (Z.div_mul (d q y) 2) by lia.
        apply Z.div_le_mono; lia.
      * pose proof (projection_metric__diameter_projection n d x y w a r p HM'
          Hx Hy Hw Ha Hr Hp HdiamR HdiamP ltac:(lia) ltac:(lia) Hxa Hay)
          as (_ & _ & Hwa).
        pose proof (projection_metric__diameter_projection n d x y w b r q HM'
          Hx Hy Hw Hb Hr Hq HdiamR HdiamQ ltac:(lia) ltac:(lia) Hxb Hby)
          as (_ & _ & Hwb).
        specialize (Hwa ltac:(lia)); specialize (Hwb ltac:(lia)).
        specialize (HwpExact ltac:(lia)); specialize (HwqExact ltac:(lia)).
        pose proof (Hecc w Hw) as Hwor.
        unfold DistanceToTreePath in Hwor.
        eapply Z.le_trans; [|exact Hwor].
        apply Z.div_le_mono; lia.
Qed.
Lemma fixed_diameter_projection__diameter_projection :
  forall n d x y a b ecc,
    TreeMetric n d ->
    0 <= x < n -> 0 <= y < n -> 0 <= a < n -> 0 <= b < n ->
    (forall u v, 0 <= u < n -> 0 <= v < n -> d u v <= d x y) ->
    (forall w, 0 <= w < n -> DistanceToTreePath d w a b <= ecc) ->
    exists p q, 0 <= p < n /\ 0 <= q < n /\
      d x p + d p q + d q y = d x y /\ d p q <= d a b /\
      (forall w, 0 <= w < n -> DistanceToTreePath d w p q <= ecc).
Proof.
  intros n d x y a b ecc HM Hx Hy Ha Hb Hd Hecc.
  pose proof HM as [Hbounds [Hdiag [Htri [Hmed Hfour]]]].
  destruct (Hmed x y a Hx Hy Ha) as (p & Hp & HdiamP & Hxa & Hya).
  destruct (Hmed x y b Hx Hy Hb) as (q & Hq & HdiamQ & Hxb & Hyb).
  pose proof (proj2 (Hbounds a p Ha Hp)).
  pose proof (proj2 (Hbounds b q Hb Hq)).
  pose proof (proj2 (Hbounds y a Hy Ha)).
  pose proof (proj2 (Hbounds y b Hy Hb)).
  pose proof (proj2 (Hbounds y p Hy Hp)).
  pose proof (proj2 (Hbounds y q Hy Hq)).
  pose proof (proj2 (Hbounds a b Ha Hb)) as Hab.
  destruct (Z_le_dec (d x p) (d x q)).
  - exists p, q. split; [exact Hp|]. split; [exact Hq|].
    eapply ordered_projection__diameter_projection; try eassumption; lia.
  - exists q, p. split; [exact Hq|]. split; [exact Hp|].
    assert (Hecc' : forall w, 0 <= w < n -> DistanceToTreePath d w b a <= ecc).
    { intros w Hw; specialize (Hecc w Hw).
      unfold DistanceToTreePath in *.
      replace (d w b + d w a - d b a) with (d w a + d w b - d a b) by lia.
      exact Hecc. }
    rewrite Hab.
    eapply ordered_projection__diameter_projection; try eassumption; lia.
Qed.
Lemma finite_vertex_max__diameter_projection :
  forall (f : Z -> Z) n,
    0 < n ->
    exists v, 0 <= v < n /\ forall w, 0 <= w < n -> f w <= f v.
Proof.
  intros f n Hn.
  assert (H : forall k : nat,
    exists v, 0 <= v <= Z.of_nat k /\
      forall w, 0 <= w <= Z.of_nat k -> f w <= f v).
  { induction k as [|k [v [Hv Hmax]]].
    - exists 0. split; [lia|].
      intros w Hw. replace w with 0 by lia. lia.
    - rewrite Nat2Z.inj_succ.
      destruct (Z_le_dec (f (Z.succ (Z.of_nat k))) (f v)).
      + exists v. split; [lia|]. intros w Hw.
        destruct (Z.eq_dec w (Z.succ (Z.of_nat k))) as [->|Hne]; [lia|].
        apply Hmax; lia.
      + exists (Z.succ (Z.of_nat k)). split; [lia|]. intros w Hw.
        destruct (Z.eq_dec w (Z.succ (Z.of_nat k))) as [->|Hne]; [lia|].
        specialize (Hmax w ltac:(lia)). lia. }
  destruct (H (Z.to_nat (n-1))) as (v & Hv & Hmax).
  rewrite Z2Nat.id in Hv, Hmax by lia.
  exists v. split; [lia|]. intros w Hw. apply Hmax; lia.
Qed.
Lemma tree_distance_nonnegative__diameter_projection :
  forall n d w a b,
  TreeMetric n d -> 0 <= w < n -> 0 <= a < n -> 0 <= b < n ->
  0 <= DistanceToTreePath d w a b.
Proof.
  intros n d w a b HM Hw Ha Hb.
  destruct HM as [Hbounds [Hdiag [Htri Hmore]]].
  pose proof (Htri a w b Ha Hw Hb).
  pose proof (proj2 (Hbounds a w Ha Hw)).
  unfold DistanceToTreePath. apply Z.div_pos; lia.
Qed.
Lemma eccentricity_progress__diameter_projection :
  forall n d a b ecc,
    0 < n -> TreeMetric n d -> 0 <= a < n -> 0 <= b < n ->
    TreeEccentricityProgress d a b n ecc <->
    max_value_of_subset Z.le (fun w : Z => 0 <= w < n)
      (fun w => DistanceToTreePath d w a b) ecc.
Proof.
  intros n d a b ecc Hn HM Ha Hb.
  unfold TreeEccentricityProgress, max_value_of_subset, max_object_of_subset.
  change
    ((exists z, ((z = 0 \/ exists w, 0 <= w < n /\
                     z = DistanceToTreePath d w a b) /\
      (forall t, (t = 0 \/ exists w, 0 <= w < n /\
                        t = DistanceToTreePath d w a b) -> t <= z)) /\ z = ecc)
     <->
     (exists w, (0 <= w < n /\
       (forall t, 0 <= t < n -> DistanceToTreePath d t a b <=
                                     DistanceToTreePath d w a b)) /\
       DistanceToTreePath d w a b = ecc)).
  split.
  - intros (z & [[H0|(w & Hw & Heq)] Hmax] & Hvalue); subst ecc.
    + assert (Hnon : 0 <= DistanceToTreePath d 0 a b)
        by (eapply tree_distance_nonnegative__diameter_projection; try eassumption; lia).
      assert (Hall : forall w, 0 <= w < n -> DistanceToTreePath d w a b <= z)
        by (intros w Hw; apply Hmax; right; now exists w).
      specialize (Hall 0 ltac:(lia)) as Hzero.
      exists 0. repeat split; try lia.
      intros t Ht. specialize (Hall t Ht); lia.
    + exists w. split; [|lia]. split; [exact Hw|].
      intros t Ht. rewrite <- Heq. apply Hmax. right. now exists t.
  - intros (w & [Hw Hmax] & Hval).
    exists (DistanceToTreePath d w a b). split; [|exact Hval].
    split; [right; now exists w|].
    intros t [->|(v & Hv & ->)].
    + eapply tree_distance_nonnegative__diameter_projection; eassumption.
    + now apply Hmax.
Qed.
Lemma path_eccentricity__diameter_projection :
  forall n d a b ecc,
    TreeMetric n d -> 0 <= a < n -> 0 <= b < n ->
    max_value_of_subset Z.le
      (fun z => exists w, 0 <= w < n /\ TreePathDistance d n w a b z)
      (fun z => z) ecc <->
    max_value_of_subset Z.le (fun w : Z => 0 <= w < n)
      (fun w => DistanceToTreePath d w a b) ecc.
Proof.
  intros n d a b ecc HM Ha Hb.
  unfold max_value_of_subset, max_object_of_subset.
  split.
  - intros (z & [(w & Hw & Hnear) Hmax] & Hval).
    apply (proj1 (tree_path_distance_formula n d w a b z HM Hw Ha Hb)) in Hnear.
    exists w. split; [|lia].
    split; [exact Hw|]. intros v Hv. rewrite <- Hnear.
    apply Hmax. exists v. split; [exact Hv|].
    apply (proj2 (tree_path_distance_formula n d v a b _ HM Hv Ha Hb)).
    reflexivity.
  - intros (w & [Hw Hmax] & Hval).
    exists (DistanceToTreePath d w a b). split; [|exact Hval].
    split.
    + exists w. split; [exact Hw|].
      apply (proj2 (tree_path_distance_formula n d w a b _ HM Hw Ha Hb)).
      reflexivity.
    + intros z (v & Hv & Hnear).
      apply (proj1 (tree_path_distance_formula n d v a b z HM Hv Ha Hb)) in Hnear.
      rewrite Hnear. now apply Hmax.
Qed.
Lemma completed_tree_core__diameter_projection :
  forall n d limit x y best,
    0 < n -> 0 <= limit -> TreeMetric n d ->
    0 <= x < n -> 0 <= y < n ->
    TreeDiameter d n (d x y) ->
    TreeCoreProgress d n limit x y (d x y) n 0 best ->
    TreeCoreResult d n limit best.
Proof.
  intros n d limit x y best Hn Hlimit HM Hx Hy Hdiam Hprogress.
  assert (HD : forall u v, 0 <= u < n -> 0 <= v < n -> d u v <= d x y).
  { destruct Hdiam as ([a b] & [Hab Hmax] & Heq).
    change (d a b = d x y) in Heq.
    intros u v Hu Hv. rewrite <- Heq. exact (Hmax (u,v) (conj Hu Hv)). }
  pose proof HM as [Hbounds [Hdiag [Htri [Hmed Hfour]]]].
  unfold TreeCoreProgress, min_value_of_subset, min_object_of_subset in Hprogress.
  destruct Hprogress as (selected & [Hsel Hleast] & Hval).
  subst selected.
  unfold TreeCoreResult, min_value_of_subset, min_object_of_subset.
  exists best. split; [|reflexivity]. split.
  - destruct Hsel as [Hsentinel|(a & b & Ha & Hb & Hloc & Hpath & Hecc)].
    + exists x,y,x,x.
      assert (Hpath : TreeSubpath d limit x y (d x y) x x).
      { unfold TreeSubpath. rewrite (Hdiag x Hx). lia. }
      split; [exact Hx|]. split; [exact Hy|]. split; [exact Hx|].
      split; [exact Hx|]. split; [exact Hdiam|]. split; [exact Hpath|].
      apply (proj2 (path_eccentricity__diameter_projection n d x x best HM Hx Hx)).
      exists y. split; [|].
      * split; [exact Hy|]. intros v Hv.
        change (DistanceToTreePath d v x x <= DistanceToTreePath d y x x).
        unfold DistanceToTreePath. rewrite (Hdiag x Hx).
        pose proof (proj2 (Hbounds x y Hx Hy)).
        pose proof (HD v x Hv Hx).
        apply Z.div_le_mono; lia.
      * change (DistanceToTreePath d y x x = best).
        unfold DistanceToTreePath. rewrite (Hdiag x Hx).
        pose proof (proj2 (Hbounds x y Hx Hy)).
        replace (d y x + d y x - 0) with (d y x * 2) by lia.
        rewrite Z.div_mul by lia. lia.
    + exists x,y,a,b.
      split; [exact Hx|]. split; [exact Hy|]. split; [exact Ha|].
      split; [exact Hb|]. split; [exact Hdiam|]. split; [exact Hpath|].
      apply (proj2 (path_eccentricity__diameter_projection n d a b best HM Ha Hb)).
      exact (proj1 (eccentricity_progress__diameter_projection n d a b best
        Hn HM Ha Hb) Hecc).
  - intros candidate (a0 & b0 & a & b & Ha0 & Hb0 & Ha & Hb & Hother & Hpath & Hecc).
    change (best <= candidate).
    apply (proj1 (path_eccentricity__diameter_projection n d a b candidate HM Ha Hb)) in Hecc.
    destruct Hecc as (w & [Hw Hmax] & Hwval).
    change (DistanceToTreePath d w a b = candidate) in Hwval.
    assert (Hecc : forall v, 0 <= v < n -> DistanceToTreePath d v a b <= candidate).
    { intros v Hv. rewrite <- Hwval. exact (Hmax v Hv). }
    destruct (fixed_diameter_projection__diameter_projection n d x y a b
      candidate HM Hx Hy Ha Hb HD Hecc)
      as (p & q & Hp & Hq & Horder & Hlength & HprojEcc).
    destruct (finite_vertex_max__diameter_projection
      (fun v => DistanceToTreePath d v p q) n Hn) as (z & Hz & Hzmax).
    assert (Hecc' : TreeEccentricityProgress d p q n (DistanceToTreePath d z p q)).
    { apply (proj2 (eccentricity_progress__diameter_projection n d p q
        (DistanceToTreePath d z p q) Hn HM Hp Hq)).
      exists z. split; [split; assumption|reflexivity]. }
    assert (Hpath' : TreeSubpath d limit x y (d x y) p q).
    { unfold TreeSubpath in Hpath |- *. split; lia. }
    assert (Hcandidate : best <= DistanceToTreePath d z p q).
    { apply (Hleast (DistanceToTreePath d z p q)). right. exists p,q.
      split; [exact Hp|]. split; [exact Hq|]. split; [left; lia|]. split; assumption. }
    specialize (HprojEcc z Hz). lia.
Qed.
Lemma floyd_prefix_cell__floyd_cell :
  forall n edges d inside k row col old next,
    2 <= n <= 300 -> 0 <= k < n -> 0 <= row < n -> 0 <= col < n ->
    TreeEdgeTable n edges d inside -> TreeMetric n d ->
    TreeDistanceProgress old d inside n k row col ->
    TreeCell next row col =
      Z.min (TreeCell old row col) (TreeCell old row k + TreeCell old k col) ->
    (forall u v, 0 <= u < n -> 0 <= v < n -> u <> row \/ v <> col ->
       TreeCell next u v = TreeCell old u v) ->
    TreeDistanceProgress next d inside n k row (col + 1).
Proof.
  intros n edges d inside k row col old next Hn Hk Hrow Hcol Htree Hmetric
    Hprogress Hcurrent Hunchanged.
  assert (Hleft : TreeCell old row k = RestrictedTreeDistance d inside k row k).
  { rewrite (Hprogress row k Hrow Hk).
    destruct (excluded_middle_informative _);
      [apply (proj1 (restricted_tree_distance_pivot n edges d inside k row Hk Htree))
      |reflexivity]. }
  assert (Hright : TreeCell old k col = RestrictedTreeDistance d inside k k col).
  { rewrite (Hprogress k col Hk Hcol).
    destruct (excluded_middle_informative _);
      [apply (proj2 (restricted_tree_distance_pivot n edges d inside k col Hk Htree))
      |reflexivity]. }
  assert (Hold : TreeCell old row col = RestrictedTreeDistance d inside k row col).
  { rewrite (Hprogress row col Hrow Hcol).
    destruct (excluded_middle_informative _); [lia|reflexivity]. }
  intros u v Hu Hv.
  destruct (Z.eq_dec u row) as [->|Hrow_ne];
    destruct (Z.eq_dec v col) as [->|Hcol_ne].
  all: try solve [rewrite Hunchanged by tauto;
    rewrite (Hprogress _ _ Hu Hv);
    destruct (excluded_middle_informative _) as [Hafter|Hafter];
    destruct (excluded_middle_informative _) as [Hbefore|Hbefore];
    try reflexivity; exfalso; lia].
  destruct (excluded_middle_informative (row < row \/ row = row /\ col < col + 1))
    as [_|Hno]; [|exfalso; apply Hno; right; lia].
  rewrite Hcurrent, Hold, Hleft, Hright.
  symmetry. exact (restricted_tree_distance_step n edges d inside k row col Hn Hk Hrow Hcol Htree Hmetric).
Qed.
Lemma tree_cell_replace__floyd_cell :
  forall (rows : list (list Z)) row col value u v,
    0 <= row < Zlength rows -> 0 <= u < Zlength rows ->
    0 <= col < Zlength (Znth row rows []) ->
    0 <= v < Zlength (Znth row rows []) ->
    TreeCell (replace_Znth row (replace_Znth col value (Znth row rows [])) rows) u v =
      if Z.eq_dec u row then if Z.eq_dec v col then value else TreeCell rows u v
      else TreeCell rows u v.
Proof.
  intros rows row col value u v Hrow Hu Hcol Hv.
  unfold TreeCell.
  destruct (Z.eq_dec u row) as [->|Hne].
  - rewrite Znth_replace_Znth_Same by assumption.
    destruct (Z.eq_dec v col) as [->|Hne].
    + apply Znth_replace_Znth_Same. assumption.
    + rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma core_prefix_min_step__candidate_minimum :
  forall d n limit x y diam row col best added next,
    0 <= row < n -> 0 <= col < n ->
    TreeSubpath d limit x y diam row col ->
    TreeEccentricityProgress d row col n added ->
    TreeCoreProgress d n limit x y diam row col best ->
    (next = best \/ next = added) -> next <= best -> next <= added ->
    TreeCoreProgress d n limit x y diam row (col + 1) next.
Proof.
  intros d n limit x y diam row col best added next Hr Hc Hpath Hadd Hold Hnext Hbest Hadd_le.
  unfold TreeCoreProgress, min_value_of_subset, min_object_of_subset in *.
  destruct Hold as [old [[Hold Hlower] ->]].
  exists next; split; [split | reflexivity].
  - destruct Hnext as [-> | ->].
    + destruct Hold as [Hold | (a & b & Ha & Hb & Hab & Hsp & He)].
      * left; exact Hold.
      * right; exists a, b; repeat (first [assumption | solve [lia] | split]).
    + right; exists row, col; repeat (first [assumption | solve [lia] | split]).
  - intros z [Hz | (a & b & Ha & Hb & Hab & Hsp & He)].
    + specialize (Hlower z (or_introl Hz)); lia.
    + assert (Hstep : a < row \/ a = row /\ b < col \/ a = row /\ b = col) by lia.
      destruct Hstep as [Hab' | [Hab' | [-> ->]]].
      * apply Z.le_trans with best; [exact Hbest | apply Hlower; right].
        exists a, b; repeat (first [assumption | solve [lia] | split]).
      * apply Z.le_trans with best; [exact Hbest | apply Hlower; right].
        exists a, b; repeat (first [assumption | solve [lia] | split]).
      * unfold TreeEccentricityProgress, max_value_of_subset, max_object_of_subset in *.
        destruct Hadd as (p & [Hp Hmaxp] & Ep).
        destruct He as (q & [Hq Hmaxq] & Eq).
        specialize (Hmaxp q Hq); specialize (Hmaxq p Hp); lia.
Qed.
Lemma core_prefix_skip_step__candidate_minimum :
  forall d n limit x y diam row col best,
    TreeCoreProgress d n limit x y diam row col best ->
    (forall z, TreeSubpath d limit x y diam row col ->
      TreeEccentricityProgress d row col n z -> best <= z) ->
    TreeCoreProgress d n limit x y diam row (col + 1) best.
Proof.
  intros d n limit x y diam row col best Hold Hskip.
  unfold TreeCoreProgress, min_value_of_subset, min_object_of_subset in *.
  destruct Hold as [old [[Hold Hlower] ->]].
  exists best; split; [split | reflexivity].
  - destruct Hold as [Hold | (a & b & Ha & Hb & Hab & Hsp & He)].
    + left; exact Hold.
    + right; exists a, b; repeat (first [assumption | solve [lia] | split]).
  - intros z [Hz | (a & b & Ha & Hb & Hab & Hsp & He)].
    + apply Hlower; left; exact Hz.
    + assert (Hstep : a < row \/ a = row /\ b < col \/ a = row /\ b = col) by lia.
      destruct Hstep as [Hab' | [Hab' | [-> ->]]].
      * apply Hlower; right; exists a, b; repeat (first [assumption | solve [lia] | split]).
      * apply Hlower; right; exists a, b; repeat (first [assumption | solve [lia] | split]).
      * apply Hskip; assumption.
Qed.
Lemma core_prefix_row_step__candidate_minimum :
  forall d n limit x y diam row best,
    TreeCoreProgress d n limit x y diam row n best ->
    TreeCoreProgress d n limit x y diam (row + 1) 0 best.
Proof.
  intros d n limit x y diam row best Hold.
  unfold TreeCoreProgress, min_value_of_subset, min_object_of_subset in *.
  destruct Hold as [old [[Hold Hlower] ->]].
  exists best; split; [split | reflexivity].
  - destruct Hold as [Hold | (a & b & Ha & Hb & Hab & Hsp & He)].
    + left; exact Hold.
    + right; exists a, b; repeat (first [assumption | solve [lia] | split]).
  - intros z [Hz | (a & b & Ha & Hb & Hab & Hsp & He)].
    + apply Hlower; left; exact Hz.
    + apply Hlower; right; exists a, b; repeat (first [assumption | solve [lia] | split]).
Qed.
Lemma zero_metric_missing_row__candidate_minimum :
  forall rows n,
    Zlength rows < n ->
    TreeMetric n (TreeCell rows) ->
    forall a b, 0 <= a < n -> 0 <= b < n -> TreeCell rows a b = 0.
Proof.
  intros rows n Hlen [Hsym [_ [Htriangle _]]] a b Ha Hb.
  pose proof (Zlength_nonneg rows) as Hnonneg.
  assert (Hi : 0 <= Zlength rows < n) by lia.
  assert (Hout : Znth (Zlength rows) rows [] = []).
  { unfold Znth; apply nth_overflow; rewrite Zlength_correct; lia. }
  assert (Hz : forall u, TreeCell rows (Zlength rows) u = 0).
  { intros u; unfold TreeCell; rewrite Hout; unfold Znth; destruct (Z.to_nat u); reflexivity. }
  specialize (Htriangle a (Zlength rows) b Ha Hi Hb).
  destruct (Hsym a (Zlength rows) Ha Hi) as [_ Hreverse].
  destruct (Hsym a b Ha Hb) as [Hbounds _].
  rewrite Hreverse, !Hz in Htriangle; lia.
Qed.
Lemma zero_metric_core_lower__candidate_minimum :
  forall rows n x y diam best a b z,
    Zlength rows < n ->
    TreeMetric n (TreeCell rows) ->
    0 <= x < n -> 0 <= y < n ->
    0 <= a < n -> 0 <= b < n ->
    diam = TreeCell rows x y -> best <= diam ->
    TreeEccentricityProgress (TreeCell rows) a b n z ->
    best <= z.
Proof.
  intros rows n x y diam best a b z Hlen Hmetric Hx Hy Ha Hb Hdiam Hbest Hmax.
  assert (diam = 0) by (rewrite Hdiam; apply (zero_metric_missing_row__candidate_minimum rows n); assumption).
  unfold TreeEccentricityProgress, max_value_of_subset, max_object_of_subset in Hmax.
  destruct Hmax as (p & [Hp Hupper] & Heq).
  specialize (Hupper 0 (or_introl eq_refl)).
  simpl in Hupper, Heq; lia.
Qed.
Lemma tree_cell_le_symbolic_read__eccentricity_scan :
  forall rows r c (fallback : list Z),
    0 <= r -> 0 <= c -> 0 <= Znth c (Znth r rows fallback) 0 ->
    TreeCell rows r c <= Znth c (Znth r rows fallback) 0.
Proof.
  intros rows r c fallback Hr Hc Hread.
  unfold TreeCell.
  destruct (Z_lt_ge_dec r (Zlength rows)) as [Hin | Hout].
  - rewrite (Znth_indep rows r [] fallback) by lia. lia.
  - assert (Hnil : Znth r rows [] = []).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hout. lia. }
    rewrite Hnil. unfold Znth at 1. destruct (Z.to_nat c); exact Hread.
Qed.
Lemma tree_chain_reads__eccentricity_scan :
  forall rows n x a b y d (fallback : list Z),
    TreeMetric n (TreeCell rows) ->
    0 <= x < n -> 0 <= a < n -> 0 <= b < n -> 0 <= y < n ->
    (forall r c, 0 <= r < n -> 0 <= c < n ->
      0 <= Znth c (Znth r rows fallback) 0) ->
    d = TreeCell rows x y ->
    Znth a (Znth x rows fallback) 0 + Znth b (Znth a rows fallback) 0 +
      Znth y (Znth b rows fallback) 0 = d ->
    Znth b (Znth a rows fallback) 0 = TreeCell rows a b /\
    TreeCell rows x a + TreeCell rows a b + TreeCell rows b y = d.
Proof.
  intros rows n x a b y d fallback Hmetric Hx Ha Hb Hy Hread Hd Hsum.
  destruct Hmetric as (_ & _ & Htri & _).
  pose proof (Htri x a y Hx Ha Hy).
  pose proof (Htri a b y Ha Hb Hy).
  pose proof (tree_cell_le_symbolic_read__eccentricity_scan
      rows x a fallback ltac:(lia) ltac:(lia) (Hread x a Hx Ha)).
  pose proof (tree_cell_le_symbolic_read__eccentricity_scan
      rows a b fallback ltac:(lia) ltac:(lia) (Hread a b Ha Hb)).
  pose proof (tree_cell_le_symbolic_read__eccentricity_scan
      rows b y fallback ltac:(lia) ltac:(lia) (Hread b y Hb Hy)).
  split; lia.
Qed.
Lemma eccentricity_prefix_max__eccentricity_scan :
  forall dist a b node current,
    0 <= node ->
    TreeEccentricityProgress dist a b node current ->
    TreeEccentricityProgress dist a b (node + 1)
      (Z.max current (DistanceToTreePath dist node a b)).
Proof.
  intros dist a b node current Hnode Hold.
  unfold TreeEccentricityProgress, max_value_of_subset, max_object_of_subset in *.
  destruct Hold as (old & [Hmember Hupper] & Heq).
  cbn in Hupper, Heq. subst old.
  assert (Hstep : forall z, z = 0 \/
      (exists w, 0 <= w < node + 1 /\ z = DistanceToTreePath dist w a b) ->
      z <= Z.max current (DistanceToTreePath dist node a b)).
  { intros z [Hz | (w & Hw & Hz)].
    - apply Z.le_trans with current; [apply Hupper; now left | apply Z.le_max_l].
    - destruct (Z.eq_dec w node) as [-> | Hneq].
      + rewrite Hz. apply Z.le_max_r.
      + apply Z.le_trans with current; [apply Hupper; right; exists w; split; [lia | exact Hz] | apply Z.le_max_l]. }
  destruct (Z_le_gt_dec current (DistanceToTreePath dist node a b)).
  - rewrite Z.max_r by lia.
    eexists; split; [split | reflexivity].
    + right. exists node. split; [lia | reflexivity].
    + intros z Hz. specialize (Hstep z Hz). now rewrite Z.max_r in Hstep by lia.
  - rewrite Z.max_l by lia.
    exists current; split; [split | reflexivity].
    + change (current = 0 \/ exists w, 0 <= w < node /\ current = DistanceToTreePath dist w a b) in Hmember.
      change (current = 0 \/ exists w, 0 <= w < node + 1 /\ current = DistanceToTreePath dist w a b).
      destruct Hmember as [-> | (w & Hw & Hz)]; [now left | right; exists w; split; [lia | exact Hz]].
    + intros z Hz. specialize (Hstep z Hz). now rewrite Z.max_l in Hstep by lia.
Qed.
Lemma floyd_empty_prefix__floyd_control :
  forall rows d inside n k,
    (forall u v, 0 <= u < n -> 0 <= v < n ->
      TreeCell rows u v = RestrictedTreeDistance d inside k u v) ->
    TreeDistanceProgress rows d inside n k 0 0.
Proof.
  intros rows d inside n k H u v Hu Hv.
  destruct (excluded_middle_informative (u < 0 \/ u = 0 /\ v < 0))
    as [Hprefix | Hprefix]; [lia | now apply H].
Qed.
Lemma floyd_next_row__floyd_control :
  forall rows d inside n k row col,
    col = n ->
    TreeDistanceProgress rows d inside n k row col ->
    TreeDistanceProgress rows d inside n k (row + 1) 0.
Proof.
  intros rows d inside n k row col -> H u v Hu Hv.
  specialize (H u v Hu Hv).
  destruct (excluded_middle_informative
    (u < row \/ u = row /\ v < n)) as [Hold | Hold];
  destruct (excluded_middle_informative
    (u < row + 1 \/ u = row + 1 /\ v < 0)) as [Hnew | Hnew];
  first [exact H | exfalso; lia].
Qed.
Lemma floyd_next_layer__floyd_control :
  forall rows d inside n k row,
    row = n ->
    TreeDistanceProgress rows d inside n k row 0 ->
    TreeDistanceProgress rows d inside n (k + 1) 0 0.
Proof.
  intros rows d inside n k row -> H.
  apply floyd_empty_prefix__floyd_control.
  intros u v Hu Hv.
  specialize (H u v Hu Hv).
  destruct (excluded_middle_informative (u < n \/ u = n /\ v < 0))
    as [Hprefix | Hprefix]; [exact H | exfalso; apply Hprefix; lia].
Qed.
Lemma floyd_finished__floyd_control :
  forall rows edges d inside n k,
    k = n -> TreeEdgeTable n edges d inside -> TreeMetric n d ->
    TreeDistanceProgress rows d inside n k 0 0 ->
    TreeEdgeTable n edges (TreeCell rows) inside /\ TreeMetric n (TreeCell rows).
Proof.
  intros rows edges d inside n k -> Htable Hmetric Hprogress.
  apply (tree_table_metric_transfer n edges d (TreeCell rows) inside);
    [| exact Htable | exact Hmetric].
  intros u v Hu Hv.
  specialize (Hprogress u v Hu Hv).
  destruct (excluded_middle_informative (u < 0 \/ u = 0 /\ v < 0))
    as [Hprefix | Hprefix]; [lia |].
  destruct Htable as [_ [Hvalid _]].
  unfold RestrictedTreeDistance in Hprogress.
  destruct (excluded_middle_informative (forall w, inside u v w -> w < n))
    as [Hall | Hall]; [exact Hprogress |].
  exfalso. apply Hall. intros w Hw.
  specialize (Hvalid u v w Hw). lia.
Qed.
