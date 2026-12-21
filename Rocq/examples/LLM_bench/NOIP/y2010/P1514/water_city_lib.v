From Stdlib Require Import ZArith List Relations ClassicalDescription.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Signature: water_to_city accepts a row-major height grid and disjoint workspaces.
   Preconditions: 1 <= rows,cols <= 500; heights lie in [1,max_height],
   max_height <= 1000000. All workspace cells are initially initialized.
   Output: minus the exact number of bottom cities unreachable from all top cities,
   or the minimum cardinality of a top-city set reaching every bottom city. *)

Definition CityNeighbor (rows cols vertex direction : Z) : Z :=
  if Z.eq_dec direction 0 then
    if Z_le_dec cols vertex then vertex - cols else -1
  else if Z.eq_dec direction 1 then
    if Z_lt_dec (vertex + cols) (rows * cols) then vertex + cols else -1
  else if Z.eq_dec direction 2 then
    if Z_lt_dec 0 (vertex mod cols) then vertex - 1 else -1
  else if Z_lt_dec (vertex mod cols + 1) cols then vertex + 1 else -1.

Definition CityDownhill (height : list Z) (rows cols u v : Z) : Prop :=
  0 <= u < rows * cols /\ 0 <= v < rows * cols /\
  ((v = u - cols) \/ (v = u + cols) \/
   (v = u - 1 /\ u mod cols > 0) \/
   (v = u + 1 /\ u mod cols + 1 < cols)) /\
  Znth v height 0 < Znth u height 0.

Definition CityWatered (height : list Z) (rows cols : Z)
    (factories : Z -> Prop) (v : Z) : Prop :=
  exists s, 0 <= s < cols /\ factories s /\
    clos_refl_trans Z (CityDownhill height rows cols) s v.

Definition CityFactoryCount (cols : Z) (factories : Z -> Prop) : Z :=
  ListLib.sum (map (fun s => if excluded_middle_informative (factories s)
                          then 1 else 0) (Zrange 0 cols)).

Definition CityMissing (height : list Z) (rows cols : Z)
    (factories : Z -> Prop) (upto : Z) : Z :=
  ListLib.sum (map (fun b =>
    if excluded_middle_informative
      (CityWatered height rows cols factories (rows * cols - cols + b))
    then 0 else 1) (Zrange 0 upto)).

Definition CityFeasible (height : list Z) (rows cols : Z)
    (factories : Z -> Prop) : Prop :=
  forall b, 0 <= b < cols ->
    CityWatered height rows cols factories (rows * cols - cols + b).

Definition WaterCitySpec (height : list Z) (rows cols answer : Z) : Prop :=
  (0 < CityMissing height rows cols (fun _ => True) cols /\
   answer = - CityMissing height rows cols (fun _ => True) cols) \/
  (CityMissing height rows cols (fun _ => True) cols = 0 /\
   min_value_of_subset Z.le (CityFeasible height rows cols)
      (CityFactoryCount cols) answer).

Definition CityMaskRank (mask : list Z) : Z :=
  ListLib.sum (map (fun i => Znth i mask 0 * Z.pow 2 i)
                  (Zrange 0 (Zlength mask))).

Definition CitySeeded (mask seen queue : list Z) (cols upto tail : Z) : Prop :=
  NoDup (sublist 0 tail queue) /\
  (forall i, 0 <= i < tail -> 0 <= Znth i queue 0 < upto) /\
  (forall v, 0 <= v < Zlength seen ->
    (Znth v seen 0 = 0 \/ Znth v seen 0 = 1) /\
    (Znth v seen 0 = 1 <->
      0 <= v < upto /\ Znth v mask 0 <> 0)) /\
  (forall v, 0 <= v < Zlength seen ->
    (Znth v seen 0 = 1 <-> In v (sublist 0 tail queue))).

Definition CityFloodProgress (height mask seen queue : list Z)
    (rows cols done tail active direction : Z) : Prop :=
  NoDup (sublist 0 tail queue) /\
  (forall i, 0 <= i < tail ->
    0 <= Znth i queue 0 < rows * cols /\
    CityWatered height rows cols (fun s => Znth s mask 0 <> 0)
      (Znth i queue 0)) /\
  (forall v, 0 <= v < rows * cols ->
    (Znth v seen 0 = 0 \/ Znth v seen 0 = 1) /\
    (Znth v seen 0 = 1 <-> In v (sublist 0 tail queue))) /\
  (forall s, 0 <= s < cols -> Znth s mask 0 <> 0 -> Znth s seen 0 = 1) /\
  (forall i v, 0 <= i < done ->
    CityDownhill height rows cols (Znth i queue 0) v -> Znth v seen 0 = 1) /\
  (active = -1 \/
    (0 <= active < rows * cols /\ In active (sublist 0 tail queue) /\
     forall d, 0 <= d < direction ->
       CityDownhill height rows cols active (CityNeighbor rows cols active d) ->
       Znth (CityNeighbor rows cols active d) seen 0 = 1)).

Definition CityCellBounds (height : list Z) (rows cols vertex low high : Z) : Prop :=
  0 <= low <= cols /\ 0 <= high <= cols /\
  forall b, 0 <= b < cols ->
    clos_refl_trans Z (CityDownhill height rows cols) vertex
      (rows * cols - cols + b) -> low <= b < high.

(* Reusable table contracts: certification over a height sublevel or the full grid.
   These preserve the one-way enclosure meaning of CityCellBounds. *)
Definition CityBoundsBelow (height left right : list Z)
    (rows cols ceiling : Z) : Prop :=
  forall v, 0 <= v < rows * cols -> Znth v height 0 < ceiling ->
    CityCellBounds height rows cols v (Znth v left 0) (Znth v right 0).

Definition CityBoundsTable (height left right : list Z) (rows cols : Z) : Prop :=
  forall v, 0 <= v < rows * cols ->
    CityCellBounds height rows cols v (Znth v left 0) (Znth v right 0).

Definition CityBoundsPartial (height : list Z)
    (rows cols vertex direction low high : Z) : Prop :=
  0 <= low <= cols /\ 0 <= high <= cols /\
  (vertex >= rows * cols - cols -> low <= vertex mod cols < high) /\
  (forall d b, 0 <= d < direction -> 0 <= b < cols ->
    CityDownhill height rows cols vertex (CityNeighbor rows cols vertex d) ->
    clos_refl_trans Z (CityDownhill height rows cols)
      (CityNeighbor rows cols vertex d) (rows * cols - cols + b) ->
    low <= b < high).

Definition CityBuckets (height heads previous : list Z)
    (cells max_height upto : Z) : Prop :=
  (forall h, 0 <= h <= max_height ->
    (-1 <= Znth h heads 0 < upto) /\
    (Znth h heads 0 = -1 \/ Znth (Znth h heads 0) height 0 = h) /\
    (forall v, 0 <= v < upto -> Znth v height 0 = h -> v <= Znth h heads 0)) /\
  (forall v, 0 <= v < upto ->
    -1 <= Znth v previous 0 < v /\
    (Znth v previous 0 = -1 \/
      Znth (Znth v previous 0) height 0 = Znth v height 0) /\
    (forall u, 0 <= u < v -> Znth u height 0 = Znth v height 0 ->
      u <= Znth v previous 0)).

Definition CityIntervalFeasible (left right : list Z) (cols upto : Z)
    (factories : Z -> Prop) : Prop :=
  forall b, 0 <= b < upto -> exists s, 0 <= s < cols /\ factories s /\
    Znth s left 0 <= b < Znth s right 0.

Definition CityGreedyFrontier (left right mask : list Z)
    (cols covered factories : Z) : Prop :=
  CityIntervalFeasible left right cols covered (fun s => Znth s mask 0 = 1) /\
  ListLib.sum mask = factories /\ Forall (fun x => x = 0 \/ x = 1) mask /\
  (forall s, 0 <= s < cols -> Znth s mask 0 = 1 -> Znth s right 0 <= covered) /\
  (forall (chosen : Z -> Prop),
    CityIntervalFeasible left right cols covered chosen ->
    factories <= CityFactoryCount cols chosen) /\
  (forall (chosen : Z -> Prop) upto,
    0 <= upto <= cols -> CityFactoryCount cols chosen <= factories ->
    CityIntervalFeasible left right cols upto chosen -> upto <= covered).

Definition CityEnumerationBest (height mask : list Z) (rows cols best : Z) : Prop :=
  Zlength mask = cols /\ Forall (fun x => x = 0 \/ x = 1) mask /\
  (exists factories, CityFeasible height rows cols factories /\
    CityFactoryCount cols factories = best) /\
  forall other, Zlength other = cols -> Forall (fun x => x = 0 \/ x = 1) other ->
    CityMaskRank other < CityMaskRank mask ->
    CityFeasible height rows cols (fun s => Znth s other 0 = 1) ->
    best <= ListLib.sum other.

(* Representation bridges decode the initialized integer mask into a set. *)
Definition CityAllMissing (height : list Z) (rows cols : Z) : Z :=
  CityMissing height rows cols (fun _ => True) cols.

Definition CityMaskFeasible (height mask : list Z) (rows cols : Z) : Prop :=
  CityFeasible height rows cols (fun s => Znth s mask 0 = 1).

Definition CityFloodResult (height mask seen : list Z)
    (rows cols upto missing : Z) : Prop :=
  (forall v, 0 <= v < rows * cols ->
    (Znth v seen 0 = 0 \/ Znth v seen 0 = 1) /\
    (Znth v seen 0 = 1 <->
      CityWatered height rows cols (fun s => Znth s mask 0 <> 0) v)) /\
  missing = CityMissing height rows cols (fun s => Znth s mask 0 <> 0) upto.

Definition CityIntervalSolution (left right mask : list Z) (cols cost : Z) : Prop :=
  Forall (fun x => x = 0 \/ x = 1) mask /\ ListLib.sum mask = cost /\
  CityIntervalFeasible left right cols cols (fun s => Znth s mask 0 = 1) /\
  min_value_of_subset Z.le (CityIntervalFeasible left right cols cols)
    (CityFactoryCount cols) cost.

Definition CityIntervalAvailable (left right : list Z) (cols : Z) : Prop :=
  CityIntervalFeasible left right cols cols (fun _ => True).

Definition CityMinimum (height : list Z) (rows cols best : Z) : Prop :=
  min_value_of_subset Z.le (CityFeasible height rows cols)
    (CityFactoryCount cols) best.

Definition CityMaskLimit (cols : Z) : Z := Z.pow 2 cols.

From Stdlib Require Import Lia.
From Stdlib Require Import micromega.Psatz.
From Stdlib Require Import Lia Psatz.
Lemma city_sum_map_fold__greedy_frontier : forall (xs : list Z) f,
  ListLib.sum (map f xs) = fold_right (fun x acc => f x + acc) 0 xs.
Proof. intros xs f; induction xs; simpl; congruence. Qed.
Lemma city_count_range__greedy_frontier : forall c P,
 CityFactoryCount c P = Sum.sum (fun i => 0 <= i < c)
   (fun i => if excluded_middle_informative (P i) then 1 else 0).
Proof.
 intros. unfold CityFactoryCount. rewrite city_sum_map_fold__greedy_frontier.
 symmetry. apply sum_range_unfold.
Qed.
Lemma city_count_list_nonneg__greedy_frontier : forall xs (P : Z -> Prop),
 0 <= ListLib.sum (map (fun s => if excluded_middle_informative (P s) then 1 else 0) xs).
Proof.
 intros xs P; induction xs; simpl; [lia|].
 destruct (excluded_middle_informative (P a)); lia.
Qed.
Lemma city_count_list_member__greedy_frontier : forall xs (P : Z -> Prop) t,
 In t xs -> P t ->
 1 <= ListLib.sum (map (fun s => if excluded_middle_informative (P s) then 1 else 0) xs).
Proof.
 intros xs P; induction xs as [|a xs IH]; intros t Hin HP; simpl in *; [contradiction|].
 pose proof (city_count_list_nonneg__greedy_frontier xs P).
 destruct Hin as [<-|Hin]; destruct (excluded_middle_informative (P a));
 try contradiction; try lia. specialize (IH t Hin HP). lia.
Qed.
Lemma city_count_remove_list__greedy_frontier : forall xs (P : Z -> Prop) t,
 NoDup xs -> In t xs -> P t ->
 ListLib.sum (map (fun s => if excluded_middle_informative (P s /\ s <> t) then 1 else 0) xs) =
 ListLib.sum (map (fun s => if excluded_middle_informative (P s) then 1 else 0) xs) - 1.
Proof.
 intros xs P; induction xs as [|a xs IH]; intros t Hnd Hin HP; [contradiction|].
 inversion Hnd as [|? ? Hnot Htail]; subst. simpl in *.
 destruct Hin as [Heq|Hin].
 - subst a. destruct (excluded_middle_informative (P t /\ t <> t)); [tauto|].
   destruct (excluded_middle_informative (P t)); [|contradiction].
   assert (He : map (fun s => if excluded_middle_informative (P s /\ s <> t) then 1 else 0) xs =
     map (fun s => if excluded_middle_informative (P s) then 1 else 0) xs).
   { apply map_ext_in. intros s Hs.
     destruct (excluded_middle_informative (P s /\ s <> t)) as [Hy|Hn];
     destruct (excluded_middle_informative (P s)) as [Hp|Hnp]; try tauto.
     exfalso. apply Hn. split; auto. intro Heq; subst s. exact (Hnot Hs). }
   rewrite He. lia.
 - assert (a <> t) by (intro; subst; contradiction).
   specialize (IH t Htail Hin HP).
   destruct (excluded_middle_informative (P a /\ a <> t));
   destruct (excluded_middle_informative (P a)); try tauto; lia.
Qed.
Lemma city_forall_index__greedy_frontier : forall (P : Z -> Prop) xs,
 Forall P xs <-> (forall i, 0 <= i < Zlength xs -> P (Znth i xs 0)).
Proof.
 intros P xs. rewrite Forall_forall. split.
 - intros H i Hi. apply H. unfold Znth. apply nth_In.
   rewrite Zlength_correct in Hi. lia.
 - intros H x Hx. apply In_nth with (d:=0) in Hx.
   destruct Hx as [n [Hn <-]]. specialize (H (Z.of_nat n)).
   unfold Znth in H. rewrite Nat2Z.id in H. apply H.
   rewrite Zlength_correct. lia.
Qed.
Lemma city_count_mask__greedy_frontier : forall c m,
 Zlength m = c -> Forall (fun x => x=0 \/ x=1) m ->
 CityFactoryCount c (fun s => Znth s m 0 = 1) = ListLib.sum m.
Proof.
 intros c m Hlen Hb. rewrite city_count_range__greedy_frontier, list_sum_as_Z_range_sum, Hlen.
 apply sum_Z_range_ext. intros i Hi.
 pose proof (proj1 (city_forall_index__greedy_frontier (fun x => x=0 \/ x=1) m) Hb i ltac:(lia)) as Hbit.
 destruct Hbit as [Hz|Ho]; rewrite ?Hz, ?Ho;
 destruct (excluded_middle_informative _); simpl; congruence.
Qed.
Lemma city_factory_count_finite__greedy_frontier : forall c P,
 0 <= CityFactoryCount c P /\
 (forall t, 0 <= t < c -> P t -> 1 <= CityFactoryCount c P) /\
 (forall t, 0 <= t < c -> P t ->
  CityFactoryCount c (fun s => P s /\ s <> t) = CityFactoryCount c P - 1).
Proof.
 intros. unfold CityFactoryCount. split.
 - apply city_count_list_nonneg__greedy_frontier.
 - split; intros t Ht HP.
   + eapply city_count_list_member__greedy_frontier; [apply In_Zrange; exact Ht|exact HP].
   + apply city_count_remove_list__greedy_frontier; auto using NoDup_Zrange.
     apply In_Zrange; exact Ht.
Qed.
Lemma city_sum_replace__greedy_frontier : forall m i v,
 0 <= i < Zlength m ->
 ListLib.sum (replace_Znth i v m) = ListLib.sum m - Znth i m 0 + v.
Proof.
 induction m as [|a m IH]; intros i v Hi; rewrite ?Zlength_nil, ?Zlength_cons in Hi; [lia|].
 destruct (Z.eq_dec i 0) as [->|Hne].
 - change (v + ListLib.sum m = a + ListLib.sum m - a + v). lia.
 - rewrite replace_Znth_cons, Znth_cons by lia. simpl.
   rewrite IH by lia. lia.
Qed.
Lemma city_greedy_init__greedy_frontier : forall l r m c,
 Zlength m = c -> (forall s, 0 <= s < c -> Znth s m 0 = 0) ->
 CityGreedyFrontier l r m c 0 0.
Proof.
 intros l r m c Hlen Hz.
 assert (Hb : Forall (fun x => x=0 \/ x=1) m).
 { apply city_forall_index__greedy_frontier. intros i Hi. left. apply Hz. lia. }
 assert (Hs : ListLib.sum m = 0).
 { rewrite list_sum_as_Z_range_sum. apply sum_Z_range_eq_zero. intros i Hi. apply Hz. lia. }
 unfold CityGreedyFrontier. split.
 - intros b Hb0. lia.
 - split; [exact Hs|]. split; [exact Hb|]. split.
   + intros s Hs0 Hsel. rewrite Hz in Hsel by exact Hs0. lia.
   + split.
     * intros P HP. apply city_factory_count_finite__greedy_frontier.
     * intros P u Hu Hcount Hfeas.
       destruct (Z_le_gt_dec u 0); auto.
       destruct (Hfeas 0 ltac:(lia)) as [s [Hsc [HP Hsr]]].
       pose proof (proj1 (proj2 (city_factory_count_finite__greedy_frontier c P)) s Hsc HP). lia.
Qed.
Lemma city_scan_progress__greedy_frontier : forall l r c covered best,
 0 <= covered < c -> CityIntervalAvailable l r c ->
 (forall s, 0 <= s < c -> Znth s l 0 <= covered -> Znth s r 0 <= best) ->
 covered < best.
Proof.
 intros l r c covered best Hc Ha Hmax.
 destruct (Ha covered Hc) as [s [Hs [_ Hlr]]].
 specialize (Hmax s Hs ltac:(lia)). lia.
Qed.
Lemma city_greedy_step__greedy_frontier : forall l r m c covered factories best t,
 Zlength m = c -> 0 <= covered < c -> covered <= best <= c ->
 0 <= t < c -> CityIntervalAvailable l r c ->
 (forall s, 0 <= s < c -> Znth s l 0 <= covered -> Znth s r 0 <= best) ->
 (covered < best -> Znth t l 0 <= covered /\ Znth t r 0 = best) ->
 CityGreedyFrontier l r m c covered factories ->
 CityGreedyFrontier l r (replace_Znth t 1 m) c best (factories+1).
Proof.
 intros l r m c covered factories best t Hlen Hcov Hbest Ht Hav Hmax Hreal HF.
 pose proof (city_scan_progress__greedy_frontier l r c covered best Hcov Hav Hmax) as Hprog.
 destruct (Hreal Hprog) as [Htl Htr].
 destruct HF as [Hfeas [Hsum [Hbin [Hends [Hlower Hdom]]]]].
 assert (Hfresh : Znth t m 0 = 0).
 { pose proof (proj1 (city_forall_index__greedy_frontier _ _) Hbin t ltac:(lia)) as Hbit.
   destruct Hbit; auto. specialize (Hends t Ht H). lia. }
 assert (Hnew : Znth t (replace_Znth t 1 m) 0 = 1).
 { apply Znth_replace_Znth_Same. lia. }
 assert (Hkeep : forall s, 0 <= s < c -> s <> t ->
   Znth s (replace_Znth t 1 m) 0 = Znth s m 0).
 { intros s Hs Hne. apply Znth_replace_Znth_Diff; lia. }
 unfold CityGreedyFrontier. split.
 - intros b Hb. destruct (Z_lt_dec b covered) as [Hbc|Hbc].
   + destruct (Hfeas b ltac:(lia)) as [s [Hs [Hsel Hlr]]].
     exists s. repeat split; try tauto.
     destruct (Z.eq_dec s t) as [->|Hne]; [exact Hnew|rewrite Hkeep; auto].
   + exists t. repeat split; try lia; auto.
 - split.
   + rewrite city_sum_replace__greedy_frontier by lia. rewrite Hsum, Hfresh. lia.
   + split.
     * apply city_forall_index__greedy_frontier. rewrite Zlength_replace_Znth, Hlen.
       intros s Hs. destruct (Z.eq_dec s t) as [->|Hne].
       -- right; exact Hnew.
       -- rewrite Hkeep by auto. apply (proj1 (city_forall_index__greedy_frontier _ _) Hbin); lia.
     * split.
       -- intros s Hs Hsel. destruct (Z.eq_dec s t) as [->|Hne]; [lia|].
          rewrite Hkeep in Hsel by auto. specialize (Hends s Hs Hsel). lia.
       -- split.
          ++ intros P HP. destruct (Z_le_gt_dec (CityFactoryCount c P) factories) as [Hcnt|Hcnt]; [|lia].
             specialize (Hdom P best ltac:(lia) Hcnt HP). lia.
          ++ intros P u Hu Hcnt HP. destruct (Z_le_gt_dec u best); auto.
             destruct (HP best ltac:(lia)) as [s [Hs [Hsel Hlr]]].
             assert (Hleft : covered < Znth s l 0).
             { destruct (Z_le_gt_dec (Znth s l 0) covered) as [Hle|Hgt]; [|lia].
               specialize (Hmax s Hs Hle). lia. }
             assert (Hremove : CityIntervalFeasible l r c (covered+1) (fun x => P x /\ x <> s)).
             { intros b Hb. destruct (HP b ltac:(lia)) as [x [Hx [Hpx Hxlr]]].
               exists x. repeat split; try tauto. intro; subst x. lia. }
             pose proof (proj2 (proj2 (city_factory_count_finite__greedy_frontier c P)) s Hs Hsel) as Hrem.
             specialize (Hdom (fun x => P x /\ x <> s) (covered+1) ltac:(lia) ltac:(lia) Hremove). lia.
Qed.
Lemma city_greedy_finish__greedy_frontier : forall l r m c f,
 Zlength m = c -> CityGreedyFrontier l r m c c f ->
 CityIntervalSolution l r m c f.
Proof.
 intros l r m c f Hlen [Hfeas [Hsum [Hbin [Hend [Hlower Hdom]]]]].
 unfold CityIntervalSolution. split; [exact Hbin|]. split; [exact Hsum|]. split; [exact Hfeas|].
 unfold min_value_of_subset, min_object_of_subset.
 exists (fun s => Znth s m 0 = 1).
 assert (Hcount : CityFactoryCount c (fun s => Znth s m 0 = 1) = f).
 { rewrite city_count_mask__greedy_frontier by auto. exact Hsum. }
 split; [split; [exact Hfeas|intros P HP; rewrite Hcount; apply Hlower; exact HP]|exact Hcount].
Qed.
Lemma city_greedy_positive__greedy_frontier : forall l r m c covered f,
 0 < c -> c <= covered -> Zlength m = c ->
 CityGreedyFrontier l r m c covered f -> 1 <= f.
Proof.
 intros l r m c covered f Hc Hcov Hlen [Hfeas [Hsum [Hbin Hrest]]].
 destruct (Hfeas 0 ltac:(lia)) as [s [Hs [Hsel Hlr]]].
 pose proof (proj1 (proj2 (city_factory_count_finite__greedy_frontier c (fun s => Znth s m 0 = 1))) s Hs Hsel).
 rewrite city_count_mask__greedy_frontier in H by auto. lia.
Qed.
Lemma city_prefix_sum_succ__selection_count : forall (xs : list Z) k,
  0 <= k < Zlength xs ->
  ListLib.sum (sublist 0 (k + 1) xs) =
  ListLib.sum (sublist 0 k xs) + Znth k xs 0.
Proof.
  intros xs k Hk.
  rewrite (sublist_split 0 (k + 1) k xs) by lia.
  rewrite (sublist_single 0 k xs Hk), sum_app.
  unfold ListLib.sum at 2. simpl. lia.
Qed.
Lemma city_prefix_member__flood_seed : forall (q : list Z) t i,
  0 <= t <= Zlength q -> 0 <= i < t ->
  In (Znth i q 0) (sublist 0 t q).
Proof.
  intros q t i Ht Hi.
  rewrite <- (Znth_sublist0 0 i t q) by lia.
  unfold Znth. apply nth_In.
  pose proof (Zlength_sublist0 t q ltac:(lia)) as Hlen.
  rewrite Zlength_correct in Hlen. lia.
Qed.
Lemma city_nodup_snoc__flood_seed : forall (l : list Z) x,
  NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros l x H. induction H; intros Hfresh; simpl.
  - constructor; [simpl; tauto | constructor].
  - constructor.
    + intro Hin. apply in_app_iff in Hin. simpl in Hin. destruct Hin as [Hin | [Heq | Hfalse]].
      * contradiction.
      * subst. apply Hfresh. left. reflexivity.
      * contradiction.
    + apply IHNoDup. intro Hin. apply Hfresh. right. exact Hin.
Qed.
Lemma city_seeded_append__flood_seed : forall mask seen queue cols source tail,
  0 <= tail <= source -> 0 <= source < cols ->
  source < Zlength seen -> tail < Zlength queue ->
  Znth source mask 0 <> 0 ->
  CitySeeded mask seen queue cols source tail ->
  CitySeeded mask (replace_Znth source 1 seen)
    (replace_Znth tail source queue) cols (source + 1) (tail + 1).
Proof.
  intros mask seen queue cols source tail Hts Hsrc Hs Hq Hmask
    [Hnd [Hqueue [Hseen Hmem]]].
  assert (Hprefix : sublist 0 tail (replace_Znth tail source queue) = sublist 0 tail queue).
  { apply (proj2 (list_eq_ext _ _ 0)). split.
    - rewrite !Zlength_sublist0; rewrite ?Zlength_replace_Znth; lia.
    - intros i Hi. rewrite Zlength_sublist0 in Hi by (rewrite Zlength_replace_Znth; lia).
      rewrite !Znth_sublist0 by lia.
      apply Znth_replace_Znth_Diff; lia. }
  assert (Happend : sublist 0 (tail + 1) (replace_Znth tail source queue) =
      sublist 0 tail queue ++ [source]).
  { rewrite (sublist_split 0 (tail+1) tail) by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Hprefix. rewrite (sublist_single 0) by (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hfresh : ~ In source (sublist 0 tail queue)).
  { intro Hin. apply (proj2 (Hmem source ltac:(lia))) in Hin.
    apply (proj1 (proj2 (Hseen source ltac:(lia)))) in Hin. lia. }
  unfold CitySeeded. rewrite Happend. rewrite Zlength_replace_Znth.
  split.
  - apply city_nodup_snoc__flood_seed; assumption.
  - split.
    + intros i Hi. destruct (Z.eq_dec i tail) as [-> | Hne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. specialize (Hqueue i ltac:(lia)). lia.
    + split.
      * intros v Hv. destruct (Z.eq_dec v source) as [-> | Hne].
        -- rewrite Znth_replace_Znth_Same by lia. split; [auto | split; intros; [split; auto; lia | reflexivity]].
        -- rewrite Znth_replace_Znth_Diff by lia.
           destruct (Hseen v Hv) as [Hb Heq]. split; [exact Hb |].
           rewrite Heq. split; intros [Hv' Hm]; split; auto; lia.
      * intros v Hv. rewrite in_app_iff. simpl.
        destruct (Z.eq_dec v source) as [-> | Hne].
        -- rewrite Znth_replace_Znth_Same by lia. tauto.
        -- rewrite Znth_replace_Znth_Diff by lia. rewrite (Hmem v Hv). intuition congruence.
Qed.
Lemma city_prefix_member__flood_control (q : list Z) (tail i : Z) :
  0 <= i < tail -> tail <= Zlength q ->
  In (Znth i q 0) (sublist 0 tail q).
Proof.
  intros Hi Htail.
  rewrite <- (Znth_sublist0 0 i tail q Hi).
  apply Znth_In_Zlength.
  rewrite Zlength_sublist by lia. lia.
Qed.
Lemma city_range_length__flood_control (n : nat) (lo : Z) :
  length (Zrange_aux lo n) = n.
Proof.
  revert lo. induction n; intros; simpl; auto.
Qed.
Lemma city_queue_capacity__flood_control (q seen : list Z)
    (tail cells v : Z) :
  0 <= tail <= cells -> cells = Zlength q ->
  NoDup (sublist 0 tail q) ->
  (forall i, 0 <= i < tail -> 0 <= Znth i q 0 < cells) ->
  (forall x, 0 <= x < cells ->
    (Znth x seen 0 = 1 <-> In x (sublist 0 tail q))) ->
  0 <= v < cells -> Znth v seen 0 = 0 -> tail < cells.
Proof.
  intros Htail Hlen Hnd Hb Hmem Hv Hzero.
  assert (Habs : ~ In v (sublist 0 tail q)).
  { intro Hin. apply (proj2 (Hmem v Hv)) in Hin. lia. }
  assert (Hnd' : NoDup (v :: sublist 0 tail q)).
  { constructor; assumption. }
  assert (Hincl : incl (v :: sublist 0 tail q) (Zrange 0 cells)).
  { intros x Hx. apply In_Zrange.
    destruct Hx as [Hx | Hx].
    - subst x. exact Hv.
    - apply In_nth with (d := 0) in Hx.
      destruct Hx as [n [Hn Hx]].
      assert (HnZ : 0 <= Z.of_nat n < tail).
      { pose proof (Zlength_sublist 0 tail q ltac:(lia)) as Hl.
        rewrite Zlength_correct in Hl. lia. }
      specialize (Hb (Z.of_nat n) HnZ).
      assert (Heq : Znth (Z.of_nat n) (sublist 0 tail q) 0 = x).
      { unfold Znth. rewrite Nat2Z.id. exact Hx. }
      rewrite Znth_sublist0 in Heq by lia.
      rewrite Heq in Hb. exact Hb. }
  pose proof (NoDup_incl_length Hnd' Hincl) as Hsize.
  simpl in Hsize.
  unfold Zrange in Hsize.
  rewrite city_range_length__flood_control in Hsize.
  assert (Hprelen : Zlength (sublist 0 tail q) = tail).
  { rewrite Zlength_sublist by lia. lia. }
  rewrite Zlength_correct in Hprelen. lia.
Qed.
Lemma firstn_append_replace__flood_append : forall (l : list Z) n v,
  (n < length l)%nat ->
  firstn (S n) (replace_nth n l v) = firstn n l ++ [v].
Proof.
  induction l as [|a l IH]; intros [|n] v H; simpl in *; try lia.
  - reflexivity.
  - rewrite IH by lia. reflexivity.
Qed.
Lemma prefix_append_replace__flood_append : forall (q : list Z) t v,
  0 <= t < Zlength q ->
  sublist 0 (t+1) (replace_Znth t v q) = sublist 0 t q ++ [v].
Proof.
  intros q t v H. unfold sublist, replace_Znth. simpl.
  replace (Z.to_nat (t+1)) with (S (Z.to_nat t)) by lia.
  apply firstn_append_replace__flood_append.
  rewrite Zlength_correct in H. lia.
Qed.
Lemma neighbor_downhill__flood_append : forall h rows cols u d v,
  0 <= u < rows*cols -> 0 <= v < rows*cols ->
  0 <= d < 4 -> v = CityNeighbor rows cols u d ->
  Znth v h 0 < Znth u h 0 -> CityDownhill h rows cols u v.
Proof.
  intros h rows cols u d v Hu Hv Hd He Hh.
  unfold CityDownhill. repeat split; try tauto; try lia.
  unfold CityNeighbor in He.
  destruct (Z.eq_dec d 0); [destruct (Z_le_dec cols u)|
    destruct (Z.eq_dec d 1); [destruct (Z_lt_dec (u+cols) (rows*cols))|
    destruct (Z.eq_dec d 2); [destruct (Z_lt_dec 0 (u mod cols))|
    destruct (Z_lt_dec (u mod cols+1) cols)]]]; intuition lia.
Qed.
Lemma city_flood_append__flood_append : forall h mask seen q rows cols done tail active direction neighbor,
  1 <= rows -> 1 <= cols ->
  Zlength seen = rows*cols -> Zlength q = rows*cols ->
  0 <= done < tail -> tail < rows*cols ->
  0 <= active < rows*cols -> 0 <= neighbor < rows*cols ->
  0 <= direction < 4 -> active = Znth done q 0 ->
  neighbor = CityNeighbor rows cols active direction ->
  Znth neighbor h 0 < Znth active h 0 -> Znth neighbor seen 0 = 0 ->
  CityFloodProgress h mask seen q rows cols done tail active direction ->
  CityFloodProgress h mask (replace_Znth neighbor 1 seen)
    (replace_Znth tail neighbor q) rows cols done (tail+1) active (direction+1).
Proof.
  intros h mask seen q rows cols done tail active direction neighbor
    Hr Hc Hls Hlq Hd Ht Ha Hn Hdir Hactive Hneighbor Hheight Hzero Hprogress.
  destruct Hprogress as (Hnodup & Hq & Hseen & Hseed & Hclosed & Hact).
  assert (Hedge : CityDownhill h rows cols active neighbor).
  { eapply neighbor_downhill__flood_append; eauto. }
  assert (Hnewwater : CityWatered h rows cols (fun s => Znth s mask 0 <> 0) neighbor).
  { specialize (Hq done ltac:(lia)) as [_ Hwater]. rewrite <- Hactive in Hwater.
    destruct Hwater as (s & Hs & Hmask & Hpath).
    exists s. split; [exact Hs|]. split; [exact Hmask|].
    eapply rt_trans; [exact Hpath|apply rt_step; exact Hedge]. }
  assert (Hfresh : ~ In neighbor (sublist 0 tail q)).
  { intro Hin. apply (proj2 (proj2 (Hseen neighbor Hn))) in Hin. lia. }
  assert (Hprefix : sublist 0 (tail+1) (replace_Znth tail neighbor q) =
                     sublist 0 tail q ++ [neighbor]).
  { apply prefix_append_replace__flood_append. lia. }
  assert (Hkeep : forall v, 0 <= v < rows*cols -> Znth v seen 0 = 1 ->
          Znth v (replace_Znth neighbor 1 seen) 0 = 1).
  { intros v Hv Hvseen. destruct (Z.eq_dec neighbor v) as [Heq|Hneq].
    - subst v. apply Znth_replace_Znth_Same. lia.
    - rewrite Znth_replace_Znth_Diff; auto; lia. }
  unfold CityFloodProgress. rewrite Hprefix.
  split.
  - apply NoDup_app; [exact Hnodup|constructor; [simpl; tauto|constructor]|].
    intros v Hv Hin. simpl in Hin. destruct Hin as [Heq|[]]. subst v. tauto.
  - split.
    + intros i Hi. destruct (Z.eq_dec i tail) as [->|Hneq].
      * rewrite Znth_replace_Znth_Same by lia. auto.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hq. lia.
    + split.
      * intros v Hv. destruct (Z.eq_dec neighbor v) as [Heq|Hneq].
        -- subst v. rewrite Znth_replace_Znth_Same by lia.
           split; [auto|split; intro; [apply in_or_app; right; simpl; auto|reflexivity]].
        -- rewrite Znth_replace_Znth_Diff by lia.
           specialize (Hseen v Hv) as [Hbinary Hiff]. split; [exact Hbinary|].
           rewrite in_app_iff. simpl. intuition congruence.
      * split.
        -- intros s Hs Hmask. apply Hkeep; [nia|apply Hseed; assumption].
        -- split.
           ++ intros i v Hi Hedge'. rewrite Znth_replace_Znth_Diff in Hedge' by lia.
              apply Hkeep; [unfold CityDownhill in Hedge'; tauto|eapply Hclosed; eauto].
           ++ right. split; [exact Ha|]. split.
              ** apply in_or_app. left. destruct Hact as [Hbad|(_ & Hin & _)]; [lia|exact Hin].
              ** intros d Hdb Hedge'. destruct (Z.eq_dec d direction) as [->|Hneq].
                 --- rewrite <- Hneighbor. apply Znth_replace_Znth_Same. lia.
                 --- apply Hkeep.
                     { unfold CityDownhill in Hedge'; tauto. }
                     { destruct Hact as [Hbad|(_ & _ & Hdone)]; [lia|]. apply Hdone; [lia|exact Hedge']. }
Qed.
Lemma city_downhill_direction__flood_direction :
  forall height rows cols u v,
    0 < rows -> 0 < cols -> CityDownhill height rows cols u v ->
    exists d, 0 <= d < 4 /\ v = CityNeighbor rows cols u d.
Proof.
  intros height rows cols u v Hr Hc [Hu [Hv [Hedge Hheight]]].
  destruct Hedge as [Heq | [Heq | [[Heq Hleft] | [Heq Hright]]]].
  - exists 0. split; [lia |]. unfold CityNeighbor.
    destruct (Z.eq_dec 0 0); [|lia].
    destruct (Z_le_dec cols u); lia.
  - exists 1. split; [lia |]. unfold CityNeighbor.
    destruct (Z.eq_dec 1 0); [lia|].
    destruct (Z.eq_dec 1 1); [|lia].
    destruct (Z_lt_dec (u + cols) (rows * cols)); lia.
  - exists 2. split; [lia |]. unfold CityNeighbor.
    destruct (Z.eq_dec 2 0); [lia|].
    destruct (Z.eq_dec 2 1); [lia|].
    destruct (Z.eq_dec 2 2); [|lia].
    destruct (Z_lt_dec 0 (u mod cols)); lia.
  - exists 3. split; [lia |]. unfold CityNeighbor.
    destruct (Z.eq_dec 3 0); [lia|].
    destruct (Z.eq_dec 3 1); [lia|].
    destruct (Z.eq_dec 3 2); [lia|].
    destruct (Z_lt_dec (u mod cols + 1) cols); lia.
Qed.
Lemma city_queue_index__flood_result : forall (q : list Z) t v,
  0 <= t <= Zlength q -> In v (sublist 0 t q) ->
  exists i, 0 <= i < t /\ Znth i q 0 = v.
Proof.
  intros q t v Ht Hin.
  apply In_nth with (d := 0) in Hin.
  destruct Hin as [n [Hn Hval]].
  pose proof (Zlength_sublist0 t q Ht) as Hl.
  exists (Z.of_nat n). split.
  - rewrite Zlength_correct in Hl. lia.
  - rewrite <- (Znth_sublist0 0 (Z.of_nat n) t q) by
      (rewrite Zlength_correct in Hl; lia).
    unfold Znth. rewrite Nat2Z.id. exact Hval.
Qed.
Lemma city_flood_closed__flood_result : forall h mask seen q rows cols t,
  1 <= rows -> 1 <= cols -> 0 <= t <= Zlength q ->
  CityFloodProgress h mask seen q rows cols t t (-1) 0 ->
  CityFloodResult h mask seen rows cols 0 0.
Proof.
  intros h mask seen q rows cols t Hr Hc Ht
    [Hnd [Hqueue [Hseen [Hseed [Hclosed Hactive]]]]].
  assert (Hindex : forall v, In v (sublist 0 t q) ->
    exists i, 0 <= i < t /\ Znth i q 0 = v).
  { intros. eapply city_queue_index__flood_result; eauto. }
  assert (Htransport : forall x y,
    clos_refl_trans Z (CityDownhill h rows cols) x y ->
    0 <= x < rows * cols -> Znth x seen 0 = 1 ->
    0 <= y < rows * cols /\ Znth y seen 0 = 1).
  { intros x y Hp. induction Hp as [x y Hxy | x | x y z Hxy IHxy Hyz IHyz];
      intros Hxb Hxs.
    - destruct (Hindex x ((proj1 (proj2 (Hseen x Hxb))) Hxs))
        as [i [Hi Heq]].
      split.
      + unfold CityDownhill in Hxy. tauto.
      + eapply Hclosed; [exact Hi |]. rewrite Heq. exact Hxy.
    - auto.
    - destruct (IHxy Hxb Hxs) as [Hyb Hys]. exact (IHyz Hyb Hys).
  }
  split.
  - intros v Hv. destruct (Hseen v Hv) as [Hbin Hiff].
    split; [exact Hbin |]. split.
    + intro Hvs. destruct (Hindex v (proj1 Hiff Hvs)) as [i [Hi Heq]].
      specialize (Hqueue i Hi). rewrite Heq in Hqueue. tauto.
    + intros [s [Hs [Hsm Hp]]].
      apply (proj2 (Htransport s v Hp ltac:(nia) (Hseed s Hs Hsm))).
  - reflexivity.
Qed.
Lemma city_missing_succ__flood_result : forall h rows cols factories k,
  0 <= k ->
  CityMissing h rows cols factories (k + 1) =
  CityMissing h rows cols factories k +
    (if excluded_middle_informative
      (CityWatered h rows cols factories (rows * cols - cols + k)) then 0 else 1).
Proof.
  intros h rows cols factories k Hk.
  unfold CityMissing, Zrange.
  replace (k + 1 - 0) with (k + 1) by lia.
  replace (k - 0) with k by lia.
  replace (Z.to_nat (k + 1)) with (Z.to_nat k + 1)%nat by lia.
  rewrite Zrange_aux_app, map_app, ListLib.sum_app.
  rewrite Z2Nat.id by lia. simpl.
  replace (0 + k) with k by lia.
  destruct (excluded_middle_informative
    (CityWatered h rows cols factories (rows * cols - cols + k))); simpl; lia.
Qed.
Lemma city_buckets_push__bucket_build :
  forall height heads previous cells max_height vertex value,
  Zlength heads = max_height + 1 -> Zlength previous = cells ->
  0 <= vertex < cells -> 0 <= value <= max_height ->
  value = Znth vertex height 0 ->
  CityBuckets height heads previous cells max_height vertex ->
  CityBuckets height (replace_Znth value vertex heads)
    (replace_Znth vertex (Znth value heads 0) previous)
    cells max_height (vertex + 1).
Proof.
  intros height heads previous cells max_height vertex value Hheads Hprev
    Hvertex Hvalue Hheight [Hb Hp].
  unfold CityBuckets. split.
  - intros h Hh. destruct (Z.eq_dec h value) as [Heq|Hneq].
    + subst h. rewrite Znth_replace_Znth_Same by lia.
      split; [lia|]. split.
      * right. symmetry. exact Hheight.
      * intros v Hv Hvh. lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (Hb h Hh) as [Hbound [Htag Hmax]].
      split; [lia|]. split; [exact Htag|].
      intros v Hv Hvh. apply Hmax; [|exact Hvh].
      assert (v <> vertex) by (intro E; subst v; congruence). lia.
  - intros v Hv. destruct (Z.eq_dec v vertex) as [Heq|Hneq].
    + subst v. rewrite Znth_replace_Znth_Same by lia.
      destruct (Hb value Hvalue) as [Hbound [Htag Hmax]].
      split; [exact Hbound|]. split.
      * destruct Htag as [Htag|Htag]; [left; exact Htag|].
        right. congruence.
      * intros u Hu Huh. apply Hmax; [exact Hu|]. congruence.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hp. lia.
Qed.
Lemma city_partial_step__cell_widen :
  forall height rows cols vertex direction low high nlow nhigh low' high',
    CityBoundsPartial height rows cols vertex direction low high ->
    CityCellBounds height rows cols (CityNeighbor rows cols vertex direction) nlow nhigh ->
    0 <= low' <= cols -> 0 <= high' <= cols ->
    low' <= low -> low' <= nlow -> high <= high' -> nhigh <= high' ->
    CityBoundsPartial height rows cols vertex (direction + 1) low' high'.
Proof.
  intros height rows cols vertex direction low high nlow nhigh low' high'
    [Hlow [Hhigh [Hself Hdirs]]] [Hnlow [Hnhigh Hneighbor]]
    Hlow' Hhigh' Hlo Hnlo Hhi Hnhi.
  unfold CityBoundsPartial.
  split; [exact Hlow'|].
  split; [exact Hhigh'|].
  split.
  - intro Hbottom. specialize (Hself Hbottom). lia.
  - intros d b Hd Hb Hdown Hpath.
    destruct (Z_lt_ge_dec d direction) as [Hold|Hnew].
    + specialize (Hdirs d b ltac:(lia) Hb Hdown Hpath). lia.
    + assert (d = direction) by lia. subst d.
      specialize (Hneighbor b Hb Hpath). lia.
Qed.
Lemma city_reach_first__cell_exit :
  forall height rows cols u v,
  clos_refl_trans Z (CityDownhill height rows cols) u v ->
  u = v \/ exists w, CityDownhill height rows cols u w /\
    clos_refl_trans Z (CityDownhill height rows cols) w v.
Proof.
  intros height rows cols u v Hpath.
  induction Hpath as [x y Hedge | x | x y z Hxy IHxy Hyz IHyz].
  - right. exists y. split; [exact Hedge | apply rt_refl].
  - left. reflexivity.
  - destruct IHxy as [Heq | [w [Hedge Htail]]].
    + subst y. exact IHyz.
    + right. exists w. split; [exact Hedge |].
      eapply rt_trans; eauto.
Qed.
Lemma city_downhill_direction__cell_exit :
  forall height rows cols u v,
  1 <= cols -> CityDownhill height rows cols u v ->
  exists d, 0 <= d < 4 /\ v = CityNeighbor rows cols u d.
Proof.
  intros height rows cols u v Hcols [Hu [Hv [Hedge Hheight]]].
  destruct Hedge as [Hup | [Hdown | [[Hleft Hleftguard] | [Hright Hrightguard]]]].
  - exists 0. split; [lia |].
    unfold CityNeighbor.
    repeat match goal with |- context [if ?p then _ else _] => destruct p end; lia.
  - exists 1. split; [lia |].
    unfold CityNeighbor.
    repeat match goal with |- context [if ?p then _ else _] => destruct p end; lia.
  - exists 2. split; [lia |].
    unfold CityNeighbor.
    repeat match goal with |- context [if ?p then _ else _] => destruct p end; lia.
  - exists 3. split; [lia |].
    unfold CityNeighbor.
    repeat match goal with |- context [if ?p then _ else _] => destruct p end; lia.
Qed.
Lemma city_partial_complete__cell_exit :
  forall height rows cols vertex low high,
  1 <= rows -> 1 <= cols -> 0 <= vertex < rows * cols ->
  CityBoundsPartial height rows cols vertex 4 low high ->
  CityCellBounds height rows cols vertex low high.
Proof.
  intros height rows cols vertex low high Hrows Hcols Hvertex
    [Hlow [Hhigh [Hself Hpartial]]].
  split; [exact Hlow |]. split; [exact Hhigh |].
  intros b Hb Hpath.
  destruct (city_reach_first__cell_exit height rows cols vertex
    (rows * cols - cols + b) Hpath) as [Heq | [w [Hedge Htail]]].
  - assert (Hmod : (rows * cols - cols + b) mod cols = b).
    { replace (rows * cols - cols + b) with (b + (rows - 1) * cols) by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small. exact Hb. }
    rewrite Heq in Hself. rewrite Hmod in Hself. apply Hself. lia.
  - destruct (city_downhill_direction__cell_exit height rows cols vertex w Hcols Hedge)
      as [d [Hd Hneighbor]].
    rewrite Hneighbor in Hedge, Htail.
    eapply Hpartial; eauto.
Qed.
Lemma city_sum_range__mask_rank : forall lo hi f,
  ListLib.sum (map f (Zrange lo hi)) =
  Sum.sum (fun i => lo <= i < hi) f.
Proof.
  intros. rewrite sum_range_unfold. unfold ListLib.sum.
  induction (Zrange lo hi); simpl; congruence.
Qed.
Lemma city_geometric__mask_rank : forall n, 0 <= n ->
  Sum.sum (fun i => 0 <= i < n) (fun i => 2 ^ i) = 2 ^ n - 1.
Proof.
  assert (Hnat : forall k : nat,
    Sum.sum (fun i => 0 <= i < Z.of_nat k) (fun i => 2 ^ i) =
    2 ^ Z.of_nat k - 1).
  { induction k as [|k IH].
    - rewrite sum_Z_range_empty by lia. reflexivity.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1) by lia.
      rewrite sum_Z_range_extend_right by lia.
      rewrite IH, Z.pow_add_r by lia. rewrite Z.pow_1_r. ring. }
  intros n Hn. rewrite <- (Z2Nat.id n Hn). apply Hnat.
Qed.
Lemma city_rank_zero__mask_rank : forall mask n,
  Zlength mask = n ->
  (forall i, 0 <= i < n -> Znth i mask 0 = 0) ->
  CityMaskRank mask = 0.
Proof.
  intros mask n Hlen Hzero. unfold CityMaskRank.
  rewrite Hlen, city_sum_range__mask_rank.
  transitivity (Sum.sum (fun i => 0 <= i < n) (fun _ => 0)).
  - apply sum_Z_range_ext. intros i Hi. rewrite Hzero by exact Hi. ring.
  - apply sum_Z_range_zero.
Qed.
Lemma city_rank_ones__mask_rank : forall mask n,
  0 <= n -> Zlength mask = n ->
  (forall i, 0 <= i < n -> Znth i mask 0 = 1) ->
  CityMaskRank mask = CityMaskLimit n - 1.
Proof.
  intros mask n Hn Hlen Hones. unfold CityMaskRank, CityMaskLimit.
  rewrite Hlen, city_sum_range__mask_rank.
  transitivity (Sum.sum (fun i => 0 <= i < n) (fun i => 2 ^ i)).
  - apply sum_Z_range_ext. intros i Hi. rewrite Hones by exact Hi. ring.
  - apply city_geometric__mask_rank. exact Hn.
Qed.
Lemma city_rank_carry__mask_rank : forall old mask n p,
  Zlength old = n -> Zlength mask = n -> 0 <= p < n ->
  Znth p mask 0 = 0 ->
  (forall i, 0 <= i < p -> Znth i old 0 = 1 /\ Znth i mask 0 = 0) ->
  (forall i, p <= i < n -> Znth i mask 0 = Znth i old 0) ->
  CityMaskRank (replace_Znth p 1 mask) = CityMaskRank old + 1.
Proof.
  intros old mask n p Hold Hmask Hp Hbit Hprefix Hsuffix.
  unfold CityMaskRank.
  rewrite Zlength_replace_Znth, Hmask, Hold, !city_sum_range__mask_rank.
  rewrite (sum_Z_range_split 0 p n) by lia.
  rewrite (sum_Z_range_split 0 p n (fun i => Znth i old 0 * 2 ^ i)) by lia.
  assert (Hlownew : Sum.sum (fun i => 0 <= i < p)
      (fun i => Znth i (replace_Znth p 1 mask) 0 * 2 ^ i) = 0).
  { transitivity (Sum.sum (fun i => 0 <= i < p) (fun _ => 0)).
    - apply sum_Z_range_ext. intros i Hi.
      rewrite Znth_replace_Znth_Diff by lia.
      rewrite (proj2 (Hprefix i Hi)). ring.
    - apply sum_Z_range_zero. }
  assert (Hlowold : Sum.sum (fun i => 0 <= i < p)
      (fun i => Znth i old 0 * 2 ^ i) = 2 ^ p - 1).
  { transitivity (Sum.sum (fun i => 0 <= i < p) (fun i => 2 ^ i)).
    - apply sum_Z_range_ext. intros i Hi.
      rewrite (proj1 (Hprefix i Hi)). ring.
    - apply city_geometric__mask_rank. lia. }
  rewrite Hlownew, Hlowold.
  rewrite (sum_Z_range_cons p n (fun i => Znth i (replace_Znth p 1 mask) 0 * 2 ^ i)) by lia.
  rewrite (sum_Z_range_cons p n (fun i => Znth i old 0 * 2 ^ i)) by lia.
  rewrite Znth_replace_Znth_Same by lia.
  assert (Holdbit : Znth p old 0 = 0).
  { rewrite <- Hsuffix by lia. exact Hbit. }
  rewrite Holdbit.
  assert (Htail : Sum.sum (fun i => p + 1 <= i < n)
      (fun i => Znth i (replace_Znth p 1 mask) 0 * 2 ^ i) =
    Sum.sum (fun i => p + 1 <= i < n) (fun i => Znth i old 0 * 2 ^ i)).
  { apply sum_Z_range_ext. intros i Hi.
    rewrite Znth_replace_Znth_Diff by lia. rewrite Hsuffix by lia. reflexivity. }
  rewrite Htail. ring.
Qed.
Lemma city_binary_point__enumeration_step : forall l,
 (forall i, 0 <= i < Zlength l -> Znth i l 0 = 0 \/ Znth i l 0 = 1) ->
 Forall (fun x => x = 0 \/ x = 1) l.
Proof.
 induction l as [|a l IH]; intros H; constructor.
 - specialize (H 0). rewrite Znth0_cons in H. apply H. rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia.
 - apply IH. intros i Hi. specialize (H (i+1)). rewrite Znth_cons in H by lia.
   replace (i+1-1) with i in H by lia. apply H. rewrite Zlength_cons; lia.
Qed.
Lemma city_rank_cons__enumeration_step : forall a l,
 CityMaskRank (a::l) = a + 2 * CityMaskRank l.
Proof.
 intros. unfold CityMaskRank. rewrite !city_sum_range__mask_rank.
 rewrite (sum_Z_range_Znth_cons_indexed 0 a l (fun i x => x * 2^i)).
 rewrite Z.pow_0_r. replace (a*1) with a by ring.
 apply f_equal. rewrite <- sum_Z_range_factor_l. apply sum_Z_range_ext.
 intros i Hi. replace (i+1) with (Z.succ i) by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma city_rank_nonneg__enumeration_step : forall l,
 Forall (fun x => x = 0 \/ x = 1) l -> 0 <= CityMaskRank l.
Proof.
 intros l H. induction H as [|a l Ha Hl IH].
 - reflexivity.
 - rewrite city_rank_cons__enumeration_step. destruct Ha; subst; lia.
Qed.
Lemma city_binary_rank_injective__enumeration_step : forall a b,
 Zlength a = Zlength b -> Forall (fun x => x=0 \/ x=1) a ->
 Forall (fun x => x=0 \/ x=1) b -> CityMaskRank a = CityMaskRank b -> a=b.
Proof.
 induction a as [|x a IH]; destruct b as [|y b]; intros Hlen Ha Hb Hr; auto;
 try (rewrite Zlength_nil, Zlength_cons in Hlen; pose proof (Zlength_nonneg a); lia);
 try (rewrite Zlength_nil, Zlength_cons in Hlen; pose proof (Zlength_nonneg b); lia).
 inversion Ha as [|? ? Hx Haa]; subst. inversion Hb as [|? ? Hy Hbb]; subst.
 rewrite !city_rank_cons__enumeration_step in Hr.
 assert (x=y) by (destruct Hx; destruct Hy; lia). subst y.
 f_equal. apply IH; auto. rewrite !Zlength_cons in Hlen; lia. lia.
Qed.
Lemma city_missing_feasible__enumeration_step : forall h rows cols factories,
 CityMissing h rows cols factories cols = 0 <-> CityFeasible h rows cols factories.
Proof.
 intros. unfold CityMissing, CityFeasible. rewrite city_sum_range__mask_rank.
 split.
 - intros Hz b Hb.
   assert (Hnon:forall i, 0<=i<cols -> 0 <=
    (if excluded_middle_informative (CityWatered h rows cols factories (rows*cols-cols+i)) then 0 else 1)).
   { intros i Hi; destruct (excluded_middle_informative (CityWatered h rows cols factories (rows*cols-cols+i))); lia. }
   pose proof (Sum.sum_nonneg_eq_zero_elim (fun i => 0<=i<cols)
    (fun i => if excluded_middle_informative (CityWatered h rows cols factories (rows*cols-cols+i)) then 0 else 1)
    Hnon Hz b Hb) as H.
   cbn beta in H. destruct (excluded_middle_informative (CityWatered h rows cols factories (rows*cols-cols+b))); auto; discriminate.
 - intros H. apply sum_Z_range_eq_zero. intros i Hi.
   destruct (excluded_middle_informative (CityWatered h rows cols factories (rows*cols-cols+i))); auto. contradiction (n (H i Hi)).
Qed.
Lemma city_count_mask__enumeration_step : forall mask cols,
 Zlength mask = cols -> Forall (fun x => x=0 \/ x=1) mask ->
 CityFactoryCount cols (fun s => Znth s mask 0 = 1) = ListLib.sum mask.
Proof.
 intros mask cols Hlen Hbin. unfold CityFactoryCount.
 rewrite city_sum_range__mask_rank, list_sum_as_Z_range_sum, Hlen.
 apply sum_Z_range_ext. intros i Hi.
 pose proof (Forall_Znth_Zlength _ mask 0 i Hbin ltac:(lia)) as Hb.
 destruct (excluded_middle_informative (Znth i mask 0=1)); destruct Hb; lia.
Qed.
Lemma city_feasible_ext__enumeration_step : forall h rows cols (p q: Z->Prop),
 (forall s, 0<=s<cols -> (p s <-> q s)) ->
 (CityFeasible h rows cols p <-> CityFeasible h rows cols q).
Proof.
 intros h rows cols p q He. unfold CityFeasible, CityWatered.
 split.
 - intros H b Hb; destruct (H b Hb) as (s & Hs & Hp & Hr).
   exists s; split; [exact Hs|]; split; [apply (He s Hs); exact Hp|exact Hr].
 - intros H b Hb; destruct (H b Hb) as (s & Hs & Hp & Hr).
   exists s; split; [exact Hs|]; split; [apply (He s Hs); exact Hp|exact Hr].
Qed.
Lemma city_mask_nonzero_feasible__enumeration_step : forall h mask rows cols,
 Zlength mask=cols -> Forall (fun x=>x=0 \/ x=1) mask ->
 (CityFeasible h rows cols (fun s=>Znth s mask 0<>0) <-> CityMaskFeasible h mask rows cols).
Proof.
 intros. unfold CityMaskFeasible. apply city_feasible_ext__enumeration_step.
 intros s Hs. pose proof (Forall_Znth_Zlength _ mask 0 s H0 ltac:(lia)) as Hb. cbn beta in Hb. lia.
Qed.
Lemma city_count_positive__enumeration_step : forall h mask rows cols,
 0<cols -> Zlength mask=cols -> Forall (fun x=>x=0 \/ x=1) mask ->
 CityMaskFeasible h mask rows cols -> 1<=ListLib.sum mask.
Proof.
 intros h mask rows cols Hcols Hlen Hbin Hfeas.
 destruct (Hfeas 0 ltac:(lia)) as (s & Hs & Hp & Hr).
 assert (Hnon: forall i, 0<=i<cols -> 0<=Znth i mask 0).
 { intros. pose proof (Forall_Znth_Zlength _ mask 0 i Hbin ltac:(lia)) as Hb. cbn beta in Hb. lia. }
 rewrite list_sum_as_Z_range_sum, Hlen.
 pose proof (Sum.sum_nonneg (fun i=>0<=i<cols) (fun i=>Znth i mask 0) Hnon) as Hn.
 destruct (Z.eq_dec (Sum.sum (fun i=>0<=i<cols) (fun i=>Znth i mask 0)) 0); try lia.
 pose proof (Sum.sum_nonneg_eq_zero_elim (fun i=>0<=i<cols) (fun i=>Znth i mask 0) Hnon e s Hs) as Hz. cbn beta in Hz. lia.
Qed.
Lemma city_all_count__enumeration_step : forall cols, 0<=cols ->
 CityFactoryCount cols (fun _=>True)=cols.
Proof.
 intros. unfold CityFactoryCount. rewrite city_sum_range__mask_rank.
 transitivity (Sum.sum (fun i=>0<=i<cols) (fun _=>1)).
 - apply sum_Z_range_ext. intros. destruct (excluded_middle_informative True); tauto.
 - rewrite sum_Z_range_const by lia. lia.
Qed.
Lemma city_enumeration_advance__enumeration_step : forall h old next rows cols best newbest,
 CityEnumerationBest h old rows cols best ->
 Zlength next=cols -> Forall (fun x=>x=0 \/ x=1) next ->
 CityMaskRank next=CityMaskRank old+1 -> newbest<=best ->
 (exists f, CityFeasible h rows cols f /\ CityFactoryCount cols f=newbest) ->
 (CityMaskFeasible h old rows cols -> newbest<=ListLib.sum old) ->
 CityEnumerationBest h next rows cols newbest.
Proof.
 intros h old next rows cols best newbest (Hlen & Hbin & Hatt & Hprev) Hnlen Hnbin Hr Hle Hnew Hcur.
 repeat split; auto. intros other Holen Hobin Hor Hof.
 destruct (Z_lt_ge_dec (CityMaskRank other) (CityMaskRank old)).
 - specialize (Hprev other Holen Hobin l Hof). lia.
 - assert (Heq:other=old).
   { apply city_binary_rank_injective__enumeration_step; auto; lia. }
   subst other. apply Hcur. exact Hof.
Qed.
Lemma city_enumeration_initial__enumeration_step : forall h mask rows cols,
 Zlength mask=cols -> 0<=cols -> (forall i, 0<=i<cols -> Znth i mask 0=0) ->
 CityAllMissing h rows cols=0 -> CityEnumerationBest h mask rows cols cols.
Proof.
 intros h mask rows cols Hlen Hcols Hzero Hall.
 assert (Hbin:Forall (fun x=>x=0 \/ x=1) mask).
 { apply city_binary_point__enumeration_step. intros; left; apply Hzero; lia. }
 assert (Hr: CityMaskRank mask=0).
 { unfold CityMaskRank. rewrite city_sum_range__mask_rank.
   apply sum_Z_range_eq_zero. intros i Hi. rewrite Hzero by lia. ring. }
 unfold CityEnumerationBest. split; [exact Hlen|]. split; [exact Hbin|]. split.
 - exists (fun _=>True). split.
   + apply city_missing_feasible__enumeration_step. exact Hall.
   + apply city_all_count__enumeration_step. exact Hcols.
 - intros other Hol Hob Hor Hof.
   pose proof (city_rank_nonneg__enumeration_step other Hob). lia.
Qed.
Lemma city_map_sum__enumeration_end : forall (l : list Z) (f : Z -> Z),
  ListLib.sum (map f l) = fold_right (fun x acc => f x + acc) 0 l.
Proof. induction l; intros; simpl; auto. rewrite IHl. reflexivity. Qed.
Lemma city_rank_range__enumeration_end : forall l,
 CityMaskRank l = Sum.sum (fun i => 0 <= i < Zlength l)
   (fun i => Znth i l 0 * 2 ^ i).
Proof. intros. unfold CityMaskRank. rewrite city_map_sum__enumeration_end. reflexivity. Qed.
Lemma city_rank_bound__enumeration_end : forall l,
 Forall (fun x => x = 0 \/ x = 1) l ->
 0 <= CityMaskRank l <= 2 ^ Zlength l - 1 /\
 (CityMaskRank l = 2 ^ Zlength l - 1 -> ListLib.sum l = Zlength l).
Proof.
 intros l H. induction H as [|a l Ha Hl IH].
 - change (0 <= 0 <= 2 ^ 0 - 1 /\ (0 = 2 ^ 0 - 1 -> 0 = 0)). lia.
 - rewrite city_rank_cons__enumeration_step, Zlength_cons.
   replace (Z.succ (Zlength l)) with (Zlength l + 1) by lia.
   rewrite Z.pow_add_r by (pose proof (Zlength_nonneg l); lia).
   change (2 ^ 1) with 2. destruct IH as [[IH0 IH1] IH2].
   unfold ListLib.sum in *.
   destruct Ha as [Ha | Ha]; subst a; cbn [fold_right]; split; try lia.
Qed.
Lemma city_representation_nat__enumeration_end : forall n (P : Z -> Prop),
 exists l, Zlength l = Z.of_nat n /\ Forall (fun x => x = 0 \/ x = 1) l /\
 forall i, 0 <= i < Z.of_nat n -> (Znth i l 0 = 1 <-> P i).
Proof.
 induction n as [|n IH]; intros P.
 - exists []. rewrite Zlength_nil. split; [reflexivity|]. split; [constructor|]. intros; lia.
 - destruct (IH (fun i => P (i+1))) as [l [Hlen [Hbin Hmem]]].
   destruct (excluded_middle_informative (P 0)) as [HP|HP].
   + exists (1 :: l). rewrite Zlength_cons. split; [lia|]. split.
     * constructor; auto.
     * intros i Hi. destruct (Z.eq_dec i 0) as [->|Hne].
       -- rewrite Znth0_cons. tauto.
       -- rewrite Znth_cons by lia. rewrite Hmem by lia.
          replace (i-1+1) with i by lia. tauto.
   + exists (0 :: l). rewrite Zlength_cons. split; [lia|]. split.
     * constructor; auto.
     * intros i Hi. destruct (Z.eq_dec i 0) as [->|Hne].
       -- rewrite Znth0_cons. split; [lia|tauto].
       -- rewrite Znth_cons by lia. rewrite Hmem by lia.
          replace (i-1+1) with i by lia. tauto.
Qed.
Lemma city_binary_representation__enumeration_end : forall cols (P : Z -> Prop),
 0 <= cols -> exists l, Zlength l = cols /\ Forall (fun x => x = 0 \/ x = 1) l /\
 (forall i, 0 <= i < cols -> (Znth i l 0 = 1 <-> P i)) /\
 ListLib.sum l = CityFactoryCount cols P.
Proof.
 intros cols P Hcols.
 destruct (city_representation_nat__enumeration_end (Z.to_nat cols) P)
 as [l [Hlen [Hbin Hmem]]].
 rewrite Z2Nat.id in Hlen, Hmem by lia.
 exists l. split; [exact Hlen|]. split; [exact Hbin|]. split; [exact Hmem|].
 rewrite list_sum_as_Z_range_sum.
 unfold CityFactoryCount. rewrite city_map_sum__enumeration_end.
 change (Sum.sum (fun i => 0 <= i < Zlength l) (fun i => Znth i l 0) =
 Sum.sum (fun i => 0 <= i < cols) (fun i => if excluded_middle_informative (P i) then 1 else 0)).
 rewrite Hlen. apply sum_Z_range_ext. intros i Hi.
 pose proof (Forall_Znth_Zlength _ l 0 i Hbin ltac:(lia)) as Hb.
 specialize (Hmem i Hi).
 destruct (excluded_middle_informative (P i)) as [HP|HP].
 - apply Hmem. exact HP.
 - destruct Hb as [Hz|Hz]; [exact Hz|]. exfalso. apply HP. apply Hmem. exact Hz.
Qed.
Lemma city_feasible_ext__enumeration_end : forall h rows cols P Q,
 (forall i, 0 <= i < cols -> (P i <-> Q i)) ->
 CityFeasible h rows cols P -> CityFeasible h rows cols Q.
Proof.
 unfold CityFeasible, CityWatered. intros h rows cols P Q He Hf b Hb.
 destruct (Hf b Hb) as [s [Hs [HP Hpath]]].
 exists s. split; [exact Hs|]. split; [apply He; assumption|exact Hpath].
Qed.
Lemma city_enumeration_finish__enumeration_end : forall h mask rows cols best,
 CityEnumerationBest h mask rows cols best ->
 CityMaskRank mask = CityMaskLimit cols - 1 -> best <= cols ->
 CityMinimum h rows cols best.
Proof.
 intros h mask rows cols best [Hlen [Hbin [[P [Hfe Hcost]] Hlow]]] Hrank Hbest.
 unfold CityMinimum, min_value_of_subset, min_object_of_subset.
 exists P. split; [split; [exact Hfe|]|exact Hcost].
 intros Q HQ.
 destruct (city_binary_representation__enumeration_end cols Q ltac:(rewrite <- Hlen; apply Zlength_nonneg))
 as [other [Hol [Hob [Hom Hoc]]]].
 pose proof (city_rank_bound__enumeration_end other Hob) as [[Hr0 Hr1] Hrmax].
 rewrite Hol in Hr1, Hrmax. unfold CityMaskLimit in Hrank.
 destruct (Z_lt_dec (CityMaskRank other) (CityMaskRank mask)) as [Hlt|Hge].
 - rewrite Hcost, <- Hoc. apply Hlow; auto.
   eapply city_feasible_ext__enumeration_end; [|exact HQ]. intros. symmetry. apply Hom; auto.
 - assert (CityMaskRank other = 2 ^ cols - 1) by lia.
   specialize (Hrmax H). rewrite Hcost, <- Hoc. lia.
Qed.
Lemma city_true_cover_interval__certified_minimum :
  forall height rows cols left right factories,
  1 <= rows -> 1 <= cols ->
  (forall v, 0 <= v < rows * cols ->
    CityCellBounds height rows cols v (Znth v left 0) (Znth v right 0)) ->
  CityFeasible height rows cols factories ->
  CityIntervalFeasible left right cols cols factories.
Proof.
  intros height rows cols left right factories Hr Hc Hb Hf b Hbr.
  destruct (Hf b Hbr) as [s [Hs [Hfs Hpath]]].
  exists s. split; [exact Hs|]. split; [exact Hfs|].
  assert (0 <= s < rows * cols) by nia.
  destruct (Hb s H) as [_ [_ Hbound]].
  exact (Hbound b Hbr Hpath).
Qed.
Lemma city_indicator_zero__certified_minimum : forall (P : Z -> Prop) l,
  0 <= ListLib.sum (map (fun b =>
    if excluded_middle_informative (P b) then 0 else 1) l) /\
  (ListLib.sum (map (fun b =>
    if excluded_middle_informative (P b) then 0 else 1) l) = 0 <->
   forall b, In b l -> P b).
Proof.
  intros P l. induction l as [|a l [Hnon Hzero]].
  - simpl. split; [lia|]. split.
    + intros _ b H. contradiction.
    + intros _. reflexivity.
  - change (0 <= (if excluded_middle_informative (P a) then 0 else 1) +
      ListLib.sum (map (fun b => if excluded_middle_informative (P b)
        then 0 else 1) l) /\
      ((if excluded_middle_informative (P a) then 0 else 1) +
      ListLib.sum (map (fun b => if excluded_middle_informative (P b)
        then 0 else 1) l) = 0 <-> forall b, In b (a :: l) -> P b)).
    destruct (excluded_middle_informative (P a)) as [Ha|Ha].
    + split; [lia|]. split.
      * intros H b [Heq|Hin].
        -- subst b. exact Ha.
        -- apply (proj1 Hzero); [lia|exact Hin].
      * intros H. assert (ListLib.sum (map (fun b =>
          if excluded_middle_informative (P b) then 0 else 1) l) = 0).
        { apply (proj2 Hzero). intros b Hin. apply H. right. exact Hin. }
        lia.
    + split; [lia|]. split.
      * intros H. lia.
      * intros H. exfalso. apply Ha. apply H. left. reflexivity.
Qed.
Lemma city_zero_missing__certified_minimum : forall height rows cols factories,
  CityMissing height rows cols factories cols = 0 <->
  CityFeasible height rows cols factories.
Proof.
  intros height rows cols factories. unfold CityMissing, CityFeasible.
  rewrite (proj2 (city_indicator_zero__certified_minimum
    (fun b => CityWatered height rows cols factories (rows * cols - cols + b))
    (Zrange 0 cols))).
  split; intros H b Hb; apply H.
  - apply In_Zrange. exact Hb.
  - apply In_Zrange. exact Hb.
Qed.
Lemma city_binary_nth__certified_minimum : forall mask s,
  Forall (fun x => x = 0 \/ x = 1) mask ->
  0 <= s < Zlength mask -> Znth s mask 0 = 0 \/ Znth s mask 0 = 1.
Proof.
  intros mask s Hmask Hs. rewrite Forall_forall in Hmask.
  apply Hmask. unfold Znth. apply nth_In. rewrite Zlength_correct in Hs. lia.
Qed.
Lemma city_certified_minimum__certified_minimum :
  forall height rows cols left right mask seen cost,
  1 <= rows -> 1 <= cols -> Zlength mask = cols ->
  CityIntervalSolution left right mask cols cost ->
  (forall v, 0 <= v < rows * cols ->
    CityCellBounds height rows cols v (Znth v left 0) (Znth v right 0)) ->
  CityFloodResult height mask seen rows cols cols 0 ->
  WaterCitySpec height rows cols cost.
Proof.
  intros height rows cols left right mask seen cost Hr Hc Hlen
    [Hbin [Hcost [Hint Hmin]]] Hbounds [_ Hmissing].
  assert (Hreal : CityFeasible height rows cols (fun s => Znth s mask 0 = 1)).
  { pose proof (proj1 (city_zero_missing__certified_minimum height rows cols
      (fun s => Znth s mask 0 <> 0)) (eq_sym Hmissing)) as Hnz.
    intros b Hb. destruct (Hnz b Hb) as [s [Hs [Hselected Hpath]]].
    exists s. split; [exact Hs|]. split; [|exact Hpath].
    pose proof (city_binary_nth__certified_minimum mask s Hbin) as Hsbin.
    assert (0 <= s < Zlength mask) by lia.
    specialize (Hsbin H). destruct Hsbin; congruence. }
  unfold WaterCitySpec. right. split.
  - apply city_zero_missing__certified_minimum.
    intros b Hb. destruct (Hreal b Hb) as [s [Hs [Hselected Hpath]]].
    exists s. split; [exact Hs|]. split; [exact I|exact Hpath].
  - destruct Hmin as [chosen [[Hchosen Hlower] Hchosen_count]].
    exists (fun s => Znth s mask 0 = 1). split.
    + split; [exact Hreal|]. intros other Hother.
      specialize (Hlower other (city_true_cover_interval__certified_minimum
        height rows cols left right other Hr Hc Hbounds Hother)).
      rewrite city_count_mask__enumeration_step by assumption.
      lia.
    + rewrite city_count_mask__enumeration_step by assumption. exact Hcost.
Qed.
Lemma city_all_mask_missing__final_routes : forall height mask rows cols,
  (forall s, 0 <= s < cols -> Znth s mask 0 = 1) ->
  CityMissing height rows cols (fun s => Znth s mask 0 <> 0) cols =
  CityAllMissing height rows cols.
Proof.
  intros height mask rows cols Hall.
  unfold CityAllMissing, CityMissing.
  f_equal. apply map_ext. intro b.
  assert (Hw : CityWatered height rows cols
      (fun s => Znth s mask 0 <> 0) (rows * cols - cols + b) <->
    CityWatered height rows cols (fun _ => True) (rows * cols - cols + b)).
  { unfold CityWatered. split.
    - intros [s [Hs [Hm Hr]]]. exists s. auto.
    - intros [s [Hs [_ Hr]]]. exists s. split; [exact Hs |].
      split; [rewrite Hall by exact Hs; discriminate | exact Hr]. }
  destruct (excluded_middle_informative (CityWatered height rows cols
    (fun s => Znth s mask 0 <> 0) (rows * cols - cols + b)));
  destruct (excluded_middle_informative (CityWatered height rows cols
    (fun _ => True) (rows * cols - cols + b))); tauto.
Qed.
Lemma sum_nonnegative__call_preconditions : forall xs,
  Forall (fun x : Z => 0 <= x) xs -> 0 <= ListLib.sum xs.
Proof.
  intros xs H. induction H; unfold ListLib.sum in *; simpl in *; lia.
Qed.
Lemma sum_zero_member__call_preconditions : forall xs x,
  Forall (fun x : Z => 0 <= x) xs -> ListLib.sum xs = 0 ->
  In x xs -> x = 0.
Proof.
  intros xs x H. induction H; intros Hsum Hin; simpl in Hin.
  - contradiction.
  - pose proof (sum_nonnegative__call_preconditions l H0) as Hpos.
    unfold ListLib.sum in Hsum. simpl in Hsum.
    destruct Hin as [Heq | Hin].
    + subst. unfold ListLib.sum in Hpos. lia.
    + apply IHForall; [unfold ListLib.sum in *; lia | exact Hin].
Qed.
Lemma city_interval_available__call_preconditions :
  forall height mask seen left right rows cols missing,
  1 <= rows -> 1 <= cols -> missing = 0 ->
  CityFloodResult height mask seen rows cols cols missing ->
  (forall v, 0 <= v < rows * cols ->
    CityCellBounds height rows cols v (Znth v left 0) (Znth v right 0)) ->
  CityIntervalAvailable left right cols.
Proof.
  intros height mask seen left right rows cols missing Hr Hc Hzero
    [_ Hmissing] Hbounds.
  unfold CityIntervalAvailable, CityIntervalFeasible.
  intros b Hb.
  assert (Hwater : CityWatered height rows cols
    (fun s => Znth s mask 0 <> 0) (rows * cols - cols + b)).
  { unfold CityMissing in Hmissing.
    set (f := fun b => if excluded_middle_informative
      (CityWatered height rows cols (fun s => Znth s mask 0 <> 0)
        (rows * cols - cols + b)) then 0 else 1) in *.
    assert (Hnonneg : Forall (fun x : Z => 0 <= x) (map f (Zrange 0 cols))).
    { apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
      destruct Hx as [k [<- Hk]]. unfold f.
      destruct excluded_middle_informative; lia. }
    assert (Hf : f b = 0).
    { eapply sum_zero_member__call_preconditions.
      - exact Hnonneg.
      - lia.
      - apply in_map. apply In_Zrange. exact Hb. }
    unfold f in Hf. destruct excluded_middle_informative; [assumption | lia]. }
  destruct Hwater as [s [Hs [Hmask Hpath]]].
  exists s. split; [exact Hs |]. split; [exact I |].
  assert (Hsgrid : 0 <= s < rows * cols) by nia.
  destruct (Hbounds s Hsgrid) as [_ [_ Hcover]].
  exact (Hcover b Hb Hpath).
Qed.
