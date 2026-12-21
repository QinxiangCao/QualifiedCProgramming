From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
From SumLib Require Export ZRange.
From SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index Require Export quicksort_lib.
Import ListNotations.
Local Open Scope Z_scope.

(* Departures are listed in temporal order; boarded records, in original
   student order, which departure carries each student. *)
Definition ShuttleSchedule (arrivals : list Z) (duration : Z)
    (departures boarded : list Z) : Prop :=
  Forall (fun departure => 0 <= departure) departures /\
  (forall trip, 0 <= trip < Zlength departures - 1 ->
    Znth trip departures 0 + duration <= Znth (trip + 1) departures 0) /\
  Forall2 (fun arrival departure =>
    arrival <= departure /\ In departure departures) arrivals boarded.

Definition TotalWaiting (arrivals boarded : list Z) : Z :=
  sum (map (fun passenger => snd passenger - fst passenger)
    (combine arrivals boarded)).

(* The candidate domain contains actual legal shuttle schedules, rather
   than DP tables or convex-hull states. *)
Definition MinimumWaiting (arrivals : list Z) (duration answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun schedule : list Z * list Z =>
      ShuttleSchedule arrivals duration (fst schedule) (snd schedule))
    (fun schedule => TotalWaiting arrivals (snd schedule)) answer.

(* The finite multiset of departure instants considered by the implementation.
   Its sufficiency for the unrestricted scheduling problem remains a theorem. *)
Definition DepartureCandidates (arrivals : list Z) (duration : Z) : list Z :=
  flat_map (fun arrival => Zrange arrival (arrival + duration)) arrivals.

(* The stored event prefix covers exactly the mathematical departure candidates. *)
Definition DepartureEventsCover (arrivals : list Z) (duration : Z)
    (events : list Z) (upto : Z) : Prop :=
  forall candidate,
    In candidate (sublist 0 upto events) <->
    In candidate (DepartureCandidates arrivals duration).

(* Stored coefficients are valid at every active storage index. *)
Definition HullCoefficientsBounded (slopes intercepts : list Z) (upto : Z) : Prop :=
  forall index, 0 <= index < upto ->
    -500 <= Znth index slopes 0 <= 0 /\
    0 <= Znth index intercepts 0 <= 4000000000.

Definition ArrivalPrefixSums (arrivals sums : list Z) (upto : Z) : Prop :=
  forall students, 0 <= students <= upto ->
    Znth students sums 0 = sum (sublist 0 students arrivals).

Definition StudentsBy (arrivals : list Z) (time : Z) : list Z :=
  filter (fun arrival => arrival <=? time) arrivals.

Definition DepartureMinimum (arrivals : list Z) (duration time cost : Z) : Prop :=
  min_value_of_subset Z.le
    (fun schedule : list Z * list Z =>
      ShuttleSchedule (StudentsBy arrivals time) duration
        (fst schedule) (snd schedule) /\
      fst schedule <> nil /\ last (fst schedule) 0 = time)
    (fun schedule => TotalWaiting (StudentsBy arrivals time) (snd schedule)) cost.

Definition DepartureTable (arrivals : list Z) (duration : Z)
    (events costs boarded : list Z) (upto : Z) : Prop :=
  forall event, 0 <= event < upto ->
    Znth event boarded 0 = Zlength (StudentsBy arrivals (Znth event events 0)) /\
    1 <= Znth event boarded 0 <= Zlength arrivals /\
    0 <= Znth event costs 0 <= 2000049500 /\
    DepartureMinimum arrivals duration (Znth event events 0) (Znth event costs 0).

(* The active coefficient lists, with optional not-yet-stored extra lines,
   represent exactly the lower envelope of all eligible prior departures.
   Extra lists are empty in stable states and singleton during tail pruning. *)
Definition HullEnvelope (costs boarded sums slopes intercepts
    extra_slopes extra_intercepts : list Z)
    (eligible head tail query_floor : Z) : Prop :=
  Zlength extra_slopes = Zlength extra_intercepts /\
  Forall (fun slope => -500 <= slope <= 0) slopes /\
  Forall (fun intercept => 0 <= intercept <= 4000000000) intercepts /\
  Forall (fun slope => -500 <= slope <= 0) extra_slopes /\
  Forall (fun intercept => 0 <= intercept <= 4000000000) extra_intercepts /\
  strict_decreasing (sublist head tail slopes ++ extra_slopes) /\
  (forall index, head <= index -> index + 2 < tail ->
    (Znth (index + 1) intercepts 0 - Znth index intercepts 0) *
      (Znth (index + 1) slopes 0 - Znth (index + 2) slopes 0) <
    (Znth (index + 2) intercepts 0 - Znth (index + 1) intercepts 0) *
      (Znth index slopes 0 - Znth (index + 1) slopes 0)) /\
  forall query value, query_floor <= query ->
    (min_value_of_subset Z.le
      (fun index => 0 <= index <
        Zlength (sublist head tail slopes ++ extra_slopes))
      (fun index =>
        Znth index (sublist head tail slopes ++ extra_slopes) 0 * query +
        Znth index (sublist head tail intercepts ++ extra_intercepts) 0) value <->
     min_value_of_subset Z.le
      (fun previous => previous = -1 \/ 0 <= previous < eligible)
      (fun previous => if previous =? -1 then 0 else
        Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
        Znth previous boarded 0 * query) value).

Definition BestCompletedDeparture (arrivals : list Z) (duration : Z)
    (events : list Z) (upto answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun value => value = 2000000000000000000 \/
      exists departures boarded,
        ShuttleSchedule arrivals duration departures boarded /\
        departures <> nil /\ In (last departures 0) (sublist 0 upto events) /\
        value = TotalWaiting arrivals boarded)
    (fun value => value) answer.

From Stdlib Require Import Lia Psatz Sorting.Permutation Sorting.Sorted.
Lemma ordered_bounds__candidate_prefix : forall arrivals ordered n,
  Zlength arrivals = n -> Permutation arrivals ordered ->
  (forall k, 0 <= k < n -> 0 <= Znth k arrivals 0 <= 4000000) ->
  forall k, 0 <= k < n -> 0 <= Znth k ordered 0 <= 4000000.
Proof.
  intros arrivals ordered n Hlen Hp Hb k Hk.
  assert (Hin : In (Znth k ordered 0) arrivals).
  { eapply Permutation_in; [exact (Permutation_sym Hp) |].
    unfold Znth. apply nth_In.
    pose proof (Permutation_length Hp).
    rewrite Zlength_correct in Hlen. lia. }
  apply In_nth with (d := 0) in Hin.
  destruct Hin as [j [Hj Ej]].
  specialize (Hb (Z.of_nat j)).
  assert (Hjz : 0 <= Z.of_nat j < n)
    by (rewrite Zlength_correct in Hlen; lia).
  specialize (Hb Hjz). unfold Znth in Hb.
  rewrite Nat2Z.id, Ej in Hb. exact Hb.
Qed.
Lemma prefix_append__candidate_prefix : forall (ordered : list Z) i,
  0 <= i < Zlength ordered ->
  sublist 0 (i + 1) ordered = sublist 0 i ordered ++ [Znth i ordered 0].
Proof.
  intros ordered i Hi. unfold sublist, Znth.
  change (Nsublist 0 (Z.to_nat (i + 1)) ordered =
    Nsublist 0 (Z.to_nat i) ordered ++ [nth (Z.to_nat i) ordered 0]).
  replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat by lia.
  apply sublist_one_ele'. rewrite Zlength_correct in Hi. lia.
Qed.
Lemma prefix_sum_append__candidate_prefix : forall ordered sums i,
  0 <= i < Zlength ordered -> Zlength sums = i + 1 ->
  ArrivalPrefixSums ordered sums i ->
  ArrivalPrefixSums ordered
    (sums ++ [Znth i sums 0 + Znth i ordered 0]) (i + 1).
Proof.
  intros ordered sums i Hi Hlen Hp j Hj.
  destruct (Z_lt_ge_dec j (i + 1)) as [Hlt | Hge].
  - rewrite app_Znth1 by lia. apply Hp. lia.
  - assert (Ej : j = i + 1) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite Hlen.
    replace (i + 1 - (i + 1)) with 0 by lia.
    change (Znth i sums 0 + Znth i ordered 0 =
      sum (sublist 0 (i + 1) ordered)).
    rewrite (Hp i) by lia.
    rewrite prefix_append__candidate_prefix by exact Hi.
    rewrite sum_app. cbn [sum fold_right]. lia.
Qed.
Lemma range_empty__candidate_prefix : forall a, Zrange a (a + 0) = [].
Proof.
  intros. unfold Zrange. replace (Z.to_nat (a + 0 - a)) with 0%nat by lia.
  reflexivity.
Qed.
Lemma range_append__candidate_prefix : forall a delay,
  0 <= delay ->
  Zrange a (a + (delay + 1)) = Zrange a (a + delay) ++ [a + delay].
Proof.
  intros a delay Hd. unfold Zrange.
  replace (Z.to_nat (a + (delay + 1) - a))
    with (Z.to_nat (a + delay - a) + 1)%nat by lia.
  rewrite Zrange_aux_app.
  replace (a + Z.of_nat (Z.to_nat (a + delay - a))) with (a + delay) by lia.
  reflexivity.
Qed.
Lemma departure_candidates_append__candidate_prefix : forall ordered i duration,
  0 <= i < Zlength ordered ->
  DepartureCandidates (sublist 0 (i + 1) ordered) duration =
    DepartureCandidates (sublist 0 i ordered) duration ++
      Zrange (Znth i ordered 0) (Znth i ordered 0 + duration).
Proof.
  intros ordered i duration Hi.
  rewrite prefix_append__candidate_prefix by exact Hi.
  unfold DepartureCandidates. rewrite flat_map_app.
  cbn [flat_map]. rewrite app_nil_r. reflexivity.
Qed.
Lemma prefix_snoc__candidate_dedup : forall (l:list Z) i,
  0 <= i < Zlength l ->
  sublist 0 (i+1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.
Lemma index_in__candidate_dedup : forall (l:list Z) k,
  0 <= k < Zlength l -> In (Znth k l 0) l.
Proof.
  intros l k Hk. unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hk. lia.
Qed.
Lemma suffix_reads__candidate_dedup : forall (a b:list Z) lo hi,
  0 <= lo -> sublist lo hi a = sublist lo hi b ->
  forall k, lo <= k < hi -> Znth k a 0 = Znth k b 0.
Proof.
  intros a b lo hi Hlo Heq k Hk.
  pose proof (f_equal (fun l => Znth (k-lo) l 0) Heq) as H.
  cbn beta in H.
  rewrite !Znth_sublist in H by lia.
  replace (k-lo+lo) with k in H by lia. exact H.
Qed.
Lemma replace_sublist_away__candidate_dedup : forall (l:list Z) u v lo hi,
  0 <= u < Zlength l -> 0 <= lo <= hi -> hi <= Zlength l ->
  (u < lo \/ hi <= u) ->
  sublist lo hi (replace_Znth u v l) = sublist lo hi l.
Proof.
  intros l u v lo hi Hu Hlo Hhi Haway.
  apply sublist_eq_from_Znth.
  - rewrite Zlength_replace_Znth. reflexivity.
  - exact Hlo.
  - rewrite Zlength_replace_Znth. exact Hhi.
  - intros k Hk. apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma replace_prefix_snoc__candidate_dedup : forall (l:list Z) u v,
  0 <= u < Zlength l ->
  sublist 0 (u+1) (replace_Znth u v l) = sublist 0 u l ++ [v].
Proof.
  intros l u v Hu.
  rewrite prefix_snoc__candidate_dedup by (rewrite Zlength_replace_Znth; lia).
  rewrite (replace_sublist_away__candidate_dedup l u v 0 u) by lia.
  rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma nodup_snoc__candidate_dedup : forall (l:list Z) v,
  NoDup l -> (forall x, In x l -> x <> v) -> NoDup (l ++ [v]).
Proof.
  intros l v Hnd. induction Hnd as [|a l Hnot Hnd IH]; intros Hnew.
  - constructor; [simpl; tauto|constructor].
  - simpl. constructor.
    + intro H. apply in_app_iff in H. destruct H as [H|H].
      * contradiction.
      * simpl in H. destruct H as [H|H].
        -- apply (Hnew a (or_introl eq_refl)). symmetry. exact H.
        -- contradiction.
    + apply IH. intros x Hx. apply Hnew. right. exact Hx.
Qed.
Lemma sorted_dedup_step__candidate_dedup : forall (s c:list Z) u i n,
  Zlength s = n -> Zlength c = n ->
  0 <= u <= i -> i < n -> increasing s ->
  NoDup (sublist 0 u c) -> increasing (sublist 0 u c) ->
  (forall x, In x (sublist 0 u c) <-> In x (sublist 0 i s)) ->
  sublist i n c = sublist i n s ->
  (0 < i -> Znth (i-1) c 0 = Znth (i-1) s 0) ->
  (i = 0 \/ Znth i c 0 <> Znth (i-1) c 0) ->
  NoDup (sublist 0 (u+1) (replace_Znth u (Znth i c 0) c)) /\
  increasing (sublist 0 (u+1) (replace_Znth u (Znth i c 0) c)) /\
  (forall x, In x (sublist 0 (u+1) (replace_Znth u (Znth i c 0) c))
    <-> In x (sublist 0 (i+1) s)) /\
  sublist (i+1) n (replace_Znth u (Znth i c 0) c) = sublist (i+1) n s /\
  Znth i (replace_Znth u (Znth i c 0) c) 0 = Znth i s 0.
Proof.
  intros s c u i n Hs Hc Hui Hin Hinc Hnd Hpi Hmem Htail Hprev Hnew.
  assert (Hui' : 0 <= u < Zlength c) by lia.
  assert (Hi : 0 <= i < Zlength s) by lia.
  assert (Hcur : Znth i c 0 = Znth i s 0).
  { apply (suffix_reads__candidate_dedup c s i n); try lia; assumption. }
  assert (Hstrict : forall x, In x (sublist 0 u c) -> x < Znth i c 0).
  { intros x Hx. destruct (Z.eq_dec i 0) as [Hz|Hz].
    - assert (u=0) by lia. subst u. rewrite Zsublist_nil in Hx by lia. contradiction.
    - assert (Hpos : 0 < i) by lia.
      assert (Hne : Znth i s 0 <> Znth (i-1) s 0).
      { rewrite <- Hcur, <- (Hprev Hpos). destruct Hnew; [lia|assumption]. }
      pose proof (proj2 (AUXLib.MonotonicList.mono_nondec_iff_increasing s) Hinc) as Hmono.
      assert (Hlast : Znth (i-1) s 0 < Znth i s 0).
      { specialize (Hmono (i-1) i ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
      assert (Hbound : Forall (fun y => y <= Znth (i-1) s 0) (sublist 0 i s)).
      { apply Forall_sublist_by_Znth_local; try lia.
        intros k Hk. apply (proj2 (AUXLib.MonotonicList.mono_nondec_iff_increasing s) Hinc); lia. }
      apply Hmem in Hx. rewrite Forall_forall in Hbound.
      specialize (Hbound x Hx). rewrite Hcur. lia. }
  rewrite replace_prefix_snoc__candidate_dedup by lia.
  split.
  - apply nodup_snoc__candidate_dedup; [exact Hnd|]. intros x Hx. specialize (Hstrict x Hx). lia.
  - split.
    + apply (proj2 (AUXLib.MonotonicList.increasing_app _ _)).
      split; [exact Hpi|]. split; [simpl; exact I|].
      intros x y Hx Hy. simpl in Hy. destruct Hy as [Hy|Hy]; [subst|contradiction].
      specialize (Hstrict x Hx). lia.
    + split.
      * intro x. rewrite prefix_snoc__candidate_dedup by lia.
        rewrite !in_app_iff. rewrite <- Hcur. rewrite Hmem. tauto.
      * split.
        -- rewrite (replace_sublist_away__candidate_dedup c u (Znth i c 0) (i+1) n) by lia.
           apply sublist_eq_from_Znth; try lia.
           intros k Hk. apply (suffix_reads__candidate_dedup c s i n); try lia; assumption.
        -- destruct (Z.eq_dec u i) as [He|He].
           ++ subst u. rewrite Znth_replace_Znth_Same by lia. exact Hcur.
           ++ rewrite Znth_replace_Znth_Diff by lia. exact Hcur.
Qed.
Lemma sorted_dedup_duplicate__candidate_dedup : forall (s c:list Z) u i n,
  Zlength s = n -> Zlength c = n -> 0 <= u <= i -> 0 < i < n ->
  (forall x, In x (sublist 0 u c) <-> In x (sublist 0 i s)) ->
  sublist i n c = sublist i n s ->
  Znth (i-1) c 0 = Znth (i-1) s 0 -> Znth i c 0 = Znth (i-1) c 0 ->
  (forall x, In x (sublist 0 u c) <-> In x (sublist 0 (i+1) s)) /\
  sublist (i+1) n c = sublist (i+1) n s /\ Znth i c 0 = Znth i s 0.
Proof.
  intros s c u i n Hs Hc Hui Hi Hmem Htail Hprev Hdup.
  assert (Hcur : Znth i c 0 = Znth i s 0).
  { apply (suffix_reads__candidate_dedup c s i n); try lia; assumption. }
  assert (Hseen : In (Znth i s 0) (sublist 0 i s)).
  { rewrite <- Hcur, Hdup, Hprev.
    rewrite <- (Znth_sublist0 0 (i-1) i s) by lia.
    apply index_in__candidate_dedup. rewrite Zlength_sublist by lia. lia. }
  split.
  - intro x. rewrite prefix_snoc__candidate_dedup by lia.
    rewrite in_app_iff. simpl. rewrite Hmem. split; [tauto|].
    intros [H|[H|H]]; [exact H|subst; exact Hseen|contradiction].
  - split.
    + apply sublist_eq_from_Znth; try lia.
      intros k Hk. apply (suffix_reads__candidate_dedup c s i n); try lia; assumption.
    + exact Hcur.
Qed.
Lemma candidate_bounds_nonempty__candidate_dedup : forall (a:list Z) d n,
  Zlength a = n -> 1 <= n -> 1 <= d <= 100 ->
  (forall k, 0 <= k < n -> 0 <= Znth k a 0 <= 4000000) ->
  (forall x, In x (DepartureCandidates a d) -> 0 <= x <= 4000099).
Proof.
  intros a d n Hlen Hn Hd Ha x Hx.
  unfold DepartureCandidates in Hx. apply in_flat_map in Hx.
  destruct Hx as [v [Hv Hx]]. apply (proj2 (In_Zrange v (v+d) x)) in Hx.
  apply In_nth with (d:=0) in Hv. destruct Hv as [k [Hk Heq]].
  assert (Hki : 0 <= Z.of_nat k < n) by (rewrite <- Hlen, Zlength_correct; lia).
  specialize (Ha (Z.of_nat k) Hki).
  unfold Znth in Ha. rewrite Nat2Z.id, Heq in Ha. lia.
Qed.
Lemma dedup_exit__candidate_dedup : forall (a s c:list Z) d n count u i,
  Zlength a = n -> 1 <= n <= 500 -> 1 <= d <= 100 -> count = n*d ->
  Zlength s = count -> Zlength c = count -> i = count -> 0 <= u <= i ->
  Permutation (DepartureCandidates a d) s ->
  (forall x, In x (sublist 0 u c) <-> In x (sublist 0 i s)) ->
  (forall k, 0 <= k < n -> 0 <= Znth k a 0 <= 4000000) ->
  1 <= u /\
  (forall x, In x (sublist 0 u c) <-> In x (DepartureCandidates a d)) /\
  (forall k, 0 <= k < u -> 0 <= Znth k c 0 <= 4000099).
Proof.
  intros a s c d n count u i Ha Hn Hd Hcount Hs Hc Hi Hu Hp Hmem Hbounds.
  assert (Hcountpos : 1 <= count) by nia.
  assert (Hmem' : forall x, In x (sublist 0 u c) <-> In x (DepartureCandidates a d)).
  { intro x. rewrite Hmem, (sublist_self s i) by lia.
    split; intro Hx.
    - eapply Permutation_in; [apply Permutation_sym; exact Hp|exact Hx].
    - eapply Permutation_in; eauto. }
  split.
  - destruct (Z.eq_dec u 0) as [Hz|Hz]; [|lia].
    assert (Hin : In (Znth 0 s 0) (sublist 0 u c)).
    { apply Hmem. rewrite sublist_self by lia.
      apply index_in__candidate_dedup. lia. }
    subst u. rewrite Zsublist_nil in Hin by lia. contradiction.
  - split; [exact Hmem'|]. intros k Hk.
    apply (candidate_bounds_nonempty__candidate_dedup a d n); try lia; try assumption.
    apply Hmem'. rewrite <- (Znth_sublist0 0 k u c) by lia.
    apply index_in__candidate_dedup. rewrite Zlength_sublist by lia. lia.
Qed.
Lemma students_before_zero__candidate_dedup : forall (a:list Z),
  Forall (fun x => 0 <= x) a -> StudentsBy a (-1) = [].
Proof.
  intros a Ha. unfold StudentsBy. induction Ha as [|x a Hx Ha IH]; simpl.
  - reflexivity.
  - rewrite (proj2 (Z.leb_gt x (-1)) ltac:(lia)). exact IH.
Qed.
Lemma best_empty__candidate_dedup : forall a d events,
  BestCompletedDeparture a d events 0 2000000000000000000.
Proof.
  intros a d events. unfold BestCompletedDeparture, min_value_of_subset, min_object_of_subset.
  exists 2000000000000000000. split; [split|reflexivity].
  - left. reflexivity.
  - intros value [Hvalue|[departures [boarded [Hschedule [Hnonempty [Hin Hvalue]]]]]].
    + subst value. lia.
    + rewrite Zsublist_nil in Hin by lia. contradiction.
Qed.
Lemma constant_minimum__candidate_dedup : forall (P:Z->Prop) (f:Z->Z) z v,
  (exists x, P x) -> (forall x, P x -> f x = z) ->
  (min_value_of_subset Z.le P f v <-> v = z).
Proof.
  intros P f z v Hex Hf. unfold min_value_of_subset, min_object_of_subset.
  change ((exists x, (P x /\ (forall y, P y -> f x <= f y)) /\ f x = v) <-> v = z).
  split.
  - intros [x [[Hx Hmin] Heq]]. rewrite Hf in Heq by exact Hx. lia.
  - intros ->. destruct Hex as [x Hx]. exists x. split; [split|].
    + exact Hx.
    + intros y Hy. rewrite (Hf x Hx), (Hf y Hy). lia.
    + apply Hf. exact Hx.
Qed.
Lemma sentinel_hull__candidate_dedup : forall sums,
  HullEnvelope [] [] sums [0] [0] [] [] 0 0 1 (-1).
Proof.
  intros sums. unfold HullEnvelope.
  cbn [sublist Znth].
  split; [reflexivity|].
  split; [constructor; [lia|constructor]|].
  split; [constructor; [lia|constructor]|].
  split; [constructor|].
  split; [constructor|].
  split; [exact I|].
  split; [intros k Hk Hkk; lia|].
  intros query value Hquery.
  assert (HL : min_value_of_subset Z.le (fun index : Z => 0 <= index < 1)
    (fun index => Znth index [0] 0 * query + Znth index [0] 0) value <-> value=0).
  { apply constant_minimum__candidate_dedup.
    - exists 0. lia.
    - intros index Hi. assert (index=0) by lia. subst index. reflexivity. }
  assert (HR : min_value_of_subset Z.le (fun previous : Z => previous = -1 \/ 0 <= previous < 0)
    (fun previous => if previous =? -1 then 0 else
       Znth previous [] 0 + Znth (Znth previous [] 0) sums 0 - Znth previous [] 0 * query) value <-> value=0).
  { apply constant_minimum__candidate_dedup.
    - exists (-1). left. reflexivity.
    - intros previous [Hp|Hp]; [subst previous; reflexivity|lia]. }
  exact (iff_trans HL (iff_sym HR)).
Qed.
Lemma sum_nonnegative__hull_insertion (l : list Z) :
  Forall (fun x => 0 <= x) l -> 0 <= sum l.
Proof.
  intro H; induction H as [|a l Ha Hl IH].
  - change (0 <= 0); lia.
  - change (0 <= a + ListLib.sum l); lia.
Qed.
Lemma constant_boarding__hull_insertion (l : list Z) (t : Z) :
  Forall (fun a => a <= t) l ->
  Forall2 (fun a d => a <= d /\ List.In d (t :: List.nil))
    l (List.map (fun _ => t) l).
Proof.
  intro H; induction H.
  - constructor.
  - cbn [List.map]; constructor; [split; [assumption | left; reflexivity] | assumption].
Qed.
Lemma constant_waiting__hull_insertion (l : list Z) (t : Z) :
  TotalWaiting l (List.map (fun _ => t) l) + sum l = t * Zlength l.
Proof.
  induction l as [|a l IH].
  - unfold TotalWaiting; cbn [List.map List.combine ListLib.sum fold_right]; rewrite Zlength_nil; lia.
  - unfold TotalWaiting, ListLib.sum in *.
    cbn [List.map List.combine fst snd ListLib.sum fold_right].
    rewrite Zlength_cons.
    nia.
Qed.
Lemma singleton_shuttle__hull_insertion (l : list Z) (duration t : Z) :
  0 <= t -> Forall (fun a => a <= t) l ->
  ShuttleSchedule l duration (t :: List.nil) (List.map (fun _ => t) l).
Proof.
  intros Ht Hl.
  unfold ShuttleSchedule.
  split.
  - constructor; [exact Ht | constructor].
  - split.
    + intros trip Htrip.
      rewrite Zlength_cons, Zlength_nil in Htrip; lia.
    + exact (constant_boarding__hull_insertion l t Hl).
Qed.
Lemma students_by_time__hull_insertion (l : list Z) (t : Z) :
  Forall (fun a => a <= t) (StudentsBy l t).
Proof.
  unfold StudentsBy.
  apply Forall_forall.
  intros a Ha.
  apply filter_In in Ha.
  destruct Ha as [_ Ha].
  apply Z.leb_le; exact Ha.
Qed.
Lemma departure_singleton_bound__hull_insertion
    (arrivals : list Z) (duration t cost : Z) :
  0 <= t -> DepartureMinimum arrivals duration t cost ->
  cost + ListLib.sum (StudentsBy arrivals t) <=
    t * Zlength (StudentsBy arrivals t).
Proof.
  intros Ht Hmin.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hmin.
  destruct Hmin as [schedule [[Hschedule Hleast] Hvalue]].
  assert (Hsingle : ShuttleSchedule (StudentsBy arrivals t) duration
    (t :: List.nil) (List.map (fun _ => t) (StudentsBy arrivals t))).
  { exact (singleton_shuttle__hull_insertion (StudentsBy arrivals t) duration t Ht
      (students_by_time__hull_insertion arrivals t)). }
  specialize (Hleast ((t :: List.nil), (List.map (fun _ => t) (StudentsBy arrivals t)))).
  cbn [fst snd] in Hleast.
  assert (Hdomain : ShuttleSchedule (StudentsBy arrivals t) duration
    (t :: List.nil) (List.map (fun _ => t) (StudentsBy arrivals t)) /\
    t :: List.nil <> List.nil /\ last (t :: List.nil) 0 = t).
  { split; [exact Hsingle | split; [discriminate | reflexivity]]. }
  specialize (Hleast Hdomain).
  pose proof (constant_waiting__hull_insertion (StudentsBy arrivals t) t) as Hwait.
  rewrite Hvalue in Hleast.
  lia.
Qed.
Lemma forall_index__hull_insertion (P : Z -> Prop) (l : list Z) (j d : Z) :
  Forall P l -> 0 <= j < Zlength l -> P (Znth j l d).
Proof.
  intros Hall Hj.
  apply (proj1 (Forall_forall P l) Hall).
  unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in Hj; lia.
Qed.
Lemma nonnegative_list_from_indices__hull_insertion (l : list Z) :
  (forall j, 0 <= j < Zlength l -> 0 <= Znth j l 0) ->
  Forall (fun a => 0 <= a) l.
Proof.
  induction l as [|a l IH]; intro H.
  - constructor.
  - constructor.
    + specialize (H 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia)).
      change (0 <= a) in H; exact H.
    + apply IH; intros j Hj.
      specialize (H (j + 1) ltac:(rewrite Zlength_cons; lia)).
      unfold Znth in H |- *.
      assert (Heq : Z.to_nat (j + 1) = S (Z.to_nat j)) by lia.
      rewrite Heq in H; cbn [nth] in H; exact H.
Qed.
Lemma forall_firstn__hull_insertion (P : Z -> Prop) (l : list Z) (n : nat) :
  Forall P l -> Forall P (firstn n l).
Proof.
  revert l; induction n as [|n IH]; intros l H.
  - constructor.
  - destruct l as [|a l].
    + constructor.
    + inversion H; subst.
      cbn [firstn]; constructor; [assumption | apply IH; assumption].
Qed.
Lemma prefix_nonnegative__hull_insertion (l : list Z) (k : Z) :
  Forall (fun a => 0 <= a) l -> 0 <= ListLib.sum (sublist 0 k l).
Proof.
  intro H.
  apply sum_nonnegative__hull_insertion.
  unfold sublist; cbn [Z.to_nat skipn].
  apply forall_firstn__hull_insertion; exact H.
Qed.
Lemma later_students_excluded__hull_insertion (l : list Z) (a t : Z) :
  increasing_aux l a -> t < a ->
  filter (fun x => x <=? t) l = List.nil.
Proof.
  revert a; induction l as [|b l IH]; intros a Hinc Ht.
  - reflexivity.
  - cbn [increasing_aux] in Hinc.
    destruct Hinc as [Hab Hinc].
    assert (Hbt : (b <=? t) = false) by (apply Z.leb_gt; lia).
    cbn [filter]; rewrite Hbt.
    exact (IH b Hinc ltac:(lia)).
Qed.
Lemma students_prefix_nat__hull_insertion (l : list Z) (t : Z) :
  increasing l ->
  filter (fun x => x <=? t) l =
    firstn (length (filter (fun x => x <=? t) l)) l.
Proof.
  induction l as [|a l IH]; intro Hinc.
  - reflexivity.
  - change (increasing_aux l a) in Hinc.
    pose proof (increasing_aux_tail_increasing l a Hinc) as Htail.
    destruct (a <=? t) eqn:Hat.
    + cbn [filter]; rewrite Hat.
      cbn [length firstn].
      f_equal; exact (IH Htail).
    + apply Z.leb_gt in Hat.
      pose proof (later_students_excluded__hull_insertion l a t Hinc Hat) as Hnone.
      cbn [filter]; rewrite (proj2 (Z.leb_gt a t) Hat), Hnone.
      reflexivity.
Qed.
Lemma students_prefix__hull_insertion (l : list Z) (t : Z) :
  increasing l ->
  StudentsBy l t = sublist 0 (Zlength (StudentsBy l t)) l.
Proof.
  intro Hinc.
  unfold sublist; cbn [Z.to_nat skipn].
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  unfold StudentsBy.
  exact (students_prefix_nat__hull_insertion l t Hinc).
Qed.
Lemma coefficient_bound__hull_insertion
    (arrivals sums events costs boarded : list Z) (duration upto e : Z) :
  increasing arrivals -> Zlength arrivals <= 500 ->
  ArrivalPrefixSums arrivals sums (Zlength arrivals) ->
  DepartureTable arrivals duration events costs boarded upto ->
  0 <= e < upto -> 0 <= Znth e events 0 <= 4000099 ->
  Znth e costs 0 + Znth (Znth e boarded 0) sums 0 <= 4000000000.
Proof.
  intros Hinc Hlen Hprefix Htable He Htime.
  destruct (Htable e He) as [Hb [Hbr [Hcost Hmin]]].
  pose proof (departure_singleton_bound__hull_insertion arrivals duration
    (Znth e events 0) (Znth e costs 0) ltac:(lia) Hmin) as Hbound.
  pose proof (students_prefix__hull_insertion arrivals (Znth e events 0) Hinc) as Hsp.
  rewrite <- Hb in Hbound, Hsp.
  specialize (Hprefix (Znth e boarded 0) ltac:(lia)).
  rewrite Hprefix, <- Hsp.
  nia.
Qed.
Lemma eligible_minimum_exists__hull_insertion (f : Z -> Z) (e : Z) :
  0 <= e -> exists v,
    min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e) f v.
Proof.
  intro He.
  assert (Hex : exists a, (a = -1 \/ 0 <= a < e) /\
      forall b, b = -1 \/ 0 <= b < e -> f a <= f b).
  {
    remember (Z.to_nat e) as n eqn:Hn.
    assert (Heq : e = Z.of_nat n) by lia.
    rewrite Heq; clear Heq He Hn e.
    induction n as [|n [a [Ha Hleast]]].
    - exists (-1); split; [left; reflexivity |].
      intros b [-> | Hb]; [lia | cbn in Hb; lia].
    - destruct (Z_le_dec (f (Z.of_nat n)) (f a)) as [Hnew | Hold].
      + exists (Z.of_nat n); split; [right; lia |].
        intros b Hb.
        destruct (Z.eq_dec b (Z.of_nat n)) as [-> | Hne]; [lia |].
        assert (Hbold : b = -1 \/ 0 <= b < Z.of_nat n) by (destruct Hb; [left | right]; lia).
        pose proof (Hleast b Hbold); lia.
      + exists a; split.
        * destruct Ha; [left | right]; lia.
        * intros b Hb.
          destruct (Z.eq_dec b (Z.of_nat n)) as [-> | Hne]; [lia |].
          apply Hleast; destruct Hb; [left | right]; lia.
  }
  destruct Hex as [a [Ha Hleast]].
  exists (f a).
  unfold min_value_of_subset, min_object_of_subset.
  exists a; split; [split; assumption | reflexivity].
Qed.
Lemma dominated_eligible_extension__hull_insertion (f : Z -> Z) (e v : Z) :
  0 <= e ->
  (forall w, min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e) f w ->
    w <= f e) ->
  (min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e) f v <->
   min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e + 1) f v).
Proof.
  intros He Hdom; split.
  - intro Hold.
    pose proof (Hdom v Hold) as Hnew.
    unfold min_value_of_subset, min_object_of_subset in Hold |- *.
    destruct Hold as [a [[Ha Hleast] Hvalue]].
    exists a; split; [split | exact Hvalue].
    + destruct Ha; [left | right]; lia.
    + intros b Hb.
      destruct (Z.eq_dec b e) as [-> | Hne]; [rewrite Hvalue; exact Hnew |].
      apply Hleast; destruct Hb; [left | right]; lia.
  - intro Hextended.
    destruct (eligible_minimum_exists__hull_insertion f e He) as [w Hold].
    pose proof (Hdom w Hold) as Hnew.
    assert (Heq : v = w).
    {
      unfold min_value_of_subset, min_object_of_subset in Hextended, Hold.
      destruct Hextended as [b [[Hb Hleastb] Hvalueb]].
      destruct Hold as [a [[Ha Hleasta] Hvaluea]].
      assert (Haext : a = -1 \/ 0 <= a < e + 1) by (destruct Ha; [left | right]; lia).
      pose proof (Hleastb a Haext) as Hvw.
      destruct (Z.eq_dec b e) as [-> | Hne].
      - lia.
      - assert (Hbold : b = -1 \/ 0 <= b < e) by (destruct Hb; [left | right]; lia).
        pose proof (Hleasta b Hbold); lia.
    }
    rewrite Heq; exact Hold.
Qed.
Lemma equal_slope_discard__hull_insertion
    (costs boarded sums slopes intercepts : list Z) (e h t qfloor : Z) :
  0 <= e -> 0 <= h < t -> Zlength slopes = t ->
  Znth (t - 1) slopes 0 = - Znth e boarded 0 ->
  Znth (t - 1) intercepts 0 <= Znth e costs 0 + Znth (Znth e boarded 0) sums 0 ->
  HullEnvelope costs boarded sums slopes intercepts List.nil List.nil e h t qfloor ->
  HullEnvelope costs boarded sums slopes intercepts List.nil List.nil (e + 1) h t qfloor.
Proof.
  intros He Hht Hlength Hslope Hintercept Henv.
  unfold HullEnvelope in Henv |- *.
  destruct Henv as (Hlen & Hs & Hb & Hes & Heb & Hdec & Hconv & Hminimum).
  split; [exact Hlen |].
  split; [exact Hs |].
  split; [exact Hb |].
  split; [exact Hes |].
  split; [exact Heb |].
  split; [exact Hdec |].
  split; [exact Hconv |].
  intros query value Hquery.
  rewrite (Hminimum query value Hquery).
  apply dominated_eligible_extension__hull_insertion; [exact He |].
  intros w Hprior.
  pose proof (proj2 (Hminimum query w Hquery) Hprior) as Hactive.
  repeat rewrite app_nil_r in Hactive.
  unfold min_value_of_subset, min_object_of_subset in Hactive.
  destruct Hactive as [a [[Ha Hleast] Hvalue]].
  assert (Hlast : 0 <= t - h - 1 < Zlength (sublist h t slopes)).
  { rewrite Zlength_sublist by lia; lia. }
  specialize (Hleast (t - h - 1) Hlast).
  rewrite Hvalue in Hleast.
  rewrite !Znth_sublist in Hleast by lia.
  replace (t - h - 1 + h) with (t - 1) in Hleast by lia.
  rewrite Hslope in Hleast.
  assert (Hsentinel : (e =? -1) = false) by (apply Z.eqb_neq; lia).
  rewrite Hsentinel.
  lia.
Qed.
Lemma students_count_monotone__hull_insertion (l : list Z) (u v : Z) :
  u <= v -> Zlength (StudentsBy l u) <= Zlength (StudentsBy l v).
Proof.
  intro Huv; unfold StudentsBy.
  induction l as [|a l IH].
  - rewrite !Zlength_nil; lia.
  - cbn [filter].
    destruct (a <=? u) eqn:Hau; destruct (a <=? v) eqn:Hav.
    + rewrite !Zlength_cons; lia.
    + apply Z.leb_le in Hau; apply Z.leb_gt in Hav; lia.
    + rewrite Zlength_cons; lia.
    + exact IH.
Qed.
Lemma increasing_indices__hull_insertion (l : list Z) (p q : Z) :
  increasing l -> 0 <= p <= q -> q < Zlength l ->
  Znth p l 0 <= Znth q l 0.
Proof.
  revert p q; induction l as [|a l IH]; intros p q Hinc Hpq Hq.
  - rewrite Zlength_nil in Hq; lia.
  - change (increasing_aux l a) in Hinc.
    destruct (Z.eq_dec p 0) as [-> | Hp].
    + rewrite Znth0_cons.
      destruct (Z.eq_dec q 0) as [-> | Hq0]; [rewrite Znth0_cons; lia |].
      rewrite Znth_cons by lia.
      apply (increasing_aux_head_le_all_In l a (Znth (q - 1) l 0) Hinc).
      unfold Znth; apply nth_In.
      rewrite Zlength_cons, Zlength_correct in Hq; lia.
    + rewrite !Znth_cons by lia.
      apply IH.
      * exact (increasing_aux_tail_increasing l a Hinc).
      * lia.
      * rewrite Zlength_cons in Hq; lia.
Qed.
Lemma envelope_last_slope_bound__hull_insertion
    (costs boarded sums slopes intercepts : list Z) (e h t floor b : Z) :
  0 <= e -> 0 <= b -> 0 <= h < t ->
  Zlength slopes = t -> Zlength intercepts = t ->
  (forall p, 0 <= p < e ->
    0 <= Znth p costs 0 + Znth (Znth p boarded 0) sums 0 /\ Znth p boarded 0 <= b) ->
  HullEnvelope costs boarded sums slopes intercepts List.nil List.nil e h t floor ->
  -b <= Znth (t - 1) slopes 0.
Proof.
  intros He Hb Hht Hsl Hib Hpriorbounds Henv.
  unfold HullEnvelope in Henv.
  destruct Henv as (_ & _ & Hintercepts & _ & _ & _ & _ & Hminimum).
  set (q := Z.max floor 4000000001).
  assert (Hqfloor : floor <= q) by (unfold q; apply Z.le_max_l).
  assert (Hqbig : 4000000001 <= q) by (unfold q; apply Z.le_max_r).
  set (f := fun p : Z => if p =? -1 then 0 else
    Znth p costs 0 + Znth (Znth p boarded 0) sums 0 - Znth p boarded 0 * q).
  destruct (eligible_minimum_exists__hull_insertion f e He) as [v Hprior].
  pose proof (proj2 (Hminimum q v Hqfloor) Hprior) as Hactive.
  assert (Hlower : -b * q <= v).
  {
    unfold min_value_of_subset, min_object_of_subset in Hprior.
    destruct Hprior as [p [[Hp Hleast] Hvalue]].
    destruct Hp as [-> | Hp].
    - change (0 = v) in Hvalue; nia.
    - destruct (Hpriorbounds p Hp) as [Hcost Hboard].
      assert (Hne : (p =? -1) = false) by (apply Z.eqb_neq; lia).
      unfold f in Hvalue; rewrite Hne in Hvalue; nia.
  }
  repeat rewrite app_nil_r in Hactive.
  unfold min_value_of_subset, min_object_of_subset in Hactive.
  destruct Hactive as [a [[Ha Hleast] Hvalue]].
  assert (Hlast : 0 <= t - h - 1 < Zlength (sublist h t slopes)).
  { rewrite Zlength_sublist by lia; lia. }
  specialize (Hleast (t - h - 1) Hlast).
  rewrite Hvalue in Hleast.
  rewrite !Znth_sublist in Hleast by lia.
  replace (t - h - 1 + h) with (t - 1) in Hleast by lia.
  pose proof (forall_index__hull_insertion (fun x => 0 <= x <= 4000000000)
    intercepts (t - 1) 0 Hintercepts ltac:(lia)) as Hintercept.
  cbv beta in Hintercept.
  nia.
Qed.
Lemma minimum_extend_index__hull_insertion
    (f g : Z -> Z) (n w c : Z) :
  0 <= n -> (forall j, 0 <= j < n -> g j = f j) -> g n = c ->
  min_value_of_subset Z.le (fun j => 0 <= j < n) f w ->
  min_value_of_subset Z.le (fun j => 0 <= j < n + 1) g (Z.min w c).
Proof.
  intros Hn Hsame Hnew Hmin.
  unfold min_value_of_subset, min_object_of_subset in Hmin |- *.
  destruct Hmin as [a [[Ha Hleast] Hvalue]].
  change (0 <= a < n) in Ha.
  destruct (Z_le_dec w c) as [Hwc | Hcw].
  - rewrite Z.min_l by lia.
    exists a; split.
    + split; [change (0 <= a < n + 1); lia |].
      intros j Hj; change (0 <= j < n + 1) in Hj.
      destruct (Z.eq_dec j n) as [-> | Hjne].
      * rewrite Hsame by exact Ha; rewrite Hnew, Hvalue; exact Hwc.
      * rewrite !Hsame by lia; apply Hleast; change (0 <= j < n); lia.
    + rewrite Hsame by exact Ha; exact Hvalue.
  - rewrite Z.min_r by lia.
    exists n; split.
    + split; [change (0 <= n < n + 1); lia |].
      intros j Hj; change (0 <= j < n + 1) in Hj.
      destruct (Z.eq_dec j n) as [-> | Hjne]; [lia |].
      rewrite Hnew, Hsame by lia.
      pose proof (Hleast j ltac:(change (0 <= j < n); lia)); lia.
    + exact Hnew.
Qed.
Lemma minimum_extend_eligible__hull_insertion (f : Z -> Z) (e w : Z) :
  0 <= e ->
  min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e) f w ->
  min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e + 1) f (Z.min w (f e)).
Proof.
  intros He Hmin.
  unfold min_value_of_subset, min_object_of_subset in Hmin |- *.
  destruct Hmin as [a [[Ha Hleast] Hvalue]].
  change (a = -1 \/ 0 <= a < e) in Ha.
  destruct (Z_le_dec w (f e)) as [Hwe | Hew].
  - rewrite Z.min_l by lia.
    exists a; split.
    + split.
      * change (a = -1 \/ 0 <= a < e + 1); destruct Ha; [left | right]; lia.
      * intros p Hp; change (p = -1 \/ 0 <= p < e + 1) in Hp.
        destruct (Z.eq_dec p e) as [-> | Hpe]; [lia |].
        apply Hleast; change (p = -1 \/ 0 <= p < e); destruct Hp; [left | right]; lia.
    + exact Hvalue.
  - rewrite Z.min_r by lia.
    exists e; split.
    + split.
      * change (e = -1 \/ 0 <= e < e + 1); right; lia.
      * intros p Hp; change (p = -1 \/ 0 <= p < e + 1) in Hp.
        destruct (Z.eq_dec p e) as [-> | Hpe]; [lia |].
        assert (Hpold : p = -1 \/ 0 <= p < e) by (destruct Hp; [left | right]; lia).
        pose proof (Hleast p Hpold); lia.
    + reflexivity.
Qed.
Lemma minima_equal__hull_insertion {A : Type} (P : A -> Prop) (f : A -> Z) (u v : Z) :
  min_value_of_subset Z.le P f u -> min_value_of_subset Z.le P f v -> u = v.
Proof.
  unfold min_value_of_subset, min_object_of_subset.
  intros [a [[Ha Hleasta] Hvaluea]] [b [[Hb Hleastb] Hvalueb]].
  pose proof (Hleasta b Hb); pose proof (Hleastb a Ha); lia.
Qed.
Lemma eligible_envelope_extension__hull_insertion
    (costs boarded sums slopes intercepts : list Z) (e h t floor m c : Z) :
  0 <= e -> 0 <= h <= t -> Zlength slopes = t -> Zlength intercepts = t ->
  m = - Znth e boarded 0 -> c = Znth e costs 0 + Znth (Znth e boarded 0) sums 0 ->
  -500 <= m <= 0 -> 0 <= c <= 4000000000 ->
  strict_decreasing (sublist h t slopes ++ (m :: List.nil)) ->
  HullEnvelope costs boarded sums slopes intercepts List.nil List.nil e h t floor ->
  HullEnvelope costs boarded sums slopes intercepts (m :: List.nil) (c :: List.nil)
    (e + 1) h t floor.
Proof.
  intros He Hht Hsl Hib Hm Hc Hmb Hcb Hnewdec Henv.
  unfold HullEnvelope in Henv |- *.
  destruct Henv as (Hlen & Hs & Hb & Hes & Heb & Hdec & Hconv & Hminimum).
  split; [rewrite !Zlength_cons, !Zlength_nil; reflexivity |].
  split; [exact Hs |].
  split; [exact Hb |].
  split; [constructor; [exact Hmb | constructor] |].
  split; [constructor; [exact Hcb | constructor] |].
  split; [exact Hnewdec |].
  split; [exact Hconv |].
  intros query value Hquery.
  repeat rewrite app_nil_r in Hminimum.
  set (f := fun p : Z => if p =? -1 then 0 else
    Znth p costs 0 + Znth (Znth p boarded 0) sums 0 - Znth p boarded 0 * query).
  destruct (eligible_minimum_exists__hull_insertion f e He) as [w Hold].
  pose proof (proj2 (Hminimum query w Hquery) Hold) as Hactiveold.
  pose proof (minimum_extend_eligible__hull_insertion f e w He Hold) as Hpriornew.
  assert (Hfe : f e = m * query + c).
  { unfold f; assert (Hne : (e =? -1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hne, Hm, Hc; ring. }
  rewrite Hfe in Hpriornew.
  set (oldm := sublist h t slopes).
  set (oldc := sublist h t intercepts).
  assert (Hlengths : Zlength oldm = Zlength oldc).
  { unfold oldm, oldc; rewrite !Zlength_sublist by lia; reflexivity. }
  assert (Hactivenew : min_value_of_subset Z.le
    (fun j => 0 <= j < Zlength (oldm ++ (m :: List.nil)))
    (fun j => Znth j (oldm ++ (m :: List.nil)) 0 * query +
      Znth j (oldc ++ (c :: List.nil)) 0) (Z.min w (m * query + c))).
  {
    rewrite Zlength_app_cons.
    eapply (minimum_extend_index__hull_insertion
      (fun j => Znth j oldm 0 * query + Znth j oldc 0)
      (fun j => Znth j (oldm ++ (m :: List.nil)) 0 * query +
        Znth j (oldc ++ (c :: List.nil)) 0)
      (Zlength oldm) w (m * query + c)).
    - apply Zlength_nonneg.
    - intros j Hj; rewrite !app_Znth1 by lia; reflexivity.
    - rewrite !app_Znth2 by lia.
      replace (Zlength oldm - Zlength oldm) with 0 by lia.
      replace (Zlength oldm - Zlength oldc) with 0 by lia.
      rewrite !Znth0_cons; reflexivity.
    - exact Hactiveold.
  }
  split; intro Hv.
  - assert (Hvalue : value = Z.min w (m * query + c)).
    { eapply minima_equal__hull_insertion; [exact Hv | exact Hactivenew]. }
    rewrite Hvalue; exact Hpriornew.
  - assert (Hvalue : value = Z.min w (m * query + c)).
    { eapply minima_equal__hull_insertion; [exact Hv | exact Hpriornew]. }
    rewrite Hvalue; exact Hactivenew.
Qed.
Lemma strict_decreasing_aux_append__hull_insertion (l : list Z) (x m : Z) :
  strict_decreasing_aux l x -> m < last (x :: l) 0 ->
  strict_decreasing_aux (l ++ (m :: List.nil)) x.
Proof.
  revert x; induction l as [|a l IH]; intros x Hdec Hlast.
  - cbn [List.app strict_decreasing_aux]; split; [exact Hlast | exact I].
  - cbn [strict_decreasing_aux] in Hdec; destruct Hdec as [Hax Htail].
    cbn [List.app strict_decreasing_aux]; split; [exact Hax |].
    apply (IH a Htail).
    change (m < last (a :: l) 0) in Hlast; exact Hlast.
Qed.
Lemma strict_decreasing_append__hull_insertion (l : list Z) (m : Z) :
  l <> List.nil -> strict_decreasing l -> m < last l 0 ->
  strict_decreasing (l ++ (m :: List.nil)).
Proof.
  destruct l as [|a l]; intros Hne Hdec Hlast; [contradiction |].
  change (strict_decreasing_aux (l ++ (m :: List.nil)) a).
  exact (strict_decreasing_aux_append__hull_insertion l a m Hdec Hlast).
Qed.
Lemma last_as_index__hull_insertion (l : list Z) :
  l <> List.nil -> last l 0 = Znth (Zlength l - 1) l 0.
Proof.
  induction l as [|a l IH]; intro Hne; [contradiction |].
  destruct l as [|b l].
  - replace (Zlength (a :: List.nil) - 1) with 0 by
      (rewrite Zlength_cons, Zlength_nil; lia).
    reflexivity.
  - assert (Hpos : 0 < Zlength (b :: l)).
    { rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia. }
    assert (Hindex : Zlength (a :: b :: l) - 1 = Zlength (b :: l)).
    { rewrite (Zlength_cons a (b :: l)); lia. }
    rewrite Hindex, Znth_cons by lia.
    change (last (b :: l) 0 = Znth (Zlength (b :: l) - 1) (b :: l) 0).
    apply IH; discriminate.
Qed.
Lemma table_prior_bounds__hull_insertion
    (arrivals sums events costs boarded : list Z) (duration upto unique e : Z) :
  Forall (fun a => 0 <= a) arrivals ->
  ArrivalPrefixSums arrivals sums (Zlength arrivals) ->
  DepartureTable arrivals duration events costs boarded upto ->
  0 <= e < upto -> upto <= unique <= Zlength events ->
  increasing (sublist 0 unique events) ->
  forall p, 0 <= p < e ->
    0 <= Znth p costs 0 + Znth (Znth p boarded 0) sums 0 /\
    Znth p boarded 0 <= Znth e boarded 0.
Proof.
  intros Hnonnegative Hprefix Htable He Hu Hinc p Hp.
  destruct (Htable p ltac:(lia)) as [Hbp [Hpr [Hpc Hpm]]].
  destruct (Htable e He) as [Hbe [Her [Hec Hem]]].
  split.
  - pose proof (prefix_nonnegative__hull_insertion arrivals (Znth p boarded 0)
      Hnonnegative) as Hsum.
    specialize (Hprefix (Znth p boarded 0) ltac:(lia)); rewrite Hprefix; lia.
  - assert (Htimes : Znth p events 0 <= Znth e events 0).
    {
      pose proof (increasing_indices__hull_insertion (sublist 0 unique events)
        p e Hinc ltac:(lia) ltac:(rewrite Zlength_sublist0 by lia; lia)) as Horder.
      rewrite !Znth_sublist0 in Horder by lia; exact Horder.
    }
    pose proof (students_count_monotone__hull_insertion arrivals
      (Znth p events 0) (Znth e events 0) Htimes) as Hcounts.
    rewrite <- Hbp, <- Hbe in Hcounts; exact Hcounts.
Qed.
Lemma minimum_mutual_domination__hull_insertion {A B : Type}
    (P : A -> Prop) (Q : B -> Prop) (f : A -> Z) (g : B -> Z) (v : Z) :
  (forall a, P a -> exists b, Q b /\ g b <= f a) ->
  (forall b, Q b -> exists a, P a /\ f a <= g b) ->
  (min_value_of_subset Z.le P f v <-> min_value_of_subset Z.le Q g v).
Proof.
  intros Hab Hba.
  unfold min_value_of_subset, min_object_of_subset.
  split.
  - intros [a [[Ha Hleast] Hvalue]].
    destruct (Hab a Ha) as [b [Hb Hba_le]].
    destruct (Hba b Hb) as [a0 [Ha0 Ha0_le]].
    pose proof (Hleast a0 Ha0) as Ha_le.
    assert (Heq : g b = f a) by lia.
    exists b; split.
    + split; [exact Hb |].
      intros b' Hb'.
      destruct (Hba b' Hb') as [a' [Ha' Ha'_le]].
      pose proof (Hleast a' Ha'); lia.
    + lia.
  - intros [b [[Hb Hleast] Hvalue]].
    destruct (Hba b Hb) as [a [Ha Hab_le]].
    destruct (Hab a Ha) as [b0 [Hb0 Hb0_le]].
    pose proof (Hleast b0 Hb0) as Hb_le.
    assert (Heq : f a = g b) by lia.
    exists a; split.
    + split; [exact Ha |].
      intros a' Ha'.
      destruct (Hab a' Ha') as [b' [Hb' Hb'_le]].
      pose proof (Hleast b' Hb'); lia.
    + lia.
Qed.
Lemma minimum_drop_dominated_penultimate__hull_insertion
    (f g : Z -> Z) (n v : Z) :
  1 <= n -> (forall j, 0 <= j < n - 1 -> g j = f j) ->
  g (n - 1) = f n -> f n <= f (n - 1) ->
  (min_value_of_subset Z.le (fun j => 0 <= j < n + 1) f v <->
   min_value_of_subset Z.le (fun j => 0 <= j < n) g v).
Proof.
  intros Hn Hsame Hnew Hdom.
  apply minimum_mutual_domination__hull_insertion.
  - intros j Hj.
    destruct (Z_lt_dec j (n - 1)) as [Hjold | Hjlast].
    + exists j; split; [lia | rewrite Hsame by lia; lia].
    + exists (n - 1); split; [lia |].
      rewrite Hnew.
      assert (Hcases : j = n - 1 \/ j = n) by lia.
      destruct Hcases as [-> | ->]; lia.
  - intros j Hj.
    destruct (Z_lt_dec j (n - 1)) as [Hjold | Hjlast].
    + exists j; split; [lia | rewrite Hsame by lia; lia].
    + exists n; split; [lia |].
      assert (Hjeq : j = n - 1) by lia.
      rewrite Hjeq, Hnew; lia.
Qed.
Lemma envelope_minimum_append__hull_insertion
    (costs boarded sums slopes intercepts : list Z) (e h t floor m c : Z) :
  0 <= e -> 0 <= h <= t -> Zlength slopes = t -> Zlength intercepts = t ->
  m = - Znth e boarded 0 -> c = Znth e costs 0 + Znth (Znth e boarded 0) sums 0 ->
  (forall query value, floor <= query ->
    (min_value_of_subset Z.le
      (fun j => 0 <= j < Zlength (sublist h t slopes))
      (fun j => Znth j (sublist h t slopes) 0 * query +
        Znth j (sublist h t intercepts) 0) value <->
     min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e)
      (fun p => if p =? -1 then 0 else Znth p costs 0 +
        Znth (Znth p boarded 0) sums 0 - Znth p boarded 0 * query) value)) ->
  forall query value, floor <= query ->
    (min_value_of_subset Z.le
      (fun j => 0 <= j < Zlength (sublist h t slopes ++ (m :: List.nil)))
      (fun j => Znth j (sublist h t slopes ++ (m :: List.nil)) 0 * query +
        Znth j (sublist h t intercepts ++ (c :: List.nil)) 0) value <->
     min_value_of_subset Z.le (fun p => p = -1 \/ 0 <= p < e + 1)
      (fun p => if p =? -1 then 0 else Znth p costs 0 +
        Znth (Znth p boarded 0) sums 0 - Znth p boarded 0 * query) value).
Proof.
  intros He Hht Hsl Hib Hm Hc Hminimum.
  intros query value Hquery.
  set (f := fun p : Z => if p =? -1 then 0 else
    Znth p costs 0 + Znth (Znth p boarded 0) sums 0 - Znth p boarded 0 * query).
  destruct (eligible_minimum_exists__hull_insertion f e He) as [w Hold].
  pose proof (proj2 (Hminimum query w Hquery) Hold) as Hactiveold.
  pose proof (minimum_extend_eligible__hull_insertion f e w He Hold) as Hpriornew.
  assert (Hfe : f e = m * query + c).
  { unfold f; assert (Hne : (e =? -1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hne, Hm, Hc; ring. }
  rewrite Hfe in Hpriornew.
  set (oldm := sublist h t slopes).
  set (oldc := sublist h t intercepts).
  assert (Hlengths : Zlength oldm = Zlength oldc).
  { unfold oldm, oldc; rewrite !Zlength_sublist by lia; reflexivity. }
  assert (Hactivenew : min_value_of_subset Z.le
    (fun j => 0 <= j < Zlength (oldm ++ (m :: List.nil)))
    (fun j => Znth j (oldm ++ (m :: List.nil)) 0 * query +
      Znth j (oldc ++ (c :: List.nil)) 0) (Z.min w (m * query + c))).
  {
    rewrite Zlength_app_cons.
    eapply (minimum_extend_index__hull_insertion
      (fun j => Znth j oldm 0 * query + Znth j oldc 0)
      (fun j => Znth j (oldm ++ (m :: List.nil)) 0 * query +
        Znth j (oldc ++ (c :: List.nil)) 0)
      (Zlength oldm) w (m * query + c)).
    - apply Zlength_nonneg.
    - intros j Hj; rewrite !app_Znth1 by lia; reflexivity.
    - rewrite !app_Znth2 by lia.
      replace (Zlength oldm - Zlength oldm) with 0 by lia.
      replace (Zlength oldm - Zlength oldc) with 0 by lia.
      rewrite !Znth0_cons; reflexivity.
    - exact Hactiveold.
  }
  split; intro Hv.
  - assert (Hvalue : value = Z.min w (m * query + c)).
    { eapply minima_equal__hull_insertion; [exact Hv | exact Hactivenew]. }
    rewrite Hvalue; exact Hpriornew.
  - assert (Hvalue : value = Z.min w (m * query + c)).
    { eapply minima_equal__hull_insertion; [exact Hv | exact Hpriornew]. }
    rewrite Hvalue; exact Hactivenew.
Qed.
Lemma equal_slope_replacement__hull_insertion
    (costs boarded sums slopes intercepts : list Z) (e h t floor m c : Z) :
  0 <= e -> 0 <= h < t -> Zlength slopes = t -> Zlength intercepts = t ->
  m = - Znth e boarded 0 -> c = Znth e costs 0 + Znth (Znth e boarded 0) sums 0 ->
  m = Znth (t - 1) slopes 0 -> c <= Znth (t - 1) intercepts 0 ->
  -500 <= m <= 0 -> 0 <= c <= 4000000000 ->
  HullEnvelope costs boarded sums slopes intercepts List.nil List.nil e h t floor ->
  HullEnvelope costs boarded sums (sublist 0 (t - 1) slopes)
    (sublist 0 (t - 1) intercepts) (m :: List.nil) (c :: List.nil)
    (e + 1) h (t - 1) floor.
Proof.
  intros He Hht Hsl Hib Hm Hc Hms Hci Hmb Hcb Henv.
  unfold HullEnvelope in Henv |- *.
  destruct Henv as (Hlen & Hs & Hb & Hes & Heb & Hdec & Hconv & Hminimum).
  repeat rewrite app_nil_r in Hdec.
  repeat rewrite app_nil_r in Hminimum.
  assert (HnestedS : sublist h (t - 1) (sublist 0 (t - 1) slopes) =
    sublist h (t - 1) slopes) by (apply Zsublist_Zsublist0; lia).
  assert (HnestedB : sublist h (t - 1) (sublist 0 (t - 1) intercepts) =
    sublist h (t - 1) intercepts) by (apply Zsublist_Zsublist0; lia).
  assert (HlastS : sublist (t - 1) t slopes = Znth (t - 1) slopes 0 :: List.nil).
  { pose proof (sublist_single 0 (t - 1) slopes ltac:(lia)) as Hsingle.
    replace (t - 1 + 1) with t in Hsingle by lia; exact Hsingle. }
  assert (HactiveS : sublist h t slopes = sublist h (t - 1) slopes ++ (m :: List.nil)).
  { rewrite (sublist_split h t (t - 1) slopes) by lia.
    rewrite HlastS, <- Hms; reflexivity. }
  split; [rewrite !Zlength_cons, !Zlength_nil; reflexivity |].
  split.
  - unfold sublist; cbn [Z.to_nat skipn]; apply forall_firstn__hull_insertion; exact Hs.
  - split.
    + unfold sublist; cbn [Z.to_nat skipn]; apply forall_firstn__hull_insertion; exact Hb.
    + split; [constructor; [exact Hmb | constructor] |].
      split; [constructor; [exact Hcb | constructor] |].
      split.
      * rewrite HnestedS, <- HactiveS; exact Hdec.
      * split.
        { intros j Hj Hjend; rewrite !Znth_sublist0 by lia; apply Hconv; lia. }
        intros query value Hquery.
        rewrite HnestedS, HnestedB.
        pose proof (envelope_minimum_append__hull_insertion costs boarded sums slopes
          intercepts e h t floor m c He ltac:(lia) Hsl Hib Hm Hc Hminimum
          query value Hquery) as Happend.
        assert (Hlm : Zlength (sublist h t slopes) = t - h) by
          (rewrite Zlength_sublist by lia; reflexivity).
        assert (Hlb : Zlength (sublist h t intercepts) = t - h) by
          (rewrite Zlength_sublist by lia; reflexivity).
        assert (Hls : Zlength (sublist h (t - 1) slopes) = t - h - 1) by
          (rewrite Zlength_sublist by lia; lia).
        assert (Hli : Zlength (sublist h (t - 1) intercepts) = t - h - 1) by
          (rewrite Zlength_sublist by lia; lia).
        rewrite Zlength_app_cons, Hlm in Happend.
        rewrite Zlength_app_cons, Hls.
        replace (t - h - 1 + 1) with (t - h) by lia.
        assert (Hdrop :
          min_value_of_subset Z.le (fun j => 0 <= j < t - h + 1)
            (fun j => Znth j (sublist h t slopes ++ (m :: List.nil)) 0 * query +
              Znth j (sublist h t intercepts ++ (c :: List.nil)) 0) value <->
          min_value_of_subset Z.le (fun j => 0 <= j < t - h)
            (fun j => Znth j (sublist h (t - 1) slopes ++ (m :: List.nil)) 0 * query +
              Znth j (sublist h (t - 1) intercepts ++ (c :: List.nil)) 0) value).
        {
          apply minimum_drop_dominated_penultimate__hull_insertion; [lia | | |].
          - intros j Hj; rewrite !app_Znth1 by lia.
            rewrite !Znth_sublist by lia; reflexivity.
          - rewrite !app_Znth2 by lia.
            replace (t - h - 1 - Zlength (sublist h (t - 1) slopes)) with 0 by lia.
            replace (t - h - 1 - Zlength (sublist h (t - 1) intercepts)) with 0 by lia.
            replace (t - h - Zlength (sublist h t slopes)) with 0 by lia.
            replace (t - h - Zlength (sublist h t intercepts)) with 0 by lia.
            rewrite !Znth0_cons; reflexivity.
          - rewrite !app_Znth2 by lia.
            replace (t - h - Zlength (sublist h t slopes)) with 0 by lia.
            replace (t - h - Zlength (sublist h t intercepts)) with 0 by lia.
            rewrite !Znth0_cons.
            rewrite !app_Znth1 by lia.
            rewrite !Znth_sublist by lia.
            replace (t - h - 1 + h) with (t - 1) by lia.
            rewrite <- Hms; lia.
        }
        rewrite <- Hdrop; exact Happend.
Qed.
Lemma three_line_dominance__hull_tail : forall a b c x y z q,
  c < b -> b < a ->
  (y-x)*(b-c) >= (z-y)*(a-b) ->
  a*q+x <= b*q+y \/ c*q+z <= b*q+y.
Proof.
  intros a b c x y z q Hcb Hba Hcross.
  destruct (Z_le_gt_dec (a*q+x) (b*q+y)); [auto|].
  right. destruct (Z_le_gt_dec (c*q+z) (b*q+y)); [auto|].
  exfalso.
  assert (P : 0 < a-b) by lia.
  assert (Q : 0 < b-c) by lia.
  assert (U : (y-x)*(b-c) < (q*(a-b))*(b-c)).
  { apply Z.mul_lt_mono_pos_r; nia. }
  assert (V : (q*(b-c))*(a-b) < (z-y)*(a-b)).
  { apply Z.mul_lt_mono_pos_r; nia. }
  nia.
Qed.
Lemma append_active__hull_tail : forall (l:list Z) x h t,
  Zlength l=t -> 0<=h<=t ->
  sublist h (t+1) (l++[x]) = sublist h t l ++ [x].
Proof.
  intros l x h t Hlen Hh.
  rewrite (sublist_split h (t+1) t (l++[x])).
  - rewrite sublist_split_app_l by lia.
    rewrite (sublist_split_app_r t (t+1) t l [x]) by lia.
    replace (t-t) with 0 by lia. replace (t+1-t) with 1 by lia.
    reflexivity.
  - lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.
Lemma nth_snoc__hull_tail : forall (l:list Z) x,
  Znth (Zlength l) (l++[x]) 0=x.
Proof.
  intros. rewrite app_Znth2 by lia.
  replace (Zlength l-Zlength l) with 0 by lia. reflexivity.
Qed.
Lemma pending_line_store__hull_tail : forall costs boarded sums slopes intercepts
  m b eligible h t qf,
  Zlength slopes=t -> Zlength intercepts=t -> 0<=h<=t ->
  (t-h<2 \/
    (Znth (t-1) intercepts 0-Znth (t-2) intercepts 0)*
      (Znth (t-1) slopes 0-m) <
    (b-Znth (t-1) intercepts 0)*
      (Znth (t-2) slopes 0-Znth (t-1) slopes 0)) ->
  HullEnvelope costs boarded sums slopes intercepts [m] [b] eligible h t qf ->
  HullEnvelope costs boarded sums (slopes++[m]) (intercepts++[b])
    nil nil eligible h (t+1) qf.
Proof.
  intros costs boarded sums slopes intercepts m b eligible h t qf Hs Hb Hh Hg HE.
  destruct HE as [He [HsF [HbF [HmF [HbbF [Hdec [Hconv Hmin]]]]]]].
  unfold HullEnvelope.
  split; [reflexivity|].
  split; [apply Forall_app; auto|].
  split; [apply Forall_app; auto|].
  split; [constructor|]. split; [constructor|].
  rewrite !app_nil_r.
  rewrite (append_active__hull_tail slopes m h t Hs Hh).
  rewrite (append_active__hull_tail intercepts b h t Hb Hh).
  split; [exact Hdec|]. split; [|exact Hmin].
  intros k Hkh Hkt.
  destruct (Z_lt_ge_dec (k+2) t) as [Hold|Hnew].
  - rewrite !app_Znth1 by lia. apply Hconv; lia.
  - assert (Ek:k=t-2) by lia. subst k.
    replace (t-2+1) with (t-1) by lia.
    replace (t-2+2) with t by lia.
    rewrite (app_Znth1 0 intercepts [b] (t-1)) by lia.
    rewrite (app_Znth1 0 intercepts [b] (t-2)) by lia.
    rewrite (app_Znth1 0 slopes [m] (t-1)) by lia.
    rewrite (app_Znth1 0 slopes [m] (t-2)) by lia.
    assert (Es:Znth t (slopes++[m]) 0=m).
    { rewrite <-Hs. apply nth_snoc__hull_tail. }
    assert (Eb:Znth t (intercepts++[b]) 0=b).
    { rewrite <-Hb. apply nth_snoc__hull_tail. }
    rewrite Es,Eb.
    destruct Hg; [lia|assumption].
Qed.
Lemma min_transfer__hull_tail : forall (P Q:Z->Prop) (f g:Z->Z) v,
  (forall i, P i -> exists j, Q j /\ g j <= f i) ->
  (forall j, Q j -> exists i, P i /\ f i = g j) ->
  (min_value_of_subset Z.le P f v <-> min_value_of_subset Z.le Q g v).
Proof.
  intros P Q f g v Hdom Hinc.
  change ((exists a, (P a /\ forall b, P b -> f a <= f b) /\ f a=v) <->
          (exists a, (Q a /\ forall b, Q b -> g a <= g b) /\ g a=v)).
  split.
  - intros [a [[Ha Hlow] Heq]].
    destruct (Hdom a Ha) as [j [Hj Hja]].
    destruct (Hinc j Hj) as [i [Hi Hij]].
    assert (Hval:g j=f a) by (specialize (Hlow i Hi); lia).
    exists j. split; [split; [exact Hj|]|lia].
    intros k Hk. destruct (Hinc k Hk) as [u [Hu Huq]].
    specialize (Hlow u Hu). lia.
  - intros [j [[Hj Hlow] Heq]].
    destruct (Hinc j Hj) as [a [Ha Haj]].
    exists a. split; [split; [exact Ha|]|lia].
    intros i Hi. destruct (Hdom i Hi) as [k [Hk Hki]].
    specialize (Hlow k Hk). lia.
Qed.
Lemma strict_pair__hull_tail : forall l i j,
  strict_decreasing l -> 0<=i -> i<j -> j<Zlength l ->
  Znth j l 0 < Znth i l 0.
Proof.
  induction l as [|x l IH]; intros i j Hdec Hi Hij Hj.
  - rewrite Zlength_nil in Hj. lia.
  - destruct (Z.eq_dec i 0) as [->|Hnz].
    + rewrite Znth0_cons. rewrite Znth_cons by lia.
      apply (strict_decreasing_aux_head_gt_all_In l x (Znth (j-1) l 0) Hdec).
      unfold Znth. apply nth_In. rewrite Zlength_cons, Zlength_correct in Hj. lia.
    + rewrite !Znth_cons by lia.
      apply IH; try lia.
      * exact (strict_decreasing_aux_tail_strict_decreasing l x Hdec).
      * rewrite Zlength_cons in Hj. lia.
Qed.
Lemma strict_aux_drop__hull_tail : forall p a b x,
  strict_decreasing_aux (p++[a;b]) x ->
  strict_decreasing_aux (p++[b]) x.
Proof.
  induction p as [|y p IH]; intros a b x H; cbn [app strict_decreasing_aux] in *.
  - destruct H as [Hax [Hba _]]. split; [lia|exact I].
  - destruct H as [Hy H]. split; [exact Hy|]. apply IH with a; exact H.
Qed.
Lemma strict_drop__hull_tail : forall p a b,
  strict_decreasing (p++[a;b]) -> strict_decreasing (p++[b]).
Proof.
  intros [|x p] a b H; [exact I|].
  change (strict_decreasing_aux (p++[b]) x).
  apply (strict_aux_drop__hull_tail p a b x H).
Qed.
Lemma sublist_prefix__hull_tail : forall (l:list Z) h u,
  sublist h u (sublist 0 u l)=sublist h u l.
Proof.
  intros. unfold sublist. cbn [Z.to_nat skipn].
  rewrite firstn_firstn, Nat.min_id. reflexivity.
Qed.
Lemma Forall_prefix__hull_tail : forall (P:Z->Prop) l u,
  Forall P l -> Forall P (sublist 0 u l).
Proof.
  intros P l u H. unfold sublist. cbn [Z.to_nat skipn].
  generalize (Z.to_nat u). induction H; intros n; destruct n; cbn; constructor; auto.
Qed.
Lemma min_drop_middle__hull_tail : forall ps bs a b m c q v n,
  Zlength ps=n -> Zlength bs=n -> 1<=n ->
  (Znth (n-1) ps 0*q+Znth (n-1) bs 0 <= a*q+b \/ m*q+c<=a*q+b) ->
  (min_value_of_subset Z.le (fun i=>0<=i<n+2)
    (fun i=>Znth i (ps++[a;m]) 0*q+Znth i (bs++[b;c]) 0) v <->
   min_value_of_subset Z.le (fun i=>0<=i<n+1)
    (fun i=>Znth i (ps++[m]) 0*q+Znth i (bs++[c]) 0) v).
Proof.
  intros ps bs a b m c q v n Hs Hb Hn Hd.
  set (f:=fun i=>Znth i (ps++[a;m]) 0*q+Znth i (bs++[b;c]) 0).
  set (g:=fun i=>Znth i (ps++[m]) 0*q+Znth i (bs++[c]) 0).
  assert (Fp:forall i,0<=i<n -> f i=Znth i ps 0*q+Znth i bs 0).
  { intros i Hi. unfold f. rewrite !app_Znth1 by lia. reflexivity. }
  assert (Gp:forall i,0<=i<n -> g i=Znth i ps 0*q+Znth i bs 0).
  { intros i Hi. unfold g. rewrite !app_Znth1 by lia. reflexivity. }
  assert (Fn:f n=a*q+b).
  { unfold f. rewrite !app_Znth2 by lia. rewrite Hs,Hb.
    replace (n-n) with 0 by lia. reflexivity. }
  assert (Ft:f (n+1)=m*q+c).
  { unfold f. rewrite !app_Znth2 by lia. rewrite Hs,Hb.
    replace (n+1-n) with 1 by lia. reflexivity. }
  assert (Gt:g n=m*q+c).
  { unfold g. rewrite !app_Znth2 by lia. rewrite Hs,Hb.
    replace (n-n) with 0 by lia. reflexivity. }
  apply min_transfer__hull_tail.
  - intros i Hi. destruct (Z_lt_ge_dec i n) as [Hip|Hit].
    + exists i. split; [lia|]. rewrite Fp,Gp by lia. lia.
    + destruct (Z.eq_dec i n) as [->|Hin].
      * destruct Hd as [Hd|Hd].
        -- exists (n-1). split; [lia|]. rewrite Gp by lia. rewrite Fn. exact Hd.
        -- exists n. split; [lia|]. rewrite Gt,Fn. exact Hd.
      * assert (i=n+1) by lia. subst i.
        exists n. split; [lia|]. rewrite Gt,Ft. lia.
  - intros j Hj. destruct (Z_lt_ge_dec j n) as [Hjp|Hjt].
    + exists j. split; [lia|]. rewrite Fp,Gp by lia. reflexivity.
    + assert (j=n) by lia. subst j.
      exists (n+1). split; [lia|]. rewrite Ft,Gt. reflexivity.
Qed.
Lemma tail_prune__hull_tail : forall costs boarded sums slopes intercepts m b e h t qf,
  Zlength slopes=t -> Zlength intercepts=t -> 0<=h -> h+2<=t ->
  (Znth (t-1) intercepts 0-Znth (t-2) intercepts 0)*
      (Znth (t-1) slopes 0-m) >=
    (b-Znth (t-1) intercepts 0)*
      (Znth (t-2) slopes 0-Znth (t-1) slopes 0) ->
  HullEnvelope costs boarded sums slopes intercepts [m] [b] e h t qf ->
  HullEnvelope costs boarded sums (sublist 0 (t-1) slopes)
    (sublist 0 (t-1) intercepts) [m] [b] e h (t-1) qf.
Proof.
  intros costs boarded sums slopes intercepts m b e h t qf Hs Hb Hh Ht Hg HE.
  destruct HE as [He [HsF [HbF [HmF [HbbF [Hdec [Hconv Hmin]]]]]]].
  assert (Ss:sublist (t-1) t slopes=[Znth (t-1) slopes 0]).
  { replace t with (t-1+1) at 2 by lia. apply sublist_single; lia. }
  assert (Sb:sublist (t-1) t intercepts=[Znth (t-1) intercepts 0]).
  { replace t with (t-1+1) at 2 by lia. apply sublist_single; lia. }
  assert (As:sublist h t slopes++[m]=
      sublist h (t-1) slopes++[Znth (t-1) slopes 0;m]).
  { rewrite (sublist_split h t (t-1) slopes) by lia.
    rewrite Ss, <-app_assoc. reflexivity. }
  assert (Ab:sublist h t intercepts++[b]=
      sublist h (t-1) intercepts++[Znth (t-1) intercepts 0;b]).
  { rewrite (sublist_split h t (t-1) intercepts) by lia.
    rewrite Sb, <-app_assoc. reflexivity. }
  assert (Lp:Zlength (sublist h (t-1) slopes)=t-1-h).
  { rewrite Zlength_sublist by lia. reflexivity. }
  assert (Lb:Zlength (sublist h (t-1) intercepts)=t-1-h).
  { rewrite Zlength_sublist by lia. reflexivity. }
  assert (Ha:Znth (t-1) slopes 0 < Znth (t-2) slopes 0).
  { pose proof (strict_pair__hull_tail (sublist h t slopes++[m])
      (t-2-h) (t-1-h) Hdec) as Hpair.
    specialize (Hpair ltac:(lia) ltac:(lia) ltac:(rewrite Zlength_app,Zlength_sublist,Zlength_cons,Zlength_nil;lia)).
    rewrite !app_Znth1 in Hpair by (rewrite Zlength_sublist;lia).
    rewrite !Znth_sublist in Hpair by lia.
    replace (t-1-h+h) with (t-1) in Hpair by lia.
    replace (t-2-h+h) with (t-2) in Hpair by lia. exact Hpair. }
  assert (Hm:m<Znth (t-1) slopes 0).
  { pose proof (strict_pair__hull_tail (sublist h t slopes++[m])
      (t-1-h) (t-h) Hdec) as Hpair.
    specialize (Hpair ltac:(lia) ltac:(lia) ltac:(rewrite Zlength_app,Zlength_sublist,Zlength_cons,Zlength_nil;lia)).
    rewrite app_Znth2 in Hpair by (rewrite Zlength_sublist;lia).
    rewrite Zlength_sublist in Hpair by lia.
    replace (t-h-(t-h)) with 0 in Hpair by lia.
    rewrite Znth0_cons in Hpair.
    rewrite app_Znth1 in Hpair by (rewrite Zlength_sublist;lia).
    rewrite Znth_sublist in Hpair by lia.
    replace (t-1-h+h) with (t-1) in Hpair by lia. exact Hpair. }
  unfold HullEnvelope.
  split; [exact He|].
  split; [apply Forall_prefix__hull_tail;exact HsF|].
  split; [apply Forall_prefix__hull_tail;exact HbF|].
  split; [exact HmF|]. split; [exact HbbF|].
  rewrite !sublist_prefix__hull_tail.
  split.
  - apply strict_drop__hull_tail with (Znth (t-1) slopes 0).
    rewrite <-As. exact Hdec.
  - split.
    + intros k Hkh Hkt. rewrite !Znth_sublist0 by lia. apply Hconv;lia.
    + intros query value Hq.
      specialize (Hmin query value Hq).
      rewrite As,Ab in Hmin.
      rewrite Zlength_app,Lp,!Zlength_cons,Zlength_nil in Hmin.
      rewrite Zlength_app,Lp,Zlength_cons,Zlength_nil.
      assert (HD:Znth (t-2) slopes 0*query+Znth (t-2) intercepts 0 <=
        Znth (t-1) slopes 0*query+Znth (t-1) intercepts 0 \/
        m*query+b<=Znth (t-1) slopes 0*query+Znth (t-1) intercepts 0).
      { apply three_line_dominance__hull_tail; assumption. }
      pose proof (min_drop_middle__hull_tail
        (sublist h (t-1) slopes) (sublist h (t-1) intercepts)
        (Znth (t-1) slopes 0) (Znth (t-1) intercepts 0)
        m b query value (t-1-h) Lp Lb ltac:(lia)) as Hdrop.
      assert (HD':Znth (t-1-h-1) (sublist h (t-1) slopes) 0*query+
        Znth (t-1-h-1) (sublist h (t-1) intercepts) 0 <=
        Znth (t-1) slopes 0*query+Znth (t-1) intercepts 0 \/
        m*query+b<=Znth (t-1) slopes 0*query+Znth (t-1) intercepts 0).
      { rewrite !Znth_sublist by lia.
        replace (t-1-h-1+h) with (t-2) by lia. exact HD. }
      specialize (Hdrop HD').
      replace (t-1-h+2) with (t-1-h+(1+1)) in Hdrop by lia.
      tauto.
Qed.
Lemma students_after_nil__event_entry : forall l time,
  Forall (fun x => time < x) l -> StudentsBy l time = nil.
Proof.
  intros l time HF. unfold StudentsBy.
  induction HF as [|a l Ha HF IH]; simpl; auto.
  assert (Hb : (a <=? time) = false) by (apply Z.leb_gt; lia).
  rewrite Hb. exact IH.
Qed.
Lemma counted_student_arrived__event_entry : forall l time student,
  increasing l -> 0 <= student < Zlength (StudentsBy l time) ->
  Znth student l 0 <= time.
Proof.
  induction l as [|a l IH]; intros time student Hinc Hstudent.
  - unfold StudentsBy in Hstudent. simpl in Hstudent.
    change (0 <= student < 0) in Hstudent. lia.
  - assert (Htail : increasing l).
    { apply increasing_aux_tail_increasing with (x := a). exact Hinc. }
    unfold StudentsBy in Hstudent. simpl in Hstudent.
    destruct (a <=? time) eqn:Ha.
    + rewrite Zlength_cons in Hstudent.
      change (0 <= student < Zlength (StudentsBy l time) + 1) in Hstudent.
      destruct (Z.eq_dec student 0) as [Hz|Hz].
      * subst student. rewrite Znth0_cons. apply Z.leb_le in Ha. exact Ha.
      * rewrite Znth_cons by lia. apply IH; [exact Htail|].
        change (0 <= student - 1 < Zlength (StudentsBy l time)). lia.
    + assert (HF : Forall (fun x => time < x) l).
      { apply Forall_forall. intros x Hx.
        pose proof (increasing_aux_head_le_all_In l a x Hinc Hx).
        apply Z.leb_gt in Ha. lia. }
      pose proof (students_after_nil__event_entry l time HF) as Hnil.
      change (0 <= student < Zlength (StudentsBy l time)) in Hstudent.
      rewrite Hnil in Hstudent. change (0 <= student < 0) in Hstudent. lia.
Qed.
Lemma last_upper_bound__event_entry : forall l default bound,
  Forall (fun x : Z => x <= bound) l -> default <= bound ->
  last l default <= bound.
Proof.
  induction l as [|a l IH]; intros default bound HF Hd; simpl; auto.
  inversion HF as [|x xs Ha Htail]; subst.
  destruct l as [|b l]; [exact Ha|].
  apply IH; assumption.
Qed.
Lemma previous_event_le__event_entry : forall events unique i,
  0 <= i < unique -> unique <= Zlength events ->
  increasing (sublist 0 unique events) ->
  0 <= Znth i events 0 ->
  last (sublist 0 i events) (-1) <= Znth i events 0.
Proof.
  intros events unique i Hi Hlen Hinc Hnonneg.
  pose proof (proj2 (AUXLib.MonotonicList.mono_nondec_iff_increasing
    (sublist 0 unique events)) Hinc) as Hmono.
  assert (Hprefixlen : Zlength (sublist 0 unique events) = unique).
  { rewrite Zlength_sublist by lia. lia. }
  apply last_upper_bound__event_entry; [|lia].
  apply Forall_sublist_by_Znth_local; try lia.
  intros k Hk.
  pose proof (Hmono k i ltac:(lia) ltac:(lia) ltac:(lia)) as Hle.
  rewrite !Znth_sublist0 in Hle by lia. exact Hle.
Qed.
Lemma passengers_at_event__event_entry : forall arrivals events unique i passengers time,
  increasing arrivals ->
  0 <= i < unique -> unique <= Zlength events ->
  increasing (sublist 0 unique events) ->
  time = Znth i events 0 -> 0 <= time ->
  passengers = Zlength (StudentsBy arrivals (last (sublist 0 i events) (-1))) ->
  forall student, 0 <= student < passengers -> Znth student arrivals 0 <= time.
Proof.
  intros arrivals events unique i passengers time Hinc Hi Hlen Hsorted Htime Hnonneg Hp student Hstudent.
  pose proof (previous_event_le__event_entry events unique i Hi Hlen Hsorted ltac:(lia)) as Hprevious.
  pose proof (counted_student_arrived__event_entry arrivals
    (last (sublist 0 i events) (-1)) student Hinc ltac:(lia)) as Hbefore.
  lia.
Qed.
Lemma restrict_hull_floor__event_entry : forall costs boarded sums slopes intercepts extras extrai eligible head tail oldfloor newfloor,
  oldfloor <= newfloor ->
  HullEnvelope costs boarded sums slopes intercepts extras extrai eligible head tail oldfloor ->
  HullEnvelope costs boarded sums slopes intercepts extras extrai eligible head tail newfloor.
Proof.
  intros costs boarded sums slopes intercepts extras extrai eligible head tail oldfloor newfloor Hfloor Hhull.
  unfold HullEnvelope in *.
  destruct Hhull as [Hlength [Hs [Hi [Hes [Hei [Hdec [Hconv Hmin]]]]]]].
  split; [exact Hlength|].
  split; [exact Hs|].
  split; [exact Hi|].
  split; [exact Hes|].
  split; [exact Hei|].
  split; [exact Hdec|].
  split; [exact Hconv|].
  intros query value Hquery. apply Hmin. lia.
Qed.
Lemma departure_bounds__event_entry : forall arrivals duration events costs boarded upto,
  DepartureTable arrivals duration events costs boarded upto ->
  forall event, 0 <= event < upto ->
    1 <= Znth event boarded 0 <= Zlength arrivals /\
    0 <= Znth event costs 0 <= 2000049500.
Proof.
  intros arrivals duration events costs boarded upto Htable event Hevent.
  specialize (Htable event Hevent). tauto.
Qed.
Lemma filter_all_le__passenger_scan : forall l t,
 Forall (fun x : Z => x <= t) l -> filter (fun x => x <=? t) l = l.
Proof.
 intros l t H; induction H; cbn [filter]; auto.
 rewrite (proj2 (Z.leb_le x t) H), IHForall. reflexivity.
Qed.
Lemma filter_all_gt__passenger_scan : forall l t,
 Forall (fun x : Z => t < x) l -> filter (fun x => x <=? t) l = nil.
Proof.
 intros l t H; induction H; cbn [filter]; auto.
 rewrite (proj2 (Z.leb_gt x t) H), IHForall. reflexivity.
Qed.
Lemma sorted_students_by_count__passenger_scan : forall l t p,
 0 <= p <= Zlength l -> increasing l ->
 (forall j, 0 <= j < p -> Znth j l 0 <= t) ->
 (p = Zlength l \/ (p < Zlength l /\ t < Znth p l 0)) ->
 p = Zlength (StudentsBy l t).
Proof.
 intros l t p Hp Hsort Hprefix Hexit.
 pose proof (proj2 (MonotonicList.mono_nondec_iff_increasing l) Hsort) as Hmono.
 assert (Hleft : Forall (fun x : Z => x <= t) (sublist 0 p l)).
 { apply (proj2 (MonotonicList.Forall_Znth _ 0 _)). intros j Hj.
   rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist0 by lia. apply Hprefix; lia. }
 assert (Hright : Forall (fun x : Z => t < x) (sublist p (Zlength l) l)).
 { apply (proj2 (MonotonicList.Forall_Znth _ 0 _)). intros j Hj.
   rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia.
   destruct Hexit as [He | [Hlt Hnext]]; [lia|].
   specialize (Hmono p (j+p) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
 unfold StudentsBy.
 rewrite <- (sublist_self l (Zlength l) eq_refl) at 1.
 rewrite (sublist_split 0 (Zlength l) p l) by lia.
 rewrite filter_app, (filter_all_le__passenger_scan _ _ Hleft),
   (filter_all_gt__passenger_scan _ _ Hright), app_nil_r.
 rewrite Zlength_sublist by lia. lia.
Qed.
Lemma min_ext__passenger_scan : forall (D : Z -> Prop) (f g : Z -> Z) v,
 (forall x, D x -> f x = g x) ->
 (min_value_of_subset Z.le D f v <-> min_value_of_subset Z.le D g v).
Proof.
 intros D f g v He. unfold min_value_of_subset, min_object_of_subset.
 split; intros [x [[Hx Hmin] Hval]]; exists x; split.
 - split; [exact Hx|]. intros y Hy. rewrite <- (He x Hx), <- (He y Hy). apply Hmin; exact Hy.
 - rewrite <- (He x Hx). exact Hval.
 - split; [exact Hx|]. intros y Hy. rewrite (He x Hx), (He y Hy). apply Hmin; exact Hy.
 - rewrite (He x Hx). exact Hval.
Qed.
Lemma table_envelope_boarded_append__passenger_scan :
 forall arrivals d events costs boarded sums slopes intercepts eligible head tail floor p i,
 Zlength boarded = i -> eligible <= i ->
 DepartureTable arrivals d events costs boarded i ->
 HullEnvelope costs boarded sums slopes intercepts nil nil eligible head tail floor ->
 DepartureTable arrivals d events costs (boarded ++ [p]) i /\
 HullEnvelope costs (boarded ++ [p]) sums slopes intercepts nil nil eligible head tail floor.
Proof.
 intros arrivals d events costs boarded sums slopes intercepts eligible head tail floor p i Hlen Hel Htab Henv.
 split.
 - intros event He. rewrite app_Znth1 by lia. apply Htab; exact He.
 - unfold HullEnvelope in *.
   destruct Henv as (H1&H2&H3&H4&H5&H6&H7&H8).
   split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
   split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
   split; [exact H7|]. intros query value Hfloor.
   specialize (H8 query value Hfloor).
   etransitivity; [exact H8|].
   apply min_ext__passenger_scan. intros previous Hprev.
   destruct Hprev as [Heq | Hrange].
   + subst previous. reflexivity.
   + rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma candidate_students_positive__passenger_scan : forall l d t,
 In t (DepartureCandidates l d) -> 1 <= Zlength (StudentsBy l t).
Proof.
 intros l d t Hc. unfold DepartureCandidates in Hc.
 apply in_flat_map in Hc. destruct Hc as [a [Ha Hrange]].
 apply (proj2 (In_Zrange a (a+d) t)) in Hrange.
 assert (Hin : In a (StudentsBy l t)).
 { unfold StudentsBy. apply filter_In. split; [exact Ha|]. apply Z.leb_le; lia. }
 destruct (StudentsBy l t) as [|b bs] eqn:E; [contradiction|].
 rewrite Zlength_cons. pose proof (Zlength_nonneg bs). lia.
Qed.
Lemma nth_member__passenger_scan : forall (l : list Z) j,
 0 <= j < Zlength l -> In (Znth j l 0) l.
Proof.
 intros l j Hj. unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.
Lemma line_bounds__passenger_scan : forall costs boarded sums slopes intercepts e h t q j,
 Zlength slopes = t -> Zlength intercepts = t -> 0 <= j < t ->
 HullEnvelope costs boarded sums slopes intercepts nil nil e h t q ->
 ((-500 <= Znth j slopes 0 /\ Znth j slopes 0 <= 0) /\
  0 <= Znth j intercepts 0) /\ Znth j intercepts 0 <= 4000000000.
Proof.
 intros costs boarded sums slopes intercepts e h t q j Hsl Hint Hj Henv.
 destruct Henv as (_ & Hs & Hi & _).
 pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hs j ltac:(lia)) as H1.
 pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hi j ltac:(lia)) as H2.
 split.
 - split; [exact H1 | exact (proj1 H2)].
 - exact (proj2 H2).
Qed.
Lemma candidate_at_event__passenger_scan : forall l d events u idx t,
 (forall c, In c (sublist 0 u events) <-> In c (DepartureCandidates l d)) ->
 t = Znth idx events 0 ->
 0 <= idx < u -> u <= Zlength events ->
 In t (DepartureCandidates l d).
Proof.
 intros l d events u idx t Heq Htime Hidx Hu.
 apply (proj1 (Heq t)). rewrite Htime.
 rewrite <- (Znth_sublist0 0 idx u events) by lia.
 apply nth_member__passenger_scan. rewrite Zlength_sublist by lia. lia.
Qed.
Lemma min_drop_first__hull_head (f g : Z -> Z) (n value : Z) :
  2 <= n -> f 1 <= f 0 ->
  (forall j, 0 <= j < n - 1 -> g j = f (j + 1)) ->
  (min_value_of_subset Z.le (fun j => 0 <= j < n - 1) g value <->
   min_value_of_subset Z.le (fun j => 0 <= j < n) f value).
Proof.
  intros Hn Hdom Hg.
  unfold min_value_of_subset, min_object_of_subset.
  change ((exists a, ((0 <= a < n - 1) /\
    forall b, 0 <= b < n - 1 -> g a <= g b) /\ g a = value) <->
    (exists a, ((0 <= a < n) /\
    forall b, 0 <= b < n -> f a <= f b) /\ f a = value)).
  split.
  - intros [a [[Ha Hbound] Heq]].
    exists (a + 1). split.
    + split; [lia |]. intros b Hb.
      rewrite <- (Hg a Ha).
      destruct (Z.eq_dec b 0) as [-> | Hnz].
      * pose proof (Hbound 0 ltac:(lia)). rewrite (Hg 0 ltac:(lia)) in H.
        change (g a <= f 1) in H. lia.
      * replace b with ((b - 1) + 1) by lia.
        rewrite <- (Hg (b - 1) ltac:(lia)). apply Hbound. lia.
    + rewrite <- (Hg a Ha). exact Heq.
  - intros [a [[Ha Hbound] Heq]].
    destruct (Z.eq_dec a 0) as [-> | Hnz].
    + exists 0. split.
      * split; [lia |]. intros b Hb.
        rewrite (Hg 0 ltac:(lia)), (Hg b Hb).
        change (f 1 <= f (b + 1)).
        pose proof (Hbound (b + 1) ltac:(lia)). lia.
      * rewrite (Hg 0 ltac:(lia)). change (f 1 = value).
        pose proof (Hbound 1 ltac:(lia)). lia.
    + exists (a - 1). split.
      * split; [lia |]. intros b Hb.
        rewrite (Hg (a - 1) ltac:(lia)), (Hg b Hb).
        replace (a - 1 + 1) with a by lia.
        apply Hbound. lia.
      * rewrite (Hg (a - 1) ltac:(lia)).
        replace (a - 1 + 1) with a by lia. exact Heq.
Qed.
Lemma head_dominance_future__hull_head
    (costs boarded sums slopes intercepts : list Z)
    (eligible head tail time : Z) :
  0 <= head -> tail - head >= 2 ->
  Zlength slopes = tail -> Zlength intercepts = tail ->
  Znth (head + 1) slopes 0 * time + Znth (head + 1) intercepts 0 <=
    Znth head slopes 0 * time + Znth head intercepts 0 ->
  HullEnvelope costs boarded sums slopes intercepts nil nil eligible head tail time ->
  HullEnvelope costs boarded sums slopes intercepts nil nil eligible (head + 1) tail time.
Proof.
  intros Hhead Htwo Hls Hli Hguard Henv.
  unfold HullEnvelope in *.
  destruct Henv as [Hlen [Hs [Hi [Hes [Hei [Hdec [Hconv Hmin]]]]]]].
  rewrite app_nil_r in Hdec.
  repeat rewrite app_nil_r in Hmin.
  assert (Ehead : sublist head tail slopes =
    Znth head slopes 0 :: sublist (head + 1) tail slopes).
  { rewrite (sublist_split head tail (head + 1) slopes) by lia.
    rewrite (sublist_single 0 head slopes) by lia. reflexivity. }
  assert (Enext : sublist (head + 1) tail slopes =
    Znth (head + 1) slopes 0 :: sublist (head + 2) tail slopes).
  { rewrite (sublist_split (head + 1) tail (head + 2) slopes) by lia.
    replace (head + 2) with ((head + 1) + 1) by lia.
    rewrite (sublist_single 0 (head + 1) slopes) by lia. reflexivity. }
  rewrite Ehead in Hdec.
  change (strict_decreasing_aux (sublist (head + 1) tail slopes)
    (Znth head slopes 0)) in Hdec.
  pose proof (strict_decreasing_aux_tail_strict_decreasing _ _ Hdec) as Hsuffix.
  assert (Hslope : Znth (head + 1) slopes 0 < Znth head slopes 0).
  { rewrite Enext in Hdec. exact (proj1 Hdec). }
  split; [exact Hlen |].
  split; [exact Hs |]. split; [exact Hi |].
  split; [exact Hes |]. split; [exact Hei |].
  split; [rewrite app_nil_r; exact Hsuffix |].
  split.
  - intros index Hlo Hup. apply Hconv; lia.
  - intros query value Hquery. rewrite !app_nil_r.
    rewrite (Zlength_sublist (head + 1) tail slopes) by lia.
    specialize (Hmin query value Hquery).
    rewrite (Zlength_sublist head tail slopes) in Hmin by lia.
    assert (Emin :
      min_value_of_subset Z.le (fun index => 0 <= index < tail - (head + 1))
        (fun index => Znth index (sublist (head + 1) tail slopes) 0 * query +
          Znth index (sublist (head + 1) tail intercepts) 0) value <->
      min_value_of_subset Z.le (fun index => 0 <= index < tail - head)
        (fun index => Znth index (sublist head tail slopes) 0 * query +
          Znth index (sublist head tail intercepts) 0) value).
    { replace (tail - (head + 1)) with (tail - head - 1) by lia.
      apply min_drop_first__hull_head; [lia | |].
      - rewrite !Znth_sublist by lia.
        replace (1 + head) with (head + 1) by lia.
        replace (0 + head) with head by lia. nia.
      - intros j Hj. rewrite !Znth_sublist by lia.
        replace (j + 1 + head) with (j + (head + 1)) by lia.
        reflexivity. }
    rewrite Emin. exact Hmin.
Qed.
Lemma last_prefix__departure_update_a : forall (events : list Z) i,
  0 <= i < Zlength events ->
  last (sublist 0 (i+1) events) (-1) = Znth i events 0.
Proof.
  intros events i Hi.
  rewrite (sublist_split 0 (i+1) i events) by lia.
  rewrite (sublist_single 0 i events) by lia.
  apply last_last.
Qed.
Lemma min_same_values__departure_update_a : forall (A : Type)
    (P : A -> Prop) (f g : A -> Z) value,
  (forall x, P x -> f x = g x) ->
  (min_value_of_subset Z.le P f value <->
   min_value_of_subset Z.le P g value).
Proof.
  intros A P f g value Hsame.
  unfold min_value_of_subset, min_object_of_subset; cbn.
  split; intros [a [[Ha Hmin] Heq]]; exists a; split.
  - split; [exact Ha |]. intros b Hb.
    rewrite <- (Hsame a Ha), <- (Hsame b Hb).
    apply Hmin; assumption.
  - rewrite <- (Hsame a Ha). exact Heq.
  - split; [exact Ha |]. intros b Hb.
    rewrite (Hsame a Ha), (Hsame b Hb).
    apply Hmin; assumption.
  - rewrite (Hsame a Ha). exact Heq.
Qed.
Lemma hull_cost_append__departure_update_a : forall costs boarded sums slopes intercepts
    extra_slopes extra_intercepts eligible head tail floor floor' cost,
  eligible <= Zlength costs -> floor <= floor' ->
  HullEnvelope costs boarded sums slopes intercepts extra_slopes extra_intercepts
    eligible head tail floor ->
  HullEnvelope (costs ++ [cost]) boarded sums slopes intercepts
    extra_slopes extra_intercepts eligible head tail floor'.
Proof.
  intros costs boarded sums slopes intercepts es ei eligible head tail floor floor' cost
    Hel Hfloor Henv.
  unfold HullEnvelope in *.
  destruct Henv as [Hlen [Hs [Hi [Hes [Hei [Hstrict [Htrip Henv]]]]]]].
  do 7 (split; [assumption |]).
  intros query value Hquery.
  rewrite Henv by lia.
  apply min_same_values__departure_update_a.
  intros previous [Hsent | Hprevious].
  - subst previous. reflexivity.
  - destruct (previous =? -1); [reflexivity |].
    rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma convex_adjacent__departure_update_a :
  forall (m b : Z -> Z) first past query,
  (forall j, first <= j -> j+1 < past -> m (j+1) < m j) ->
  (forall j, first <= j -> j+2 < past ->
    (b (j+1)-b j)*(m (j+1)-m (j+2)) <
    (b (j+2)-b (j+1))*(m j-m (j+1))) ->
  m first*query+b first < m (first+1)*query+b (first+1) ->
  forall n : nat, first+Z.of_nat n+1 < past ->
    m (first+Z.of_nat n)*query+b (first+Z.of_nat n) <
    m (first+Z.of_nat n+1)*query+b (first+Z.of_nat n+1).
Proof.
  intros m b first past query Hs Hcross Hfirst n.
  induction n as [|n IH]; intros Hn.
  - cbn. replace (first+0) with first by lia. exact Hfirst.
  - assert (Hidx : first+Z.of_nat (S n) = first+Z.of_nat n+1) by lia.
    rewrite Hidx in *.
    specialize (IH ltac:(lia)).
    pose proof (Hs (first+Z.of_nat n) ltac:(lia) ltac:(lia)) as Hs1.
    pose proof (Hs (first+Z.of_nat n+1) ltac:(lia) ltac:(lia)) as Hs2.
    pose proof (Hcross (first+Z.of_nat n) ltac:(lia) ltac:(lia)) as Hc.
    replace (first+Z.of_nat n+1+1) with (first+Z.of_nat n+2) in * by lia.
    nia.
Qed.
Lemma convex_head_minimum__departure_update_a :
  forall (m b : Z -> Z) first past query,
  (forall j, first <= j -> j+1 < past -> m (j+1) < m j) ->
  (forall j, first <= j -> j+2 < past ->
    (b (j+1)-b j)*(m (j+1)-m (j+2)) <
    (b (j+2)-b (j+1))*(m j-m (j+1))) ->
  (past-first < 2 \/
    m first*query+b first < m (first+1)*query+b (first+1)) ->
  forall j, first <= j < past ->
    m first*query+b first <= m j*query+b j.
Proof.
  intros m b first past query Hs Hcross Hfirst j Hj.
  destruct Hfirst as [Hsingle | Hfirst].
  - replace j with first by lia. lia.
  - assert (Hidx : j = first+Z.of_nat (Z.to_nat (j-first))) by lia.
    rewrite Hidx in Hj |- *.
    set (n := Z.to_nat (j-first)) in *.
    clearbody n. clear j Hidx.
    revert Hj. induction n as [|n IH]; intros Hj.
    + cbn. replace (first+0) with first by lia. lia.
    + assert (Hn : first+Z.of_nat n < past) by lia.
      specialize (IH ltac:(lia)).
      pose proof (convex_adjacent__departure_update_a m b first past query
        Hs Hcross Hfirst n ltac:(lia)) as Hstep.
      assert (Hidx : first+Z.of_nat (S n) = first+Z.of_nat n+1) by lia.
      rewrite Hidx in *. lia.
Qed.
Lemma strict_decreasing_adjacent__departure_update_a : forall xs i,
  strict_decreasing xs -> 0 <= i -> i+1 < Zlength xs ->
  Znth (i+1) xs 0 < Znth i xs 0.
Proof.
  intros xs. induction xs as [|a xs IH]; intros i Hstrict Hi Hbound.
  - rewrite Zlength_nil in Hbound. lia.
  - rewrite Zlength_cons in Hbound.
    destruct (Z.eq_dec i 0) as [Hz | Hnz].
    + subst i. destruct xs as [|b xs].
      * rewrite Zlength_nil in Hbound. lia.
      * cbn in Hstrict. destruct Hstrict as [Hba Hrest].
        rewrite Znth0_cons, Znth_cons by lia.
        replace (0+1-1) with 0 by lia. rewrite Znth0_cons. exact Hba.
    + rewrite !Znth_cons by lia.
      replace (i+1-1) with (i-1+1) by lia.
      apply IH; try lia.
      apply strict_decreasing_aux_tail_strict_decreasing with a. exact Hstrict.
Qed.
Lemma hull_query_minimum__departure_update_a :
  forall costs boarded sums slopes intercepts eligible head tail time,
  Zlength slopes = tail -> Zlength intercepts = tail -> 0 <= head < tail ->
  HullEnvelope costs boarded sums slopes intercepts (@nil Z) (@nil Z) eligible head tail time ->
  (tail-head < 2 \/
    Znth head slopes 0*time+Znth head intercepts 0 <
    Znth (head+1) slopes 0*time+Znth (head+1) intercepts 0) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
      Znth previous boarded 0*time)
    (Znth head slopes 0*time+Znth head intercepts 0).
Proof.
  intros costs boarded sums slopes intercepts eligible head tail time
    Hslopes Hintercepts Hhead Henv Hfirst.
  unfold HullEnvelope in Henv.
  destruct Henv as [Hlen [Hs [Hi [Hes [Hei [Hstrict [Htrip Henv]]]]]]].
  rewrite app_nil_r in Hstrict.

  apply (proj1 (Henv time _ ltac:(lia))).
  rewrite !app_nil_r.
  unfold min_value_of_subset, min_object_of_subset; cbn.
  exists 0. split.
  - split.
    + change (0 <= 0 < Zlength (sublist head tail slopes)).
      rewrite Zlength_sublist by lia. lia.
    + intros j Hj.
      change (0 <= j < Zlength (sublist head tail slopes)) in Hj.
      rewrite Zlength_sublist in Hj by lia.
      rewrite !Znth_sublist by lia.
      replace (0+head) with head by lia.
      apply (convex_head_minimum__departure_update_a
        (fun k => Znth k slopes 0) (fun k => Znth k intercepts 0)
        head tail time).
      * intros k Hk Hkt.
        pose proof (strict_decreasing_adjacent__departure_update_a _ (k-head) Hstrict
          ltac:(lia) ltac:(rewrite Zlength_sublist by lia; lia)) as Hmono.
        rewrite !Znth_sublist in Hmono by lia.
        replace (k-head+head) with k in Hmono by lia.
        replace (k-head+1+head) with (k+1) in Hmono by lia.
        exact Hmono.
      * exact Htrip.
      * exact Hfirst.
      * lia.
  - rewrite !Znth_sublist by lia.
    replace (0+head) with head by lia. reflexivity.
Qed.
Lemma total_waiting_nonnegative__departure_update_a : forall arrivals boarded,
  Forall2 (fun a d : Z => a <= d) arrivals boarded ->
  0 <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals boarded H.
  unfold TotalWaiting, sum.
  induction H; cbn; lia.
Qed.
Lemma single_departure_schedule__departure_update_a : forall arrivals duration time,
  Forall (fun a : Z => a <= time) arrivals -> 0 <= time ->
  ShuttleSchedule arrivals duration [time] (repeat time (length arrivals)).
Proof.
  intros arrivals duration time Harr Htime.
  unfold ShuttleSchedule. split.
  - constructor; [assumption | constructor].
  - split.
    + intros trip Htrip. rewrite Zlength_cons, Zlength_nil in Htrip. lia.
    + induction Harr as [|a arrivals Ha Hall IH].
      * constructor.
      * cbn. constructor.
        -- split; [assumption | left; reflexivity].
        -- exact IH.
Qed.
Lemma single_departure_waiting__departure_update_a : forall arrivals time,
  TotalWaiting arrivals (repeat time (length arrivals)) =
  time*Zlength arrivals - sum arrivals.
Proof.
  intros arrivals time. induction arrivals as [|a arrivals IH].
  - change (0 = time*0-0). lia.
  - change (time-a+TotalWaiting arrivals (repeat time (length arrivals)) =
      time*Zlength (a::arrivals)-(a+sum arrivals)).
    rewrite IH, Zlength_cons. ring.
Qed.
Lemma students_by_arrived__departure_update_a : forall arrivals time,
  Forall (fun a : Z => a <= time) (StudentsBy arrivals time).
Proof.
  intros arrivals time. unfold StudentsBy.
  apply Forall_forall. intros a Ha. apply filter_In in Ha.
  apply Z.leb_le. tauto.
Qed.
Lemma departure_minimum_feasible_upper__departure_update_a :
  forall arrivals duration time cost,
  0 <= time -> DepartureMinimum arrivals duration time cost ->
  cost <= time*Zlength (StudentsBy arrivals time)-sum (StudentsBy arrivals time).
Proof.
  intros arrivals duration time cost Htime Hmin.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hmin.
  cbn in Hmin.
  destruct Hmin as [schedule [[Hschedule Hlower] Hcost]].
  pose proof (Hlower ([time], repeat time (length (StudentsBy arrivals time)))) as Hbound.
  cbn in Hbound.
  assert (Hfeasible : ShuttleSchedule (StudentsBy arrivals time) duration
    [time] (repeat time (length (StudentsBy arrivals time)))).
  { apply single_departure_schedule__departure_update_a;
      [apply students_by_arrived__departure_update_a | assumption]. }
  specialize (Hbound ltac:(split; [exact Hfeasible | split; [discriminate | reflexivity]])).
  rewrite single_departure_waiting__departure_update_a in Hbound.
  lia.
Qed.
Lemma filter_length_bound__departure_update_a : forall (A : Type) (f : A -> bool) xs,
  (length (filter f xs) <= length xs)%nat.
Proof.
  intros A f xs. induction xs as [|a xs IH]; cbn; [lia |].
  destruct (f a); cbn; lia.
Qed.
Lemma full_filter__departure_update_a : forall (A : Type) (f : A -> bool) xs,
  Zlength (filter f xs) = Zlength xs -> filter f xs = xs.
Proof.
  intros A f xs. rewrite !Zlength_correct.
  induction xs as [|a xs IH]; intros Hlen; [reflexivity |].
  cbn in Hlen |- *. destruct (f a) eqn:Ha; cbn in Hlen |- *.
  - f_equal. apply IH. lia.
  - pose proof (filter_length_bound__departure_update_a A f xs). lia.
Qed.
Lemma sum_upper__departure_update_a : forall xs time,
  Forall (fun a : Z => a <= time) xs -> sum xs <= time*Zlength xs.
Proof.
  intros xs time H. induction H as [|a xs Ha Hall IH].
  - rewrite Zlength_nil. change (0 <= time*0). lia.
  - rewrite Zlength_cons. change (a+sum xs <= time*(Zlength xs+1)). nia.
Qed.
Lemma final_batch_upper__departure_update_a : forall arrivals n k time,
  Zlength arrivals = n -> 0 <= k <= n ->
  Forall (fun a : Z => a <= time) arrivals ->
  sum arrivals - sum (sublist 0 k arrivals) <= time*(n-k).
Proof.
  intros arrivals n k time Hlen Hk Hall.
  assert (Hsplit : arrivals = sublist 0 k arrivals ++ sublist k n arrivals).
  { rewrite <- (sublist_self arrivals n (eq_sym Hlen)) at 1.
    apply sublist_split; lia. }
  assert (Htail : Forall (fun a : Z => a <= time) (sublist k n arrivals)).
  { rewrite Hsplit in Hall. apply Forall_app in Hall. tauto. }
  pose proof (sum_upper__departure_update_a _ time Htail) as Hupper.
  rewrite Zlength_sublist in Hupper by lia.
  rewrite Hsplit at 1. rewrite sum_app. lia.
Qed.
Lemma complete_computed_nonnegative__departure_update_a :
  forall arrivals duration events costs boarded sums n i eligible time value,
  Zlength arrivals = n -> 0 <= time -> eligible <= i ->
  ArrivalPrefixSums arrivals sums n ->
  Zlength (StudentsBy arrivals time) = n ->
  DepartureTable arrivals duration events costs boarded i ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
      Znth previous boarded 0*time) value ->
  0 <= time*n-Znth n sums 0+value.
Proof.
  intros arrivals duration events costs boarded sums n i eligible time value
    Hlen Htime Heli Hsums Hcomplete Htable Hmin.
  assert (Hfull : StudentsBy arrivals time = arrivals).
  { unfold StudentsBy. apply full_filter__departure_update_a.
    change (Zlength (StudentsBy arrivals time) = Zlength arrivals). lia. }
  pose proof (students_by_arrived__departure_update_a arrivals time) as Hall.
  rewrite Hfull in Hall.
  assert (Hn : 0 <= n) by (pose proof (Zlength_nonneg arrivals); lia).
  specialize (Hsums n ltac:(lia)) as Hsumfull.
  rewrite (sublist_self arrivals n (eq_sym Hlen)) in Hsumfull.
  unfold min_value_of_subset, min_object_of_subset in Hmin; cbn in Hmin.
  destruct Hmin as [previous [[Hprevious Hlower] Hvalue]].
  destruct Hprevious as [Hsent | Hprevious].
  - subst previous. cbn in Hvalue.
    pose proof (sum_upper__departure_update_a arrivals time Hall).
    lia.
  - assert (Hpreviousi : 0 <= previous < i) by lia.
    specialize (Htable previous Hpreviousi).
    destruct Htable as [Hboard [Hboardrange [Hcost Hminimum]]].
    destruct (previous =? -1) eqn:Hsent.
    { apply Z.eqb_eq in Hsent. lia. }
    assert (Hprefix : Znth (Znth previous boarded 0) sums 0 =
      sum (sublist 0 (Znth previous boarded 0) arrivals)).
    { apply Hsums. lia. }
    pose proof (final_batch_upper__departure_update_a arrivals n
      (Znth previous boarded 0) time Hlen ltac:(lia) Hall) as Hbatch.
    nia.
Qed.
Lemma completed_departure_extension__departure_update_a :
  forall arrivals duration events i time answer cost,
  StudentsBy arrivals time = arrivals ->
  sublist 0 (i+1) events = sublist 0 i events ++ [time] ->
  BestCompletedDeparture arrivals duration events i answer ->
  DepartureMinimum arrivals duration time cost -> cost < answer ->
  BestCompletedDeparture arrivals duration events (i+1) cost.
Proof.
  intros arrivals duration events i time answer cost Hfull Hprefix Hbest Hnew Hbetter.
  unfold DepartureMinimum in Hnew. rewrite Hfull in Hnew.
  unfold min_value_of_subset, min_object_of_subset in Hnew; cbn in Hnew.
  destruct Hnew as [[departures boarded]
    [[[Hschedule [Hnonempty Hlast]] Hnewlower] Hnewvalue]].
  cbn in *.
  unfold BestCompletedDeparture, min_value_of_subset, min_object_of_subset in Hbest |- *.
  cbn in Hbest |- *.
  destruct Hbest as [old [[Hold Hlower] Holdvalue]].
  exists cost. split; [split | reflexivity].
  - right. exists departures, boarded. split; [exact Hschedule |].
    split; [exact Hnonempty |]. split.
    + rewrite Hprefix, Hlast. apply in_or_app. right. cbn; auto.
    + symmetry. exact Hnewvalue.
  - intros value Hvalue. destruct Hvalue as [Hsent | Hvalue].
    + subst value. pose proof (Hlower 2000000000000000000 (or_introl eq_refl)). lia.
    + destruct Hvalue as [departures' [boarded' [Hschedule'
        [Hnonempty' [Hlastin Hvalue]]]]].
      rewrite Hprefix in Hlastin. apply in_app_or in Hlastin.
      destruct Hlastin as [Hprevious | Hcurrent].
      * assert (Hvalueold : value = 2000000000000000000 \/
          exists ds bs, ShuttleSchedule arrivals duration ds bs /\
            ds <> nil /\ In (last ds 0) (sublist 0 i events) /\
            value = TotalWaiting arrivals bs).
        { right. exists departures', boarded'. tauto. }
        specialize (Hlower value Hvalueold). lia.
      * cbn in Hcurrent. destruct Hcurrent as [Htime | Hfalse]; [|contradiction].
        specialize (Hnewlower (departures', boarded')
          ltac:(cbn; split; [exact Hschedule' | split; [exact Hnonempty' | symmetry; exact Htime]])).
        cbn in Hnewlower. lia.
Qed.
Lemma candidate_interval__departure_update_a : forall arrivals duration time,
  In time (DepartureCandidates arrivals duration) <->
  exists arrival, In arrival arrivals /\ arrival <= time < arrival+duration.
Proof.
  intros arrivals duration time. unfold DepartureCandidates.
  rewrite in_flat_map. split.
  - intros [arrival [Hin Hrange]]. exists arrival. split; [assumption |].
    apply In_Zrange. exact Hrange.
  - intros [arrival [Hin Hrange]]. exists arrival. split; [assumption |].
    apply In_Zrange. exact Hrange.
Qed.
Lemma normalized_batch_candidate__departure_update_a :
  forall arrivals duration previous earliest latest original,
  In earliest arrivals -> In latest arrivals ->
  earliest <= latest -> previous < earliest -> 1 <= duration ->
  latest <= original -> previous+duration <= original ->
  In (Z.max latest (previous+duration)) (DepartureCandidates arrivals duration) /\
  Z.max latest (previous+duration) <= original.
Proof.
  intros arrivals duration previous earliest latest original
    Hearliest Hlatest Hbatch Hprevious Hduration Hlatesttime Hgap.
  split; [apply candidate_interval__departure_update_a | lia].
  destruct (Z_le_dec (previous+duration) latest) as [Hmax | Hmax].
  - rewrite Z.max_l by lia. exists latest. split; [assumption | lia].
  - rewrite Z.max_r by lia. exists earliest. split; [assumption | lia].
Qed.
Lemma nonempty_list_minimum__departure_update_a : forall xs : list Z,
  xs <> nil -> exists least, In least xs /\ forall item, In item xs -> least <= item.
Proof.
  intros xs. induction xs as [|a xs IH]; intros Hnonempty; [contradiction |].
  destruct xs as [|b xs].
  - exists a. split; [left; reflexivity |]. intros item [Hitem | Hfalse];
      [subst item; lia | contradiction].
  - destruct (IH ltac:(discriminate)) as [least [Hin Hlower]].
    destruct (Z_le_dec a least) as [Haleast | Hleasta].
    + exists a. split; [left; reflexivity |].
      intros item [Hitem | Hitem]; [subst item; lia |].
      specialize (Hlower item Hitem). lia.
    + exists least. split; [right; exact Hin |].
      intros item [Hitem | Hitem]; [subst item; lia |].
      apply Hlower; assumption.
Qed.
Lemma earliest_departure_choice__departure_update_a :
  forall departures arrival target,
  In target departures -> arrival <= target ->
  exists chosen, In chosen departures /\ arrival <= chosen /\ chosen <= target /\
    forall other, In other departures -> arrival <= other -> chosen <= other.
Proof.
  intros departures arrival target Htarget Harrival.
  assert (Hfiltered : In target (filter (fun d => arrival <=? d) departures)).
  { apply filter_In. split; [assumption | apply Z.leb_le; assumption]. }
  assert (Hnonempty : filter (fun d => arrival <=? d) departures <> nil).
  { intros Hnil. rewrite Hnil in Hfiltered. contradiction. }
  destruct (nonempty_list_minimum__departure_update_a _ Hnonempty)
    as [chosen [Hchosen Hlower]].
  apply filter_In in Hchosen. destruct Hchosen as [Hchosen Hvalid].
  apply Z.leb_le in Hvalid.
  exists chosen. split; [exact Hchosen |]. split; [exact Hvalid |].
  split; [apply Hlower; exact Hfiltered |].
  intros other Hin Hvalid'. apply Hlower. apply filter_In.
  split; [assumption | apply Z.leb_le; assumption].
Qed.
Lemma greedy_boarding_cost__departure_update_a :
  forall arrivals boarded departures,
  Forall2 (fun a d : Z => a <= d /\ In d departures) arrivals boarded ->
  exists greedy,
    Forall2 (fun a d : Z => a <= d /\ In d departures /\
      forall other, In other departures -> a <= other -> d <= other) arrivals greedy /\
    TotalWaiting arrivals greedy <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals boarded departures H.
  induction H as [|arrival departure arrivals boarded Hfirst Htail IH].
  - exists nil. split; [constructor | lia].
  - destruct Hfirst as [Harrival Hdeparture].
    destruct (earliest_departure_choice__departure_update_a departures arrival departure
      Hdeparture Harrival) as [chosen [Hchosen [Hvalid [Hbetter Hearliest]]]].
    destruct IH as [greedy [Hgreedy Hcost]].
    exists (chosen::greedy). split.
    + constructor; [tauto | exact Hgreedy].
    + change (chosen-arrival+TotalWaiting arrivals greedy <=
        departure-arrival+TotalWaiting arrivals boarded). lia.
Qed.
Lemma departure_gap_all_pairs__departure_update_a :
  forall departures duration,
  0 <= duration ->
  (forall trip, 0 <= trip < Zlength departures-1 ->
    Znth trip departures 0+duration <= Znth (trip+1) departures 0) ->
  forall i j, 0 <= i < j -> j < Zlength departures ->
    Znth i departures 0+duration <= Znth j departures 0.
Proof.
  intros departures duration Hd Hgap i j Hij Hj.
  assert (Hindex : j = i+Z.of_nat (S (Z.to_nat (j-i-1)))) by lia.
  rewrite Hindex in Hj |- *.
  set (n := Z.to_nat (j-i-1)) in *.
  clearbody n. assert (Hi : 0 <= i) by lia.
  clear j Hindex Hij.
  revert Hj. induction n as [|n IH]; intros Hj.
  - replace (i+Z.of_nat (S 0)) with (i+1) by lia. apply Hgap. lia.
  - assert (Hindex : i+Z.of_nat (S (S n)) = i+Z.of_nat (S n)+1) by lia.
    rewrite Hindex in Hj |- *.
    specialize (IH ltac:(lia)).
    pose proof (Hgap (i+Z.of_nat (S n)) ltac:(lia)) as Hstep.
    lia.
Qed.
Lemma last_index__departure_update_a : forall xs : list Z,
  xs <> nil -> last xs 0 = Znth (Zlength xs-1) xs 0.
Proof.
  intros xs. induction xs using rev_ind; intros Hnonempty; [contradiction |].
  rewrite last_last.
  assert (Hindex : Zlength (xs++[x])-1 = Zlength xs).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  rewrite Hindex.
  rewrite app_Znth2 by lia.
  replace (Zlength xs-Zlength xs) with 0 by lia.
  rewrite Znth0_cons. reflexivity.
Qed.
Lemma schedule_departure_upper__departure_update_a :
  forall arrivals duration departures boarded time,
  0 <= duration -> ShuttleSchedule arrivals duration departures boarded ->
  departures <> nil -> last departures 0 = time ->
  Forall (fun departure : Z => departure <= time) departures.
Proof.
  intros arrivals duration departures boarded time Hd Hschedule Hnonempty Hlast.
  destruct Hschedule as [Hnonnegative [Hgap Hboard]].
  rewrite last_index__departure_update_a in Hlast by assumption.
  apply Forall_forall. intros departure Hin.
  apply In_nth with (d:=0) in Hin.
  destruct Hin as [index [Hindex Hdeparture]].
  assert (Hrange : 0 <= Z.of_nat index < Zlength departures).
  { rewrite Zlength_correct. lia. }
  assert (Hnth : Znth (Z.of_nat index) departures 0 = departure).
  { unfold Znth. rewrite Nat2Z.id. exact Hdeparture. }
  destruct (Z.eq_dec (Z.of_nat index) (Zlength departures-1)) as [Hlastindex | Hearlier].
  - rewrite Hlastindex, Hlast in Hnth. lia.
  - pose proof (departure_gap_all_pairs__departure_update_a departures duration Hd Hgap
      (Z.of_nat index) (Zlength departures-1) ltac:(lia) ltac:(lia)) as Hbound.
    lia.
Qed.
Lemma waiting_append__departure_update_a : forall arrivals boarded extra extra_boarded,
  length arrivals = length boarded ->
  TotalWaiting (arrivals++extra) (boarded++extra_boarded) =
  TotalWaiting arrivals boarded + TotalWaiting extra extra_boarded.
Proof.
  intros arrivals. induction arrivals as [|a arrivals IH];
    intros boarded extra extra_boarded Hlength; destruct boarded as [|d boarded];
    cbn in Hlength; try discriminate.
  - reflexivity.
  - change (d-a+TotalWaiting (arrivals++extra) (boarded++extra_boarded) =
      (d-a+TotalWaiting arrivals boarded)+TotalWaiting extra extra_boarded).
    rewrite IH by lia. ring.
Qed.
Lemma schedule_append__departure_update_a :
  forall arrivals duration departures boarded pending time,
  ShuttleSchedule arrivals duration departures boarded ->
  Forall (fun departure : Z => departure+duration <= time) departures ->
  Forall (fun arrival : Z => arrival <= time) pending -> 0 <= time ->
  ShuttleSchedule (arrivals++pending) duration (departures++[time])
    (boarded++repeat time (length pending)).
Proof.
  intros arrivals duration departures boarded pending time
    [Hnonnegative [Hgap Hboard]] Hbefore Hpending Htime.
  unfold ShuttleSchedule. split.
  - apply Forall_app. split; [assumption | constructor; [assumption | constructor]].
  - split.
    + intros trip Htrip. rewrite Zlength_app, Zlength_cons, Zlength_nil in Htrip.
      assert (Hrange : 0 <= trip < Zlength departures) by lia.
      rewrite app_Znth1 by lia.
      destruct (Z_lt_dec (trip+1) (Zlength departures)) as [Hinterior | Hlast].
      * rewrite app_Znth1 by lia. apply Hgap. lia.
      * rewrite app_Znth2 by lia.
        replace (trip+1-Zlength departures) with 0 by lia.
        rewrite Znth0_cons. rewrite Forall_forall in Hbefore.
        apply Hbefore. unfold Znth. apply nth_In.
        rewrite Zlength_correct in Hrange. lia.
    + assert (Hprefix : Forall2 (fun a d : Z => a <= d /\
          In d (departures++[time])) arrivals boarded).
      { induction Hboard as [|a d arrivals boarded Hpair Htail IH].
        - constructor.
        - constructor; [|exact IH]. destruct Hpair as [Hvalid Hin].
          split; [assumption | apply in_or_app; left; assumption]. }
      assert (Hsuffix : Forall2 (fun a d : Z => a <= d /\
          In d (departures++[time])) pending (repeat time (length pending))).
      { induction Hpending as [|a pending Ha Hrest IH].
        - constructor.
        - cbn. constructor; [|exact IH]. split; [assumption |].
          apply in_or_app. right. left. reflexivity. }
      clear Hboard.
      induction Hprefix as [|a d arrivals boarded Hpair Htail IH]; cbn.
      * exact Hsuffix.
      * constructor; [exact Hpair | exact IH].
Qed.
Lemma remap_last_boarding__departure_update_a :
  forall arrivals boarded earlier original normalized,
  normalized <= original ->
  Forall (fun a : Z => a <= normalized) arrivals ->
  Forall2 (fun a d : Z => a <= d /\ In d (earlier++[original])) arrivals boarded ->
  Forall2 (fun a d : Z => a <= d /\ In d (earlier++[normalized])) arrivals
    (List.map (fun d => if d =? original then normalized else d) boarded) /\
  TotalWaiting arrivals (List.map (fun d => if d =? original then normalized else d) boarded)
    <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals boarded earlier original normalized Hle Hall Hboard.
  revert Hall. induction Hboard as [|a d arrivals boarded Hpair Htail IH]; intros Hall.
  - cbn [List.map]. split; [apply Forall2_nil | change (0 <= 0); lia].
  - inversion Hall as [|a' arrivals' Ha Hrest]; subst.
    destruct (IH Hrest) as [Hnew Hcost].
    destruct Hpair as [Hvalid Hin]. cbn.
    destruct (d =? original) eqn:Hd.
    + split.
      * constructor; [|exact Hnew]. split; [assumption |].
        apply in_or_app. right. left. reflexivity.
      * apply Z.eqb_eq in Hd. subst d.
        change (normalized-a+TotalWaiting arrivals
          (List.map (fun d => if d =? original then normalized else d) boarded) <=
          original-a+TotalWaiting arrivals boarded). lia.
    + split.
      * constructor; [|exact Hnew]. split; [assumption |].
        apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        -- apply in_or_app. left. assumption.
        -- cbn in Hin. destruct Hin as [Heq | Hfalse]; [|contradiction].
           apply Z.eqb_neq in Hd. congruence.
      * change (d-a+TotalWaiting arrivals
          (List.map (fun d => if d =? original then normalized else d) boarded) <=
          d-a+TotalWaiting arrivals boarded). lia.
Qed.
Lemma normalize_last_schedule__departure_update_a :
  forall arrivals duration earlier boarded original normalized,
  ShuttleSchedule arrivals duration (earlier++[original]) boarded ->
  0 <= normalized <= original ->
  Forall (fun departure : Z => departure+duration <= normalized) earlier ->
  Forall (fun arrival : Z => arrival <= normalized) arrivals ->
  ShuttleSchedule arrivals duration (earlier++[normalized])
    (List.map (fun d => if d =? original then normalized else d) boarded) /\
  TotalWaiting arrivals (List.map (fun d => if d =? original then normalized else d) boarded)
    <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals duration earlier boarded original normalized
    [Hnonnegative [Hgap Hboard]] Hnormalized Hbefore Harrivals.
  destruct (remap_last_boarding__departure_update_a arrivals boarded earlier original
    normalized ltac:(lia) Harrivals Hboard) as [Hnewboard Hcost].
  split; [|exact Hcost]. unfold ShuttleSchedule.
  apply Forall_app in Hnonnegative. split.
  - apply Forall_app. split; [tauto | constructor; [lia | constructor]].
  - split; [|exact Hnewboard].
    intros trip Htrip. rewrite Zlength_app, Zlength_cons, Zlength_nil in Htrip.
    assert (Hrange : 0 <= trip < Zlength earlier) by lia.
    rewrite app_Znth1 by lia.
    destruct (Z_lt_dec (trip+1) (Zlength earlier)) as [Hinterior | Hlast].
    + pose proof (Hgap trip ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)) as Hstep.
      rewrite !app_Znth1 in Hstep by lia. rewrite app_Znth1 by lia. exact Hstep.
    + rewrite app_Znth2 by lia.
      replace (trip+1-Zlength earlier) with 0 by lia.
      rewrite Znth0_cons. rewrite Forall_forall in Hbefore.
      apply Hbefore. unfold Znth. apply nth_In.
      rewrite Zlength_correct in Hrange. lia.
Qed.
Lemma filter_true__departure_update_a : forall (A : Type) (f : A -> bool) xs,
  Forall (fun a => f a = true) xs -> filter f xs = xs.
Proof.
  intros A f xs H. induction H; cbn; [reflexivity |]. rewrite H, IHForall. reflexivity.
Qed.
Lemma filter_false__departure_update_a : forall (A : Type) (f : A -> bool) xs,
  Forall (fun a => f a = false) xs -> filter f xs = nil.
Proof.
  intros A f xs H. induction H; cbn; [reflexivity |]. rewrite H, IHForall. reflexivity.
Qed.
Lemma students_partition__departure_update_a : forall arrivals time,
  increasing arrivals ->
  arrivals = StudentsBy arrivals time ++ filter (fun a => time <? a) arrivals.
Proof.
  intros arrivals time. induction arrivals as [|a arrivals IH]; intros Hinc; [reflexivity |].
  assert (Htailinc : increasing arrivals).
  { apply increasing_aux_tail_increasing with a. exact Hinc. }
  destruct (Z_le_dec a time) as [Harrived | Hfuture].
  - unfold StudentsBy. cbn.
    assert (Ha : (a <=? time) = true) by (apply Z.leb_le; lia).
    assert (Hb : (time <? a) = false) by (apply Z.ltb_ge; lia).
    rewrite Ha, Hb. cbn. f_equal. apply IH. assumption.
  - assert (Hall : Forall (fun arrival : Z => time < arrival) (a::arrivals)).
    { apply Forall_forall. intros arrival Hin. cbn in Hin.
      destruct Hin as [Heq | Hin]; [subst arrival; lia |].
      pose proof (increasing_aux_head_le_all_In arrivals a arrival Hinc Hin). lia. }
    assert (Hnone : StudentsBy (a::arrivals) time = nil).
    { unfold StudentsBy. apply filter_false__departure_update_a.
      apply Forall_forall. intros arrival Hin. rewrite Forall_forall in Hall.
      specialize (Hall arrival Hin). apply Z.leb_gt. assumption. }
    assert (Hremaining : filter (fun arrival => time <? arrival) (a::arrivals) = a::arrivals).
    { apply filter_true__departure_update_a.
      apply Forall_forall. intros arrival Hin. rewrite Forall_forall in Hall.
      specialize (Hall arrival Hin). apply Z.ltb_lt. assumption. }
    rewrite Hnone, Hremaining. reflexivity.
Qed.
Lemma students_prefix__departure_update_a : forall arrivals time,
  increasing arrivals ->
  StudentsBy arrivals time = sublist 0 (Zlength (StudentsBy arrivals time)) arrivals.
Proof.
  intros arrivals time Hinc.
  pose proof (students_partition__departure_update_a arrivals time Hinc) as Hpartition.
  set (passed := StudentsBy arrivals time) in *.
  rewrite Hpartition. rewrite sublist_app_exact1. reflexivity.
Qed.
Lemma computed_feasible_schedule__departure_update_a :
  forall arrivals duration events costs boarded sums n i eligible time value,
  Zlength arrivals = n -> increasing arrivals -> 1 <= duration -> 0 <= time ->
  StudentsBy arrivals time = arrivals -> ArrivalPrefixSums arrivals sums n ->
  DepartureTable arrivals duration events costs boarded i -> eligible <= i ->
  (forall previous, 0 <= previous < eligible ->
    Znth previous events 0 <= time-duration) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0+Znth (Znth previous boarded 0) sums 0-
      Znth previous boarded 0*time) value ->
  exists departures riders,
    ShuttleSchedule arrivals duration departures riders /\ departures <> nil /\
    last departures 0 = time /\
    TotalWaiting arrivals riders = time*n-Znth n sums 0+value.
Proof.
  intros arrivals duration events costs boarded sums n i eligible time value
    Hlen Hinc Hduration Htime Hfull Hsums Htable Heli Hdeadline Hmin.
  assert (Hn : 0 <= n) by (pose proof (Zlength_nonneg arrivals); lia).
  pose proof (Hsums n ltac:(lia)) as Hsumfull.
  rewrite (sublist_self arrivals n (eq_sym Hlen)) in Hsumfull.
  pose proof (students_by_arrived__departure_update_a arrivals time) as Hall.
  rewrite Hfull in Hall.
  unfold min_value_of_subset, min_object_of_subset in Hmin; cbn in Hmin.
  destruct Hmin as [previous [[Hprevious Hlower] Hvalue]].
  destruct Hprevious as [Hsent | Hprevious].
  - subst previous. cbn in Hvalue.
    exists [time], (repeat time (length arrivals)). split.
    + apply single_departure_schedule__departure_update_a; assumption.
    + split; [discriminate |]. split; [reflexivity |].
      rewrite single_departure_waiting__departure_update_a. lia.
  - pose proof (Htable previous ltac:(lia)) as Hentry.
    destruct Hentry as [Hcount [Hcountrange [Hcost Hminimum]]].
    destruct (previous =? -1) eqn:Hsent; [apply Z.eqb_eq in Hsent; lia |].
    unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hminimum.
    cbn in Hminimum.
    destruct Hminimum as [[old_departures old_riders]
      [[[Hold [Hnonempty Hlast]] Holdlower] Holdvalue]].
    cbn in Hold, Hnonempty, Hlast, Holdvalue.
    set (passed := StudentsBy arrivals (Znth previous events 0)) in *.
    set (pending := filter (fun a => Znth previous events 0 <? a) arrivals).
    assert (Hpartition : arrivals = passed++pending).
    { apply students_partition__departure_update_a. assumption. }
    assert (Hpending : Forall (fun a : Z => a <= time) pending).
    { rewrite Hpartition in Hall. apply Forall_app in Hall. tauto. }
    assert (Hbefore : Forall (fun d : Z => d+duration <= time) old_departures).
    { pose proof (schedule_departure_upper__departure_update_a passed duration
        old_departures old_riders (Znth previous events 0) ltac:(lia)
        Hold Hnonempty Hlast) as Hupper.
      apply Forall_forall. intros d Hin. rewrite Forall_forall in Hupper.
      specialize (Hupper d Hin). specialize (Hdeadline previous Hprevious). lia. }
    assert (Hnew : ShuttleSchedule arrivals duration (old_departures++[time])
      (old_riders++repeat time (length pending))).
    { rewrite Hpartition. apply schedule_append__departure_update_a; assumption. }
    assert (Hlength : length passed = length old_riders).
    { destruct Hold as [_ [_ Hboarding]]. apply Forall2_length in Hboarding. exact Hboarding. }
    assert (Hprefixsum : Znth (Znth previous boarded 0) sums 0 = sum passed).
    { transitivity (sum (sublist 0 (Znth previous boarded 0) arrivals)).
      - apply Hsums. lia.
      - f_equal. rewrite Hcount.
        change (sublist 0 (Zlength (StudentsBy arrivals (Znth previous events 0))) arrivals =
          StudentsBy arrivals (Znth previous events 0)).
        symmetry. apply students_prefix__departure_update_a. assumption. }
    assert (Hlengthpart : n = Zlength passed+Zlength pending).
    { rewrite Hpartition, Zlength_app in Hlen. lia. }
    assert (Hsumpart : sum arrivals = sum passed+sum pending).
    { rewrite Hpartition at 1. rewrite sum_app. reflexivity. }
    exists (old_departures++[time]), (old_riders++repeat time (length pending)).
    split; [exact Hnew |]. split.
    + intros Hnil. apply app_eq_nil in Hnil. destruct Hnil as [_ Hbad]. discriminate.
    + split; [apply last_last |].
      rewrite Hpartition at 1.
      rewrite waiting_append__departure_update_a by assumption.
      rewrite single_departure_waiting__departure_update_a. nia.
Qed.
Lemma forall2_split_left__departure_update_a :
  forall (R : Z -> Z -> Prop) before after paired,
  Forall2 R (before++after) paired ->
  exists paired_before paired_after,
    paired = paired_before++paired_after /\
    Forall2 R before paired_before /\ Forall2 R after paired_after.
Proof.
  intros R before. induction before as [|a before IH]; intros after paired H.
  - exists nil, paired. split; [reflexivity |]. split; [constructor | exact H].
  - destruct paired as [|b paired]; inversion H as [|a' b' before' paired' Hpair Htail]; subst.
    destruct (IH after paired Htail) as [paired_before [paired_after [Hsplit [Hbefore Hafter]]]].
    exists (b::paired_before), paired_after. split.
    + cbn. rewrite Hsplit. reflexivity.
    + split; [constructor; assumption | assumption].
Qed.
Lemma greedy_prefix_boarding__departure_update_a :
  forall earlier final cutoff arrivals riders,
  In cutoff earlier -> cutoff < final ->
  Forall (fun a : Z => a <= cutoff) arrivals ->
  Forall2 (fun a d : Z => a <= d /\ In d (earlier++[final]) /\
    forall other, In other (earlier++[final]) -> a <= other -> d <= other) arrivals riders ->
  Forall2 (fun a d : Z => a <= d /\ In d earlier) arrivals riders.
Proof.
  intros earlier final cutoff arrivals riders Hcutoff Hfinal Hall Hboard.
  revert Hall. induction Hboard as [|a d arrivals riders Hpair Htail IH]; intros Hall.
  - constructor.
  - inversion Hall as [|a' arrivals' Ha Hrest]; subst.
    constructor; [|apply IH; assumption].
    destruct Hpair as [Hvalid [Hin Hearliest]]. split; [assumption |].
    assert (Hsmall : d <= cutoff).
    { apply Hearliest; [apply in_or_app; left; assumption | assumption]. }
    apply in_app_or in Hin. destruct Hin as [Hin | Hin]; [assumption |].
    cbn in Hin. destruct Hin as [Heq | Hfalse]; [lia | contradiction].
Qed.
Lemma greedy_suffix_boarding__departure_update_a :
  forall earlier final cutoff arrivals riders,
  Forall (fun d : Z => d <= cutoff) earlier ->
  Forall (fun a : Z => cutoff < a) arrivals ->
  Forall2 (fun a d : Z => a <= d /\ In d (earlier++[final]) /\
    forall other, In other (earlier++[final]) -> a <= other -> d <= other) arrivals riders ->
  riders = repeat final (length arrivals).
Proof.
  intros earlier final cutoff arrivals riders Hearlier Hall Hboard.
  revert Hall. induction Hboard as [|a d arrivals riders Hpair Htail IH]; intros Hall.
  - reflexivity.
  - inversion Hall as [|a' arrivals' Ha Hrest]; subst.
    destruct Hpair as [Hvalid [Hin Hearliest]].
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + rewrite Forall_forall in Hearlier. specialize (Hearlier d Hin). lia.
    + cbn in Hin. destruct Hin as [Heq | Hfalse]; [|contradiction].
      cbn. f_equal; [lia | apply IH; assumption].
Qed.
Lemma nonempty_last_in__departure_update_a : forall xs : list Z,
  xs <> nil -> In (last xs 0) xs.
Proof.
  intros xs Hnonempty. rewrite last_index__departure_update_a by assumption.
  unfold Znth. apply nth_In.
  assert (Hpositive : 0 < Zlength xs).
  { destruct xs; [contradiction |]. rewrite Zlength_cons.
    pose proof (Zlength_nonneg xs). lia. }
  rewrite Zlength_correct in *. lia.
Qed.
Lemma greedy_final_decomposition__departure_update_a :
  forall arrivals duration earlier final cutoff riders,
  increasing arrivals -> 0 <= duration -> earlier <> nil -> last earlier 0 = cutoff ->
  cutoff < final ->
  ShuttleSchedule arrivals duration (earlier++[final]) riders ->
  Forall2 (fun a d : Z => a <= d /\ In d (earlier++[final]) /\
    forall other, In other (earlier++[final]) -> a <= other -> d <= other) arrivals riders ->
  exists prefix_riders,
    ShuttleSchedule (StudentsBy arrivals cutoff) duration earlier prefix_riders /\
    riders = prefix_riders++repeat final
      (length (filter (fun a => cutoff <? a) arrivals)) /\
    TotalWaiting arrivals riders =
      TotalWaiting (StudentsBy arrivals cutoff) prefix_riders +
      final*Zlength (filter (fun a => cutoff <? a) arrivals)-
      sum (filter (fun a => cutoff <? a) arrivals).
Proof.
  intros arrivals duration earlier final cutoff riders Hinc Hduration Hnonempty Hlast
    Hfinal [Hnonnegative [Hgap Hboard]] Hgreedy.
  apply Forall_app in Hnonnegative. destruct Hnonnegative as [Hnonnegative Hfinalnonnegative].
  assert (Hprefixgap : forall trip, 0 <= trip < Zlength earlier-1 ->
    Znth trip earlier 0+duration <= Znth (trip+1) earlier 0).
  { intros trip Htrip.
    pose proof (Hgap trip ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)) as Hstep.
    rewrite !app_Znth1 in Hstep by lia. exact Hstep. }
  assert (Hupper : Forall (fun d : Z => d <= cutoff) earlier).
  { apply Forall_forall. intros d Hin. apply In_nth with (d:=0) in Hin.
    destruct Hin as [j [Hj Hd]].
    assert (Hrange : 0 <= Z.of_nat j < Zlength earlier).
    { rewrite Zlength_correct. lia. }
    assert (Hnth : Znth (Z.of_nat j) earlier 0 = d).
    { unfold Znth. rewrite Nat2Z.id. assumption. }
    rewrite last_index__departure_update_a in Hlast by assumption.
    destruct (Z.eq_dec (Z.of_nat j) (Zlength earlier-1)) as [Heq | Hneq].
    - rewrite Heq, Hlast in Hnth. lia.
    - pose proof (departure_gap_all_pairs__departure_update_a earlier duration Hduration
        Hprefixgap (Z.of_nat j) (Zlength earlier-1) ltac:(lia) ltac:(lia)). lia. }
  pose proof (students_partition__departure_update_a arrivals cutoff Hinc) as Hpartition.
  rewrite Hpartition in Hgreedy.
  destruct (forall2_split_left__departure_update_a _ _ _ _ Hgreedy)
    as [prefix_riders [suffix_riders [Hriders [Hprefix Hsuffix]]]].
  assert (Hcutoffin : In cutoff earlier).
  { rewrite <- Hlast. apply nonempty_last_in__departure_update_a. assumption. }
  pose proof (greedy_prefix_boarding__departure_update_a earlier final cutoff _ _
    Hcutoffin Hfinal (students_by_arrived__departure_update_a arrivals cutoff) Hprefix) as Hvalidprefix.
  assert (Hpending : Forall (fun a : Z => cutoff < a)
    (filter (fun a => cutoff <? a) arrivals)).
  { apply Forall_forall. intros a Hin. apply filter_In in Hin.
    apply Z.ltb_lt. tauto. }
  pose proof (greedy_suffix_boarding__departure_update_a earlier final cutoff _ _
    Hupper Hpending Hsuffix) as Hvalidsuffix.
  exists prefix_riders. split.
  - unfold ShuttleSchedule. tauto.
  - rewrite <- Hvalidsuffix. split; [exact Hriders |].
    rewrite Hriders, Hpartition at 1.
    rewrite waiting_append__departure_update_a by
      (apply Forall2_length in Hvalidprefix; exact Hvalidprefix).
    rewrite Hvalidsuffix, single_departure_waiting__departure_update_a. ring.
Qed.
Lemma prefix_departures_model__departure_update_a :
  forall arrivals duration prefix suffix riders,
  ShuttleSchedule arrivals duration (prefix++suffix) riders ->
  ShuttleSchedule nil duration prefix nil.
Proof.
  intros arrivals duration prefix suffix riders [Hnonnegative [Hgap Hboard]].
  unfold ShuttleSchedule. apply Forall_app in Hnonnegative.
  split; [tauto |]. split; [|constructor].
  intros trip Htrip.
  pose proof (Hgap trip ltac:(rewrite Zlength_app; pose proof (Zlength_nonneg suffix); lia)) as Hstep.
  rewrite !app_Znth1 in Hstep by lia. exact Hstep.
Qed.
Lemma delete_unused_penultimate__departure_update_a :
  forall arrivals duration before previous final riders,
  0 <= duration ->
  ShuttleSchedule arrivals duration (before++[previous;final]) riders ->
  ~ In previous riders ->
  ShuttleSchedule arrivals duration (before++[final]) riders.
Proof.
  intros arrivals duration before previous final riders Hduration Hschedule Hunused.
  pose proof Hschedule as [Hnonnegative [Hgap Hboard]].
  assert (Hmodelbefore : ShuttleSchedule nil duration before nil).
  { eapply prefix_departures_model__departure_update_a. exact Hschedule. }
  assert (Hwhole : ShuttleSchedule arrivals duration ((before++[previous])++[final]) riders).
  { rewrite <- app_assoc. exact Hschedule. }
  pose proof (prefix_departures_model__departure_update_a _ _ _ _ _ Hwhole) as Hmodelprevious.
  assert (Hpreviousnonempty : before++[previous] <> nil).
  { intros Hnil. apply app_eq_nil in Hnil. destruct Hnil as [_ Hbad]. discriminate. }
  pose proof (schedule_departure_upper__departure_update_a nil duration
    (before++[previous]) nil previous Hduration Hmodelprevious Hpreviousnonempty
    ltac:(apply last_last)) as Hupper.
  apply Forall_app in Hupper. destruct Hupper as [Hupper Hupperlast].
  assert (Hgapfinal : previous+duration <= final).
  { pose proof (Hgap (Zlength before)
      ltac:(rewrite Zlength_app, !Zlength_cons, Zlength_nil;
        pose proof (Zlength_nonneg before); lia)) as Hstep.
    rewrite !app_Znth2 in Hstep by lia.
    replace (Zlength before-Zlength before) with 0 in Hstep by lia.
    replace (Zlength before+1-Zlength before) with 1 in Hstep by lia.
    cbn [Znth] in Hstep. exact Hstep. }
  assert (Hbefore : Forall (fun d : Z => d+duration <= final) before).
  { apply Forall_forall. intros d Hin. rewrite Forall_forall in Hupper.
    specialize (Hupper d Hin). lia. }
  assert (Hfinal : 0 <= final).
  { rewrite Forall_forall in Hnonnegative. apply Hnonnegative.
    apply in_or_app. right. cbn; auto. }
  pose proof (schedule_append__departure_update_a nil duration before nil nil final
    Hmodelbefore Hbefore ltac:(constructor) Hfinal) as Hmodelnew.
  cbn in Hmodelnew.
  destruct Hmodelnew as [Hnonnegative' [Hgap' Hnilboard]].
  unfold ShuttleSchedule. split; [assumption |]. split; [assumption |].
  clear Hschedule Hwhole.
  revert Hunused. induction Hboard as [|a d arrivals riders Hpair Htail IH]; intros Hunused.
  - constructor.
  - constructor.
    + destruct Hpair as [Hvalid Hin]. split; [assumption |].
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * apply in_or_app. left. assumption.
      * cbn in Hin. destruct Hin as [Hprevious | [Hfinaleq | Hfalse]].
        -- exfalso. apply Hunused. left. congruence.
        -- apply in_or_app. right. left. assumption.
        -- contradiction.
    + apply IH. intros Hin. apply Hunused. right. assumption.
Qed.
Lemma forall2_weaken__departure_update_a :
  forall (R S : Z -> Z -> Prop) xs ys,
  (forall a b, R a b -> S a b) -> Forall2 R xs ys -> Forall2 S xs ys.
Proof.
  intros R S xs ys Himp H. induction H; constructor; auto.
Qed.
Lemma greedy_schedule__departure_update_a :
  forall arrivals duration departures riders,
  ShuttleSchedule arrivals duration departures riders ->
  exists greedy,
    ShuttleSchedule arrivals duration departures greedy /\
    Forall2 (fun a d : Z => a <= d /\ In d departures /\
      forall other, In other departures -> a <= other -> d <= other) arrivals greedy /\
    TotalWaiting arrivals greedy <= TotalWaiting arrivals riders.
Proof.
  intros arrivals duration departures riders [Hnonnegative [Hgap Hboard]].
  destruct (greedy_boarding_cost__departure_update_a _ _ _ Hboard)
    as [greedy [Hgreedy Hcost]].
  exists greedy. split; [|tauto]. unfold ShuttleSchedule. split; [assumption |].
  split; [assumption |]. eapply forall2_weaken__departure_update_a; [|exact Hgreedy].
  intros a d [Ha [Hin Hminimum]]. tauto.
Qed.
Lemma schedule_last_decompose__departure_update_a :
  forall departures time, departures <> nil -> last departures 0 = time ->
  exists prefix, departures = prefix++[time].
Proof.
  intros departures time Hnonempty Hlast. induction departures using rev_ind.
  - contradiction.
  - rewrite last_last in Hlast. subst x. exists departures. reflexivity.
Qed.
Lemma nonempty_list_maximum__departure_update_a : forall xs : list Z,
  xs <> nil -> exists greatest, In greatest xs /\ forall item, In item xs -> item <= greatest.
Proof.
  intros xs. induction xs as [|a xs IH]; intros Hnonempty; [contradiction |].
  destruct xs as [|b xs].
  - exists a. split; [left; reflexivity |]. intros item [Hitem | Hfalse];
      [subst item; lia | contradiction].
  - destruct (IH ltac:(discriminate)) as [greatest [Hin Hupper]].
    destruct (Z_le_dec a greatest) as [Hagreatest | Hgreatesta].
    + exists greatest. split; [right; exact Hin |].
      intros item [Hitem | Hitem]; [subst item; lia |]. apply Hupper; assumption.
    + exists a. split; [left; reflexivity |].
      intros item [Hitem | Hitem]; [subst item; lia |].
      specialize (Hupper item Hitem). lia.
Qed.
Lemma students_between_equal__departure_update_a : forall arrivals lower upper,
  lower <= upper -> Forall (fun a : Z => a <= lower) (StudentsBy arrivals upper) ->
  StudentsBy arrivals lower = StudentsBy arrivals upper.
Proof.
  intros arrivals. induction arrivals as [|a arrivals IH]; intros lower upper Hle Hall;
    [reflexivity |].
  unfold StudentsBy in Hall |- *. cbn in Hall |- *.
  destruct (a <=? upper) eqn:Hupper.
  - inversion Hall as [|a' arrivals' Ha Hrest]; subst.
    assert (Hlower : (a <=? lower) = true) by (apply Z.leb_le; assumption).
    rewrite Hlower. f_equal. apply IH; assumption.
  - apply Z.leb_gt in Hupper.
    assert (Hlower : (a <=? lower) = false) by (apply Z.leb_gt; lia).
    rewrite Hlower. apply IH; assumption.
Qed.
Lemma forall2_right_member__departure_update_a :
  forall (R : Z -> Z -> Prop) xs ys y,
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intros R xs ys y H. induction H as [|a b xs ys Hpair Htail IH]; intros Hin;
    [contradiction |].
  cbn in Hin. destruct Hin as [Heq | Hin].
  - subst y. exists a. split; [left; reflexivity | assumption].
  - destruct (IH Hin) as [x [Hinx HR]]. exists x.
    split; [right; assumption | assumption].
Qed.
Lemma increasing_index_le__departure_update_a : forall xs i j,
  increasing xs -> 0 <= i <= j -> j < Zlength xs -> Znth i xs 0 <= Znth j xs 0.
Proof.
  intros xs. induction xs as [|a xs IH]; intros i j Hinc Hij Hj.
  - rewrite Zlength_nil in Hj. lia.
  - rewrite Zlength_cons in Hj.
    destruct (Z.eq_dec i 0) as [Hi | Hi].
    + subst i. rewrite Znth0_cons.
      destruct (Z.eq_dec j 0) as [Hj0 | Hj0].
      * subst j. rewrite Znth0_cons. lia.
      * rewrite Znth_cons by lia.
        apply increasing_aux_head_le_all_In with xs; [exact Hinc |].
        unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
    + rewrite !Znth_cons by lia. apply IH; try lia.
      apply increasing_aux_tail_increasing with a. exact Hinc.
Qed.
Lemma candidate_eligible_index__departure_update_a :
  forall arrivals duration events unique i eligible time candidate,
  1 <= duration -> unique <= Zlength events -> 0 <= i < unique ->
  time = Znth i events 0 -> increasing (sublist 0 unique events) ->
  (forall value, In value (sublist 0 unique events) <->
    In value (DepartureCandidates arrivals duration)) ->
  In candidate (DepartureCandidates arrivals duration) -> candidate <= time-duration ->
  0 <= eligible <= i ->
  (eligible = i \/ eligible < i /\ time-duration < Znth eligible events 0) ->
  exists index, 0 <= index < eligible /\ Znth index events 0 = candidate.
Proof.
  intros arrivals duration events unique i eligible time candidate Hd Hlen Hi Htime Hinc
    Hcoverage Hcandidate Hdeadline Heligible Hmaximal.
  apply Hcoverage in Hcandidate. apply In_nth with (d:=0) in Hcandidate.
  destruct Hcandidate as [j [Hj Hcandidate]].
  assert (Hsublength : Zlength (sublist 0 unique events) = unique).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hjrange : 0 <= Z.of_nat j < unique).
  { rewrite <- Hsublength. rewrite Zlength_correct. lia. }
  assert (Hread : Znth (Z.of_nat j) events 0 = candidate).
  { rewrite <- Znth_sublist0 with (hi:=unique) by lia.
    unfold Znth. rewrite Nat2Z.id. exact Hcandidate. }
  assert (Hmono : forall a b, 0 <= a <= b -> b < unique ->
    Znth a events 0 <= Znth b events 0).
  { intros a b Hab Hb.
    pose proof (increasing_index_le__departure_update_a (sublist 0 unique events)
      a b Hinc Hab ltac:(rewrite Zlength_sublist by lia; lia)) as Hbound.
    rewrite !Znth_sublist0 in Hbound by lia. exact Hbound. }
  assert (Hbefore : Z.of_nat j < i).
  { destruct (Z_lt_dec (Z.of_nat j) i); [assumption |].
    pose proof (Hmono i (Z.of_nat j) ltac:(lia) ltac:(lia)). lia. }
  exists (Z.of_nat j). split; [|exact Hread].
  destruct Hmaximal as [Heq | [Hel Hnext]]; [lia |].
  destruct (Z_lt_dec (Z.of_nat j) eligible); [lia |].
  pose proof (Hmono eligible (Z.of_nat j) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma normalize_used_predecessor__departure_update_a :
  forall arrivals duration before previous final greedy prefix_riders,
  1 <= duration -> Forall (fun a : Z => 0 <= a) arrivals ->
  Forall2 (fun a d : Z => a <= d /\ In d ((before++[previous])++[final]) /\
    forall other, In other ((before++[previous])++[final]) -> a <= other -> d <= other)
    arrivals greedy ->
  In previous greedy ->
  ShuttleSchedule (StudentsBy arrivals previous) duration (before++[previous]) prefix_riders ->
  exists candidate departures riders,
    In candidate (DepartureCandidates arrivals duration) /\ 0 <= candidate <= previous /\
    StudentsBy arrivals candidate = StudentsBy arrivals previous /\
    ShuttleSchedule (StudentsBy arrivals candidate) duration departures riders /\
    departures <> nil /\ last departures 0 = candidate /\
    TotalWaiting (StudentsBy arrivals candidate) riders <=
      TotalWaiting (StudentsBy arrivals previous) prefix_riders.
Proof.
  intros arrivals duration before previous final greedy prefix_riders
    Hduration Hnonnegative Hgreedy Hused Hprefix.
  destruct (forall2_right_member__departure_update_a _ _ _ _ Hgreedy Hused)
    as [fresh [Hfreshin [Hfreshvalid [Hfreshdeparture Hfreshminimum]]]].
  assert (Hfreshpassed : In fresh (StudentsBy arrivals previous)).
  { unfold StudentsBy. apply filter_In. split; [assumption | apply Z.leb_le; assumption]. }
  assert (Hpassednonempty : StudentsBy arrivals previous <> nil).
  { intros Hnil. rewrite Hnil in Hfreshpassed. contradiction. }
  destruct (nonempty_list_maximum__departure_update_a _ Hpassednonempty)
    as [latest [Hlatest Hmaximum]].
  assert (Hlatestarrivals : In latest arrivals).
  { unfold StudentsBy in Hlatest. apply filter_In in Hlatest. tauto. }
  assert (Hlatesttime : latest <= previous).
  { unfold StudentsBy in Hlatest. apply filter_In in Hlatest.
    apply Z.leb_le. tauto. }
  assert (Hlatestnonnegative : 0 <= latest).
  { rewrite Forall_forall in Hnonnegative. apply Hnonnegative. assumption. }
  assert (Halllatest : Forall (fun a : Z => a <= latest) (StudentsBy arrivals previous)).
  { apply Forall_forall. exact Hmaximum. }
  assert (Hnormal : exists candidate,
    In candidate (DepartureCandidates arrivals duration) /\
    0 <= candidate <= previous /\
    Forall (fun d : Z => d+duration <= candidate) before /\
    Forall (fun a : Z => a <= candidate) (StudentsBy arrivals previous)).
  { destruct before as [|first before].
    - exists latest. split.
      + apply candidate_interval__departure_update_a. exists latest. split; [assumption | lia].
      + split; [lia |]. split; [constructor | assumption].
    - set (prior := last (first::before) 0).
      assert (Hbeforenonempty : first::before <> nil) by discriminate.
      pose proof Hprefix as [Hdeparts [Hgap Hboarding]].
      assert (Hpositive : 0 < Zlength (first::before)).
      { rewrite Zlength_cons. pose proof (Zlength_nonneg before). lia. }
      assert (Hlastgap : prior+duration <= previous).
      { pose proof (Hgap (Zlength (first::before)-1)
          ltac:(rewrite Zlength_app_cons; lia)) as Hstep.
        rewrite app_Znth1 in Hstep at 1 by lia.
        rewrite app_Znth2 in Hstep by lia.
        replace (Zlength (first::before)-1+1-Zlength (first::before)) with 0 in Hstep by lia.
        rewrite Znth0_cons in Hstep.
        rewrite <- (last_index__departure_update_a (first::before) Hbeforenonempty) in Hstep.
        exact Hstep. }
      assert (Hpriorin : In prior (((first::before)++[previous])++[final])).
      { apply in_or_app. left. apply in_or_app. left.
        apply nonempty_last_in__departure_update_a. assumption. }
      assert (Hfreshafter : prior < fresh).
      { destruct (Z_lt_dec prior fresh); [assumption |].
        pose proof (Hfreshminimum prior Hpriorin ltac:(lia)). lia. }
      set (candidate := Z.max latest (prior+duration)).
      pose proof (normalized_batch_candidate__departure_update_a arrivals duration prior fresh
        latest previous Hfreshin Hlatestarrivals (Hmaximum fresh Hfreshpassed)
        Hfreshafter Hduration Hlatesttime Hlastgap) as [Hcandidate Hcandidatebound].
      assert (Hbeforemodel : ShuttleSchedule nil duration (first::before) nil).
      { eapply prefix_departures_model__departure_update_a. exact Hprefix. }
      pose proof (schedule_departure_upper__departure_update_a nil duration (first::before)
        nil prior ltac:(lia) Hbeforemodel Hbeforenonempty eq_refl) as Hbeforeupper.
      exists candidate. split; [exact Hcandidate |]. split; [unfold candidate; lia |]. split.
      + apply Forall_forall. intros d Hin. rewrite Forall_forall in Hbeforeupper.
        specialize (Hbeforeupper d Hin). unfold candidate. lia.
      + apply Forall_forall. intros a Hin. specialize (Hmaximum a Hin). unfold candidate. lia. }
  destruct Hnormal as [candidate [Hcandidate [Hcandidatebound [Hbefore Hall]]]].
  destruct (normalize_last_schedule__departure_update_a (StudentsBy arrivals previous) duration
    before prefix_riders previous candidate Hprefix Hcandidatebound Hbefore Hall)
    as [Hschedule Hcost].
  pose proof (students_between_equal__departure_update_a arrivals candidate previous
    ltac:(lia) Hall) as Hsame.
  exists candidate, (before++[candidate]),
    (List.map (fun d => if d =? previous then candidate else d) prefix_riders).
  split; [assumption |]. split; [assumption |]. split; [assumption |].
  rewrite Hsame. split; [exact Hschedule |]. split.
  - intros Hnil. apply app_eq_nil in Hnil. destruct Hnil as [_ Hbad]. discriminate.
  - split; [apply last_last | exact Hcost].
Qed.
Lemma departure_minimum_lower__departure_update_a :
  forall arrivals duration time cost departures riders,
  DepartureMinimum arrivals duration time cost ->
  ShuttleSchedule (StudentsBy arrivals time) duration departures riders ->
  departures <> nil -> last departures 0 = time ->
  cost <= TotalWaiting (StudentsBy arrivals time) riders.
Proof.
  intros arrivals duration time cost departures riders Hmin Hschedule Hnonempty Hlast.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hmin; cbn in Hmin.
  destruct Hmin as [schedule [[Hvalid Hlower] Hvalue]].
  specialize (Hlower (departures,riders)
    ltac:(cbn; split; [exact Hschedule | split; [exact Hnonempty | exact Hlast]])).
  cbn in Hlower. lia.
Qed.
Lemma last_gap__departure_update_a :
  forall arrivals duration prefix final riders,
  prefix <> nil -> ShuttleSchedule arrivals duration (prefix++[final]) riders ->
  last prefix 0+duration <= final.
Proof.
  intros arrivals duration prefix final riders Hnonempty [Hnonnegative [Hgap Hboard]].
  assert (Hpositive : 0 < Zlength prefix).
  { destruct prefix; [contradiction |]. rewrite Zlength_cons.
    pose proof (Zlength_nonneg prefix). lia. }
  pose proof (Hgap (Zlength prefix-1)
    ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)) as Hstep.
  rewrite app_Znth1 in Hstep at 1 by lia. rewrite app_Znth2 in Hstep by lia.
  replace (Zlength prefix-1+1-Zlength prefix) with 0 in Hstep by lia.
  rewrite Znth0_cons in Hstep.
  rewrite <- (last_index__departure_update_a prefix Hnonempty) in Hstep. exact Hstep.
Qed.
Lemma candidate_schedule_lower__departure_update_a :
  forall arrivals duration events costs boarded sums n i eligible unique time value,
  Zlength arrivals = n -> increasing arrivals -> Forall (fun a : Z => 0 <= a) arrivals ->
  1 <= duration -> 0 <= time -> ArrivalPrefixSums arrivals sums n ->
  DepartureTable arrivals duration events costs boarded i ->
  0 <= eligible <= i -> unique <= Zlength events -> 0 <= i < unique ->
  time = Znth i events 0 -> increasing (sublist 0 unique events) ->
  (forall candidate, In candidate (sublist 0 unique events) <->
    In candidate (DepartureCandidates arrivals duration)) ->
  (eligible = i \/ eligible < i /\ time-duration < Znth eligible events 0) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0+Znth (Znth previous boarded 0) sums 0-
      Znth previous boarded 0*time) value ->
  forall departures riders,
  ShuttleSchedule arrivals duration departures riders ->
  departures <> nil -> last departures 0 = time ->
  time*n-Znth n sums 0+value <= TotalWaiting arrivals riders.
Proof.
  intros arrivals duration events costs boarded sums n i eligible unique time value
    Hlen Hinc Hnonnegative Hduration Htime Hsums Htable Heligible HlenEvents Hi
    HtimeRead HincEvents Hcoverage Hmaximal Hquery.
  assert (Hn : 0 <= n) by (pose proof (Zlength_nonneg arrivals); lia).
  pose proof (Hsums n ltac:(lia)) as Hsumfull.
  rewrite (sublist_self arrivals n (eq_sym Hlen)) in Hsumfull.
  assert (Hquerylower : forall previous, previous = -1 \/ 0 <= previous < eligible ->
    value <= (if previous =? -1 then 0 else Znth previous costs 0+
      Znth (Znth previous boarded 0) sums 0-Znth previous boarded 0*time)).
  { unfold min_value_of_subset, min_object_of_subset in Hquery; cbn in Hquery.
    destruct Hquery as [selected [[Hselected Hlower] Hvalue]].
    intros previous Hprevious. specialize (Hlower previous Hprevious). lia. }
  assert (Hvaluezero : value <= 0).
  { pose proof (Hquerylower (-1) (or_introl eq_refl)) as Hzero. cbn in Hzero. exact Hzero. }
  assert (Hlower : forall prefix riders,
    ShuttleSchedule arrivals duration (prefix++[time]) riders ->
    time*n-Znth n sums 0+value <= TotalWaiting arrivals riders).
  { intros prefix. induction prefix as [|previous before IH] using rev_ind;
      intros riders Hschedule.
    - destruct (greedy_schedule__departure_update_a _ _ _ _ Hschedule)
        as [greedy [Hgreedyschedule [Hgreedy Hcost]]].
      assert (Hall : Forall (fun a : Z => -1 < a) arrivals).
      { apply Forall_forall. intros a Hin. rewrite Forall_forall in Hnonnegative.
        specialize (Hnonnegative a Hin). lia. }
      pose proof (greedy_suffix_boarding__departure_update_a nil time (-1) arrivals greedy
        ltac:(constructor) Hall Hgreedy) as Hsingle.
      rewrite Hsingle, single_departure_waiting__departure_update_a in Hcost. lia.
    - destruct (greedy_schedule__departure_update_a _ _ _ _ Hschedule)
        as [greedy [Hgreedyschedule [Hgreedy Hcost]]].
      assert (Hprefixnonempty : before++[previous] <> nil).
      { intros Hnil. apply app_eq_nil in Hnil. destruct Hnil as [_ Hbad]. discriminate. }
      pose proof (last_gap__departure_update_a _ _ _ _ _ Hprefixnonempty Hgreedyschedule) as Hgap.
      rewrite last_last in Hgap.
      destruct (in_dec Z.eq_dec previous greedy) as [Hused | Hunused].
      + destruct (greedy_final_decomposition__departure_update_a arrivals duration
          (before++[previous]) time previous greedy Hinc ltac:(lia) Hprefixnonempty
          ltac:(apply last_last) ltac:(lia) Hgreedyschedule Hgreedy)
          as [prefix_riders [Hprefixschedule [Hriders Hdecomp]]].
        destruct (normalize_used_predecessor__departure_update_a arrivals duration before previous
          time greedy prefix_riders Hduration Hnonnegative Hgreedy Hused Hprefixschedule)
          as [candidate [normalized_departures [normalized_riders
            [Hcandidate [Hcandidatebounds [Hsame [Hnormalized
              [Hnormalizednonempty [Hnormalizedlast Hnormalizedcost]]]]]]]]].
        destruct (candidate_eligible_index__departure_update_a arrivals duration events unique i
          eligible time candidate Hduration HlenEvents Hi HtimeRead HincEvents Hcoverage
          Hcandidate ltac:(lia) Heligible Hmaximal) as [index [Hindex Hread]].
        pose proof (Htable index ltac:(lia)) as Hentry. rewrite Hread in Hentry.
        destruct Hentry as [Hcount [Hcountrange [Hentrycost Hminimum]]].
        pose proof (departure_minimum_lower__departure_update_a arrivals duration candidate
          (Znth index costs 0) normalized_departures normalized_riders Hminimum Hnormalized
          Hnormalizednonempty Hnormalizedlast) as Hminimumlower.
        rewrite Hsame in Hminimumlower, Hnormalizedcost, Hcount.
        assert (Hprefixsum : Znth (Znth index boarded 0) sums 0 =
          sum (StudentsBy arrivals previous)).
        { transitivity (sum (sublist 0 (Znth index boarded 0) arrivals)).
          - apply Hsums. lia.
          - f_equal. rewrite Hcount. symmetry.
            apply students_prefix__departure_update_a. assumption. }
        pose proof (Hquerylower index (or_intror Hindex)) as Hline.
        assert (Hsentinel : (index =? -1) = false) by (apply Z.eqb_neq; lia).
        rewrite Hsentinel in Hline.
        pose proof (students_partition__departure_update_a arrivals previous Hinc) as Hpartition.
        assert (Hlengthpart : n = Zlength (StudentsBy arrivals previous)+
          Zlength (filter (fun a => previous <? a) arrivals)).
        { rewrite Hpartition, Zlength_app in Hlen. lia. }
        assert (Hsumpart : sum arrivals = sum (StudentsBy arrivals previous)+
          sum (filter (fun a => previous <? a) arrivals)).
        { rewrite Hpartition at 1. rewrite sum_app. reflexivity. }
        nia.
      + assert (Hwhole : ShuttleSchedule arrivals duration (before++[previous;time]) greedy).
        { rewrite <- app_assoc in Hgreedyschedule. exact Hgreedyschedule. }
        pose proof (delete_unused_penultimate__departure_update_a arrivals duration before
          previous time greedy ltac:(lia) Hwhole Hunused) as Hdeleted.
        pose proof (IH greedy Hdeleted). lia. }
  intros departures riders Hschedule Hnonempty Hlast.
  destruct (schedule_last_decompose__departure_update_a departures time Hnonempty Hlast)
    as [prefix Hprefix]. subst departures. exact (Hlower prefix riders Hschedule).
Qed.
Lemma fixed_departure_candidate_recurrence__departure_update_a :
  forall arrivals duration events costs boarded sums n i eligible unique time value,
  Zlength arrivals = n -> increasing arrivals -> Forall (fun a : Z => 0 <= a) arrivals ->
  1 <= duration -> 0 <= time -> StudentsBy arrivals time = arrivals ->
  ArrivalPrefixSums arrivals sums n -> DepartureTable arrivals duration events costs boarded i ->
  0 <= eligible <= i -> unique <= Zlength events -> 0 <= i < unique ->
  time = Znth i events 0 -> increasing (sublist 0 unique events) ->
  (forall candidate, In candidate (sublist 0 unique events) <->
    In candidate (DepartureCandidates arrivals duration)) ->
  (eligible = i \/ eligible < i /\ time-duration < Znth eligible events 0) ->
  (forall previous, 0 <= previous < eligible -> Znth previous events 0 <= time-duration) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0+Znth (Znth previous boarded 0) sums 0-
      Znth previous boarded 0*time) value ->
  DepartureMinimum arrivals duration time (time*n-Znth n sums 0+value).
Proof.
  intros arrivals duration events costs boarded sums n i eligible unique time value
    Hlen Hinc Hnonnegative Hduration Htime Hfull Hsums Htable Heligible HlenEvents
    Hi HtimeRead HincEvents Hcoverage Hmaximal Hdeadline Hquery.
  destruct (computed_feasible_schedule__departure_update_a arrivals duration events costs boarded
    sums n i eligible time value Hlen Hinc Hduration Htime Hfull Hsums Htable
    (proj2 Heligible) Hdeadline Hquery)
    as [departures [riders [Hschedule [Hnonempty [Hlast Hcost]]]]].
  pose proof (candidate_schedule_lower__departure_update_a arrivals duration events costs boarded
    sums n i eligible unique time value Hlen Hinc Hnonnegative Hduration Htime Hsums Htable
    Heligible HlenEvents Hi HtimeRead HincEvents Hcoverage Hmaximal Hquery) as Hlower.
  unfold DepartureMinimum. rewrite Hfull.
  unfold min_value_of_subset, min_object_of_subset; cbn.
  exists (departures,riders). cbn. split; [split | exact Hcost].
  - split; [exact Hschedule | split; [exact Hnonempty | exact Hlast]].
  - intros [other_departures other_riders] Hother. cbn in Hother |- *.
    rewrite Hcost. destruct Hother as [Hother [Hothernonempty Hotherlast]].
    eapply Hlower; eassumption.
Qed.
Lemma sum_nonnegative__departure_update_a : forall xs,
  Forall (fun a : Z => 0 <= a) xs -> 0 <= sum xs.
Proof.
  intros xs H. induction H as [|a xs Ha Hall IH].
  - change (0 <= 0). lia.
  - change (0 <= a+sum xs). lia.
Qed.
Lemma nonnegative_from_indices__departure_update_a : forall xs n,
  Zlength xs = n -> (forall i, 0 <= i < n -> 0 <= Znth i xs 0) ->
  Forall (fun a : Z => 0 <= a) xs.
Proof.
  intros xs n Hlen Hbound. apply Forall_forall. intros a Hin.
  apply In_nth with (d:=0) in Hin. destruct Hin as [j [Hj Hread]].
  pose proof (Hbound (Z.of_nat j) ltac:(rewrite Zlength_correct in Hlen; lia)) as Ha.
  unfold Znth in Ha. rewrite Nat2Z.id in Ha. lia.
Qed.
Lemma departure_minimum_numeric__departure_update_a :
  forall arrivals duration time cost,
  Forall (fun a : Z => 0 <= a) arrivals -> Zlength arrivals <= 500 ->
  0 <= time <= 4000099 -> StudentsBy arrivals time = arrivals ->
  DepartureMinimum arrivals duration time cost -> 0 <= cost <= 2000049500.
Proof.
  intros arrivals duration time cost Hnonnegative Hcount Htime Hfull Hmin.
  pose proof (departure_minimum_feasible_upper__departure_update_a arrivals duration time cost
    ltac:(lia) Hmin) as Hupper. rewrite Hfull in Hupper.
  pose proof (sum_nonnegative__departure_update_a arrivals Hnonnegative) as Hsum.
  pose proof (Zlength_nonneg arrivals) as Hlength.
  assert (Hproduct : time*Zlength arrivals <= 4000099*Zlength arrivals) by
    (apply Z.mul_le_mono_nonneg_r; lia).
  split; [|lia].
  unfold DepartureMinimum in Hmin. rewrite Hfull in Hmin.
  unfold min_value_of_subset, min_object_of_subset in Hmin; cbn in Hmin.
  destruct Hmin as [[departures riders] [[[Hschedule [Hnonempty Hlast]] Hlower] Hvalue]].
  cbn in Hschedule, Hvalue.
  destruct Hschedule as [_ [_ Hboard]].
  assert (Hvalid : Forall2 (fun a d : Z => a <= d) arrivals riders).
  { eapply (forall2_weaken__departure_update_a
      (fun a d : Z => a <= d /\ In d departures) (fun a d : Z => a <= d) arrivals riders).
    - intros a d [Ha Hin]. exact Ha.
    - exact Hboard. }
  pose proof (total_waiting_nonnegative__departure_update_a arrivals riders Hvalid). lia.
Qed.
Lemma departure_table_append__departure_update_a :
  forall arrivals duration events costs boarded i time cost,
  Zlength costs = i -> Znth i events 0 = time ->
  Znth i boarded 0 = Zlength (StudentsBy arrivals time) ->
  1 <= Zlength (StudentsBy arrivals time) <= Zlength arrivals ->
  0 <= cost <= 2000049500 -> DepartureTable arrivals duration events costs boarded i ->
  DepartureMinimum arrivals duration time cost ->
  DepartureTable arrivals duration events (costs++[cost]) boarded (i+1).
Proof.
  intros arrivals duration events costs boarded i time cost
    Hlen Htime Hboarded Hcount Hcost Htable Hminimum.
  unfold DepartureTable in *. intros event Hevent.
  destruct (Z_lt_dec event i) as [Hold | Hnew].
  - rewrite app_Znth1 by lia. apply Htable. lia.
  - replace event with i by lia. rewrite Htime.
    rewrite app_Znth2 by lia.
    replace (i-Zlength costs) with 0 by lia. rewrite Znth0_cons.
    split; [exact Hboarded |]. split; [rewrite Hboarded; exact Hcount |].
    split; assumption.
Qed.
Lemma prefix_endpoint__departure_update_b (events : list Z) i d :
  0 <= i < Zlength events ->
  last (sublist 0 (i + 1) events) d = Znth i events 0.
Proof.
  intros Hi.
  rewrite (sublist_split 0 (i+1) i events) by lia.
  rewrite (sublist_single 0 i events) by lia.
  apply last_last.
Qed.
Lemma minimum_extensional__departure_update_b {A : Type}
    (P : A -> Prop) (f g : A -> Z) value :
  (forall a, P a -> f a = g a) ->
  (min_value_of_subset Z.le P f value <->
   min_value_of_subset Z.le P g value).
Proof.
  intros Hfg.
  unfold min_value_of_subset, min_object_of_subset.
  split; intros [a [[Ha Hmin] Heq]]; exists a; split.
  - split; [exact Ha|]. intros b Hb.
    rewrite <- (Hfg a Ha), <- (Hfg b Hb). apply Hmin; exact Hb.
  - rewrite <- (Hfg a Ha). exact Heq.
  - split; [exact Ha|]. intros b Hb.
    rewrite (Hfg a Ha), (Hfg b Hb). apply Hmin; exact Hb.
  - rewrite (Hfg a Ha). exact Heq.
Qed.
Lemma envelope_append__departure_update_b costs boarded sums slopes intercepts
    eligible head tail floor value :
  eligible <= Zlength costs ->
  HullEnvelope costs boarded sums slopes intercepts [] []
    eligible head tail floor ->
  HullEnvelope (costs ++ [value]) boarded sums slopes intercepts [] []
    eligible head tail floor.
Proof.
  intros Hlen Henv.
  unfold HullEnvelope in *.
  destruct Henv as [H1 [H2 [H3 [H4 [H5 [H6 [H7 H8]]]]]]].
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
  split; [exact H7|].
  intros query result Hfloor.
  rewrite (H8 query result Hfloor).
  apply minimum_extensional__departure_update_b.
  intros previous Hprevious.
  destruct (previous =? -1) eqn:Hsent; [reflexivity|].
  destruct Hprevious as [Hsent'|Hrange].
  - subst. rewrite Z.eqb_refl in Hsent. discriminate.
  - rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma departure_upper__departure_update_b departures duration :
  0 <= duration ->
  (forall trip, 0 <= trip < Zlength departures - 1 ->
    Znth trip departures 0 + duration <= Znth (trip+1) departures 0) ->
  Forall (fun v => v <= last departures 0) departures.
Proof.
  intros Hd.
  induction departures as [|a rest IH]; intros Hsteps; [constructor|].
  destruct rest as [|b rest].
  - constructor; [cbn; lia|constructor].
  - assert (Htail : forall trip, 0 <= trip < Zlength (b::rest) - 1 ->
        Znth trip (b::rest) 0 + duration <= Znth (trip+1) (b::rest) 0).
    { intros trip Htrip.
      specialize (Hsteps (trip+1)).
      rewrite Zlength_cons in Hsteps.
      specialize (Hsteps ltac:(lia)).
      rewrite (Znth_cons 0 (trip+1+1) a (b::rest)) in Hsteps by lia.
      rewrite (Znth_cons 0 (trip+1) a (b::rest)) in Hsteps by lia.
      replace (trip + 1 - 1) with trip in Hsteps by lia.
      replace (trip + 1 + 1 - 1) with (trip+1) in Hsteps by lia.
      exact Hsteps. }
    specialize (IH Htail).
    assert (Hab : a <= b).
    { specialize (Hsteps 0).
      rewrite !Zlength_cons in Hsteps.
      pose proof (Zlength_nonneg rest).
      specialize (Hsteps ltac:(lia)).
      change (a + duration <= b) in Hsteps. lia. }
    inversion IH as [|? ? Hb Hrest]; subst.
    change (Forall (fun v => v <= last (b::rest) 0) (a::b::rest)).
    constructor; [lia|exact IH].
Qed.
Lemma complete_arrivals_before_last__departure_update_b arrivals duration departures boarded time :
  0 <= duration ->
  ShuttleSchedule arrivals duration departures boarded ->
  last departures 0 = time ->
  StudentsBy arrivals time = arrivals.
Proof.
  intros Hd [Hnonneg [Hsteps Hboarded]] Htime.
  pose proof (departure_upper__departure_update_b departures duration Hd Hsteps) as Hupper.
  rewrite Htime in Hupper.
  assert (Ha : Forall (fun a => a <= time) arrivals).
  { induction Hboarded as [|a b arrivals boarded [Hab Hin] Hrel IH].
    - constructor.
    - constructor; [|exact IH].
      rewrite Forall_forall in Hupper. specialize (Hupper b Hin). lia. }
  clear Hboarded.
  unfold StudentsBy.
  induction Ha as [|a arrivals Ha Hrest IH]; [reflexivity|].
  cbn. rewrite (proj2 (Z.leb_le a time) Ha), IH. reflexivity.
Qed.
Lemma completed_departure_extension__departure_update_b arrivals duration events i answer time :
  0 <= i < Zlength events -> 0 <= duration ->
  time = Znth i events 0 ->
  Zlength (StudentsBy arrivals time) <> Zlength arrivals ->
  BestCompletedDeparture arrivals duration events i answer ->
  BestCompletedDeparture arrivals duration events (i+1) answer.
Proof.
  intros Hi Hd Htime Hmissing Hbest.
  unfold BestCompletedDeparture in *.
  unfold min_value_of_subset, min_object_of_subset in *.
  assert (Hdomain : forall value,
    (value = 2000000000000000000 \/
      exists departures boarded,
        ShuttleSchedule arrivals duration departures boarded /\
        departures <> [] /\ In (last departures 0) (sublist 0 (i+1) events) /\
        value = TotalWaiting arrivals boarded) <->
    (value = 2000000000000000000 \/
      exists departures boarded,
        ShuttleSchedule arrivals duration departures boarded /\
        departures <> [] /\ In (last departures 0) (sublist 0 i events) /\
        value = TotalWaiting arrivals boarded)).
  { intros value.
    rewrite (sublist_split 0 (i+1) i events) by lia.
    rewrite (sublist_single 0 i events) by lia.
    split; intros [Hsent|[departures [boarded [Hs [Hne [Hin Heq]]]]]]; auto.
    - apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
      + right. exists departures, boarded. auto.
      + cbn in Hin. destruct Hin as [Hlast|Hfalse]; [|contradiction].
        exfalso. apply Hmissing.
        rewrite (complete_arrivals_before_last__departure_update_b arrivals duration
          departures boarded time Hd Hs ltac:(congruence)). reflexivity.
    - right. exists departures, boarded. split; [exact Hs|].
      split; [exact Hne|]. split; [|exact Heq].
      apply in_app_iff. left. exact Hin. }
  destruct Hbest as [a [[Ha Hmin] Heq]].
  exists a. split; [|exact Heq]. split.
  - apply Hdomain. exact Ha.
  - intros b Hb. apply Hmin. apply Hdomain. exact Hb.
Qed.
Lemma singleton_schedule__departure_update_b arrivals duration time :
  0 <= time -> Forall (fun a => a <= time) arrivals ->
  ShuttleSchedule arrivals duration [time] (repeat time (length arrivals)).
Proof.
  intros Htime Harrivals.
  unfold ShuttleSchedule.
  split; [constructor; [exact Htime|constructor]|].
  split.
  - intros trip Htrip. rewrite Zlength_cons, Zlength_nil in Htrip. lia.
  - induction Harrivals as [|a arrivals Ha Hrest IH]; cbn; constructor; auto.
Qed.
Lemma singleton_waiting__departure_update_b arrivals time :
  TotalWaiting arrivals (repeat time (length arrivals)) =
  time * Zlength arrivals - sum arrivals.
Proof.
  unfold TotalWaiting.
  induction arrivals as [|a arrivals IH].
  - rewrite Zlength_nil. change (0 = time*0-0). ring.
  - rewrite Zlength_cons. cbn [length repeat combine map].
    change (time-a + sum (map (fun passenger : Z*Z => snd passenger - fst passenger)
      (combine arrivals (repeat time (length arrivals)))) =
      time * (Zlength arrivals+1) - (a+sum arrivals)).
    rewrite IH. ring.
Qed.
Lemma fixed_departure_singleton_upper__departure_update_b arrivals duration time cost :
  0 <= time -> DepartureMinimum arrivals duration time cost ->
  cost <= time * Zlength (StudentsBy arrivals time) - sum (StudentsBy arrivals time).
Proof.
  intros Htime Hmin.
  assert (Harrivals : Forall (fun a => a <= time) (StudentsBy arrivals time)).
  { apply Forall_forall. intros a Hin.
    unfold StudentsBy in Hin. apply filter_In in Hin.
    destruct Hin as [_ Hin]. apply Z.leb_le. exact Hin. }
  pose proof (singleton_schedule__departure_update_b (StudentsBy arrivals time)
    duration time Htime Harrivals) as Hsingle.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hmin.
  destruct Hmin as [[departures boarded] [[Hs Hlower] Hcost]].
  specialize (Hlower ([time], repeat time (length (StudentsBy arrivals time)))).
  cbn [fst snd] in Hlower, Hcost.
  rewrite <- Hcost.
  rewrite <- singleton_waiting__departure_update_b.
  apply Hlower.
  split; [exact Hsingle|]. split; [discriminate|reflexivity].
Qed.
Lemma convex_adjacent_monotone__departure_update_b (slope intercept : Z -> Z)
    head tail query :
  (forall j, head <= j -> j+1 < tail -> slope (j+1) < slope j) ->
  (forall j, head <= j -> j+2 < tail ->
    (intercept (j+1)-intercept j) * (slope (j+1)-slope (j+2)) <
    (intercept (j+2)-intercept (j+1)) * (slope j-slope (j+1))) ->
  slope head * query + intercept head <=
    slope (head+1) * query + intercept (head+1) ->
  forall j, head <= j -> j+1 < tail ->
    slope j * query + intercept j <=
      slope (j+1) * query + intercept (j+1).
Proof.
  intros Hslopes Hconvex Hfirst j Hj Hjt.
  remember (Z.to_nat (j-head)) as steps eqn:Hsteps.
  revert j Hj Hjt Hsteps.
  induction steps as [|steps IH]; intros j Hj Hjt Hsteps.
  - assert (j=head) by lia. subst. exact Hfirst.
  - assert (Hprev : slope (j-1) * query + intercept (j-1) <=
                    slope j * query + intercept j).
    { pose proof (IH (j-1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hprevious.
      replace (j-1+1) with j in Hprevious by lia. exact Hprevious. }
    pose proof (Hslopes (j-1) ltac:(lia) ltac:(lia)) as Hs1.
    pose proof (Hslopes j Hj Hjt) as Hs2.
    pose proof (Hconvex (j-1) ltac:(lia) ltac:(lia)) as Hcross.
    replace (j-1+1) with j in Hs1, Hcross by lia.
    replace (j-1+2) with (j+1) in Hcross by lia.
    assert (Hproduct :
      ((intercept j-intercept (j-1)) -
       (slope (j-1)-slope j)*query) * (slope j-slope (j+1)) >= 0).
    { apply Z.le_ge. apply Z.mul_nonneg_nonneg; nia. }
    nia.
Qed.
Lemma convex_head_minimum__departure_update_b (slope intercept : Z -> Z)
    head tail query :
  head < tail ->
  (forall j, head <= j -> j+1 < tail -> slope (j+1) < slope j) ->
  (forall j, head <= j -> j+2 < tail ->
    (intercept (j+1)-intercept j) * (slope (j+1)-slope (j+2)) <
    (intercept (j+2)-intercept (j+1)) * (slope j-slope (j+1))) ->
  (tail = head+1 \/ slope head * query + intercept head <=
    slope (head+1) * query + intercept (head+1)) ->
  min_value_of_subset Z.le (fun j => head <= j < tail)
    (fun j => slope j * query + intercept j)
    (slope head * query + intercept head).
Proof.
  intros Hht Hslopes Hconvex Hfirst.
  unfold min_value_of_subset, min_object_of_subset.
  exists head. split; [split; [change (head <= head < tail); lia|]|reflexivity].
  intros j Hj. change (head <= j < tail) in Hj. destruct Hj as [Hj Hjt].
  destruct Hfirst as [Hsingle|Hfirst].
  - assert (j=head) by lia. subst. lia.
  - pose proof (convex_adjacent_monotone__departure_update_b slope intercept
      head tail query Hslopes Hconvex Hfirst) as Hadj.
    remember (Z.to_nat (j-head)) as steps eqn:Hsteps.
    revert j Hj Hjt Hsteps.
    induction steps as [|steps IH]; intros j Hj Hjt Hsteps.
    + assert (j=head) by lia. subst. lia.
    + assert (Hprev : slope head * query + intercept head <=
                      slope (j-1) * query + intercept (j-1)).
      { apply IH; lia. }
      pose proof (Hadj (j-1) ltac:(lia) ltac:(lia)) as Hstep.
      replace (j-1+1) with j in Hstep by lia. lia.
Qed.
Lemma strict_decreasing_adjacent__departure_update_b l j :
  0 <= j -> j+1 < Zlength l -> strict_decreasing l ->
  Znth (j+1) l 0 < Znth j l 0.
Proof.
  revert j.
  induction l as [|a rest IH]; intros j Hj Hjt Hdec.
  - rewrite Zlength_nil in Hjt. lia.
  - destruct rest as [|b rest].
    + rewrite Zlength_cons, Zlength_nil in Hjt. lia.
    + destruct (Z.eq_dec j 0) as [->|Hj0].
      * change (b < a). exact (proj1 Hdec).
      * pose proof (strict_decreasing_aux_tail_strict_decreasing (b::rest) a Hdec) as Htail.
        specialize (IH (j-1) ltac:(lia) ltac:(rewrite Zlength_cons in Hjt; lia) Htail).
        rewrite (Znth_cons 0 (j+1) a (b::rest)) by lia.
        rewrite (Znth_cons 0 j a (b::rest)) by lia.
        replace (j+1-1) with j by lia.
        replace (j-1+1) with j in IH by lia. exact IH.
Qed.
Lemma envelope_head_value__departure_update_b costs boarded sums slopes intercepts
    eligible head tail query :
  Zlength slopes = tail -> Zlength intercepts = tail ->
  0 <= head < tail ->
  HullEnvelope costs boarded sums slopes intercepts [] [] eligible head tail query ->
  (tail-head < 2 \/
    Znth head slopes 0 * query + Znth head intercepts 0 <=
    Znth (head+1) slopes 0 * query + Znth (head+1) intercepts 0) ->
  min_value_of_subset Z.le (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
      Znth previous boarded 0 * query)
    (Znth head slopes 0 * query + Znth head intercepts 0).
Proof.
  intros Hsl Hic Hht Henv Hfirst.
  unfold HullEnvelope in Henv.
  destruct Henv as [H1 [H2 [H3 [H4 [H5 [Hdec [Hconvex Hminimum]]]]]]].
  apply (proj1 (Hminimum query _ ltac:(lia))).
  rewrite !app_nil_r in *.
  assert (Hlen : Zlength (sublist head tail slopes) = tail-head).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hvalue : Znth head slopes 0 * query + Znth head intercepts 0 =
    Znth 0 (sublist head tail slopes) 0 * query +
      Znth 0 (sublist head tail intercepts) 0).
  { rewrite !Znth_sublist by lia. replace (0+head) with head by lia. reflexivity. }
  rewrite Hvalue.
  apply (convex_head_minimum__departure_update_b
    (fun j => Znth j (sublist head tail slopes) 0)
    (fun j => Znth j (sublist head tail intercepts) 0)
    0 (Zlength (sublist head tail slopes)) query).
  - lia.
  - intros j Hj Hjt. apply strict_decreasing_adjacent__departure_update_b; auto.
  - intros j Hj Hjt.
    rewrite !Znth_sublist by lia.
    specialize (Hconvex (j+head) ltac:(lia) ltac:(lia)).
    replace (j+1+head) with (j+head+1) by lia.
    replace (j+2+head) with (j+head+2) by lia.
    exact Hconvex.
  - destruct (Z.eq_dec (tail-head) 1) as [Hsingle|Hmulti].
    + left. lia.
    + destruct Hfirst as [Hsingle|Hfirst]; [lia|].
      right. rewrite !Znth_sublist by lia.
      replace (0+head) with head by lia.
      replace (0+1+head) with (head+1) by lia. exact Hfirst.
Qed.
Lemma fixed_departure_candidate_recurrence__departure_update_b
    arrivals duration time eligible (line : Z -> Z) base optimum :
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible) line optimum ->
  (forall previous, previous = -1 \/ 0 <= previous < eligible ->
    exists departures boarded,
      ShuttleSchedule (StudentsBy arrivals time) duration departures boarded /\
      departures <> [] /\ last departures 0 = time /\
      TotalWaiting (StudentsBy arrivals time) boarded = base + line previous) ->
  (forall departures boarded,
    ShuttleSchedule (StudentsBy arrivals time) duration departures boarded ->
    departures <> [] -> last departures 0 = time ->
    exists previous, (previous = -1 \/ 0 <= previous < eligible) /\
      base + line previous <= TotalWaiting (StudentsBy arrivals time) boarded) ->
  DepartureMinimum arrivals duration time (base + optimum).
Proof.
  intros Hminimum Hextend Hnormalize.
  unfold min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [previous [[Hprevious Hleast] Hoptimum]].
  destruct (Hextend previous Hprevious) as
    [departures [boarded [Hschedule [Hnonempty [Hlast Hcost]]]]].
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset.
  exists (departures, boarded). cbn [fst snd]. split.
  - split; [split; [exact Hschedule|auto]|].
    intros [other_departures other_boarded] Hother.
    cbn [fst snd] in Hother |- *.
    destruct Hother as [Hother [Hnonempty_other Hlast_other]].
    destruct (Hnormalize other_departures other_boarded Hother
      Hnonempty_other Hlast_other) as [prior [Hprior Hlower]].
    specialize (Hleast prior Hprior). lia.
  - lia.
Qed.
Lemma last_index__departure_update_b l : l <> [] ->
  last l 0 = Znth (Zlength l-1) l 0.
Proof.
  intros Hne.
  assert (Hpositive : 0 < Zlength l).
  { destruct l; [contradiction|]. rewrite Zlength_cons.
    pose proof (Zlength_nonneg l). lia. }
  pose proof (prefix_endpoint__departure_update_b l (Zlength l-1) 0 ltac:(lia)) as H.
  replace (Zlength l-1+1) with (Zlength l) in H by lia.
  rewrite sublist_self in H by reflexivity. exact H.
Qed.
Lemma append_schedule__departure_update_b old fresh duration departures boarded time :
  ShuttleSchedule old duration departures boarded -> departures <> [] ->
  0 <= time -> last departures 0 + duration <= time ->
  Forall (fun a => a <= time) fresh ->
  ShuttleSchedule (old++fresh) duration (departures++[time])
    (boarded++repeat time (length fresh)).
Proof.
  intros [Hnonneg [Hsteps Hboarded]] Hne Htime Hgap Hfresh.
  unfold ShuttleSchedule.
  split.
  - apply Forall_app. split; [exact Hnonneg|]. constructor; [exact Htime|constructor].
  - split.
    + intros trip Htrip.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Htrip.
      destruct (Z_lt_dec (trip+1) (Zlength departures)) as [Hinside|Hlast].
      * rewrite !app_Znth1 by lia. apply Hsteps. lia.
      * assert (Hindex : trip+1 = Zlength departures) by lia.
        rewrite (app_Znth1 0 departures [time] trip) by lia.
        rewrite (app_Znth2 0 departures [time] (trip+1)) by lia.
        rewrite Hindex. replace (Zlength departures-Zlength departures) with 0 by lia.
        rewrite Znth0_cons.
        replace trip with (Zlength departures-1) by lia.
        rewrite <- last_index__departure_update_b by exact Hne. exact Hgap.
    + apply Forall2_app.
      * clear Hsteps Hnonneg Hne Hgap.
        induction Hboarded as [|a b old boarded [Hab Hin] Hrest IH]; constructor; auto.
        split; [exact Hab|]. apply in_app_iff. left. exact Hin.
      * induction Hfresh as [|a fresh Ha Hrest IH]; cbn; constructor; auto.
        split; [exact Ha|]. apply in_app_iff. right. cbn. auto.
Qed.
Lemma append_waiting__departure_update_b old fresh boarded time :
  length old = length boarded ->
  TotalWaiting (old++fresh) (boarded++repeat time (length fresh)) =
    TotalWaiting old boarded + time * Zlength fresh - sum fresh.
Proof.
  intros Hlen. unfold TotalWaiting.
  rewrite combine_app by exact Hlen.
  rewrite map_app, sum_app.
  change (TotalWaiting old boarded +
    TotalWaiting fresh (repeat time (length fresh)) =
    TotalWaiting old boarded + time*Zlength fresh-sum fresh).
  rewrite singleton_waiting__departure_update_b. ring.
Qed.
Lemma sorted_students_prefix__departure_update_b arrivals time :
  increasing arrivals ->
  StudentsBy arrivals time = sublist 0 (Zlength (StudentsBy arrivals time)) arrivals.
Proof.
  intros Hinc.
  assert (Hprefix : filter (fun a => a <=? time) arrivals =
    firstn (length (filter (fun a => a <=? time) arrivals)) arrivals).
  { revert Hinc. induction arrivals as [|a rest IH]; intros Hinc; [reflexivity|].
    change (increasing_aux rest a) in Hinc.
    pose proof (increasing_aux_tail_increasing rest a Hinc) as Htail.
    specialize (IH Htail).
    destruct (a <=? time) eqn:Ha.
    - cbn [filter]. rewrite Ha. cbn [length firstn]. f_equal. exact IH.
    - assert (Hall : Forall (fun x => time < x) rest).
      { apply Forall_forall. intros x Hin.
        pose proof (increasing_aux_head_le_all_In rest a x Hinc Hin).
        apply Z.leb_gt in Ha. lia. }
      assert (Hempty : filter (fun x => x <=? time) rest = []).
      { clear IH Hinc Htail. induction Hall as [|x rest Hx Hrest IH].
        - reflexivity.
        - cbn [filter]. rewrite (proj2 (Z.leb_gt x time) Hx), IH. reflexivity. }
      cbn [filter]. rewrite Ha, Hempty. reflexivity. }
  unfold StudentsBy, sublist.
  rewrite Zlength_correct, Nat2Z.id. cbn [skipn]. exact Hprefix.
Qed.
Lemma normalized_final_candidate__departure_update_b arrivals duration maximum first previous old :
  1 <= duration -> In maximum arrivals -> In first arrivals ->
  first <= maximum -> previous < first ->
  maximum <= old -> previous+duration <= old ->
  maximum <= Z.max maximum (previous+duration) /\
  previous+duration <= Z.max maximum (previous+duration) /\
  Z.max maximum (previous+duration) <= old /\
  In (Z.max maximum (previous+duration)) (DepartureCandidates arrivals duration).
Proof.
  intros Hd Hmaximum Hfirst Hfm Hpf Hmo Hpo.
  split; [apply Z.le_max_l|]. split; [apply Z.le_max_r|].
  split; [apply Z.max_lub; assumption|].
  unfold DepartureCandidates. apply in_flat_map.
  destruct (Z_le_dec (previous+duration) maximum) as [Hleft|Hright].
  - rewrite Z.max_l by exact Hleft.
    exists maximum. split; [exact Hmaximum|]. apply In_Zrange. lia.
  - rewrite Z.max_r by lia.
    exists first. split; [exact Hfirst|]. apply In_Zrange. lia.
Qed.
Lemma waiting_map_decrease__departure_update_b arrivals boarded (f : Z -> Z) :
  length arrivals = length boarded ->
  Forall (fun b => f b <= b) boarded ->
  TotalWaiting arrivals (map f boarded) <= TotalWaiting arrivals boarded.
Proof.
  revert boarded.
  induction arrivals as [|a arrivals IH]; intros boarded Hlen Hless.
  - destruct boarded; [change (0 <= 0); lia|discriminate].
  - destruct boarded as [|b boarded]; [discriminate|].
    inversion Hless as [|? ? Hb Hrest]; subst.
    assert (Htail : TotalWaiting arrivals (map f boarded) <= TotalWaiting arrivals boarded).
    { apply IH; [cbn in Hlen; lia|exact Hrest]. }
    change (f b-a + TotalWaiting arrivals (map f boarded) <=
            b-a + TotalWaiting arrivals boarded). lia.
Qed.
Lemma departure_minimum_extend__departure_update_b arrivals duration previous time cost old fresh :
  StudentsBy arrivals previous = old ->
  StudentsBy arrivals time = old++fresh ->
  0 <= time -> previous+duration <= time ->
  Forall (fun a => a <= time) fresh ->
  DepartureMinimum arrivals duration previous cost ->
  exists departures boarded,
    ShuttleSchedule (StudentsBy arrivals time) duration departures boarded /\
    departures <> [] /\ last departures 0 = time /\
    TotalWaiting (StudentsBy arrivals time) boarded =
      cost + time * Zlength fresh - sum fresh.
Proof.
  intros Hold Hfull Htime Hgap Hfresh Hminimum.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [[departures boarded] [[[Hschedule [Hne Hlast]] Hlower] Hcost]].
  cbn [fst snd] in Hschedule, Hne, Hlast, Hcost.
  rewrite Hold in Hschedule, Hcost.
  exists (departures++[time]), (boarded++repeat time (length fresh)).
  rewrite Hfull. split.
  - apply append_schedule__departure_update_b; auto. rewrite Hlast. exact Hgap.
  - split.
    + intro Hnil. apply app_eq_nil in Hnil. destruct Hnil as [_ Hnil]. discriminate.
    + split; [apply last_last|].
      rewrite append_waiting__departure_update_b.
      * rewrite Hcost. reflexivity.
      * destruct Hschedule as [_ [_ Hboarded]]. apply Forall2_length in Hboarded.
        exact Hboarded.
Qed.
Lemma normalize_last_schedule__departure_update_b arrivals duration prefix boarded old new :
  ShuttleSchedule arrivals duration (prefix++[old]) boarded -> prefix <> [] ->
  0 <= new -> new <= old -> last prefix 0+duration <= new ->
  Forall (fun a => a <= new) arrivals ->
  exists normalized_boarded,
    ShuttleSchedule arrivals duration (prefix++[new]) normalized_boarded /\
    TotalWaiting arrivals normalized_boarded <= TotalWaiting arrivals boarded.
Proof.
  intros Hschedule Hprefix Hnew Hdecrease Hgap Hall.
  destruct Hschedule as [Hnonneg [Hsteps Hboarded]].
  assert (Hempty : ShuttleSchedule [] duration prefix []).
  { unfold ShuttleSchedule. split.
    - apply Forall_app in Hnonneg. exact (proj1 Hnonneg).
    - split; [|constructor]. intros trip Htrip.
      specialize (Hsteps trip).
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hsteps.
      specialize (Hsteps ltac:(lia)).
      rewrite !app_Znth1 in Hsteps by lia. exact Hsteps. }
  pose proof (append_schedule__departure_update_b [] [] duration prefix [] new
    Hempty Hprefix Hnew Hgap (Forall_nil _)) as Hnew_departures.
  destruct Hnew_departures as [Hnew_nonneg [Hnew_steps _]].
  exists (map (fun b => if b =? old then new else b) boarded).
  split.
  - unfold ShuttleSchedule. split; [exact Hnew_nonneg|]. split; [exact Hnew_steps|].
    clear Hsteps Hnonneg Hempty Hnew_nonneg Hnew_steps.
    revert Hall.
    induction Hboarded as [|a b arrivals boarded [Hab Hin] Hrest IH]; intros Hall.
    + constructor.
    + inversion Hall as [|? ? Ha Htail]; subst.
      cbn [map]. constructor; [|apply IH; exact Htail].
      destruct (b =? old) eqn:Hb.
      * split; [exact Ha|]. apply in_app_iff. right. cbn. auto.
      * split; [exact Hab|]. apply in_app_iff in Hin.
        apply in_app_iff. left. destruct Hin as [Hin|Hin]; [exact Hin|].
        cbn in Hin. destruct Hin as [Hin|Hin]; [|contradiction].
        subst b. rewrite Z.eqb_refl in Hb. discriminate.
  - apply waiting_map_decrease__departure_update_b.
    + apply Forall2_length in Hboarded. exact Hboarded.
    + apply Forall_forall. intros b Hin.
      destruct (b =? old) eqn:Hb; [apply Z.eqb_eq in Hb; subst; exact Hdecrease|lia].
Qed.
Lemma last_member__departure_update_b l : l <> [] -> In (last l 0) l.
Proof.
  induction l as [|a rest IH]; intros Hne; [contradiction|].
  destruct rest as [|b rest]; [cbn; auto|].
  right. apply IH. discriminate.
Qed.
Lemma remove_last_schedule__departure_update_b arrivals duration prefix boarded old :
  ShuttleSchedule arrivals duration (prefix++[old]) boarded -> prefix <> [] ->
  last prefix 0 <= old ->
  Forall (fun a => a <= last prefix 0) arrivals ->
  exists shortened_boarded,
    ShuttleSchedule arrivals duration prefix shortened_boarded /\
    TotalWaiting arrivals shortened_boarded <= TotalWaiting arrivals boarded.
Proof.
  intros [Hnonneg [Hsteps Hboarded]] Hprefix Hdecrease Hall.
  exists (map (fun b => if b =? old then last prefix 0 else b) boarded).
  split.
  - unfold ShuttleSchedule. split.
    + apply Forall_app in Hnonneg. exact (proj1 Hnonneg).
    + split.
      * intros trip Htrip. specialize (Hsteps trip).
        rewrite Zlength_app, Zlength_cons, Zlength_nil in Hsteps.
        specialize (Hsteps ltac:(lia)).
        rewrite !app_Znth1 in Hsteps by lia. exact Hsteps.
      * clear Hsteps Hnonneg. revert Hall.
        induction Hboarded as [|a b arrivals boarded [Hab Hin] Hrest IH]; intros Hall.
        -- constructor.
        -- inversion Hall as [|? ? Ha Htail]; subst.
           cbn [map]. constructor; [|apply IH; exact Htail].
           destruct (b =? old) eqn:Hb.
           ++ split; [exact Ha|]. apply last_member__departure_update_b. exact Hprefix.
           ++ split; [exact Hab|]. apply in_app_iff in Hin.
              destruct Hin as [Hin|Hin]; [exact Hin|].
              cbn in Hin. destruct Hin as [Hin|Hin]; [|contradiction].
              subst b. rewrite Z.eqb_refl in Hb. discriminate.
  - apply waiting_map_decrease__departure_update_b.
    + apply Forall2_length in Hboarded. exact Hboarded.
    + apply Forall_forall. intros b Hin.
      destruct (b =? old) eqn:Hb; [apply Z.eqb_eq in Hb; subst; exact Hdecrease|lia].
Qed.
Lemma last_trip_gap__departure_update_b arrivals duration prefix boarded old :
  ShuttleSchedule arrivals duration (prefix++[old]) boarded -> prefix <> [] ->
  last prefix 0+duration <= old.
Proof.
  intros [_ [Hsteps _]] Hne.
  assert (Hlen : 0 < Zlength prefix).
  { destruct prefix; [contradiction|]. rewrite Zlength_cons.
    pose proof (Zlength_nonneg prefix). lia. }
  specialize (Hsteps (Zlength prefix-1)).
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hsteps.
  specialize (Hsteps ltac:(lia)).
  rewrite (app_Znth1 0 prefix [old] (Zlength prefix-1)) in Hsteps by lia.
  replace (Zlength prefix-1+1) with (Zlength prefix) in Hsteps by lia.
  rewrite app_Znth2 in Hsteps by lia.
  replace (Zlength prefix-Zlength prefix) with 0 in Hsteps by lia.
  rewrite Znth0_cons in Hsteps.
  rewrite <- last_index__departure_update_b in Hsteps by exact Hne. exact Hsteps.
Qed.
Lemma schedule_normalize_endpoint__departure_update_b arrivals duration maximum departures :
  1 <= duration -> 0 <= maximum -> In maximum arrivals ->
  Forall (fun a => a <= maximum) arrivals ->
  forall boarded, ShuttleSchedule arrivals duration departures boarded ->
  exists normalized_departures normalized_boarded,
    ShuttleSchedule arrivals duration normalized_departures normalized_boarded /\
    normalized_departures <> [] /\
    In (last normalized_departures 0) (DepartureCandidates arrivals duration) /\
    last normalized_departures 0 <= last departures 0 /\
    TotalWaiting arrivals normalized_boarded <= TotalWaiting arrivals boarded.
Proof.
  intros Hd Hmaximum Hmember Hupper.
  induction departures using rev_ind; intros boarded Hschedule.
  - destruct Hschedule as [_ [_ Hboarded]].
    destruct arrivals as [|a arrivals]; [contradiction|].
    inversion Hboarded as [|? ? ? ? Hpair Hrest]; subst.
    destruct Hpair as [_ Hfalse]. contradiction.
  - assert (Hmax_last : maximum <= x).
    { pose proof (complete_arrivals_before_last__departure_update_b arrivals duration
        (departures++[x]) boarded x ltac:(lia) Hschedule (last_last departures x 0)) as Hfilter.
      pose proof Hmember as Hin. rewrite <- Hfilter in Hin.
      unfold StudentsBy in Hin. apply filter_In in Hin.
      apply Z.leb_le. exact (proj2 Hin). }
    destruct (list_eq_dec Z.eq_dec departures []) as [Hnil|Hnonempty].
    + subst departures. cbn [app] in Hschedule.
      assert (Hboarded : boarded = repeat x (length arrivals)).
      { destruct Hschedule as [_ [_ Hboarded]].
        clear Hupper Hmember IHdepartures.
        induction Hboarded as [|a b arrivals boarded [Hab Hin] Hrest IH].
        - reflexivity.
        - cbn in Hin. destruct Hin as [Hin|Hin]; [subst b|contradiction].
          cbn [length repeat]. f_equal. exact IH. }
      exists [maximum], (repeat maximum (length arrivals)).
      split; [apply singleton_schedule__departure_update_b; assumption|].
      split; [discriminate|]. split.
      * cbn [last]. unfold DepartureCandidates. apply in_flat_map.
        exists maximum. split; [exact Hmember|]. apply In_Zrange. lia.
      * split; [cbn [last app]; exact Hmax_last|].
        rewrite Hboarded, !singleton_waiting__departure_update_b.
        pose proof (Zlength_nonneg arrivals). nia.
    + pose proof (last_trip_gap__departure_update_b arrivals duration departures boarded x
        Hschedule Hnonempty) as Hgap.
      destruct (Z_le_dec maximum (last departures 0)) as [Hbefore|Hafter].
      * assert (Hall : Forall (fun a => a <= last departures 0) arrivals).
        { apply Forall_forall. intros a Hin. rewrite Forall_forall in Hupper.
          specialize (Hupper a Hin). lia. }
        destruct (remove_last_schedule__departure_update_b arrivals duration departures boarded x
          Hschedule Hnonempty ltac:(lia) Hall) as [short_boarded [Hshort Hshort_cost]].
        destruct (IHdepartures short_boarded Hshort) as
          [final_departures [final_boarded [Hfinal [Hfinal_ne [Hcandidate [Hlast Hcost]]]]]].
        exists final_departures, final_boarded.
        split; [exact Hfinal|]. split; [exact Hfinal_ne|]. split; [exact Hcandidate|].
        split; [rewrite last_last; lia|lia].
      * assert (Hall : Forall (fun a => a <= Z.max maximum (last departures 0+duration)) arrivals).
        { apply Forall_forall. intros a Hin. rewrite Forall_forall in Hupper.
          specialize (Hupper a Hin).
          pose proof (Z.le_max_l maximum (last departures 0+duration)). lia. }
        destruct (normalized_final_candidate__departure_update_b arrivals duration maximum maximum
          (last departures 0) x Hd Hmember Hmember ltac:(lia) ltac:(lia) Hmax_last Hgap)
          as [Hleft [Hright [Hnew_old Hcandidate]]].
        destruct (normalize_last_schedule__departure_update_b arrivals duration departures boarded x
          (Z.max maximum (last departures 0+duration)) Hschedule Hnonempty
          ltac:(lia) Hnew_old Hright Hall) as [final_boarded [Hfinal Hcost]].
        exists (departures++[Z.max maximum (last departures 0+duration)]), final_boarded.
        split; [exact Hfinal|]. split.
        -- intro Hnil. apply app_eq_nil in Hnil. destruct Hnil as [_ Hnil]. discriminate.
        -- rewrite !last_last. split; [exact Hcandidate|]. split; assumption.
Qed.
Lemma schedule_final_split__departure_update_b old fresh duration prefix boarded time :
  0 <= duration -> prefix <> [] ->
  Forall (fun a => a <= last prefix 0) old ->
  Forall (fun a => last prefix 0 < a) fresh ->
  ShuttleSchedule (old++fresh) duration (prefix++[time]) boarded ->
  exists prefix_boarded,
    ShuttleSchedule old duration prefix prefix_boarded /\
    TotalWaiting old prefix_boarded + time*Zlength fresh-sum fresh <=
      TotalWaiting (old++fresh) boarded.
Proof.
  intros Hd Hprefix Hold Hfresh Hschedule.
  pose proof (last_trip_gap__departure_update_b (old++fresh) duration prefix boarded time
    Hschedule Hprefix) as Hgap.
  destruct Hschedule as [Hnonneg [Hsteps Hboarded]].
  apply Forall2_split_app1 in Hboarded.
  destruct Hboarded as [old_boarded [fresh_boarded [Hboarded [Hrel_old Hrel_fresh]]]].
  assert (Hprefix_upper : Forall (fun d => d <= last prefix 0) prefix).
  { apply departure_upper__departure_update_b with (duration:=duration); [exact Hd|].
    intros trip Htrip. specialize (Hsteps trip).
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hsteps.
    specialize (Hsteps ltac:(lia)). rewrite !app_Znth1 in Hsteps by lia. exact Hsteps. }
  assert (Hfresh_repeat : fresh_boarded = repeat time (length fresh)).
  { clear Hboarded. revert Hfresh.
    induction Hrel_fresh as [|a b fresh fresh_boarded [Hab Hin] Hrest IH]; intros Hfresh.
    - reflexivity.
    - inversion Hfresh as [|? ? Ha Htail]; subst.
      assert (Hb : b=time).
      { apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
        - rewrite Forall_forall in Hprefix_upper. specialize (Hprefix_upper b Hin). lia.
        - cbn in Hin. destruct Hin as [Hin|Hin]; [congruence|contradiction]. }
      subst b. cbn [length repeat]. f_equal. apply IH. exact Htail. }
  assert (Hschedule_old : ShuttleSchedule old duration (prefix++[time]) old_boarded).
  { unfold ShuttleSchedule. split; [exact Hnonneg|]. split; assumption. }
  destruct (remove_last_schedule__departure_update_b old duration prefix old_boarded time
    Hschedule_old Hprefix ltac:(lia) Hold) as [prefix_boarded [Hshort Hcost]].
  exists prefix_boarded. split; [exact Hshort|].
  rewrite Hboarded, Hfresh_repeat.
  rewrite append_waiting__departure_update_b; [lia|].
  apply Forall2_length in Hrel_old. exact Hrel_old.
Qed.
Lemma nonnegative_maximum__departure_update_b arrivals :
  arrivals <> [] -> Forall (fun a => 0 <= a) arrivals ->
  exists maximum, 0 <= maximum /\ In maximum arrivals /\
    Forall (fun a => a <= maximum) arrivals.
Proof.
  induction arrivals as [|a rest IH]; intros Hne Hnonnegative; [contradiction|].
  inversion Hnonnegative as [|? ? Ha Hrest]; subst.
  destruct rest as [|b rest].
  - exists a. split; [exact Ha|]. split; [cbn; auto|]. constructor; [lia|constructor].
  - destruct (IH ltac:(discriminate) Hrest) as [maximum [Hm [Hin Hbound]]].
    destruct (Z_le_dec a maximum) as [Ham|Ham].
    + exists maximum. split; [exact Hm|]. split; [right; exact Hin|]. constructor; assumption.
    + exists a. split; [exact Ha|]. split; [left; reflexivity|]. constructor; [lia|].
      apply Forall_forall. intros x Hx. rewrite Forall_forall in Hbound.
      specialize (Hbound x Hx). lia.
Qed.
Lemma students_shrink__departure_update_b arrivals high low :
  low <= high -> Forall (fun a => a <= low) (StudentsBy arrivals high) ->
  StudentsBy arrivals low = StudentsBy arrivals high.
Proof.
  intros Horder. unfold StudentsBy.
  induction arrivals as [|a rest IH]; intros Hall; [reflexivity|].
  cbn [filter] in Hall |- *.
  destruct (a <=? high) eqn:Hhigh.
  - inversion Hall as [|? ? Ha Htail]; subst.
    rewrite (proj2 (Z.leb_le a low) Ha). f_equal. apply IH. exact Htail.
  - assert (Hlow : (a <=? low) = false).
    { apply Z.leb_gt. apply Z.leb_gt in Hhigh. lia. }
    rewrite Hlow. apply IH. exact Hall.
Qed.
Lemma students_empty_after__departure_update_b arrivals time :
  Forall (fun a => time < a) arrivals -> StudentsBy arrivals time = [].
Proof.
  intros Hall. unfold StudentsBy.
  induction Hall as [|a arrivals Ha Hrest IH]; [reflexivity|].
  cbn [filter]. rewrite (proj2 (Z.leb_gt a time) Ha), IH. reflexivity.
Qed.
Lemma students_partition__departure_update_b arrivals previous time :
  increasing arrivals -> previous <= time ->
  exists fresh,
    StudentsBy arrivals time = StudentsBy arrivals previous ++ fresh /\
    Forall (fun a => previous < a /\ a <= time) fresh.
Proof.
  intros Hinc Horder. revert Hinc.
  induction arrivals as [|a rest IH]; intros Hinc.
  - exists []. split; [reflexivity|constructor].
  - change (increasing_aux rest a) in Hinc.
    destruct (a <=? previous) eqn:Hprevious.
    + apply Z.leb_le in Hprevious.
      destruct (IH (increasing_aux_tail_increasing rest a Hinc)) as [fresh [Hsplit Hfresh]].
      exists fresh. split; [|exact Hfresh]. unfold StudentsBy in *.
      cbn [filter]. rewrite (proj2 (Z.leb_le a previous) Hprevious).
      rewrite (proj2 (Z.leb_le a time) ltac:(lia)). rewrite Hsplit. reflexivity.
    + assert (Hall : Forall (fun x => previous < x) (a::rest)).
      { apply Forall_forall. intros x Hin. cbn in Hin.
        apply Z.leb_gt in Hprevious. destruct Hin as [->|Hin]; [exact Hprevious|].
        pose proof (increasing_aux_head_le_all_In rest a x Hinc Hin). lia. }
      exists (StudentsBy (a::rest) time). split.
      * rewrite (students_empty_after__departure_update_b (a::rest) previous Hall). reflexivity.
      * apply Forall_forall. intros x Hin.
        unfold StudentsBy in Hin. apply filter_In in Hin. destruct Hin as [Hin Hxt].
        rewrite Forall_forall in Hall. specialize (Hall x Hin).
        apply Z.leb_le in Hxt. auto.
Qed.
Lemma singleton_cost__departure_update_b arrivals duration time boarded :
  ShuttleSchedule arrivals duration [time] boarded ->
  TotalWaiting arrivals boarded = time*Zlength arrivals-sum arrivals.
Proof.
  intros [_ [_ Hboarded]].
  assert (Hrepeat : boarded=repeat time (length arrivals)).
  { induction Hboarded as [|a b arrivals boarded [Hab Hin] Hrest IH]; [reflexivity|].
    cbn in Hin. destruct Hin as [Hin|Hin]; [subst b|contradiction].
    cbn [length repeat]. f_equal. exact IH. }
  rewrite Hrepeat. apply singleton_waiting__departure_update_b.
Qed.
Lemma schedule_predecessor_lower__departure_update_b arrivals duration time departures boarded :
  1 <= duration -> increasing arrivals -> Forall (fun a => 0 <= a) arrivals ->
  ShuttleSchedule (StudentsBy arrivals time) duration departures boarded ->
  departures <> [] -> last departures 0=time ->
  time*Zlength (StudentsBy arrivals time)-sum (StudentsBy arrivals time) <=
    TotalWaiting (StudentsBy arrivals time) boarded \/
  exists previous prior_departures prior_boarded,
    previous <= time-duration /\ In previous (DepartureCandidates arrivals duration) /\
    ShuttleSchedule (StudentsBy arrivals previous) duration prior_departures prior_boarded /\
    prior_departures <> [] /\ last prior_departures 0=previous /\
    (time*Zlength (StudentsBy arrivals time)-sum (StudentsBy arrivals time)) +
    (TotalWaiting (StudentsBy arrivals previous) prior_boarded +
      sum (StudentsBy arrivals previous)-time*Zlength (StudentsBy arrivals previous)) <=
    TotalWaiting (StudentsBy arrivals time) boarded.
Proof.
  intros Hd Hinc Hnonnegative Hschedule Hne Hlast.
  apply exists_last in Hne. destruct Hne as [prefix [final Hdepartures]].
  subst departures. rewrite last_last in Hlast. subst final.
  destruct (list_eq_dec Z.eq_dec prefix []) as [Hnil|Hprefix].
  - subst prefix. cbn [app] in Hschedule. left.
    rewrite (singleton_cost__departure_update_b _ _ _ _ Hschedule). lia.
  - pose proof (last_trip_gap__departure_update_b _ _ _ _ _ Hschedule Hprefix) as Hgap.
    destruct (students_partition__departure_update_b arrivals (last prefix 0) time
      Hinc ltac:(lia)) as [fresh [Hsplit Hfresh]].
    assert (Hold : Forall (fun a => a <= last prefix 0) (StudentsBy arrivals (last prefix 0))).
    { apply Forall_forall. intros a Hin. unfold StudentsBy in Hin.
      apply filter_In in Hin. apply Z.leb_le. exact (proj2 Hin). }
    assert (Hfresh_lower : Forall (fun a => last prefix 0 < a) fresh).
    { apply Forall_forall. intros a Hin. rewrite Forall_forall in Hfresh.
      exact (proj1 (Hfresh a Hin)). }
    rewrite Hsplit in Hschedule.
    destruct (schedule_final_split__departure_update_b (StudentsBy arrivals (last prefix 0)) fresh
      duration prefix boarded time ltac:(lia)
      Hprefix Hold Hfresh_lower Hschedule) as [prefix_boarded [Hprior Hlower]].
    destruct (list_eq_dec Z.eq_dec (StudentsBy arrivals (last prefix 0)) []) as [Hold_empty|Hold_ne].
    + left. rewrite Hold_empty in Hsplit, Hlower.
      cbn [app] in Hsplit. rewrite Hsplit.
      change (0+time*Zlength fresh-sum fresh <= TotalWaiting fresh boarded) in Hlower.
      exact Hlower.
    + assert (Hprior_nonnegative : Forall (fun a => 0 <= a) (StudentsBy arrivals (last prefix 0))).
      { apply Forall_forall. intros a Hin. unfold StudentsBy in Hin.
        apply filter_In in Hin. rewrite Forall_forall in Hnonnegative.
        apply Hnonnegative. exact (proj1 Hin). }
      destruct (nonnegative_maximum__departure_update_b _ Hold_ne Hprior_nonnegative)
        as [maximum [Hm [Hmember Hupper]]].
      destruct (schedule_normalize_endpoint__departure_update_b _ duration maximum prefix Hd Hm
        Hmember Hupper prefix_boarded Hprior) as
        [prior_departures [prior_boarded [Hnormalized [Hnormalized_ne [Hcandidate [Hendpoint Hcost]]]]]].
      assert (Hbefore : Forall (fun a => a <= last prior_departures 0)
          (StudentsBy arrivals (last prefix 0))).
      { pose proof (complete_arrivals_before_last__departure_update_b _ duration prior_departures
          prior_boarded (last prior_departures 0) ltac:(lia) Hnormalized eq_refl) as Hfilter.
        apply Forall_forall. intros a Hin. rewrite <- Hfilter in Hin.
        unfold StudentsBy in Hin. apply filter_In in Hin. apply Z.leb_le. exact (proj2 Hin). }
      pose proof (students_shrink__departure_update_b arrivals (last prefix 0)
        (last prior_departures 0) Hendpoint Hbefore) as Hstable.
      right. exists (last prior_departures 0), prior_departures, prior_boarded.
      split; [lia|]. split.
      * unfold DepartureCandidates in Hcandidate |- *.
        apply in_flat_map in Hcandidate. destruct Hcandidate as [anchor [Hanchor Hrange]].
        apply in_flat_map. exists anchor. split; [|exact Hrange].
        unfold StudentsBy in Hanchor. apply filter_In in Hanchor. exact (proj1 Hanchor).
      * split; [rewrite Hstable; exact Hnormalized|].
        split; [exact Hnormalized_ne|]. split; [reflexivity|].
        rewrite Hstable.
        rewrite Hsplit, Zlength_app, sum_app. nia.
Qed.
Lemma index_member__departure_update_b l j :
  0 <= j < Zlength l -> In (Znth j l 0) l.
Proof.
  intros Hj. unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.
Lemma increasing_index__departure_update_b l : increasing l ->
  forall i j, 0 <= i -> i <= j -> j < Zlength l -> Znth i l 0 <= Znth j l 0.
Proof.
  intros Hinc. revert Hinc.
  induction l as [|a rest IH]; intros Hinc i j Hi Hij Hj.
  - rewrite Zlength_nil in Hj. lia.
  - pose proof (increasing_aux_tail_increasing rest a Hinc) as Htail.
    destruct (Z.eq_dec i 0) as [->|Hi0].
    + rewrite Znth0_cons. destruct (Z.eq_dec j 0) as [->|Hj0]; [rewrite Znth0_cons; lia|].
      rewrite Znth_cons by lia.
      apply increasing_aux_head_le_all_In with (l:=rest); [exact Hinc|].
      apply index_member__departure_update_b. rewrite Zlength_cons in Hj. lia.
    + rewrite (Znth_cons 0 i a rest) by lia.
      rewrite (Znth_cons 0 j a rest) by lia.
      apply IH; try assumption; rewrite Zlength_cons in Hj; lia.
Qed.
Lemma candidate_eligible_index__departure_update_b arrivals duration events unique eligible floor candidate :
  0 <= eligible < unique -> unique <= Zlength events ->
  increasing (sublist 0 unique events) ->
  (forall x, In x (sublist 0 unique events) <-> In x (DepartureCandidates arrivals duration)) ->
  floor < Znth eligible events 0 -> candidate <= floor ->
  In candidate (DepartureCandidates arrivals duration) ->
  exists j, 0 <= j < eligible /\ Znth j events 0=candidate.
Proof.
  intros Helig Hlen Hinc Hmembership Hfloor Hcandidate Hin.
  apply Hmembership in Hin.
  apply In_nth with (d:=0) in Hin.
  destruct Hin as [index [Hindex Hnth]].
  assert (Hlength : Zlength (sublist 0 unique events)=unique).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hj : 0 <= Z.of_nat index < unique).
  { rewrite Zlength_correct in Hlength. lia. }
  assert (Hread : Znth (Z.of_nat index) events 0=candidate).
  { rewrite <- (Znth_sublist0 0 (Z.of_nat index) unique events) by lia. unfold Znth. rewrite Nat2Z.id. exact Hnth. }
  exists (Z.of_nat index). split; [|exact Hread].
  destruct (Z_lt_dec (Z.of_nat index) eligible) as [Hbefore|Hafter]; [lia|].
  pose proof (increasing_index__departure_update_b _ Hinc eligible (Z.of_nat index)
    ltac:(lia) ltac:(lia) ltac:(lia)) as Hmono.
  rewrite !Znth_sublist0 in Hmono by lia. rewrite Hread in Hmono. lia.
Qed.
Lemma students_sum_lookup__departure_update_b arrivals sums time :
  increasing arrivals -> ArrivalPrefixSums arrivals sums (Zlength arrivals) ->
  Znth (Zlength (StudentsBy arrivals time)) sums 0 = sum (StudentsBy arrivals time).
Proof.
  intros Hinc Hsums.
  assert (Hlength : (length (StudentsBy arrivals time) <= length arrivals)%nat).
  { clear Hinc Hsums. unfold StudentsBy. induction arrivals as [|a rest IH]; [cbn; lia|].
    cbn [filter length]. destruct (a <=? time); cbn [length]; lia. }
  unfold ArrivalPrefixSums in Hsums.
  specialize (Hsums (Zlength (StudentsBy arrivals time)) ltac:(rewrite !Zlength_correct; lia)).
  rewrite <- (sorted_students_prefix__departure_update_b arrivals time Hinc) in Hsums.
  exact Hsums.
Qed.
Lemma departure_minimum_lower__departure_update_b arrivals duration time cost departures boarded :
  DepartureMinimum arrivals duration time cost ->
  ShuttleSchedule (StudentsBy arrivals time) duration departures boarded ->
  departures <> [] -> last departures 0=time ->
  cost <= TotalWaiting (StudentsBy arrivals time) boarded.
Proof.
  intros Hmin Hs Hne Hlast.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hmin.
  destruct Hmin as [[ds bs] [[Hfeasible Hlower] Heq]].
  specialize (Hlower (departures, boarded) ltac:(split; [exact Hs|auto])).
  cbn [fst snd] in Hlower, Heq. lia.
Qed.
Lemma departure_recurrence_actual__departure_update_b arrivals duration events costs boarded sums
    eligible upto time optimum :
  1 <= duration -> 0 <= time -> increasing arrivals -> Forall (fun a => 0 <= a) arrivals ->
  ArrivalPrefixSums arrivals sums (Zlength arrivals) ->
  DepartureTable arrivals duration events costs boarded upto ->
  0 <= eligible <= upto ->
  (forall j, 0 <= j < eligible -> Znth j events 0 <= time-duration) ->
  (forall candidate, In candidate (DepartureCandidates arrivals duration) ->
    candidate <= time-duration -> exists j, 0 <= j < eligible /\ Znth j events 0=candidate) ->
  min_value_of_subset Z.le (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
      Znth previous boarded 0*time) optimum ->
  DepartureMinimum arrivals duration time
    (time*Zlength (StudentsBy arrivals time)-
      Znth (Zlength (StudentsBy arrivals time)) sums 0+optimum).
Proof.
  intros Hd Htime Hinc Hnonnegative Hsums Htable Helig Heligible Hcoverage Hminimum.
  pose proof (students_sum_lookup__departure_update_b arrivals sums time Hinc Hsums) as Hsum_total.
  eapply (fixed_departure_candidate_recurrence__departure_update_b arrivals duration time eligible
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
      Znth previous boarded 0*time)
    (time*Zlength (StudentsBy arrivals time)-Znth (Zlength (StudentsBy arrivals time)) sums 0)
    optimum); [exact Hminimum| |].
  - intros previous [Hsent|Hprevious].
    + subst previous. cbn beta. rewrite Z.eqb_refl.
      exists [time], (repeat time (length (StudentsBy arrivals time))).
      split.
      * apply singleton_schedule__departure_update_b; [exact Htime|].
        apply Forall_forall. intros a Hin. unfold StudentsBy in Hin.
        apply filter_In in Hin. apply Z.leb_le. exact (proj2 Hin).
      * split; [discriminate|]. split; [reflexivity|].
        rewrite singleton_waiting__departure_update_b, Hsum_total.
        ring.
    + assert (Hnot : (previous =? -1)=false) by (apply Z.eqb_neq; lia).
      rewrite Hnot.
      pose proof (Htable previous ltac:(lia)) as Hentry.
      destruct Hentry as [Hcount [Hbound [Hcost_bound Hprior]]].
      pose proof (Heligible previous Hprevious) as Hprior_time.
      destruct (students_partition__departure_update_b arrivals (Znth previous events 0) time
        Hinc ltac:(lia)) as [fresh [Hsplit Hfresh]].
      assert (Hfresh_time : Forall (fun a => a <= time) fresh).
      { apply Forall_forall. intros a Hin. rewrite Forall_forall in Hfresh.
        exact (proj2 (Hfresh a Hin)). }
      destruct (departure_minimum_extend__departure_update_b arrivals duration (Znth previous events 0)
        time (Znth previous costs 0) (StudentsBy arrivals (Znth previous events 0)) fresh
        eq_refl Hsplit Htime ltac:(lia) Hfresh_time Hprior)
        as [ds [bs [Hschedule [Hne [Hlast Hcost]]]]].
      exists ds, bs. split; [exact Hschedule|]. split; [exact Hne|]. split; [exact Hlast|].
      rewrite Hcost, Hcount.
      pose proof (students_sum_lookup__departure_update_b arrivals sums (Znth previous events 0)
        Hinc Hsums) as Hsum_prior.
      assert (Hlength : Zlength (StudentsBy arrivals time) =
        Zlength (StudentsBy arrivals (Znth previous events 0))+Zlength fresh).
      { rewrite Hsplit, Zlength_app. reflexivity. }
      assert (Hsum : sum (StudentsBy arrivals time) =
        sum (StudentsBy arrivals (Znth previous events 0))+sum fresh).
      { rewrite Hsplit, sum_app. reflexivity. }
      nia.
  - intros ds bs Hschedule Hne Hlast.
    destruct (schedule_predecessor_lower__departure_update_b arrivals duration time ds bs
      Hd Hinc Hnonnegative Hschedule Hne Hlast) as [Hsingle|Hprior].
    + exists (-1). split; [left; reflexivity|]. cbn beta. rewrite Z.eqb_refl. lia.
    + destruct Hprior as [prior [prior_ds [prior_bs [Hprior_time [Hcandidate
        [Hprior_schedule [Hprior_ne [Hprior_last Hlower]]]]]]]].
      destruct (Hcoverage prior Hcandidate Hprior_time) as [j [Hj Hread]].
      exists j. split; [right; exact Hj|].
      assert (Hnot : (j =? -1)=false) by (apply Z.eqb_neq; lia). rewrite Hnot.
      pose proof (Htable j ltac:(lia)) as Hentry.
      destruct Hentry as [Hcount [Hbound [Hcost_bound Hprior_minimum]]].
      rewrite Hread in Hcount, Hprior_minimum.
      pose proof (departure_minimum_lower__departure_update_b arrivals duration prior
        (Znth j costs 0) prior_ds prior_bs Hprior_minimum Hprior_schedule Hprior_ne Hprior_last) as Hcost.
      rewrite Hcount.
      pose proof (students_sum_lookup__departure_update_b arrivals sums prior Hinc Hsums) as Hsum_prior.
      nia.
Qed.
Lemma schedule_waiting_nonnegative__departure_update_b arrivals duration departures boarded :
  ShuttleSchedule arrivals duration departures boarded -> 0 <= TotalWaiting arrivals boarded.
Proof.
  intros [_ [_ Hboarded]].
  induction Hboarded as [|a b arrivals boarded [Hab Hin] Hrest IH].
  - change (0 <= 0). lia.
  - change (0 <= b-a+TotalWaiting arrivals boarded). lia.
Qed.
Lemma sum_nonnegative__departure_update_b arrivals :
  Forall (fun a => 0 <= a) arrivals -> 0 <= sum arrivals.
Proof.
  intros Hnonnegative. induction Hnonnegative as [|a arrivals Ha Hrest IH].
  - change (0 <= 0). lia.
  - change (0 <= a+sum arrivals). lia.
Qed.
Lemma departure_minimum_bounds__departure_update_b arrivals duration time cost :
  0 <= time <= 4000099 -> Zlength (StudentsBy arrivals time) <= 500 ->
  Forall (fun a => 0 <= a) arrivals ->
  DepartureMinimum arrivals duration time cost -> 0 <= cost <= 2000049500.
Proof.
  intros Htime Hcount Hnonnegative Hminimum.
  pose proof (fixed_departure_singleton_upper__departure_update_b arrivals duration time cost
    ltac:(lia) Hminimum) as Hupper.
  assert (Hnonnegative_students : Forall (fun a => 0 <= a) (StudentsBy arrivals time)).
  { apply Forall_forall. intros a Hin. unfold StudentsBy in Hin. apply filter_In in Hin.
    rewrite Forall_forall in Hnonnegative. apply Hnonnegative. exact (proj1 Hin). }
  pose proof (sum_nonnegative__departure_update_b _ Hnonnegative_students) as Hsum.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [[ds bs] [[Hfeasible Hlower] Hcost]].
  cbn [fst snd] in Hfeasible, Hcost. destruct Hfeasible as [Hschedule _].
  pose proof (schedule_waiting_nonnegative__departure_update_b _ _ _ _ Hschedule) as Hlow.
  change (0 <= TotalWaiting (StudentsBy arrivals time) bs) in Hlow.
  pose proof (Zlength_nonneg (StudentsBy arrivals time)) as Hlength_nonnegative.
  assert (Hproduct_time : 0 <= (4000099-time)*Zlength (StudentsBy arrivals time)).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (Hproduct_count : 0 <= 4000099*(500-Zlength (StudentsBy arrivals time))).
  { apply Z.mul_nonneg_nonneg; lia. }
  nia.
Qed.
Lemma departure_table_append__departure_update_b arrivals duration events costs boarded upto time cost :
  0 <= upto -> Zlength costs=upto -> Znth upto events 0=time ->
  Znth upto boarded 0=Zlength (StudentsBy arrivals time) ->
  1 <= Zlength (StudentsBy arrivals time) <= Zlength arrivals ->
  0 <= cost <= 2000049500 -> DepartureMinimum arrivals duration time cost ->
  DepartureTable arrivals duration events costs boarded upto ->
  DepartureTable arrivals duration events (costs++[cost]) boarded (upto+1).
Proof.
  intros Hupto Hlen Htime Hboarded Hcount Hcost Hminimum Htable.
  unfold DepartureTable in *. intros event Hevent.
  destruct (Z_lt_dec event upto) as [Hold|Hnew].
  - rewrite app_Znth1 by lia. apply Htable. lia.
  - assert (event=upto) by lia. subst event.
    rewrite Htime, Hboarded.
    rewrite app_Znth2 by lia. rewrite Hlen.
    replace (upto-upto) with 0 by lia. rewrite Znth0_cons.
    split; [reflexivity|]. split; [exact Hcount|]. split; assumption.
Qed.
Lemma index_nonnegative__departure_update_b arrivals n :
  Zlength arrivals=n ->
  (forall k, 0 <= k < n -> 0 <= Znth k arrivals 0 <= 4000000) ->
  Forall (fun a => 0 <= a) arrivals.
Proof.
  intros Hlen Hbounds. apply Forall_forall. intros a Hin.
  apply In_nth with (d:=0) in Hin. destruct Hin as [index [Hindex Hnth]].
  pose proof (Hbounds (Z.of_nat index) ltac:(rewrite Zlength_correct in Hlen; lia)) as Hbound.
  unfold Znth in Hbound. rewrite Nat2Z.id, Hnth in Hbound. lia.
Qed.
Lemma hull_departure_table_step__departure_update_b arrivals duration events costs boarded sums slopes intercepts
    eligible head tail upto unique time n :
  Zlength arrivals=n -> n <= 500 ->
  (forall k, 0 <= k < n -> 0 <= Znth k arrivals 0 <= 4000000) ->
  Zlength costs=upto -> Zlength slopes=tail -> Zlength intercepts=tail ->
  0 <= head < tail -> 0 <= eligible <= upto -> upto < unique -> unique <= Zlength events ->
  increasing (sublist 0 unique events) ->
  (forall x, In x (sublist 0 unique events) <-> In x (DepartureCandidates arrivals duration)) ->
  time=Znth upto events 0 -> 0 <= time <= 4000099 -> 1 <= duration -> increasing arrivals ->
  ArrivalPrefixSums arrivals sums n -> DepartureTable arrivals duration events costs boarded upto ->
  HullEnvelope costs boarded sums slopes intercepts [] [] eligible head tail time ->
  (forall j, 0 <= j < eligible -> Znth j events 0 <= time-duration) ->
  time-duration < Znth eligible events 0 ->
  (tail-head < 2 \/ Znth head slopes 0*time+Znth head intercepts 0 <=
    Znth (head+1) slopes 0*time+Znth (head+1) intercepts 0) ->
  1 <= Zlength (StudentsBy arrivals time) <= n ->
  Znth upto boarded 0=Zlength (StudentsBy arrivals time) ->
  DepartureTable arrivals duration events
    (costs++[time*Zlength (StudentsBy arrivals time)-
      Znth (Zlength (StudentsBy arrivals time)) sums 0+
      (Znth head slopes 0*time+Znth head intercepts 0)]) boarded (upto+1).
Proof.
  intros Hlen Hn Hbounds Hcosts Hslopes Hintercepts Hhead Helig Hu Hunique Hinc_events
    Hmembers Htime Htime_bounds Hd Hinc Hsums Htable Henv Heligible Hmaximal Hhead_min Hcount Hboarded.
  pose proof (index_nonnegative__departure_update_b arrivals n Hlen Hbounds) as Hnonnegative.
  pose proof (envelope_head_value__departure_update_b costs boarded sums slopes intercepts
    eligible head tail time Hslopes Hintercepts Hhead Henv Hhead_min) as Hquery.
  assert (Hcoverage : forall candidate, In candidate (DepartureCandidates arrivals duration) ->
    candidate <= time-duration -> exists j, 0 <= j < eligible /\ Znth j events 0=candidate).
  { intros candidate Hin Hbefore. eapply candidate_eligible_index__departure_update_b; eauto; lia. }
  assert (Hsums' : ArrivalPrefixSums arrivals sums (Zlength arrivals)).
  { rewrite Hlen. exact Hsums. }
  pose proof (departure_recurrence_actual__departure_update_b arrivals duration events costs boarded sums
    eligible upto time (Znth head slopes 0*time+Znth head intercepts 0)
    Hd ltac:(lia) Hinc Hnonnegative Hsums' Htable Helig Heligible Hcoverage Hquery) as Hminimum.
  pose proof (departure_minimum_bounds__departure_update_b arrivals duration time _
    Htime_bounds ltac:(lia) Hnonnegative Hminimum) as Hcost_bound.
  eapply (departure_table_append__departure_update_b arrivals duration events costs boarded upto time
    (time*Zlength (StudentsBy arrivals time)-Znth (Zlength (StudentsBy arrivals time)) sums 0+
      (Znth head slopes 0*time+Znth head intercepts 0))).
  - lia.
  - exact Hcosts.
  - symmetry. exact Htime.
  - exact Hboarded.
  - rewrite Hlen. exact Hcount.
  - exact Hcost_bound.
  - exact Hminimum.
  - exact Htable.
Qed.
Lemma prefix_last__departure_update_c : forall (events : list Z) i d,
  0 <= i < Zlength events ->
  last (sublist 0 (i + 1) events) d = Znth i events 0.
Proof.
  intros events i d Hi.
  rewrite (sublist_split 0 (i + 1) i events) by lia.
  rewrite (sublist_single 0 i events) by lia.
  apply last_last.
Qed.
Lemma min_domain_ext__departure_update_c : forall (A : Type)
  (P : A -> Prop) (f g : A -> Z) v,
  (forall a, P a -> f a = g a) ->
  (min_value_of_subset Z.le P f v <-> min_value_of_subset Z.le P g v).
Proof.
  intros A P f g v Heq.
  unfold min_value_of_subset, min_object_of_subset.
  change ((exists a, (P a /\ forall b, P b -> f a <= f b) /\ f a = v) <->
          (exists a, (P a /\ forall b, P b -> g a <= g b) /\ g a = v)).
  split; intros [a [[Ha Hleast] Hv]]; exists a; split.
  - split; [exact Ha|]. intros b Hb. rewrite <- (Heq a Ha), <- (Heq b Hb). auto.
  - rewrite <- (Heq a Ha). exact Hv.
  - split; [exact Ha|]. intros b Hb. rewrite (Heq a Ha), (Heq b Hb). auto.
  - rewrite (Heq a Ha). exact Hv.
Qed.
Lemma envelope_append__departure_update_c : forall costs boarded sums slopes intercepts
  eligible head tail floor value,
  eligible <= Zlength costs ->
  HullEnvelope costs boarded sums slopes intercepts nil nil eligible head tail floor ->
  HullEnvelope (costs ++ [value]) boarded sums slopes intercepts nil nil
    eligible head tail floor.
Proof.
  intros costs boarded sums slopes intercepts eligible head tail floor value Hel Henv.
  unfold HullEnvelope in *.
  destruct Henv as [Hlen [Hs [Hb [Hes [Heb [Hdec [Hconv Henv]]]]]]].
  split; [exact Hlen|]. split; [exact Hs|]. split; [exact Hb|].
  split; [exact Hes|]. split; [exact Heb|]. split; [exact Hdec|].
  split; [exact Hconv|].
  intros query v Hfloor. rewrite (Henv query v Hfloor).
  apply min_domain_ext__departure_update_c.
  intros previous Hprevious.
  destruct (Z.eqb_spec previous (-1)) as [Heq|Hneq]; [reflexivity|].
  destruct Hprevious as [Heq|Hrange]; [contradiction|].
  rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma studentsby_length_le__departure_update_c : forall arrivals time,
  Zlength (StudentsBy arrivals time) <= Zlength arrivals.
Proof.
  intros arrivals time. induction arrivals as [|a arrivals IH].
  - unfold StudentsBy. simpl. lia.
  - unfold StudentsBy in *. simpl.
    destruct (a <=? time); rewrite ?Zlength_cons; lia.
Qed.
Lemma studentsby_full__departure_update_c : forall arrivals time,
  Zlength (StudentsBy arrivals time) = Zlength arrivals ->
  StudentsBy arrivals time = arrivals.
Proof.
  intros arrivals. induction arrivals as [|a arrivals IH]; intros time Heq.
  - reflexivity.
  - unfold StudentsBy in *. simpl in *.
    destruct (a <=? time) eqn:Ha.
    + rewrite !Zlength_cons in Heq. f_equal. apply IH. lia.
    + pose proof (studentsby_length_le__departure_update_c arrivals time) as Hle.
      unfold StudentsBy in Hle. rewrite Zlength_cons in Heq. lia.
Qed.
Lemma completed_departure_extension__departure_update_c : forall arrivals duration events i
  answer cost,
  0 <= i < Zlength events ->
  Zlength (StudentsBy arrivals (Znth i events 0)) = Zlength arrivals ->
  DepartureMinimum arrivals duration (Znth i events 0) cost ->
  BestCompletedDeparture arrivals duration events i answer ->
  answer <= cost ->
  BestCompletedDeparture arrivals duration events (i + 1) answer.
Proof.
  intros arrivals duration events i answer cost Hi Hfull Hcost Hbest Hanswer.
  pose proof (studentsby_full__departure_update_c _ _ Hfull) as Heq.
  unfold DepartureMinimum in Hcost. rewrite Heq in Hcost.
  unfold min_value_of_subset, min_object_of_subset in Hcost.
  change (exists schedule : list Z * list Z,
    ((ShuttleSchedule arrivals duration (fst schedule) (snd schedule) /\
      fst schedule <> nil /\ last (fst schedule) 0 = Znth i events 0) /\
      forall other : list Z * list Z,
        ShuttleSchedule arrivals duration (fst other) (snd other) /\
        fst other <> nil /\ last (fst other) 0 = Znth i events 0 ->
        TotalWaiting arrivals (snd schedule) <= TotalWaiting arrivals (snd other)) /\
      TotalWaiting arrivals (snd schedule) = cost) in Hcost.
  destruct Hcost as [schedule [[Hschedule Hleast] Hvalue]].
  unfold BestCompletedDeparture, min_value_of_subset, min_object_of_subset in *.
  destruct Hbest as [v [[Hv Hmin] Hanswer_value]].
  exists v. split; [split|exact Hanswer_value].
  - destruct Hv as [Hv|[departures [boarded [Hs [Hnonempty [Hin Hwaiting]]]]]].
    + left. exact Hv.
    + right. exists departures, boarded. split; [exact Hs|].
      split; [exact Hnonempty|]. split; [|exact Hwaiting].
      rewrite (sublist_split 0 (i + 1) i events) by lia.
      apply in_or_app. left. exact Hin.
  - intros w Hw. destruct Hw as [Hw|[departures [boarded [Hs [Hnonempty [Hin Hwaiting]]]]]].
    + apply Hmin. left. exact Hw.
    + rewrite (sublist_split 0 (i + 1) i events) in Hin by lia.
      rewrite (sublist_single 0 i events) in Hin by lia.
      apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      * apply Hmin. right. exists departures, boarded.
        split; [exact Hs|]. split; [exact Hnonempty|]. split; assumption.
      * simpl in Hin. destruct Hin as [Hin|Hin]; [|contradiction].
        specialize (Hleast (departures, boarded)). simpl in Hleast.
        assert (cost <= TotalWaiting arrivals boarded).
        { rewrite <- Hvalue. apply Hleast. split; [exact Hs|]. split; [exact Hnonempty|]. symmetry. exact Hin. }
        lia.
Qed.
Lemma strict_nth_pair__departure_update_c : forall slopes i j,
  strict_decreasing slopes ->
  (i < j < length slopes)%nat ->
  nth j slopes 0 < nth i slopes 0.
Proof.
  intros slopes. induction slopes as [|a slopes IH]; intros i j Hdec Hij.
  - simpl in Hij. lia.
  - destruct i as [|i], j as [|j]; simpl in *; try lia.
    + eapply strict_decreasing_aux_head_gt_all_In; [exact Hdec|].
      apply nth_In. lia.
    + apply IH; [|lia].
      eapply strict_decreasing_aux_tail_strict_decreasing. exact Hdec.
Qed.
Lemma strict_Znth_pair__departure_update_c : forall slopes i j,
  strict_decreasing slopes ->
  0 <= i < j -> j < Zlength slopes ->
  Znth j slopes 0 < Znth i slopes 0.
Proof.
  intros slopes i j Hdec Hij Hj. unfold Znth.
  apply strict_nth_pair__departure_update_c; [exact Hdec|].
  rewrite Zlength_correct in Hj. lia.
Qed.
Lemma active_slopes_adjacent__departure_update_c : forall slopes head tail index,
  0 <= head -> tail <= Zlength slopes ->
  head <= index -> index + 1 < tail ->
  strict_decreasing (sublist head tail slopes) ->
  Znth (index + 1) slopes 0 < Znth index slopes 0.
Proof.
  intros slopes head tail index Hhead Htail Hindex Hnext Hdec.
  assert (Hlen : Zlength (sublist head tail slopes) = tail - head).
  { rewrite Zlength_sublist by lia. reflexivity. }
  pose proof (strict_Znth_pair__departure_update_c (sublist head tail slopes)
    (index - head) (index + 1 - head) Hdec ltac:(lia) ltac:(lia)) as Horder.
  rewrite !Znth_sublist in Horder by lia.
  replace (index + 1 - head + head) with (index + 1) in Horder by lia.
  replace (index - head + head) with index in Horder by lia.
  exact Horder.
Qed.
Lemma convex_three__departure_update_c : forall mA mB mC bA bB bC q,
  mB < mA -> mC < mB ->
  (bB - bA) * (mB - mC) < (bC - bB) * (mA - mB) ->
  mA * q + bA <= mB * q + bB ->
  mB * q + bB < mC * q + bC.
Proof.
  intros mA mB mC bA bB bC q HAB HBC Hconv Hfirst.
  assert (Hprod : 0 <= (bB - bA - q * (mA - mB)) * (mB - mC)).
  { apply Z.mul_nonneg_nonneg; nia. }
  assert (Hpositive : 0 < (bC - bB - q * (mB - mC)) * (mA - mB)) by nia.
  assert (Hnext : q * (mB - mC) < bC - bB).
  { destruct (Z_lt_ge_dec (q * (mB - mC)) (bC - bB)); [assumption|].
    assert (Hnegative : 0 <= (q * (mB - mC) - (bC - bB)) * (mA - mB)).
    { apply Z.mul_nonneg_nonneg; lia. }
    nia. }
  nia.
Qed.
Lemma convex_head_minimum__departure_update_c : forall slopes intercepts head tail q,
  0 <= head < tail ->
  tail <= Zlength slopes ->
  strict_decreasing (sublist head tail slopes) ->
  (forall index, head <= index -> index + 2 < tail ->
    (Znth (index + 1) intercepts 0 - Znth index intercepts 0) *
      (Znth (index + 1) slopes 0 - Znth (index + 2) slopes 0) <
    (Znth (index + 2) intercepts 0 - Znth (index + 1) intercepts 0) *
      (Znth index slopes 0 - Znth (index + 1) slopes 0)) ->
  (tail - head < 2 \/
    Znth head slopes 0 * q + Znth head intercepts 0 <=
      Znth (head + 1) slopes 0 * q + Znth (head + 1) intercepts 0) ->
  forall index, head <= index < tail ->
    Znth head slopes 0 * q + Znth head intercepts 0 <=
      Znth index slopes 0 * q + Znth index intercepts 0.
Proof.
  intros slopes intercepts head tail q Hht Htail Hdec Hconv Hfirst.
  assert (Hstep : forall k : nat, head + Z.of_nat (S k) < tail ->
    Znth (head + Z.of_nat k) slopes 0 * q + Znth (head + Z.of_nat k) intercepts 0 <=
    Znth (head + Z.of_nat (S k)) slopes 0 * q +
      Znth (head + Z.of_nat (S k)) intercepts 0).
  { induction k as [|k IH]; intros Hbound.
    - simpl. replace (head + 0) with head by lia.
      destruct Hfirst as [Hshort|Hfirst]; [lia|exact Hfirst].
    - rewrite !Nat2Z.inj_succ in *.
      replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1) in * by lia.
      replace (Z.succ (Z.of_nat k + 1)) with (Z.of_nat k + 1 + 1) in * by lia.
      set (index := head + Z.of_nat k) in *.
      assert (Hk : head <= index) by (unfold index; lia).
      assert (Hprev := IH ltac:(lia)).
      assert (HAB := active_slopes_adjacent__departure_update_c slopes head tail
        index ltac:(lia) Htail Hk ltac:(lia) Hdec).
      assert (HBC := active_slopes_adjacent__departure_update_c slopes head tail
        (index + 1) ltac:(lia) Htail ltac:(lia) ltac:(lia) Hdec).
      replace (index + 1 + 1) with (index + 2) in HBC by lia.
      specialize (Hconv index Hk ltac:(lia)).
      replace (head + (Z.of_nat k + 1)) with (index + 1) in * by (unfold index; lia).
      replace (head + (Z.of_nat k + 1 + 1)) with (index + 2) in * by (unfold index; lia).
      pose proof (convex_three__departure_update_c _ _ _ _ _ _ q HAB HBC Hconv Hprev).
      lia. }
  assert (Hleast : forall k : nat, head + Z.of_nat k < tail ->
    Znth head slopes 0 * q + Znth head intercepts 0 <=
      Znth (head + Z.of_nat k) slopes 0 * q + Znth (head + Z.of_nat k) intercepts 0).
  { induction k as [|k IH]; intros Hbound.
    - simpl. replace (head + 0) with head by lia. lia.
    - pose proof (Hstep k Hbound).
      specialize (IH ltac:(rewrite Nat2Z.inj_succ in Hbound; lia)). lia. }
  intros index Hindex.
  specialize (Hleast (Z.to_nat (index - head))).
  replace (head + Z.of_nat (Z.to_nat (index - head))) with index in Hleast by lia.
  apply Hleast. lia.
Qed.
Lemma hull_query_minimum__departure_update_c : forall costs boarded sums slopes intercepts
  eligible head tail time,
  0 <= head < tail -> tail <= Zlength slopes ->
  HullEnvelope costs boarded sums slopes intercepts nil nil eligible head tail time ->
  (tail - head < 2 \/
    Znth head slopes 0 * time + Znth head intercepts 0 <=
      Znth (head + 1) slopes 0 * time + Znth (head + 1) intercepts 0) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 -
      Znth previous boarded 0 * time)
    (Znth head slopes 0 * time + Znth head intercepts 0).
Proof.
  intros costs boarded sums slopes intercepts eligible head tail time Hht Htail Henv Hfirst.
  unfold HullEnvelope in Henv.
  destruct Henv as [_ [_ [_ [_ [_ [Hdec [Hconv Henv]]]]]]].
  rewrite app_nil_r in Hdec.
  pose proof (convex_head_minimum__departure_update_c slopes intercepts head tail time
    Hht Htail Hdec Hconv Hfirst) as Hleast.
  apply (proj1 (Henv time (Znth head slopes 0 * time + Znth head intercepts 0) ltac:(lia))).
  rewrite !app_nil_r.
  unfold min_value_of_subset, min_object_of_subset.
  change (exists index,
    ((0 <= index < Zlength (sublist head tail slopes)) /\
      forall other, 0 <= other < Zlength (sublist head tail slopes) ->
        Znth index (sublist head tail slopes) 0 * time +
          Znth index (sublist head tail intercepts) 0 <=
        Znth other (sublist head tail slopes) 0 * time +
          Znth other (sublist head tail intercepts) 0) /\
    Znth index (sublist head tail slopes) 0 * time +
      Znth index (sublist head tail intercepts) 0 =
      Znth head slopes 0 * time + Znth head intercepts 0).
  assert (Hlen : Zlength (sublist head tail slopes) = tail - head).
  { rewrite Zlength_sublist by lia. reflexivity. }
  exists 0. split; [split|].
  - lia.
  - intros other Hother. rewrite !Znth_sublist by lia. simpl.
    apply Hleast. lia.
  - rewrite !Znth_sublist by lia. simpl. reflexivity.
Qed.
Lemma waiting_nonnegative__departure_update_c : forall arrivals boarded,
  Forall2 (fun a b => a <= b) arrivals boarded ->
  0 <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals boarded Hbound. unfold TotalWaiting.
  induction Hbound; simpl; lia.
Qed.
Lemma single_waiting__departure_update_c : forall arrivals time,
  TotalWaiting arrivals (map (fun _ => time) arrivals) =
    time * Zlength arrivals - sum arrivals.
Proof.
  intros arrivals time. unfold TotalWaiting.
  induction arrivals as [|a arrivals IH]; simpl.
  - rewrite Zlength_nil. lia.
  - rewrite Zlength_cons. lia.
Qed.
Lemma studentsby_bounded__departure_update_c : forall arrivals time,
  Forall (fun arrival => arrival <= time) (StudentsBy arrivals time).
Proof.
  intros arrivals time. unfold StudentsBy. induction arrivals as [|a arrivals IH]; simpl.
  - constructor.
  - destruct (a <=? time) eqn:Ha; [constructor|]; auto.
    apply Z.leb_le. exact Ha.
Qed.
Lemma single_schedule__departure_update_c : forall arrivals duration time,
  0 <= time -> Forall (fun arrival => arrival <= time) arrivals ->
  ShuttleSchedule arrivals duration [time] (map (fun _ => time) arrivals).
Proof.
  intros arrivals duration time Htime Harrivals.
  unfold ShuttleSchedule. split.
  - constructor; [exact Htime|constructor].
  - split.
    + intros trip Htrip. rewrite Zlength_cons, Zlength_nil in Htrip. lia.
    + induction Harrivals; simpl.
      * constructor.
      * constructor.
        -- split; [assumption|simpl; auto].
        -- exact IHHarrivals.
Qed.
Lemma departure_single_upper__departure_update_c : forall arrivals duration time cost,
  0 <= time -> DepartureMinimum arrivals duration time cost ->
  cost + sum (StudentsBy arrivals time) <=
    time * Zlength (StudentsBy arrivals time).
Proof.
  intros arrivals duration time cost Htime Hminimum.
  pose proof (single_schedule__departure_update_c (StudentsBy arrivals time)
    duration time Htime (studentsby_bounded__departure_update_c arrivals time)) as Hsingle.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [schedule [[Hs Hleast] Hvalue]].
  specialize (Hleast ([time], map (fun _ => time) (StudentsBy arrivals time))).
  simpl in Hleast.
  assert (Hbound : cost <= TotalWaiting (StudentsBy arrivals time)
    (map (fun _ => time) (StudentsBy arrivals time))).
  { rewrite <- Hvalue. apply Hleast.
    split; [exact Hsingle|]. split; [discriminate|reflexivity]. }
  rewrite single_waiting__departure_update_c in Hbound. lia.
Qed.
Lemma departure_table_extend__departure_update_c : forall arrivals duration events costs boarded i cost,
  Zlength costs = i -> 0 <= i ->
  DepartureTable arrivals duration events costs boarded i ->
  Znth i boarded 0 = Zlength (StudentsBy arrivals (Znth i events 0)) ->
  1 <= Znth i boarded 0 <= Zlength arrivals ->
  0 <= cost <= 2000049500 ->
  DepartureMinimum arrivals duration (Znth i events 0) cost ->
  DepartureTable arrivals duration events (costs ++ [cost]) boarded (i + 1).
Proof.
  intros arrivals duration events costs boarded i cost Hlen Hi Htable Hboarded Hcount Hcost Hminimum.
  unfold DepartureTable in *. intros event Hevent.
  destruct (Z_lt_ge_dec event i) as [Hold|Hnew].
  - rewrite app_Znth1 by lia. apply Htable. lia.
  - assert (event = i) by lia. subst event.
    rewrite app_Znth2 by lia. rewrite Hlen.
    replace (i - i) with 0 by lia. cbn [Znth].
    split; [exact Hboarded|]. split; [exact Hcount|]. split; assumption.
Qed.
Lemma departure_nonnegative__departure_update_c : forall arrivals duration time cost,
  DepartureMinimum arrivals duration time cost -> 0 <= cost.
Proof.
  intros arrivals duration time cost Hminimum.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [[departures boarded] [[[Hschedule Hrest] Hleast] Hvalue]].
  simpl in Hschedule, Hvalue. unfold ShuttleSchedule in Hschedule.
  destruct Hschedule as [_ [_ Hboarding]].
  assert (Hbound : Forall2 (fun a b => a <= b) (StudentsBy arrivals time) boarded).
  { clear Hrest Hleast Hvalue.
    revert Hboarding. generalize (StudentsBy arrivals time) as students.
    intros students Hboarding.
    induction Hboarding as [|a b students boarded Hab Hboarding IH].
    - constructor.
    - constructor; [tauto|exact IH]. }
  pose proof (waiting_nonnegative__departure_update_c _ _ Hbound). lia.
Qed.
Lemma in_index__departure_update_c : forall values value,
  In value values -> exists index, 0 <= index < Zlength values /\ Znth index values 0 = value.
Proof.
  intros values. induction values as [|a values IH]; intros value Hin.
  - contradiction.
  - destruct Hin as [Hin|Hin].
    + subst value. exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg values); lia|reflexivity].
    + destruct (IH value Hin) as [index [Hindex Heq]].
      exists (index + 1). split; [rewrite Zlength_cons; lia|].
      rewrite Znth_cons by lia. replace (index + 1 - 1) with index by lia. exact Heq.
Qed.
Lemma increasing_nth_pair__departure_update_c : forall values i j,
  increasing values -> (i <= j < length values)%nat -> nth i values 0 <= nth j values 0.
Proof.
  intros values. induction values as [|a values IH]; intros i j Hinc Hij.
  - simpl in Hij. lia.
  - destruct i as [|i], j as [|j]; simpl in *; try lia.
    + eapply increasing_aux_head_le_all_In; [exact Hinc|]. apply nth_In. lia.
    + apply IH; [|lia]. eapply increasing_aux_tail_increasing. exact Hinc.
Qed.
Lemma increasing_Znth_pair__departure_update_c : forall values i j,
  increasing values -> 0 <= i <= j -> j < Zlength values ->
  Znth i values 0 <= Znth j values 0.
Proof.
  intros values i j Hinc Hij Hj. unfold Znth.
  apply increasing_nth_pair__departure_update_c; [exact Hinc|].
  rewrite Zlength_correct in Hj. lia.
Qed.
Lemma gap_candidate_arrival__departure_update_c : forall arrivals duration events unique i time,
  1 <= duration -> 0 <= i < unique -> unique <= Zlength events ->
  time = Znth i events 0 ->
  increasing (sublist 0 unique events) ->
  (forall candidate, In candidate (sublist 0 unique events) <->
    In candidate (DepartureCandidates arrivals duration)) ->
  (forall previous, 0 <= previous < i -> Znth previous events 0 <= time - duration) ->
  In time arrivals.
Proof.
  intros arrivals duration events unique i time Hd Hi Hlen Htime Hinc Hmembers Hprior.
  assert (Hprefixlen : Zlength (sublist 0 unique events) = unique).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hcurrent : In time (sublist 0 unique events)).
  { replace time with (Znth i (sublist 0 unique events) 0).
    - unfold Znth. apply nth_In. rewrite Zlength_correct in Hprefixlen. lia.
    - rewrite Znth_sublist0 by lia. congruence. }
  apply (proj1 (Hmembers time)) in Hcurrent.
  unfold DepartureCandidates in Hcurrent. apply in_flat_map in Hcurrent.
  destruct Hcurrent as [arrival [Harrival Hrange]]. apply In_Zrange in Hrange.
  destruct (Z.eq_dec arrival time) as [Heq|Hneq]; [subst arrival; exact Harrival|].
  assert (Hnear : In (time - 1) (DepartureCandidates arrivals duration)).
  { unfold DepartureCandidates. apply in_flat_map. exists arrival. split; [exact Harrival|].
    apply In_Zrange. lia. }
  apply (proj2 (Hmembers (time - 1))) in Hnear.
  destruct (in_index__departure_update_c _ _ Hnear) as [previous [Hprevious Hvalue]].
  assert (Hprev : previous < i).
  { destruct (Z_lt_ge_dec previous i); [assumption|].
    pose proof (increasing_Znth_pair__departure_update_c _ i previous Hinc ltac:(lia)
      ltac:(lia)) as Horder.
    assert (Hcurrentread : Znth i (sublist 0 unique events) 0 = time).
    { rewrite Znth_sublist0 by lia. congruence. }
    lia. }
  specialize (Hprior previous ltac:(lia)).
  rewrite Znth_sublist0 in Hvalue by lia. lia.
Qed.
Lemma departures_last_max__departure_update_c : forall departures duration,
  1 <= duration ->
  (forall trip, 0 <= trip < Zlength departures - 1 ->
    Znth trip departures 0 + duration <= Znth (trip + 1) departures 0) ->
  forall departure, In departure departures -> departure <= last departures 0.
Proof.
  intros departures. induction departures as [|a departures IH]; intros duration Hd Hspacing departure Hin.
  - contradiction.
  - destruct departures as [|b departures].
    + simpl in *. destruct Hin as [Hin|Hin]; [subst; lia|contradiction].
    + assert (Hab : a + duration <= b).
      { specialize (Hspacing 0 ltac:(rewrite !Zlength_cons; pose proof (Zlength_nonneg departures); lia)).
        exact Hspacing. }
      assert (Htail : forall trip, 0 <= trip < Zlength (b :: departures) - 1 ->
        Znth trip (b :: departures) 0 + duration <= Znth (trip + 1) (b :: departures) 0).
      { intros trip Htrip. specialize (Hspacing (trip + 1) ltac:(rewrite Zlength_cons; lia)).
        rewrite (Znth_cons 0 (trip + 1) a (b :: departures)) in Hspacing by lia.
        rewrite (Znth_cons 0 (trip + 1 + 1) a (b :: departures)) in Hspacing by lia.
        replace (trip + 1 - 1) with trip in Hspacing by lia.
        replace (trip + 1 + 1 - 1) with (trip + 1) in Hspacing by lia.
        exact Hspacing. }
      specialize (IH duration Hd Htail).
      simpl in Hin. destruct Hin as [Hin|Hin].
      * subst departure. specialize (IH b ltac:(simpl; auto)).
        change (a <= last (b :: departures) 0). lia.
      * specialize (IH departure Hin). exact IH.
Qed.
Lemma schedule_arrival_last__departure_update_c : forall arrivals duration departures boarded arrival,
  1 <= duration -> ShuttleSchedule arrivals duration departures boarded ->
  In arrival arrivals -> arrival <= last departures 0.
Proof.
  intros arrivals duration departures boarded arrival Hd Hschedule Hin.
  unfold ShuttleSchedule in Hschedule. destruct Hschedule as [_ [Hspacing Hboarding]].
  assert (Hlast := departures_last_max__departure_update_c departures duration Hd Hspacing).
  assert (Harrivals : Forall (fun a => a <= last departures 0) arrivals).
  { clear Hin arrival. induction Hboarding.
    - constructor.
    - constructor; [destruct H as [Harrival Hdeparture]; pose proof (Hlast y Hdeparture); lia|exact IHHboarding]. }
  rewrite Forall_forall in Harrivals. apply Harrivals. exact Hin.
Qed.
Lemma best_before_arrival__departure_update_c : forall arrivals duration events i time answer,
  1 <= duration -> In time arrivals ->
  (forall previous, 0 <= previous < i -> Znth previous events 0 < time) ->
  0 <= i <= Zlength events ->
  BestCompletedDeparture arrivals duration events i answer ->
  answer = 2000000000000000000.
Proof.
  intros arrivals duration events i time answer Hd Hin Hprior Hi Hbest.
  unfold BestCompletedDeparture, min_value_of_subset, min_object_of_subset in Hbest.
  destruct Hbest as [value [[Hvalue Hleast] Heq]]. simpl in Heq.
  destruct Hvalue as [Hvalue|[departures [boarded [Hschedule [Hnonempty [Hmember Hwaiting]]]]]].
  - lia.
  - pose proof (schedule_arrival_last__departure_update_c _ _ _ _ _ Hd Hschedule Hin) as Hlast.
    destruct (in_index__departure_update_c _ _ Hmember) as [previous [Hprevious Hread]].
    rewrite Zlength_sublist in Hprevious by lia.
    rewrite Znth_sublist0 in Hread by lia.
    specialize (Hprior previous ltac:(lia)). lia.
Qed.
Lemma firstn_sum_nonnegative__departure_update_c : forall arrivals k,
  Forall (fun arrival => 0 <= arrival) arrivals -> 0 <= sum (firstn k arrivals).
Proof.
  intros arrivals k Hbound. revert k. induction Hbound; intros [|k]; simpl; try lia.
  specialize (IHHbound k). lia.
Qed.
Lemma prefix_total_nonnegative__departure_update_c : forall arrivals sums n,
  0 <= n -> ArrivalPrefixSums arrivals sums n ->
  (forall index, 0 <= index < Zlength arrivals -> 0 <= Znth index arrivals 0) ->
  0 <= Znth n sums 0.
Proof.
  intros arrivals sums n Hn Hprefix Hbound.
  unfold ArrivalPrefixSums in Hprefix. rewrite (Hprefix n ltac:(lia)).
  assert (Hforall : Forall (fun arrival => 0 <= arrival) arrivals).
  { rewrite Forall_forall. intros arrival Hin.
    destruct (in_index__departure_update_c _ _ Hin) as [index [Hindex Heq]].
    specialize (Hbound index Hindex). lia. }
  unfold sublist. simpl. apply firstn_sum_nonnegative__departure_update_c. exact Hforall.
Qed.
Lemma equal_eligible_impossible__departure_update_c : forall arrivals duration events sums costs
  slopes intercepts n i unique head tail time retval answer,
  Zlength arrivals = n -> Zlength costs = i ->
  1 <= duration -> 1 <= n <= 500 ->
  0 <= i < unique -> unique <= Zlength events -> 0 <= head < tail ->
  time = Znth i events 0 -> 0 <= time <= 4000099 ->
  increasing (sublist 0 unique events) ->
  (forall candidate, In candidate (sublist 0 unique events) <->
    In candidate (DepartureCandidates arrivals duration)) ->
  (forall previous, 0 <= previous < i -> Znth previous events 0 <= time - duration) ->
  ArrivalPrefixSums arrivals sums n ->
  (forall index, 0 <= index < n -> 0 <= Znth index arrivals 0 /\ Znth index arrivals 0 <= 4000000) ->
  (forall index, 0 <= index < tail ->
    ((-500 <= Znth index slopes 0 /\ Znth index slopes 0 <= 0) /\
      0 <= Znth index intercepts 0) /\ Znth index intercepts 0 <= 4000000000) ->
  BestCompletedDeparture arrivals duration events i answer ->
  retval = Znth head slopes 0 * time + Znth head intercepts 0 ->
  Znth i (costs ++ [time * n - Znth n sums 0 + retval]) 0 >= answer -> False.
Proof.
  intros arrivals duration events sums costs slopes intercepts n i unique head tail time retval answer
    Hlen Hcostlen Hd Hn Hi Hevents Hhead Htime Htimebound Hinc Hmembers Hprior Hprefix
    Harrivals Hlines Hbest Hretval Hcomputed.
  pose proof (gap_candidate_arrival__departure_update_c arrivals duration events unique i time
    Hd Hi Hevents Htime Hinc Hmembers Hprior) as Hnew.
  assert (Hanswer : answer = 2000000000000000000).
  { eapply best_before_arrival__departure_update_c with (arrivals := arrivals)
      (duration := duration) (events := events) (i := i) (time := time) (answer := answer);
      [exact Hd|exact Hnew| |lia|exact Hbest].
    intros previous Hprevious. specialize (Hprior previous Hprevious). lia. }
  assert (Hsum : 0 <= Znth n sums 0).
  { eapply prefix_total_nonnegative__departure_update_c; [lia|exact Hprefix|].
    intros index Hindex. specialize (Harrivals index ltac:(lia)). tauto. }
  specialize (Hlines head Hhead).
  rewrite app_Znth2 in Hcomputed by lia. rewrite Hcostlen in Hcomputed.
  replace (i - i) with 0 in Hcomputed by lia.
  change (time * n - Znth n sums 0 + retval >= answer) in Hcomputed.
  assert (Hproduct : time * n <= 4000099 * 500) by nia.
  assert (Hslope : 0 <= (- Znth head slopes 0) * time).
  { apply Z.mul_nonneg_nonneg; lia. }
  nia.
Qed.
Lemma waiting_map_le__departure_update_c : forall arrivals boarded (reassign : Z -> Z),
  Forall (fun departure => reassign departure <= departure) boarded ->
  TotalWaiting arrivals (map reassign boarded) <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals. induction arrivals as [|arrival arrivals IH]; intros boarded reassign Hle.
  - unfold TotalWaiting. simpl. lia.
  - destruct boarded as [|departure boarded].
    + unfold TotalWaiting. simpl. lia.
    + inversion Hle; subst.
      specialize (IH boarded reassign ltac:(assumption)).
      unfold TotalWaiting in *. simpl in *. lia.
Qed.
Lemma schedule_reassign__departure_update_c : forall arrivals duration departures boarded
  new_departures (reassign : Z -> Z),
  ShuttleSchedule arrivals duration departures boarded ->
  Forall (fun departure => 0 <= departure) new_departures ->
  (forall trip, 0 <= trip < Zlength new_departures - 1 ->
    Znth trip new_departures 0 + duration <= Znth (trip + 1) new_departures 0) ->
  (forall arrival departure, In arrival arrivals -> arrival <= departure /\ In departure departures ->
    arrival <= reassign departure /\ In (reassign departure) new_departures) ->
  (forall departure, In departure boarded -> reassign departure <= departure) ->
  ShuttleSchedule arrivals duration new_departures (map reassign boarded) /\
  TotalWaiting arrivals (map reassign boarded) <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals duration departures boarded new_departures reassign Hschedule Hnonnegative
    Hspacing Hlegal Hdecrease.
  unfold ShuttleSchedule in Hschedule. destruct Hschedule as [_ [_ Hboarding]].
  split.
  - unfold ShuttleSchedule. split; [exact Hnonnegative|]. split; [exact Hspacing|].
    clear Hdecrease. revert Hlegal. induction Hboarding; intros Hlegal; simpl.
    + constructor.
    + constructor.
      * apply Hlegal; [left; reflexivity|assumption].
      * apply IHHboarding. intros arrival departure Hin Hrelation.
        apply Hlegal; [right; exact Hin|exact Hrelation].
  - apply waiting_map_le__departure_update_c.
    rewrite Forall_forall. exact Hdecrease.
Qed.
Lemma nonempty_maximum__departure_update_c : forall students : list Z,
  students <> nil -> exists latest,
    In latest students /\ forall arrival, In arrival students -> arrival <= latest.
Proof.
  intros students. induction students as [|a students IH]; intros Hnonempty.
  - contradiction.
  - destruct students as [|b students].
    + exists a. simpl. split; [auto|]. intros arrival [Heq|Hfalse]; [subst; lia|contradiction].
    + destruct (IH ltac:(discriminate)) as [latest [Hin Hmaximum]].
      destruct (Z_le_gt_dec a latest) as [Hle|Hgt].
      * exists latest. split; [right; exact Hin|]. intros arrival [Heq|Harrival].
        -- subst. exact Hle.
        -- apply Hmaximum. exact Harrival.
      * exists a. split; [left; reflexivity|]. intros arrival [Heq|Harrival].
        -- subst. lia.
        -- specialize (Hmaximum arrival Harrival). lia.
Qed.
Lemma studentsby_restrict__departure_update_c : forall arrivals earlier later,
  earlier <= later ->
  Forall (fun arrival => arrival <= earlier) (StudentsBy arrivals later) ->
  StudentsBy arrivals earlier = StudentsBy arrivals later.
Proof.
  intros arrivals. induction arrivals as [|a arrivals IH]; intros earlier later Horder Hbound.
  - reflexivity.
  - unfold StudentsBy in *. simpl in *.
    destruct (a <=? later) eqn:Hlater.
    + inversion Hbound; subst.
      assert (Hearly : (a <=? earlier) = true) by (apply Z.leb_le; assumption).
      rewrite Hearly. f_equal. apply IH; assumption.
    + assert (Hearly : (a <=? earlier) = false).
      { apply Z.leb_gt. apply Z.leb_gt in Hlater. lia. }
      rewrite Hearly. apply IH; assumption.
Qed.
Lemma studentsby_member__departure_update_c : forall arrivals time arrival,
  In arrival (StudentsBy arrivals time) -> In arrival arrivals /\ arrival <= time.
Proof.
  intros arrivals time arrival Hin. unfold StudentsBy in Hin.
  apply filter_In in Hin. destruct Hin as [Hin Htime].
  split; [exact Hin|apply Z.leb_le; exact Htime].
Qed.
Lemma last_Znth__departure_update_c : forall values : list Z,
  values <> nil -> Znth (Zlength values - 1) values 0 = last values 0.
Proof.
  intros values Hnonempty.
  assert (Hpositive : 0 < Zlength values).
  { destruct values; [contradiction|]. rewrite Zlength_cons. pose proof (Zlength_nonneg values). lia. }
  pose proof (prefix_last__departure_update_c values (Zlength values - 1) 0 ltac:(lia)) as Hlast.
  replace (Zlength values - 1 + 1) with (Zlength values) in Hlast by lia.
  assert (Hfull : sublist 0 (Zlength values) values = values).
  { unfold sublist. rewrite Zlength_correct, Nat2Z.id. simpl. apply firstn_all. }
  rewrite Hfull in Hlast. symmetry. exact Hlast.
Qed.
Lemma append_spacing__departure_update_c : forall prefix duration time,
  (forall trip, 0 <= trip < Zlength prefix - 1 ->
    Znth trip prefix 0 + duration <= Znth (trip + 1) prefix 0) ->
  (prefix = nil \/ last prefix 0 + duration <= time) ->
  forall trip, 0 <= trip < Zlength (prefix ++ [time]) - 1 ->
    Znth trip (prefix ++ [time]) 0 + duration <= Znth (trip + 1) (prefix ++ [time]) 0.
Proof.
  intros prefix duration time Hspacing Hgap trip Htrip.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Htrip.
  destruct (Z_lt_ge_dec trip (Zlength prefix - 1)) as [Hinterior|Hfinal].
  - rewrite !app_Znth1 by lia. apply Hspacing. lia.
  - assert (Heq : trip = Zlength prefix - 1) by lia. subst trip.
    assert (Hnonempty : prefix <> nil).
    { intros Hempty. subst prefix. rewrite Zlength_nil in Htrip. lia. }
    rewrite app_Znth1 by lia. rewrite app_Znth2 by lia.
    replace (Zlength prefix - 1 + 1 - Zlength prefix) with 0 by lia.
    change (Znth (Zlength prefix - 1) prefix 0 + duration <= time).
    rewrite last_Znth__departure_update_c by exact Hnonempty.
    destruct Hgap as [Hempty|Hgap]; [contradiction|exact Hgap].
Qed.
Lemma prefix_spacing__departure_update_c : forall prefix duration time,
  (forall trip, 0 <= trip < Zlength (prefix ++ [time]) - 1 ->
    Znth trip (prefix ++ [time]) 0 + duration <= Znth (trip + 1) (prefix ++ [time]) 0) ->
  forall trip, 0 <= trip < Zlength prefix - 1 ->
    Znth trip prefix 0 + duration <= Znth (trip + 1) prefix 0.
Proof.
  intros prefix duration time Hspacing trip Htrip.
  specialize (Hspacing trip ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)).
  rewrite !app_Znth1 in Hspacing by lia. exact Hspacing.
Qed.
Lemma final_spacing__departure_update_c : forall prefix duration time,
  prefix <> nil ->
  (forall trip, 0 <= trip < Zlength (prefix ++ [time]) - 1 ->
    Znth trip (prefix ++ [time]) 0 + duration <= Znth (trip + 1) (prefix ++ [time]) 0) ->
  last prefix 0 + duration <= time.
Proof.
  intros prefix duration time Hnonempty Hspacing.
  assert (Hpositive : 0 < Zlength prefix).
  { destruct prefix; [contradiction|]. rewrite Zlength_cons. pose proof (Zlength_nonneg prefix). lia. }
  specialize (Hspacing (Zlength prefix - 1)
    ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)).
  rewrite app_Znth1 in Hspacing by lia. rewrite app_Znth2 in Hspacing by lia.
  replace (Zlength prefix - 1 + 1 - Zlength prefix) with 0 in Hspacing by lia.
  change (Znth (Zlength prefix - 1) prefix 0 + duration <= time) in Hspacing.
  rewrite last_Znth__departure_update_c in Hspacing by exact Hnonempty. exact Hspacing.
Qed.
Lemma replace_final_schedule__departure_update_c : forall arrivals duration prefix time earlier boarded,
  ShuttleSchedule arrivals duration (prefix ++ [time]) boarded ->
  0 <= earlier -> earlier <= time ->
  Forall (fun arrival => arrival <= earlier) arrivals ->
  (prefix = nil \/ last prefix 0 + duration <= earlier) ->
  exists new_boarded,
    ShuttleSchedule arrivals duration (prefix ++ [earlier]) new_boarded /\
    TotalWaiting arrivals new_boarded <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals duration prefix time earlier boarded Hschedule Hearlier Horder Harrivals Hgap.
  pose proof Hschedule as Hparts. unfold ShuttleSchedule in Hparts.
  destruct Hparts as [Hnonnegative [Hspacing Hboarding]].
  apply Forall_app in Hnonnegative. destruct Hnonnegative as [Hprefix Htime].
  exists (map (fun departure => if departure =? time then earlier else departure) boarded).
  eapply schedule_reassign__departure_update_c; [exact Hschedule| | | |].
  - apply Forall_app. split; [exact Hprefix|constructor; [exact Hearlier|constructor]].
  - apply append_spacing__departure_update_c; [|exact Hgap].
    eapply prefix_spacing__departure_update_c. exact Hspacing.
  - intros arrival departure Hin [Harrival Hdeparture].
    destruct (Z.eqb_spec departure time) as [Heq|Hneq].
    + rewrite Forall_forall in Harrivals. split; [apply Harrivals; exact Hin|].
      apply in_or_app. right. simpl. auto.
    + split; [exact Harrival|]. apply in_app_or in Hdeparture.
      destruct Hdeparture as [Hdeparture|Hdeparture].
      * apply in_or_app. left. exact Hdeparture.
      * simpl in Hdeparture. destruct Hdeparture as [Heq|Hfalse]; [congruence|contradiction].
  - intros departure Hin. destruct (Z.eqb_spec departure time); subst; lia.
Qed.
Lemma delete_final_schedule__departure_update_c : forall arrivals duration prefix time boarded,
  1 <= duration -> prefix <> nil ->
  ShuttleSchedule arrivals duration (prefix ++ [time]) boarded ->
  Forall (fun arrival => arrival <= last prefix 0) arrivals ->
  exists new_boarded,
    ShuttleSchedule arrivals duration prefix new_boarded /\
    TotalWaiting arrivals new_boarded <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals duration prefix time boarded Hd Hnonempty Hschedule Harrivals.
  pose proof Hschedule as Hparts. unfold ShuttleSchedule in Hparts.
  destruct Hparts as [Hnonnegative [Hspacing Hboarding]].
  apply Forall_app in Hnonnegative. destruct Hnonnegative as [Hprefix Htime].
  pose proof (final_spacing__departure_update_c prefix duration time Hnonempty Hspacing) as Hgap.
  assert (Hlast : In (last prefix 0) prefix).
  { rewrite <- last_Znth__departure_update_c by exact Hnonempty.
    unfold Znth. apply nth_In. pose proof (Zlength_correct prefix) as Hprefix_length.
    assert (0 < Zlength prefix).
    { destruct prefix; [contradiction|]. rewrite Zlength_cons. pose proof (Zlength_nonneg prefix). lia. }
    lia. }
  exists (map (fun departure => if departure =? time then last prefix 0 else departure) boarded).
  eapply schedule_reassign__departure_update_c; [exact Hschedule|exact Hprefix| | |].
  - eapply prefix_spacing__departure_update_c. exact Hspacing.
  - intros arrival departure Hin [Harrival Hdeparture].
    destruct (Z.eqb_spec departure time) as [Heq|Hneq].
    + rewrite Forall_forall in Harrivals. split; [apply Harrivals; exact Hin|exact Hlast].
    + split; [exact Harrival|]. apply in_app_or in Hdeparture.
      destruct Hdeparture as [Hdeparture|Hdeparture]; [exact Hdeparture|].
      simpl in Hdeparture. destruct Hdeparture as [Heq|Hfalse]; [congruence|contradiction].
  - intros departure Hin. destruct (Z.eqb_spec departure time); subst; lia.
Qed.
Lemma normalize_nonempty_schedule__departure_update_c : forall departures,
  forall arrivals duration time boarded,
  1 <= duration -> Forall (fun arrival => 0 <= arrival) arrivals ->
  ShuttleSchedule (StudentsBy arrivals time) duration departures boarded ->
  departures <> nil -> last departures 0 = time -> StudentsBy arrivals time <> nil ->
  exists candidate normalized normalized_boarded,
    In candidate (DepartureCandidates arrivals duration) /\
    0 <= candidate <= time /\
    StudentsBy arrivals candidate = StudentsBy arrivals time /\
    ShuttleSchedule (StudentsBy arrivals candidate) duration normalized normalized_boarded /\
    normalized <> nil /\ last normalized 0 = candidate /\
    TotalWaiting (StudentsBy arrivals candidate) normalized_boarded <=
      TotalWaiting (StudentsBy arrivals time) boarded.
Proof.
  intros departures. induction departures as [|final prefix IH] using rev_ind;
    intros arrivals duration time boarded Hd Harrivals Hschedule Hnonempty Hlast Hserved.
  - contradiction.
  - rewrite last_last in Hlast. subst final.
    destruct (nonempty_maximum__departure_update_c _ Hserved) as [latest [Hlatest Hmaximum]].
    destruct (studentsby_member__departure_update_c _ _ _ Hlatest) as [Hglobal Hlatest_time].
    assert (Hlatest_nonnegative : 0 <= latest).
    { rewrite Forall_forall in Harrivals. apply Harrivals. exact Hglobal. }
    assert (Hlatest_bound : Forall (fun arrival => arrival <= latest) (StudentsBy arrivals time)).
    { rewrite Forall_forall. exact Hmaximum. }
    destruct (list_eq_dec Z.eq_dec prefix nil) as [Hempty|Hprefix].
    + subst prefix. simpl in Hschedule.
      destruct (replace_final_schedule__departure_update_c (StudentsBy arrivals time)
        duration nil time latest boarded Hschedule Hlatest_nonnegative Hlatest_time Hlatest_bound
        ltac:(left; reflexivity)) as [new_boarded [Hnew Hcost]].
      assert (Hrestrict : StudentsBy arrivals latest = StudentsBy arrivals time).
      { apply studentsby_restrict__departure_update_c; assumption. }
      exists latest, [latest], new_boarded.
      split.
      * unfold DepartureCandidates. apply in_flat_map. exists latest. split; [exact Hglobal|].
        apply In_Zrange. lia.
      * split; [lia|]. split; [exact Hrestrict|]. rewrite Hrestrict.
        split; [exact Hnew|]. split; [discriminate|]. split; [reflexivity|exact Hcost].
    + pose proof Hschedule as Hparts. unfold ShuttleSchedule in Hparts.
      destruct Hparts as [_ [Hspacing Hboarding]].
      pose proof (final_spacing__departure_update_c prefix duration time Hprefix Hspacing) as Hgap.
      destruct (Z_le_gt_dec latest (last prefix 0)) as [Hearly|Hnewarrival].
      * assert (Hserved_bound : Forall (fun arrival => arrival <= last prefix 0) (StudentsBy arrivals time)).
        { rewrite Forall_forall. intros arrival Hin. specialize (Hmaximum arrival Hin). lia. }
        destruct (delete_final_schedule__departure_update_c (StudentsBy arrivals time)
          duration prefix time boarded Hd Hprefix Hschedule Hserved_bound)
          as [new_boarded [Hnew Hcost]].
        assert (Hrestrict : StudentsBy arrivals (last prefix 0) = StudentsBy arrivals time).
        { apply studentsby_restrict__departure_update_c; [lia|exact Hserved_bound]. }
        rewrite <- Hrestrict in Hnew.
        assert (Hserved_previous : StudentsBy arrivals (last prefix 0) <> nil).
        { rewrite Hrestrict. exact Hserved. }
        destruct (IH arrivals duration (last prefix 0) new_boarded Hd Harrivals Hnew Hprefix
          eq_refl Hserved_previous) as [candidate [normalized [normalized_boarded
          [Hcandidate [Hcandidate_bound [Hstudents [Hnormalized [Hnormalized_nonempty
            [Hnormalized_last Hnormalized_cost]]]]]]]]].
        exists candidate, normalized, normalized_boarded.
        split; [exact Hcandidate|]. split; [lia|]. split; [rewrite Hstudents; exact Hrestrict|].
        split; [exact Hnormalized|]. split; [exact Hnormalized_nonempty|].
        split; [exact Hnormalized_last|]. rewrite Hrestrict in Hnormalized_cost. lia.
      * set (candidate := Z.max latest (last prefix 0 + duration)).
        assert (Hcandidate_bound : latest <= candidate /\ last prefix 0 + duration <= candidate /\ candidate <= time).
        { unfold candidate. split; [apply Z.le_max_l|]. split; [apply Z.le_max_r|]. apply Z.max_lub; assumption. }
        assert (Hcandidate : In candidate (DepartureCandidates arrivals duration)).
        { unfold DepartureCandidates. apply in_flat_map. exists latest. split; [exact Hglobal|].
          apply In_Zrange. unfold candidate.
          destruct (Z_le_gt_dec latest (last prefix 0 + duration)).
          - rewrite Z.max_r by lia. lia.
          - rewrite Z.max_l by lia. lia. }
        assert (Hserved_bound : Forall (fun arrival => arrival <= candidate) (StudentsBy arrivals time)).
        { rewrite Forall_forall. intros arrival Hin. specialize (Hmaximum arrival Hin). lia. }
        destruct (replace_final_schedule__departure_update_c (StudentsBy arrivals time)
          duration prefix time candidate boarded Hschedule ltac:(lia) ltac:(lia) Hserved_bound
          ltac:(right; lia)) as [new_boarded [Hnew Hcost]].
        assert (Hrestrict : StudentsBy arrivals candidate = StudentsBy arrivals time).
        { apply studentsby_restrict__departure_update_c; [lia|exact Hserved_bound]. }
        exists candidate, (prefix ++ [candidate]), new_boarded.
        split; [exact Hcandidate|]. split; [lia|]. split; [exact Hrestrict|]. rewrite Hrestrict.
        split; [exact Hnew|]. split.
        -- intros Hempty. assert (Hpositive : 0 < Zlength (prefix ++ [candidate])).
           { rewrite Zlength_app, Zlength_cons, Zlength_nil. pose proof (Zlength_nonneg prefix). lia. }
           rewrite Hempty, Zlength_nil in Hpositive. lia.
        -- split; [apply last_last|exact Hcost].
Qed.
Lemma split_final_boarding__departure_update_c : forall arrivals boarded prefix final previous,
  previous < final -> In previous prefix ->
  (forall departure, In departure prefix -> departure <= previous) ->
  Forall2 (fun arrival departure => arrival <= departure /\ In departure (prefix ++ [final]))
    arrivals boarded ->
  exists before_boarded,
    Forall2 (fun arrival departure => arrival <= departure /\ In departure prefix)
      (StudentsBy arrivals previous) before_boarded /\
    TotalWaiting (StudentsBy arrivals previous) before_boarded +
      sum (map (fun arrival => final - arrival)
        (filter (fun arrival => negb (arrival <=? previous)) arrivals)) <=
      TotalWaiting arrivals boarded.
Proof.
  intros arrivals boarded prefix final previous Htime Hprevious Hprefix Hboarding.
  induction Hboarding as [|arrival departure arrivals boarded Hlegal Hboarding IH].
  - exists nil. split; [constructor|]. unfold StudentsBy, TotalWaiting. simpl. lia.
  - destruct IH as [before_boarded [Hbefore Hcost]].
    destruct Hlegal as [Harrival Hdeparture].
    destruct (arrival <=? previous) eqn:Harrived.
    + pose proof (proj1 (Z.leb_le arrival previous) Harrived) as Harrived_bound.
      destruct (departure <=? previous) eqn:Hearly.
      * pose proof (proj1 (Z.leb_le departure previous) Hearly) as Hearly_bound.
        assert (Hin : In departure prefix).
        { apply in_app_or in Hdeparture. destruct Hdeparture as [Hin|Hin]; [exact Hin|].
          simpl in Hin. destruct Hin as [Heq|Hfalse]; [subst; lia|contradiction]. }
        exists (departure :: before_boarded). split.
        -- unfold StudentsBy. simpl. rewrite Harrived. constructor; [split; assumption|exact Hbefore].
        -- unfold StudentsBy. simpl. rewrite Harrived. simpl.
           unfold StudentsBy, TotalWaiting in *. simpl in *. lia.
      * pose proof (proj1 (Z.leb_gt departure previous) Hearly) as Hearly_bound.
        exists (previous :: before_boarded). split.
        -- unfold StudentsBy. simpl. rewrite Harrived. constructor; [split; assumption|exact Hbefore].
        -- unfold StudentsBy. simpl. rewrite Harrived. simpl.
           unfold StudentsBy, TotalWaiting in *. simpl in *. lia.
    + pose proof (proj1 (Z.leb_gt arrival previous) Harrived) as Harrived_bound.
      assert (Hfinal : departure = final).
      { apply in_app_or in Hdeparture. destruct Hdeparture as [Hin|Hin].
        - specialize (Hprefix departure Hin). lia.
        - simpl in Hin. destruct Hin as [Heq|Hfalse]; [congruence|contradiction]. }
      subst departure. exists before_boarded. split.
      * unfold StudentsBy. simpl. rewrite Harrived. exact Hbefore.
      * unfold StudentsBy. simpl. rewrite Harrived. simpl.
        unfold StudentsBy, TotalWaiting in *. simpl in *. lia.
Qed.
Lemma sum_waiting_constant__departure_update_c : forall arrivals final,
  sum (map (fun arrival => final - arrival) arrivals) = final * Zlength arrivals - sum arrivals.
Proof.
  intros arrivals final. induction arrivals; simpl.
  - rewrite Zlength_nil. lia.
  - rewrite Zlength_cons. lia.
Qed.
Lemma filter_partition_length__departure_update_c : forall arrivals previous,
  Zlength (StudentsBy arrivals previous) +
    Zlength (filter (fun arrival => negb (arrival <=? previous)) arrivals) = Zlength arrivals.
Proof.
  intros arrivals previous. unfold StudentsBy. induction arrivals; simpl.
  - rewrite Zlength_nil. lia.
  - destruct (a <=? previous); simpl; rewrite !Zlength_cons; lia.
Qed.
Lemma filter_partition_sum__departure_update_c : forall arrivals previous,
  sum (StudentsBy arrivals previous) +
    sum (filter (fun arrival => negb (arrival <=? previous)) arrivals) = sum arrivals.
Proof.
  intros arrivals previous. unfold StudentsBy. induction arrivals; simpl.
  - lia.
  - destruct (a <=? previous); simpl; lia.
Qed.
Lemma studentsby_empty_above__departure_update_c : forall arrivals time,
  Forall (fun arrival => time < arrival) arrivals -> StudentsBy arrivals time = nil.
Proof.
  intros arrivals time Hbound. unfold StudentsBy.
  induction Hbound as [|arrival arrivals Harrival Hrest IH]; simpl.
  - reflexivity.
  - assert (Hfalse : (arrival <=? time) = false) by (apply Z.leb_gt; lia).
    rewrite Hfalse. exact IH.
Qed.
Lemma studentsby_firstn__departure_update_c : forall arrivals time,
  increasing arrivals -> StudentsBy arrivals time = firstn (length (StudentsBy arrivals time)) arrivals.
Proof.
  intros arrivals. induction arrivals as [|a arrivals IH]; intros time Hinc.
  - reflexivity.
  - change (increasing_aux arrivals a) in Hinc.
    unfold StudentsBy. simpl. destruct (a <=? time) eqn:Harrived.
    + simpl. f_equal. change (StudentsBy arrivals time = firstn (length (StudentsBy arrivals time)) arrivals).
      apply IH. eapply increasing_aux_tail_increasing. exact Hinc.
    + assert (Hempty : StudentsBy arrivals time = nil).
      { apply studentsby_empty_above__departure_update_c. rewrite Forall_forall.
        intros arrival Hin. pose proof (increasing_aux_head_le_all_In _ _ _ Hinc Hin).
        apply Z.leb_gt in Harrived. lia. }
      unfold StudentsBy in Hempty. rewrite Hempty. reflexivity.
Qed.
Lemma prefixsum_studentsby__departure_update_c : forall arrivals sums n time,
  Zlength arrivals = n -> increasing arrivals -> ArrivalPrefixSums arrivals sums n ->
  Znth (Zlength (StudentsBy arrivals time)) sums 0 = sum (StudentsBy arrivals time).
Proof.
  intros arrivals sums n time Hlen Hinc Hprefix.
  pose proof (studentsby_length_le__departure_update_c arrivals time) as Hupper.
  pose proof (Zlength_nonneg (StudentsBy arrivals time)) as Hlower.
  unfold ArrivalPrefixSums in Hprefix. rewrite Hprefix by lia.
  rewrite <- students_prefix__departure_update_a by exact Hinc. reflexivity.
Qed.
Lemma forall2_length__departure_update_c : forall (A B : Type) (P : A -> B -> Prop) left right,
  Forall2 P left right -> length left = length right.
Proof. intros A B P left right H. induction H; simpl; congruence. Qed.
Lemma waiting_app__departure_update_c : forall left right boarded_left boarded_right,
  length left = length boarded_left ->
  TotalWaiting (left ++ right) (boarded_left ++ boarded_right) =
    TotalWaiting left boarded_left + TotalWaiting right boarded_right.
Proof.
  intros left right boarded_left boarded_right Hlength. unfold TotalWaiting.
  rewrite combine_app by exact Hlength. rewrite map_app, sum_app. reflexivity.
Qed.
Lemma append_final_schedule__departure_update_c : forall left right duration departures boarded final,
  ShuttleSchedule left duration departures boarded ->
  0 <= final -> Forall (fun arrival => arrival <= final) right ->
  (departures = nil \/ last departures 0 + duration <= final) ->
  ShuttleSchedule (left ++ right) duration (departures ++ [final])
    (boarded ++ map (fun _ => final) right) /\
  TotalWaiting (left ++ right) (boarded ++ map (fun _ => final) right) =
    TotalWaiting left boarded + final * Zlength right - sum right.
Proof.
  intros left right duration departures boarded final Hschedule Hfinal Hright Hgap.
  unfold ShuttleSchedule in Hschedule. destruct Hschedule as [Hnonnegative [Hspacing Hboarding]].
  split.
  - unfold ShuttleSchedule. split.
    + apply Forall_app. split; [exact Hnonnegative|constructor; [exact Hfinal|constructor]].
    + split; [apply append_spacing__departure_update_c; assumption|].
      apply Forall2_app.
      * clear Hright. induction Hboarding.
        -- constructor.
        -- constructor; [|exact IHHboarding]. destruct H as [Harrival Hin]. split; [exact Harrival|].
           apply in_or_app. left. exact Hin.
      * clear Hboarding. induction Hright; simpl.
        -- constructor.
        -- constructor; [|exact IHHright]. split; [assumption|]. apply in_or_app. right. simpl. auto.
  - rewrite waiting_app__departure_update_c by (eapply forall2_length__departure_update_c; exact Hboarding).
    rewrite single_waiting__departure_update_c. lia.
Qed.
Lemma eligible_cover__departure_update_c : forall arrivals duration events unique eligible cutoff candidate,
  0 <= eligible < unique -> unique <= Zlength events ->
  increasing (sublist 0 unique events) ->
  (forall value, In value (sublist 0 unique events) <-> In value (DepartureCandidates arrivals duration)) ->
  cutoff < Znth eligible events 0 ->
  In candidate (DepartureCandidates arrivals duration) -> candidate <= cutoff ->
  exists previous, 0 <= previous < eligible /\ Znth previous events 0 = candidate.
Proof.
  intros arrivals duration events unique eligible cutoff candidate Heligible Hlen Hinc Hmembers
    Hcutoff Hcandidate Hcandidate_bound.
  apply (proj2 (Hmembers candidate)) in Hcandidate.
  destruct (in_index__departure_update_c _ _ Hcandidate) as [previous [Hprevious Hvalue]].
  assert (Hprefixlen : Zlength (sublist 0 unique events) = unique).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hbefore : previous < eligible).
  { destruct (Z_lt_ge_dec previous eligible); [assumption|].
    pose proof (increasing_Znth_pair__departure_update_c _ eligible previous Hinc ltac:(lia)
      ltac:(lia)) as Horder.
    assert (Heligible_read : Znth eligible (sublist 0 unique events) 0 = Znth eligible events 0).
    { rewrite Znth_sublist0 by lia. reflexivity. }
    lia. }
  exists previous. split; [lia|]. rewrite Znth_sublist0 in Hvalue by lia. exact Hvalue.
Qed.
Lemma final_batch_waiting__departure_update_c : forall arrivals previous final,
  sum (map (fun arrival => final - arrival)
    (filter (fun arrival => negb (arrival <=? previous)) arrivals)) =
  final * (Zlength arrivals - Zlength (StudentsBy arrivals previous)) -
    (sum arrivals - sum (StudentsBy arrivals previous)).
Proof.
  intros arrivals previous final. rewrite sum_waiting_constant__departure_update_c.
  pose proof (filter_partition_length__departure_update_c arrivals previous).
  pose proof (filter_partition_sum__departure_update_c arrivals previous). nia.
Qed.
Lemma nonempty_rev__departure_update_c : forall values : list Z,
  values <> nil -> exists prefix final, values = prefix ++ [final].
Proof.
  intros values. induction values as [|final prefix IH] using rev_ind; intros Hnonempty.
  - contradiction.
  - exists prefix, final. reflexivity.
Qed.
Lemma minimum_lower__departure_update_c : forall (A : Type) (P : A -> Prop) (f : A -> Z) value a,
  min_value_of_subset Z.le P f value -> P a -> value <= f a.
Proof.
  intros A P f value a Hminimum Ha.
  unfold min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [best [[Hbest Hleast] Heq]]. rewrite <- Heq. apply Hleast. exact Ha.
Qed.
Lemma departure_lower__departure_update_c : forall arrivals duration time cost departures boarded,
  DepartureMinimum arrivals duration time cost ->
  ShuttleSchedule (StudentsBy arrivals time) duration departures boarded ->
  departures <> nil -> last departures 0 = time ->
  cost <= TotalWaiting (StudentsBy arrivals time) boarded.
Proof.
  intros arrivals duration time cost departures boarded Hminimum Hschedule Hnonempty Hlast.
  unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [best [[Hbest Hleast] Heq]]. rewrite <- Heq.
  apply (Hleast (departures, boarded)).
  split; [exact Hschedule|]. split; assumption.
Qed.
Lemma last_member__departure_update_c : forall values : list Z,
  values <> nil -> In (last values 0) values.
Proof.
  intros values Hnonempty. rewrite <- last_Znth__departure_update_c by exact Hnonempty.
  unfold Znth. apply nth_In. pose proof (Zlength_correct values) as Hlength.
  assert (Hpositive : 0 < Zlength values).
  { destruct values; [contradiction|]. rewrite Zlength_cons. pose proof (Zlength_nonneg values). lia. }
  lia.
Qed.
Lemma singleton_boarding__departure_update_c : forall arrivals boarded final,
  Forall2 (fun arrival departure => arrival <= departure /\ In departure [final]) arrivals boarded ->
  boarded = map (fun _ => final) arrivals.
Proof.
  intros arrivals boarded final Hboarding. induction Hboarding; simpl.
  - reflexivity.
  - destruct H as [Harrival Hin]. simpl in Hin.
    destruct Hin as [Heq|Hfalse]; [|contradiction]. subst y. f_equal. exact IHHboarding.
Qed.
Lemma fixed_departure_lower__departure_update_c : forall arrivals duration events costs eligible final value,
  1 <= duration -> Forall (fun arrival => 0 <= arrival) arrivals ->
  (forall previous, 0 <= previous < eligible -> Znth previous events 0 <= final - duration) ->
  (forall candidate, In candidate (DepartureCandidates arrivals duration) -> candidate <= final - duration ->
    exists previous, 0 <= previous < eligible /\ Znth previous events 0 = candidate) ->
  (forall previous, 0 <= previous < eligible ->
    DepartureMinimum arrivals duration (Znth previous events 0) (Znth previous costs 0)) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + sum (StudentsBy arrivals (Znth previous events 0)) -
        Zlength (StudentsBy arrivals (Znth previous events 0)) * final) value ->
  forall departures boarded,
    ShuttleSchedule arrivals duration departures boarded ->
    departures <> nil -> last departures 0 = final ->
    final * Zlength arrivals - sum arrivals + value <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals duration events costs eligible final value Hd Hnonnegative Hqualify Hcover Htable Hminimum
    departures boarded Hschedule Hnonempty Hlast.
  assert (Hsentinel : value <= 0).
  { pose proof (minimum_lower__departure_update_c Z _ _ value (-1) Hminimum
      (or_introl eq_refl)) as Hzero. exact Hzero. }
  destruct (nonempty_rev__departure_update_c _ Hnonempty) as [prefix [last_time Heq]].
  subst departures. rewrite last_last in Hlast. subst last_time.
  pose proof Hschedule as Hparts. unfold ShuttleSchedule in Hparts.
  destruct Hparts as [Hdepartures [Hspacing Hboarding]].
  destruct (list_eq_dec Z.eq_dec prefix nil) as [Hempty|Hprefix].
  - subst prefix. simpl in Hboarding.
    pose proof (singleton_boarding__departure_update_c _ _ _ Hboarding) as Heq.
    rewrite Heq, single_waiting__departure_update_c. lia.
  - pose proof (final_spacing__departure_update_c prefix duration final Hprefix Hspacing) as Hgap.
    pose proof (prefix_spacing__departure_update_c prefix duration final Hspacing) as Hprefix_spacing.
    pose proof (departures_last_max__departure_update_c prefix duration Hd Hprefix_spacing) as Hprefix_max.
    destruct (split_final_boarding__departure_update_c arrivals boarded prefix final (last prefix 0)
      ltac:(lia) (last_member__departure_update_c _ Hprefix) Hprefix_max Hboarding)
      as [before_boarded [Hbefore Hcost]].
    rewrite final_batch_waiting__departure_update_c in Hcost.
    destruct (list_eq_dec Z.eq_dec (StudentsBy arrivals (last prefix 0)) nil) as [Hempty|Hserved].
    + rewrite Hempty in Hcost.
      change (0 + (final * (Zlength arrivals - 0) - (sum arrivals - 0)) <=
        TotalWaiting arrivals boarded) in Hcost. lia.
    + apply Forall_app in Hdepartures. destruct Hdepartures as [Hprefix_nonnegative Hfinal_nonnegative].
      assert (Hbefore_schedule : ShuttleSchedule (StudentsBy arrivals (last prefix 0)) duration prefix before_boarded).
      { unfold ShuttleSchedule. split; [exact Hprefix_nonnegative|]. split; assumption. }
      destruct (normalize_nonempty_schedule__departure_update_c prefix arrivals duration (last prefix 0)
        before_boarded Hd Hnonnegative Hbefore_schedule Hprefix eq_refl Hserved)
        as [candidate [normalized [normalized_boarded [Hcandidate [Hcandidate_bound [Hstudents
          [Hnormalized [Hnormalized_nonempty [Hnormalized_last Hnormalized_cost]]]]]]]]].
      destruct (Hcover candidate Hcandidate ltac:(lia)) as [previous [Hprevious Hread]].
      pose proof (Htable previous Hprevious) as Hprevious_minimum. rewrite Hread in Hprevious_minimum.
      pose proof (departure_lower__departure_update_c _ _ _ _ _ _ Hprevious_minimum Hnormalized
        Hnormalized_nonempty Hnormalized_last) as Hprevious_lower.
      pose proof (minimum_lower__departure_update_c _ _ _ _ previous Hminimum (or_intror Hprevious)) as Hcoefficient.
      change (value <= (if previous =? -1 then 0 else Znth previous costs 0 +
        sum (StudentsBy arrivals (Znth previous events 0)) -
        Zlength (StudentsBy arrivals (Znth previous events 0)) * final)) in Hcoefficient.
      assert (Hnot_sentinel : (previous =? -1) = false) by (apply Z.eqb_neq; lia).
      rewrite Hnot_sentinel, Hread in Hcoefficient.
      rewrite Hstudents in Hcoefficient, Hprevious_lower, Hnormalized_cost. nia.
Qed.
Lemma fixed_departure_attained__departure_update_c : forall arrivals duration events costs eligible final value,
  increasing arrivals -> 0 <= final -> Forall (fun arrival => arrival <= final) arrivals ->
  (forall previous, 0 <= previous < eligible -> Znth previous events 0 <= final - duration) ->
  (forall previous, 0 <= previous < eligible ->
    DepartureMinimum arrivals duration (Znth previous events 0) (Znth previous costs 0)) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + sum (StudentsBy arrivals (Znth previous events 0)) -
        Zlength (StudentsBy arrivals (Znth previous events 0)) * final) value ->
  exists departures boarded,
    ShuttleSchedule arrivals duration departures boarded /\ departures <> nil /\
    last departures 0 = final /\
    TotalWaiting arrivals boarded = final * Zlength arrivals - sum arrivals + value.
Proof.
  intros arrivals duration events costs eligible final value Hinc Hfinal Harrived Hqualify Htable Hminimum.
  unfold min_value_of_subset, min_object_of_subset in Hminimum.
  destruct Hminimum as [previous [[Hprevious Hleast] Hvalue]].
  destruct Hprevious as [Hsentinel|Hprevious].
  - subst previous. change (0 = value) in Hvalue.
    exists [final], (map (fun _ => final) arrivals).
    split; [apply single_schedule__departure_update_c; assumption|].
    split; [discriminate|]. split; [reflexivity|]. rewrite single_waiting__departure_update_c. lia.
  - change ((if previous =? -1 then 0 else Znth previous costs 0 +
      sum (StudentsBy arrivals (Znth previous events 0)) -
      Zlength (StudentsBy arrivals (Znth previous events 0)) * final) = value) in Hvalue.
    assert (Hnot_sentinel : (previous =? -1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hnot_sentinel in Hvalue.
    pose proof (Htable previous Hprevious) as Hprevious_minimum.
    unfold DepartureMinimum, min_value_of_subset, min_object_of_subset in Hprevious_minimum.
    destruct Hprevious_minimum as [[departures boarded] [[Hlegal Hprevious_least] Hwaiting]].
    simpl in Hlegal, Hwaiting. destruct Hlegal as [Hschedule [Hnonempty Hlast]].
    change (last departures 0 = Znth previous events 0) in Hlast.
    change (TotalWaiting (StudentsBy arrivals (Znth previous events 0)) boarded = Znth previous costs 0) in Hwaiting.
    set (right := skipn (length (StudentsBy arrivals (Znth previous events 0))) arrivals).
    assert (Hsplit : arrivals = StudentsBy arrivals (Znth previous events 0) ++ right).
    { pose proof (firstn_skipn (length (StudentsBy arrivals (Znth previous events 0))) arrivals) as Hfirstn.
      rewrite <- (studentsby_firstn__departure_update_c arrivals (Znth previous events 0) Hinc) in Hfirstn.
      symmetry. exact Hfirstn. }
    assert (Hright : Forall (fun arrival => arrival <= final) right).
    { rewrite Hsplit in Harrived. apply Forall_app in Harrived. tauto. }
    pose proof (Hqualify previous Hprevious) as Htime.
    destruct (append_final_schedule__departure_update_c (StudentsBy arrivals (Znth previous events 0))
      right duration departures boarded final Hschedule Hfinal Hright ltac:(right; rewrite Hlast; lia))
      as [Hnew Hcost].
    rewrite <- Hsplit in Hnew, Hcost.
    pose proof (f_equal (@Zlength Z) Hsplit) as Hlength. rewrite Zlength_app in Hlength.
    pose proof (f_equal sum Hsplit) as Hsum. rewrite sum_app in Hsum.
    exists (departures ++ [final]), (boarded ++ map (fun _ => final) right).
    split; [exact Hnew|]. split.
    + intros Hempty. apply (f_equal (@length Z)) in Hempty. rewrite length_app in Hempty. simpl in Hempty. lia.
    + split; [apply last_last|]. nia.
Qed.
Lemma studentsby_all__departure_update_c : forall arrivals final,
  Forall (fun arrival => arrival <= final) arrivals -> StudentsBy arrivals final = arrivals.
Proof.
  intros arrivals final Harrived. unfold StudentsBy.
  induction Harrived as [|arrival arrivals Harrival Hrest IH]; simpl.
  - reflexivity.
  - assert (Htrue : (arrival <=? final) = true) by (apply Z.leb_le; assumption).
    rewrite Htrue, IH. reflexivity.
Qed.
Lemma fixed_departure_candidate_recurrence__departure_update_c : forall arrivals duration events costs eligible final value,
  1 <= duration -> increasing arrivals -> 0 <= final ->
  Forall (fun arrival => 0 <= arrival) arrivals ->
  Forall (fun arrival => arrival <= final) arrivals ->
  (forall previous, 0 <= previous < eligible -> Znth previous events 0 <= final - duration) ->
  (forall candidate, In candidate (DepartureCandidates arrivals duration) -> candidate <= final - duration ->
    exists previous, 0 <= previous < eligible /\ Znth previous events 0 = candidate) ->
  (forall previous, 0 <= previous < eligible ->
    DepartureMinimum arrivals duration (Znth previous events 0) (Znth previous costs 0)) ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + sum (StudentsBy arrivals (Znth previous events 0)) -
        Zlength (StudentsBy arrivals (Znth previous events 0)) * final) value ->
  DepartureMinimum arrivals duration final (final * Zlength arrivals - sum arrivals + value).
Proof.
  intros arrivals duration events costs eligible final value Hd Hinc Hfinal Hnonnegative Harrived Hqualify Hcover Htable Hminimum.
  destruct (fixed_departure_attained__departure_update_c arrivals duration events costs eligible final value
    Hinc Hfinal Harrived Hqualify Htable Hminimum) as [departures [boarded [Hschedule [Hnonempty [Hlast Hwaiting]]]]].
  unfold DepartureMinimum. rewrite (studentsby_all__departure_update_c _ _ Harrived).
  unfold min_value_of_subset, min_object_of_subset.
  exists (departures, boarded). split; [split|exact Hwaiting].
  - split; [exact Hschedule|]. split; assumption.
  - intros [other_departures other_boarded] Hother. simpl in *.
    destruct Hother as [Hother_schedule [Hother_nonempty Hother_last]].
    rewrite Hwaiting.
    exact (fixed_departure_lower__departure_update_c arrivals duration events costs eligible final value
      Hd Hnonnegative Hqualify Hcover Htable Hminimum other_departures other_boarded
      Hother_schedule Hother_nonempty Hother_last).
Qed.
Lemma semantic_coefficient_minimum__departure_update_c : forall arrivals duration events costs boarded sums
  n i eligible final value,
  Zlength arrivals = n -> increasing arrivals -> ArrivalPrefixSums arrivals sums n ->
  DepartureTable arrivals duration events costs boarded i -> eligible <= i ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 - Znth previous boarded 0 * final) value ->
  min_value_of_subset Z.le
    (fun previous => previous = -1 \/ 0 <= previous < eligible)
    (fun previous => if previous =? -1 then 0 else
      Znth previous costs 0 + sum (StudentsBy arrivals (Znth previous events 0)) -
        Zlength (StudentsBy arrivals (Znth previous events 0)) * final) value.
Proof.
  intros arrivals duration events costs boarded sums n i eligible final value Hlen Hinc Hprefix Htable Heligible Hminimum.
  assert (Heq : forall previous, previous = -1 \/ 0 <= previous < eligible ->
    (if previous =? -1 then 0 else
      Znth previous costs 0 + Znth (Znth previous boarded 0) sums 0 - Znth previous boarded 0 * final) =
    (if previous =? -1 then 0 else
      Znth previous costs 0 + sum (StudentsBy arrivals (Znth previous events 0)) -
        Zlength (StudentsBy arrivals (Znth previous events 0)) * final)).
  { intros previous Hprevious. destruct (Z.eqb_spec previous (-1)) as [Hsentinel|Hnot_sentinel]; [reflexivity|].
    destruct Hprevious as [Hsentinel|Hprevious]; [contradiction|].
    unfold DepartureTable in Htable. destruct (Htable previous ltac:(lia)) as [Hboarded Hrest].
    rewrite Hboarded, (prefixsum_studentsby__departure_update_c arrivals sums n (Znth previous events 0) Hlen Hinc Hprefix).
    reflexivity. }
  apply (proj1 (min_domain_ext__departure_update_c Z _ _ _ value Heq)). exact Hminimum.
Qed.
Lemma indexed_nonnegative__departure_update_c : forall arrivals n,
  Zlength arrivals = n ->
  (forall index, 0 <= index < n -> 0 <= Znth index arrivals 0 /\ Znth index arrivals 0 <= 4000000) ->
  Forall (fun arrival => 0 <= arrival) arrivals.
Proof.
  intros arrivals n Hlen Hbound. rewrite Forall_forall. intros arrival Hin.
  destruct (in_index__departure_update_c _ _ Hin) as [index [Hindex Heq]].
  specialize (Hbound index ltac:(lia)). lia.
Qed.
Lemma new_departure_from_hull__departure_update_c : forall arrivals duration events costs boarded sums slopes intercepts
  n i unique eligible head tail final value,
  Zlength arrivals = n -> Zlength slopes = tail ->
  1 <= duration -> 0 <= final -> increasing arrivals ->
  Forall (fun arrival => 0 <= arrival) arrivals ->
  Zlength (StudentsBy arrivals final) = n ->
  0 <= eligible < unique -> unique <= Zlength events -> eligible <= i ->
  0 <= head < tail ->
  increasing (sublist 0 unique events) ->
  (forall candidate, In candidate (sublist 0 unique events) <->
    In candidate (DepartureCandidates arrivals duration)) ->
  (forall previous, 0 <= previous < eligible -> Znth previous events 0 <= final - duration) ->
  final - duration < Znth eligible events 0 ->
  ArrivalPrefixSums arrivals sums n -> DepartureTable arrivals duration events costs boarded i ->
  HullEnvelope costs boarded sums slopes intercepts nil nil eligible head tail final ->
  value = Znth head slopes 0 * final + Znth head intercepts 0 ->
  (tail - head < 2 \/ Znth head slopes 0 * final + Znth head intercepts 0 <=
    Znth (head + 1) slopes 0 * final + Znth (head + 1) intercepts 0) ->
  DepartureMinimum arrivals duration final (final * n - Znth n sums 0 + value).
Proof.
  intros arrivals duration events costs boarded sums slopes intercepts n i unique eligible head tail final value
    Hlen Hslopes Hd Hfinal Hinc Hnonnegative Hcount Heligible Hevents Hei Hhead Hinc_events Hmembers
    Hqualify Hcutoff Hprefix Htable Henv Hvalue Hhead_minimum.
  assert (Hfull : StudentsBy arrivals final = arrivals).
  { apply studentsby_full__departure_update_c. lia. }
  assert (Harrived : Forall (fun arrival => arrival <= final) arrivals).
  { rewrite <- Hfull. apply studentsby_bounded__departure_update_c. }
  pose proof (hull_query_minimum__departure_update_c costs boarded sums slopes intercepts eligible head tail final
    Hhead ltac:(lia) Henv Hhead_minimum) as Hraw_minimum.
  rewrite <- Hvalue in Hraw_minimum.
  pose proof (semantic_coefficient_minimum__departure_update_c arrivals duration events costs boarded sums n i eligible
    final value Hlen Hinc Hprefix Htable Hei Hraw_minimum) as Hsemantic_minimum.
  assert (Hcover : forall candidate, In candidate (DepartureCandidates arrivals duration) -> candidate <= final - duration ->
    exists previous, 0 <= previous < eligible /\ Znth previous events 0 = candidate).
  { intros candidate Hcandidate Hcandidate_bound.
    exact (eligible_cover__departure_update_c arrivals duration events unique eligible (final - duration) candidate
      Heligible Hevents Hinc_events Hmembers Hcutoff Hcandidate Hcandidate_bound). }
  assert (Hminima : forall previous, 0 <= previous < eligible ->
    DepartureMinimum arrivals duration (Znth previous events 0) (Znth previous costs 0)).
  { intros previous Hprevious. unfold DepartureTable in Htable.
    destruct (Htable previous ltac:(lia)) as [_ [_ [_ Hminimum]]]. exact Hminimum. }
  pose proof (fixed_departure_candidate_recurrence__departure_update_c arrivals duration events costs eligible final value
    Hd Hinc Hfinal Hnonnegative Harrived Hqualify Hcover Hminima Hsemantic_minimum) as Hnew.
  pose proof (prefixsum_studentsby__departure_update_c arrivals sums n final Hlen Hinc Hprefix) as Hsum.
  rewrite Hfull, Hlen in Hsum. rewrite Hlen, <- Hsum in Hnew. exact Hnew.
Qed.
Lemma departure_numeric_bounds__departure_update_c : forall arrivals duration final cost n,
  Zlength arrivals = n -> 1 <= n <= 500 -> 0 <= final <= 4000099 ->
  Forall (fun arrival => 0 <= arrival) arrivals -> Zlength (StudentsBy arrivals final) = n ->
  DepartureMinimum arrivals duration final cost -> 0 <= cost <= 2000049500.
Proof.
  intros arrivals duration final cost n Hlen Hn Hfinal Hnonnegative Hcount Hminimum.
  pose proof (departure_nonnegative__departure_update_c _ _ _ _ Hminimum) as Hlower.
  pose proof (departure_single_upper__departure_update_c arrivals duration final cost ltac:(lia) Hminimum) as Hupper.
  assert (Hfull : StudentsBy arrivals final = arrivals).
  { apply studentsby_full__departure_update_c. lia. }
  rewrite Hfull, Hlen in Hupper.
  pose proof (firstn_sum_nonnegative__departure_update_c arrivals (length arrivals) Hnonnegative) as Hsum.
  rewrite firstn_all in Hsum.
  assert (Hproduct : final * n <= 4000099 * 500) by nia. lia.
Qed.
Lemma waiting_cons__schedule_final : forall a b aa bb,
  TotalWaiting (a :: aa) (b :: bb) = b - a + TotalWaiting aa bb.
Proof. intros. unfold TotalWaiting. cbn [combine List.map ListLib.sum fold_right]. reflexivity. Qed.
Lemma boarding_permutation__schedule_final : forall arrivals ordered,
  Permutation arrivals ordered -> forall departures boarded,
  Forall2 (fun arrival departure => arrival <= departure /\ In departure departures)
    arrivals boarded ->
  exists boarded',
    Forall2 (fun arrival departure => arrival <= departure /\ In departure departures)
      ordered boarded' /\ TotalWaiting arrivals boarded = TotalWaiting ordered boarded'.
Proof.
  intros arrivals ordered HP.
  induction HP as [|x aa aa' HP IH|x y aa|aa middle zz HP1 IH1 HP2 IH2];
    intros departures boarded HB.
  - inversion HB; subst. exists nil. split; [constructor | reflexivity].
  - inversion HB as [|a b ax bt HAB HT]; subst.
    destruct (IH departures bt HT) as [bs' [HR HE]].
    exists (b :: bs'). split.
    + constructor; assumption.
    + rewrite !waiting_cons__schedule_final. now rewrite HE.
  - inversion HB as [|a b ax bt HAB HT]; subst.
    inversion HT as [|a c ax bs HAC HS]; subst.
    exists (c :: b :: bs). split.
    + constructor; [exact HAC | constructor; assumption].
    + rewrite !waiting_cons__schedule_final. lia.
  - destruct (IH1 departures boarded HB) as [bs [HR HE]].
    destruct (IH2 departures bs HR) as [bs' [HR' HE']].
    exists bs'. split; [exact HR' | congruence].
Qed.
Lemma schedule_permutation__schedule_final : forall arrivals ordered duration departures boarded,
  Permutation arrivals ordered -> ShuttleSchedule arrivals duration departures boarded ->
  exists boarded', ShuttleSchedule ordered duration departures boarded' /\
    TotalWaiting arrivals boarded = TotalWaiting ordered boarded'.
Proof.
  intros arrivals ordered duration departures boarded HP [HN [HS HB]].
  destruct (boarding_permutation__schedule_final arrivals ordered HP departures boarded HB)
    as [boarded' [HB' HE]].
  exists boarded'. split; [split; [exact HN | split; assumption] | exact HE].
Qed.
Lemma minimum_waiting_permutation__schedule_final : forall arrivals ordered duration answer,
  Permutation arrivals ordered -> MinimumWaiting ordered duration answer ->
  MinimumWaiting arrivals duration answer.
Proof.
  intros arrivals ordered duration answer HP.
  unfold MinimumWaiting, min_value_of_subset, min_object_of_subset.
  intros [[departures boarded] [[HS Hmin] HE]]. cbn [fst snd] in HS, Hmin, HE.
  destruct (schedule_permutation__schedule_final ordered arrivals duration departures boarded
    (Permutation_sym HP) HS) as [boarded' [HS' HE']].
  exists (departures, boarded'). cbn [fst snd]. split.
  - split; [exact HS' |]. intros [dd bb] HH. cbn [fst snd] in HH |- *.
    destruct (schedule_permutation__schedule_final arrivals ordered duration dd bb HP HH)
      as [bb' [HH' HC]].
    specialize (Hmin (dd, bb') HH'). cbn [fst snd] in Hmin. lia.
  - lia.
Qed.
Lemma arrival_maximum__schedule_final : forall arrivals bound,
  arrivals <> nil -> Forall (fun a => 0 <= a <= bound) arrivals ->
  exists maximum, In maximum arrivals /\ 0 <= maximum <= bound /\
    Forall (fun a => a <= maximum) arrivals.
Proof.
  induction arrivals as [|a aa IH]; intros bound Hne HB; [contradiction |].
  inversion HB as [|? ? HA HT]; subst.
  destruct aa as [|h tl].
  - exists a. split; [left; reflexivity |]. split; [exact HA |].
    constructor; [lia | constructor].
  - destruct (IH bound ltac:(discriminate) HT) as [m [HM [HBM HU]]].
    destruct (Z_le_dec a m).
    + exists m. split; [right; exact HM |]. split; [exact HBM |].
      constructor; assumption.
    + exists a. split; [left; reflexivity |]. split; [exact HA |].
      constructor; [lia |]. rewrite Forall_forall in HU |- *. intros x HX. specialize (HU x HX). lia.
Qed.
Lemma singleton_boarding__schedule_final : forall arrivals maximum,
  Forall (fun a => a <= maximum) arrivals ->
  Forall2 (fun arrival departure => arrival <= departure /\ In departure [maximum])
    arrivals (repeat maximum (length arrivals)).
Proof.
  intros arrivals maximum H. induction H; cbn [length repeat].
  - constructor.
  - constructor; [split; [assumption | left; reflexivity] | assumption].
Qed.
Lemma singleton_waiting_bound__schedule_final : forall arrivals maximum bound,
  Forall (fun a => 0 <= a <= maximum) arrivals -> maximum <= bound ->
  0 <= TotalWaiting arrivals (repeat maximum (length arrivals)) <=
    Zlength arrivals * bound.
Proof.
  intros arrivals maximum bound H HM. induction H.
  - cbn [length repeat TotalWaiting combine List.map ListLib.sum fold_right].
    rewrite Zlength_nil. lia.
  - cbn [length repeat]. rewrite waiting_cons__schedule_final, Zlength_cons. nia.
Qed.
Lemma singleton_candidate__schedule_final : forall arrivals duration maximum,
  1 <= duration -> 0 <= maximum -> In maximum arrivals ->
  Forall (fun a => a <= maximum) arrivals ->
  ShuttleSchedule arrivals duration [maximum] (repeat maximum (length arrivals)) /\
  In maximum (DepartureCandidates arrivals duration).
Proof.
  intros arrivals duration maximum HD HM HI HU. split.
  - split; [constructor; [exact HM | constructor] |]. split.
    + intros trip HT. rewrite Zlength_cons, Zlength_nil in HT. lia.
    + apply singleton_boarding__schedule_final. exact HU.
  - unfold DepartureCandidates. apply in_flat_map. exists maximum. split; [exact HI |].
    apply In_Zrange. lia.
Qed.
Lemma completed_attainment__schedule_final : forall arrivals duration events upto answer,
  1 <= duration -> 1 <= Zlength arrivals <= 500 ->
  Forall (fun a => 0 <= a <= 4000000) arrivals ->
  (forall candidate, In candidate (DepartureCandidates arrivals duration) ->
    In candidate (sublist 0 upto events)) ->
  BestCompletedDeparture arrivals duration events upto answer ->
  exists departures boarded, ShuttleSchedule arrivals duration departures boarded /\
    departures <> nil /\ In (last departures 0) (sublist 0 upto events) /\
    TotalWaiting arrivals boarded = answer.
Proof.
  intros arrivals duration events upto answer HD Hlen HB HC Hbest.
  assert (Hne : arrivals <> nil).
  { intros E. rewrite E, Zlength_nil in Hlen. lia. }
  destruct (arrival_maximum__schedule_final arrivals 4000000 Hne HB)
    as [maximum [HI [HM HU]]].
  destruct (singleton_candidate__schedule_final arrivals duration maximum HD
    (proj1 HM) HI HU) as [HS Hcand].
  assert (Hnonneg : Forall (fun a => 0 <= a <= maximum) arrivals).
  { rewrite Forall_forall in HB, HU. apply Forall_forall. intros a HA.
    split; [exact (proj1 (HB a HA)) | exact (HU a HA)]. }
  pose proof (singleton_waiting_bound__schedule_final arrivals maximum 4000000
    Hnonneg (proj2 HM)) as Hcost.
  unfold BestCompletedDeparture, min_value_of_subset, min_object_of_subset in Hbest.
  destruct Hbest as [v [[Hv Hmin] HE]].
  specialize (Hmin (TotalWaiting arrivals (repeat maximum (length arrivals)))).
  assert (Hfeasible :
    TotalWaiting arrivals (repeat maximum (length arrivals)) = 2000000000000000000 \/
    exists departures boarded,
      ShuttleSchedule arrivals duration departures boarded /\ departures <> nil /\
      In (last departures 0) (sublist 0 upto events) /\
      TotalWaiting arrivals (repeat maximum (length arrivals)) = TotalWaiting arrivals boarded).
  { right. exists [maximum], (repeat maximum (length arrivals)). split; [exact HS |].
    split; [discriminate |]. split; [cbn [last]; apply HC; exact Hcand | reflexivity]. }
  specialize (Hmin Hfeasible).
  destruct Hv as [Hsent | [departures [boarded [HS' [HN [HEnd Hval]]]]]].
  - nia.
  - exists departures, boarded. split; [exact HS' |]. split; [exact HN |].
    split; [exact HEnd | congruence].
Qed.
Lemma cap_boarding_waiting__schedule_final : forall arrivals boarded cap,
  Forall2 (fun a b => a <= b) arrivals boarded ->
  Forall (fun a => a <= cap) arrivals ->
  Forall2 (fun a b => a <= b) arrivals (List.map (fun b => Z.min b cap) boarded) /\
  TotalWaiting arrivals (List.map (fun b => Z.min b cap) boarded) <=
    TotalWaiting arrivals boarded.
Proof.
  intros arrivals boarded cap HB. induction HB; intros HC.
  - split; [constructor | cbn [List.map TotalWaiting combine ListLib.sum fold_right]; lia].
  - inversion HC as [|? ? HXC HTC]; subst.
    destruct (IHHB HTC) as [HR HW]. cbn [List.map]. split.
    + constructor; [apply Z.min_glb; assumption | exact HR].
    + rewrite !waiting_cons__schedule_final. pose proof (Z.le_min_l y cap). lia.
Qed.
Lemma indexed_spacing_strong__schedule_final : forall duration departures,
  0 <= duration ->
  (forall trip, 0 <= trip < Zlength departures - 1 ->
    Znth trip departures 0 + duration <= Znth (trip + 1) departures 0) ->
  StronglySorted (fun a b => a + duration <= b) departures.
Proof.
  intros duration departures HD. induction departures as [|a tail IH]; intros HS.
  - constructor.
  - assert (HT : forall trip, 0 <= trip < Zlength tail - 1 ->
      Znth trip tail 0 + duration <= Znth (trip + 1) tail 0).
    { intros trip Htrip. specialize (HS (trip + 1)).
      rewrite Zlength_cons in HS.
      specialize (HS ltac:(lia)). rewrite !Znth_cons in HS by lia.
      replace (trip + 1 - 1) with trip in HS by lia.
      replace (trip + 1 + 1 - 1) with (trip + 1) in HS by lia. exact HS. }
    pose proof (IH HT) as Hsorted. constructor; [exact Hsorted |].
    destruct tail as [|b tl]; [constructor |].
    assert (HAB : a + duration <= b).
    { specialize (HS 0). rewrite !Zlength_cons in HS.
      pose proof (Zlength_nonneg tl). specialize (HS ltac:(lia)).
      rewrite Znth0_cons in HS. replace (0 + 1) with 1 in HS by lia.
      rewrite Znth_cons in HS by lia. rewrite Znth0_cons in HS. exact HS. }
    inversion Hsorted as [|? ? HST HBT]; subst. constructor; [exact HAB |].
    rewrite Forall_forall in HBT |- *. intros x HX. specialize (HBT x HX). lia.
Qed.
Lemma strong_indexed_spacing__schedule_final : forall duration departures,
  StronglySorted (fun a b => a + duration <= b) departures ->
  forall trip, 0 <= trip < Zlength departures - 1 ->
    Znth trip departures 0 + duration <= Znth (trip + 1) departures 0.
Proof.
  intros duration departures HS. induction HS as [|a tail HS IH HF]; intros trip HT.
  - rewrite Zlength_nil in HT. lia.
  - rewrite Zlength_cons in HT. destruct (Z.eq_dec trip 0) as [E|E].
    + subst trip. destruct tail as [|b tl].
      * rewrite Zlength_nil in HT. lia.
      * rewrite Znth0_cons. replace (0 + 1) with 1 by lia.
        rewrite Znth_cons by lia. rewrite Znth0_cons.
        inversion HF; assumption.
    + rewrite !Znth_cons by lia.
      replace (trip + 1 - 1) with (trip - 1 + 1) by lia.
      apply IH. lia.
Qed.
Lemma capped_departures__schedule_final : forall departures duration maximum floor,
  1 <= duration -> 0 <= maximum -> 0 <= floor -> floor < maximum + duration ->
  StronglySorted (fun a b => a + duration <= b) departures ->
  Forall (fun b => floor <= b) departures -> departures <> nil ->
  maximum <= last departures 0 ->
  exists departures' endpoint,
    StronglySorted (fun a b => a + duration <= b) departures' /\
    Forall (fun b => floor <= b) departures' /\ departures' <> nil /\
    last departures' 0 = endpoint /\ maximum <= endpoint < maximum + duration /\
    (forall b, In b departures -> In (Z.min b endpoint) departures').
Proof.
  intros departures duration maximum floor HD HM HL HLM HS.
  revert maximum floor HM HL HLM.
  induction HS as [|a tail HS IH HF];
    intros maximum floor HM HL HLM Hlower Hne Hend.
  - contradiction.
  - inversion Hlower as [|? ? HLA HLT]; subst.
    destruct (Z_le_dec maximum a) as [HMA|HMA].
    + exists [Z.max maximum floor], (Z.max maximum floor).
      split; [constructor; constructor |]. split.
      * constructor; [apply Z.le_max_r | constructor].
      * split; [discriminate |]. split; [reflexivity |]. split.
        -- split; [apply Z.le_max_l |]. destruct (Z_le_dec maximum floor).
           ++ rewrite Z.max_r by lia. exact HLM.
           ++ rewrite Z.max_l by lia. lia.
        -- intros b HB. assert (HAB : a <= b).
           { destruct HB as [E|HB]; [subst b; lia |].
             rewrite Forall_forall in HF. specialize (HF b HB). lia. }
           assert (HQB : Z.max maximum floor <= b) by (apply Z.max_lub; lia).
           rewrite Z.min_r by exact HQB. left; reflexivity.
    + assert (HTne : tail <> nil).
      { intros E. subst tail. cbn [last] in Hend. lia. }
      assert (Hend' : maximum <= last tail 0).
      { destruct tail as [|b tl]; [contradiction |]. exact Hend. }
      destruct (IH maximum (a + duration) HM ltac:(lia) ltac:(lia)
        HF HTne Hend') as [ds [endpoint [HSS [Hlow [Hnn [Hlast [Hrange Hcap]]]]]]].
      exists (a :: ds), endpoint. split.
      * constructor; assumption.
      * split.
        -- constructor; [exact HLA |]. rewrite Forall_forall in Hlow |- *.
           intros b HB. specialize (Hlow b HB). lia.
        -- split; [discriminate |]. split.
           ++ destruct ds; [contradiction | exact Hlast].
           ++ split; [exact Hrange |]. intros b HB.
              destruct HB as [E|HB].
              ** subst b. rewrite Z.min_l by lia. left; reflexivity.
              ** right. apply Hcap. exact HB.
Qed.
Lemma strong_last_upper__schedule_final : forall duration departures,
  0 <= duration -> StronglySorted (fun a b => a + duration <= b) departures ->
  Forall (fun b => b <= last departures 0) departures.
Proof.
  intros duration departures HD HS. induction HS as [|a tail HS IH HF].
  - constructor.
  - destruct tail as [|b tl].
    + cbn [last]. constructor; [lia | constructor].
    + change (Forall (fun x => x <= last (b :: tl) 0) (a :: b :: tl)).
      assert (HB : b <= last (b :: tl) 0).
      { rewrite Forall_forall in IH. apply IH. left; reflexivity. }
      assert (HAB : a + duration <= b) by (inversion HF; assumption).
      constructor; [lia | exact IH].
Qed.
Lemma boarding_member__schedule_final : forall arrivals boarded departures maximum,
  Forall2 (fun a b => a <= b /\ In b departures) arrivals boarded ->
  In maximum arrivals -> exists b, maximum <= b /\ In b departures.
Proof.
  intros arrivals boarded departures maximum HB. induction HB; intros HM.
  - contradiction.
  - destruct HM as [E|HM].
    + subst x. exists y. exact H.
    + apply IHHB. exact HM.
Qed.
Lemma cap_boarding_membership__schedule_final : forall arrivals boarded departures cap departures',
  Forall2 (fun a b => a <= b /\ In b departures) arrivals boarded ->
  Forall (fun a => a <= cap) arrivals ->
  (forall b, In b departures -> In (Z.min b cap) departures') ->
  Forall2 (fun a b => a <= b /\ In b departures') arrivals
    (List.map (fun b => Z.min b cap) boarded).
Proof.
  intros arrivals boarded departures cap departures' HB.
  induction HB; intros HC HM; cbn [List.map].
  - constructor.
  - inversion HC as [|? ? HX HT]; subst. constructor.
    + split; [apply Z.min_glb; tauto | apply HM; tauto].
    + apply IHHB; assumption.
Qed.
Lemma boarding_le__schedule_final : forall arrivals boarded departures,
  Forall2 (fun a b => a <= b /\ In b departures) arrivals boarded ->
  Forall2 (fun a b => a <= b) arrivals boarded.
Proof.
  intros arrivals boarded departures HB. induction HB.
  - constructor.
  - constructor; tauto.
Qed.
Lemma schedule_candidate_normalization__schedule_final : forall arrivals duration departures boarded,
  arrivals <> nil -> 1 <= duration ->
  Forall (fun a => 0 <= a <= 4000000) arrivals ->
  ShuttleSchedule arrivals duration departures boarded ->
  exists departures' boarded', ShuttleSchedule arrivals duration departures' boarded' /\
    departures' <> nil /\ In (last departures' 0) (DepartureCandidates arrivals duration) /\
    TotalWaiting arrivals boarded' <= TotalWaiting arrivals boarded.
Proof.
  intros arrivals duration departures boarded Hne HD HA [HN [Hspacing HB]].
  destruct (arrival_maximum__schedule_final arrivals 4000000 Hne HA)
    as [maximum [HM [Hbound HU]]].
  pose proof (indexed_spacing_strong__schedule_final duration departures ltac:(lia) Hspacing)
    as HS.
  destruct (boarding_member__schedule_final arrivals boarded departures maximum HB HM)
    as [b [HMb Hb]].
  assert (HDne : departures <> nil) by (intros E; rewrite E in Hb; contradiction).
  pose proof (strong_last_upper__schedule_final duration departures ltac:(lia) HS) as Hup.
  rewrite Forall_forall in Hup. specialize (Hup b Hb).
  destruct (capped_departures__schedule_final departures duration maximum 0 HD
    (proj1 Hbound) ltac:(lia) ltac:(lia) HS HN HDne ltac:(lia))
    as [ds [endpoint [HS' [HN' [Hne' [Hlast [Hinterval Hcap]]]]]]].
  assert (Hcaparr : Forall (fun a => a <= endpoint) arrivals).
  { rewrite Forall_forall in HU |- *. intros a HI. specialize (HU a HI). lia. }
  exists ds, (List.map (fun b => Z.min b endpoint) boarded). split.
  - split; [exact HN' |]. split.
    + apply strong_indexed_spacing__schedule_final. exact HS'.
    + eapply cap_boarding_membership__schedule_final; eauto.
  - split; [exact Hne' |]. split.
    + rewrite Hlast. unfold DepartureCandidates. apply in_flat_map.
      exists maximum. split; [exact HM | apply In_Zrange; exact Hinterval].
    + assert (HBle : Forall2 (fun a b => a <= b) arrivals boarded).
      { exact (boarding_le__schedule_final arrivals boarded departures HB). }
      exact (proj2 (cap_boarding_waiting__schedule_final arrivals boarded endpoint HBle Hcaparr)).
Qed.
Lemma completed_minimum__schedule_final : forall arrivals duration events upto answer,
  1 <= duration -> 1 <= Zlength arrivals <= 500 ->
  Forall (fun a => 0 <= a <= 4000000) arrivals ->
  (forall candidate, In candidate (DepartureCandidates arrivals duration) ->
    In candidate (sublist 0 upto events)) ->
  BestCompletedDeparture arrivals duration events upto answer ->
  MinimumWaiting arrivals duration answer.
Proof.
  intros arrivals duration events upto answer HD Hlen HA HC HB.
  destruct (completed_attainment__schedule_final arrivals duration events upto answer
    HD Hlen HA HC HB) as [departures [boarded [HS [Hne [Hend HE]]]]].
  unfold MinimumWaiting, min_value_of_subset, min_object_of_subset.
  exists (departures, boarded). cbn [fst snd]. split; [|exact HE].
  split; [exact HS |]. intros [dd bb] HH. cbn [fst snd] in HH |- *.
  assert (Harrne : arrivals <> nil).
  { intros E. rewrite E, Zlength_nil in Hlen. lia. }
  destruct (schedule_candidate_normalization__schedule_final arrivals duration dd bb
    Harrne HD HA HH) as [ds [bs [HSS [HNN [HEnd Hcost]]]]].
  unfold BestCompletedDeparture, min_value_of_subset, min_object_of_subset in HB.
  destruct HB as [v [[Hv Hmin] Hvans]].
  assert (Hmem : TotalWaiting arrivals bs = 2000000000000000000 \/
    exists d b, ShuttleSchedule arrivals duration d b /\ d <> nil /\
      In (last d 0) (sublist 0 upto events) /\ TotalWaiting arrivals bs = TotalWaiting arrivals b).
  { right. exists ds, bs. split; [exact HSS |]. split; [exact HNN |].
    split; [apply HC; exact HEnd | reflexivity]. }
  specialize (Hmin (TotalWaiting arrivals bs) Hmem). lia.
Qed.
Lemma arrival_bounds__schedule_final : forall arrivals n,
  Zlength arrivals = n ->
  (forall k, 0 <= k < n -> 0 <= Znth k arrivals 0 <= 4000000) ->
  Forall (fun a => 0 <= a <= 4000000) arrivals.
Proof.
  intros arrivals. induction arrivals as [|a aa IH]; intros n Hlen HB.
  - constructor.
  - rewrite Zlength_cons in Hlen. pose proof (Zlength_nonneg aa) as Hnonneg.
    constructor.
    + specialize (HB 0 ltac:(lia)). rewrite Znth0_cons in HB. exact HB.
    + apply (IH (n - 1)); [lia |]. intros k HK.
      specialize (HB (k + 1) ltac:(lia)). rewrite Znth_cons in HB by lia.
      replace (k + 1 - 1) with k in HB by lia. exact HB.
Qed.
Lemma sepcon_association_pointwise__schedule_final :
  forall (P Q R : SimpleC.SL.SeparationLogic.naive_C_Rules.expr) m,
  SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P Q) R m <-> SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q R) m.
Proof.
  intros P Q R m. unfold SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon. split.
  - intros [ab [c [J [[a [b [Jab [HP HQ]]]] HR]]]].
    destruct (SimpleC.SL.SeparationLogic.naive_C_Rules.join_assoc a b c ab m Jab J) as [bc [Jbc Jac]].
    exists a, bc. split; [exact Jac |]. split; [exact HP |].
    exists b, c. split; [exact Jbc |]. split; assumption.
  - intros [a [bc [J [HP [b [c [Jbc [HQ HR]]]]]]]].
    pose proof (SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm b c bc Jbc) as Jcb.
    pose proof (SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm a bc m J) as Jbca.
    destruct (SimpleC.SL.SeparationLogic.naive_C_Rules.join_assoc c b a bc m Jcb Jbca) as [ba [Jba Jcba]].
    pose proof (SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm b a ba Jba) as Jab.
    pose proof (SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm c ba m Jcba) as Jbac.
    exists ba, c. split; [exact Jbac |]. split; [|exact HR].
    exists a, b. split; [exact Jab |]. split; assumption.
Qed.
Lemma sepcon_association_eq__schedule_final : forall (P Q R : SimpleC.SL.SeparationLogic.naive_C_Rules.expr),
  SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P Q) R = SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q R).
Proof.
  intros P Q R. apply AUXLib.Axioms.pred_ext1. intros m.
  apply sepcon_association_pointwise__schedule_final.
Qed.
Lemma associate_pre_twelve__schedule_final :
  forall (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 R : SimpleC.SL.SeparationLogic.naive_C_Rules.expr),
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 P2) P3) P4) P5) P6) P7) P8) P9) P10) P11) P12) R ->
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P2 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P3 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P4 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P5 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P6 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P7 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P8 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P9 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P10 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P11 P12))))))))))) R.
Proof.
  intros P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 R H. repeat rewrite sepcon_association_eq__schedule_final in H. exact H.
Qed.
Lemma associate_post_six__schedule_final :
  forall (P Q1 Q2 Q3 Q4 Q5 Q6 : SimpleC.SL.SeparationLogic.naive_C_Rules.expr),
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 P (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q1 Q2) Q3) Q4) Q5) Q6) ->
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 P (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q2 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q3 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q4 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q5 Q6))))).
Proof.
  intros P Q1 Q2 Q3 Q4 Q5 Q6 H. repeat rewrite sepcon_association_eq__schedule_final in H. exact H.
Qed.
Lemma arrival_prefix_bounds__prefix_safety : forall (ordered sums : list Z) n upto k,
  Zlength ordered = n -> 0 <= n <= 500 ->
  0 <= k <= upto -> upto <= n ->
  (forall j, 0 <= j < n -> 0 <= Znth j ordered 0 <= 4000000) ->
  ArrivalPrefixSums ordered sums upto ->
  0 <= Znth k sums 0 <= 2000000000.
Proof.
  intros ordered sums n upto k Hlen Hn Hk Hupto Hvalues Hprefix.
  rewrite (Hprefix k Hk).
  assert (Hsum : 0 <= sum (sublist 0 k ordered) <=
      Z.of_nat (length (sublist 0 k ordered)) * 4000000).
  { apply sum_bound. intros j Hj.
    destruct (Z_lt_ge_dec j k) as [Hlt|Hge].
    - rewrite Znth_sublist0 by lia. apply Hvalues. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  rewrite <- Zlength_correct in Hsum.
  rewrite Zlength_sublist in Hsum by lia.
  nia.
Qed.
Lemma sepcon_assoc_eq__prefix_safety : forall
  (P Q R : SimpleC.SL.SeparationLogic.naive_C_Rules.model -> Prop),
  SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon
    (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P Q) R =
  SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P
    (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon Q R).
Proof.
  intros P Q R. apply AUXLib.Axioms.pred_ext1. intro m.
  unfold SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon.
  split.
  - intros [m12 [m3 [J [ [m1 [m2 [J12 [HP HQ]]]] HR]]]].
    destruct (SimpleC.SL.SeparationLogic.naive_C_Rules.join_assoc
      m1 m2 m3 m12 m J12 J) as [m23 [J23 J1]].
    exists m1, m23. split; [exact J1|].
    split; [exact HP|]. exists m2, m3. auto.
  - intros [m1 [m23 [J [HP [m2 [m3 [J23 [HQ HR]]]]]]]].
    pose proof (SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm
      m1 m23 m J) as J'.
    pose proof (SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm
      m2 m3 m23 J23) as J23'.
    destruct (SimpleC.SL.SeparationLogic.naive_C_Rules.join_assoc
      m3 m2 m1 m23 m J23' J') as [m12 [J12 J3]].
    exists m12, m3. split.
    + apply SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm. exact J3.
    + split; [|exact HR]. exists m1, m2. split.
      * apply SimpleC.SL.SeparationLogic.naive_C_Rules.join_comm. exact J12.
      * auto.
Qed.
Lemma reassociate14__prefix_safety : forall (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 Q : SimpleC.SL.SeparationLogic.naive_C_Rules.model -> Prop),
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 P2) P3) P4) P5) P6) P7) P8) P9) P10) P11) P12) P13) P14) Q ->
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P2 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P3 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P4 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P5 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P6 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P7 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P8 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P9 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P10 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P11 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P12 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P13 P14))))))))))))) Q.
Proof.
  intros P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 Q H.
  repeat rewrite sepcon_assoc_eq__prefix_safety in H.
  exact H.
Qed.
Lemma reassociate15__prefix_safety : forall (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 Q : SimpleC.SL.SeparationLogic.naive_C_Rules.model -> Prop),
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 P2) P3) P4) P5) P6) P7) P8) P9) P10) P11) P12) P13) P14) P15) Q ->
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P2 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P3 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P4 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P5 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P6 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P7 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P8 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P9 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P10 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P11 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P12 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P13 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P14 P15)))))))))))))) Q.
Proof.
  intros P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 Q H.
  repeat rewrite sepcon_assoc_eq__prefix_safety in H.
  exact H.
Qed.
Lemma reassociate27__prefix_safety : forall (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 Q : SimpleC.SL.SeparationLogic.naive_C_Rules.model -> Prop),
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 P2) P3) P4) P5) P6) P7) P8) P9) P10) P11) P12) P13) P14) P15) P16) P17) P18) P19) P20) P21) P22) P23) P24) P25) P26) P27) Q ->
  SimpleC.SL.SeparationLogic.naive_C_Rules.derivable1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P1 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P2 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P3 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P4 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P5 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P6 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P7 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P8 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P9 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P10 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P11 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P12 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P13 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P14 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P15 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P16 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P17 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P18 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P19 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P20 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P21 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P22 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P23 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P24 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P25 (SimpleC.SL.SeparationLogic.naive_C_Rules.sepcon P26 P27)))))))))))))))))))))))))) Q.
Proof.
  intros P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 Q H.
  repeat rewrite sepcon_assoc_eq__prefix_safety in H.
  exact H.
Qed.
Lemma prefix_sum_bounds__query_safety_a :
  forall (a s : list Z) n p,
    Zlength a = n -> 1 <= p <= n -> n <= 500 ->
    (forall k, 0 <= k < n -> 0 <= Znth k a 0 <= 4000000) ->
    ArrivalPrefixSums a s n ->
    0 <= Znth p s 0 <= 2000000500.
Proof.
  intros a s n p Hlen Hp Hn Ha Hprefix.
  assert (Hplen : Zlength (sublist 0 p a) = p).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hnonempty : sublist 0 p a <> nil).
  { intro Hnil. rewrite Hnil, Zlength_nil in Hplen. lia. }
  assert (Hbound : forall k, 0 <= k < Z.of_nat (length (sublist 0 p a)) ->
    0 <= Znth k (sublist 0 p a) 0 < 4000001).
  { intros k Hk. rewrite <- Zlength_correct in Hk.
    rewrite Hplen in Hk.
    rewrite Znth_sublist by lia.
    replace (k + 0) with k by lia.
    specialize (Ha k ltac:(lia)). lia. }
  pose proof (sum_bound_lt 4000001 (sublist 0 p a) Hnonempty Hbound) as Hsum.
  rewrite <- Zlength_correct in Hsum.
  rewrite Hplen in Hsum.
  unfold ArrivalPrefixSums in Hprefix.
  rewrite Hprefix by lia. nia.
Qed.
Lemma prefix_bound__query_safety_b : forall ordered sums n p,
 Zlength ordered = n -> n <= 500 -> 0 <= p <= n ->
 (forall k, 0 <= k < n -> 0 <= Znth k ordered 0 <= 4000000) ->
 ArrivalPrefixSums ordered sums n ->
 0 <= Znth p sums 0 <= 2000000000.
Proof.
 intros ordered sums n p Hlen Hn Hp Hord Hpre.
 unfold ArrivalPrefixSums in Hpre.
 rewrite (Hpre p Hp).
 assert (Hsub : Zlength (sublist 0 p ordered) = p).
 { rewrite Zlength_sublist by lia. lia. }
 pose proof (sum_bound 4000000 (sublist 0 p ordered)) as Hb.
 assert (Hpoint : forall k, 0 <= k ->
   0 <= Znth k (sublist 0 p ordered) 0 <= 4000000).
 { intros k Hk. destruct (Z_lt_ge_dec k p).
   - rewrite Znth_sublist by lia. replace (k + 0) with k by lia.
     apply Hord. lia.
   - unfold Znth. rewrite nth_overflow by (rewrite Zlength_correct in Hsub; lia). lia. }
 specialize (Hb Hpoint).
 rewrite <- Zlength_correct in Hb. rewrite Hsub in Hb. nia.
Qed.
