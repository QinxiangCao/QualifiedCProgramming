From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* A tap becomes free at the latest completion time of its assigned students;
   an unused tap is free at time zero. *)
Definition TapCompletion
    (water owners starts : list Z) (tap ready : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun i => 0 <= i < Zlength water /\ Znth i owners 0 = tap)
    (fun i => Znth i starts 0 + Znth i water 0) 0 ready.

(* Declarative physical schedule, not an algorithm or an execution trace.
   Students begin in queue order. Each chosen tap has finished all earlier
   users, with no idle gap before this user. At a positive starting time,
   every tap still has an earlier assigned user completing at or after it;
   hence the waiting student could not have begun any sooner. *)
Definition WaterSchedule
    (water : list Z) (m : Z) (owners starts : list Z) : Prop :=
  Zlength owners = Zlength water /\
  Zlength starts = Zlength water /\
  increasing starts /\
  forall i, 0 <= i < Zlength water ->
    0 <= Znth i owners 0 < m /\
    0 <= Znth i starts 0 /\
    (forall j, 0 <= j < i -> Znth j owners 0 = Znth i owners 0 ->
      Znth j starts 0 + Znth j water 0 <= Znth i starts 0) /\
    (Znth i starts 0 = 0 \/
      exists j, 0 <= j < i /\ Znth j owners 0 = Znth i owners 0 /\
        Znth j starts 0 + Znth j water 0 = Znth i starts 0) /\
    (forall tap, 0 <= tap < m ->
      Znth i starts 0 = 0 \/
      exists j, 0 <= j < i /\ Znth j owners 0 = tap /\
        Znth i starts 0 <= Znth j starts 0 + Znth j water 0).

(* The requested elapsed time is the last student's completion time in the
   physical FIFO, continuously serving schedule. No workspace appears here. *)
Definition WaterQueueSpec (water : list Z) (m answer : Z) : Prop :=
  exists owners starts,
    WaterSchedule water m owners starts /\
    max_value_of_subset Z.le
      (fun i => 0 <= i < Zlength water)
      (fun i => Znth i starts 0 + Znth i water 0) answer.

(* Mathematical progress of a scheduled input prefix. The last clause is the
   common lower bound on tap availability needed to append queue-ordered
   start times; readiness itself always means actual student completions. *)
Definition WaterQueuePrefix
    (water : list Z) (m processed : Z) (ready : list Z) : Prop :=
  exists owners starts,
    WaterSchedule (sublist 0 processed water) m owners starts /\
    forall tap, 0 <= tap < m ->
      TapCompletion (sublist 0 processed water) owners starts tap
        (Znth tap ready 0) /\
      forall i, 0 <= i < processed -> Znth i starts 0 <= Znth tap ready 0.

From Stdlib Require Import Lia.
Lemma tap_completion_bounds__final_result :
  forall water owners starts tap ready,
    TapCompletion water owners starts tap ready ->
    0 <= ready /\
    (forall i, 0 <= i < Zlength water -> Znth i owners 0 = tap ->
      Znth i starts 0 + Znth i water 0 <= ready) /\
    (0 < ready -> exists i,
      0 <= i < Zlength water /\ Znth i owners 0 = tap /\
      Znth i starts 0 + Znth i water 0 = ready).
Proof.
  intros water owners starts tap ready H.
  unfold TapCompletion, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in H.
  destruct H as [[[i [[Hi Hmax] Heq]] Hnonneg] | [Hmax Heq]].
  - split; [exact Hnonneg |]. split.
    + intros j Hj Ho. specialize (Hmax j (conj Hj Ho)). lia.
    + intros _. exists i. destruct Hi as [Hi Ho]. auto.
  - split; [lia |]. split.
    + intros j Hj Ho. specialize (Hmax j (conj Hj Ho)). lia.
    + intros Hpositive. lia.
Qed.
Lemma water_prefix_result__final_result :
  forall water m ready answer,
    0 < Zlength water ->
    0 < m ->
    (forall i, 0 <= i < Zlength water -> 1 <= Znth i water 0) ->
    WaterQueuePrefix water m (Zlength water) ready ->
    (forall tap, 0 <= tap < m -> Znth tap ready 0 <= answer) ->
    (answer = 0 \/ exists tap, 0 <= tap < m /\ answer = Znth tap ready 0) ->
    WaterQueueSpec water m answer.
Proof.
  intros water m ready answer Hlen Hm Hpositive Hprefix Hupper Hattained.
  destruct Hprefix as [owners [starts [Hschedule Htaps]]].
  rewrite sublist_self in Hschedule, Htaps by reflexivity.
  pose proof Hschedule as Hschedule_fields.
  destruct Hschedule_fields as [Howners [Hstarts [Hincreasing Hstudent]]].
  pose proof (Hstudent 0 ltac:(lia)) as [Howner0 [Hstart0 Hrest0]].
  destruct (Htaps (Znth 0 owners 0) Howner0) as [Htap0 Hstartbounds0].
  pose proof (tap_completion_bounds__final_result water owners starts
    (Znth 0 owners 0) (Znth (Znth 0 owners 0) ready 0) Htap0)
    as [Hready0 [Hcompletion0 Hattain0]].
  pose proof (Hcompletion0 0 ltac:(lia) eq_refl) as Hfinish0.
  pose proof (Hpositive 0 ltac:(lia)) as Hwater0.
  pose proof (Hupper (Znth 0 owners 0) Howner0) as Hanswer0.
  assert (Hanswer_positive : 0 < answer) by lia.
  destruct Hattained as [Hzero | [tap [Htap_range Heq]]]; [lia |].
  destruct (Htaps tap Htap_range) as [Hcompletion Hstartbounds].
  pose proof (tap_completion_bounds__final_result water owners starts tap
    (Znth tap ready 0) Hcompletion) as [Hready [Hbounds Hattain]].
  destruct (Hattain ltac:(lia)) as [i [Hi [Howner_i Hfinish_i]]].
  exists owners, starts. split; [exact Hschedule |].
  unfold max_value_of_subset, max_object_of_subset.
  exists i. split.
  - split; [exact Hi |]. intros j Hj.
    pose proof (Hstudent j Hj) as [Howner_j Hstudent_j].
    destruct (Htaps (Znth j owners 0) Howner_j) as [Hcompletion_j Hstart_j].
    pose proof (tap_completion_bounds__final_result water owners starts
      (Znth j owners 0) (Znth (Znth j owners 0) ready 0) Hcompletion_j)
      as [Hready_j [Hbounds_j Hattain_j]].
    pose proof (Hbounds_j j Hj eq_refl) as Hfinish_j.
    pose proof (Hupper (Znth j owners 0) Howner_j) as Hupper_j.
    lia.
  - lia.
Qed.
Lemma nth_snoc_last__schedule_append : forall (xs : list Z) x,
  Znth (Zlength xs) (xs ++ [x]) 0 = x.
Proof.
  intros. rewrite app_Znth2 by lia. rewrite Z.sub_diag. reflexivity.
Qed.
Lemma increasing_aux_snoc__schedule_append : forall xs head last,
  increasing_aux xs head -> head <= last ->
  (forall i, 0 <= i < Zlength xs -> Znth i xs 0 <= last) ->
  increasing_aux (xs ++ [last]) head.
Proof.
  induction xs as [|a xs IH]; intros head last Hinc Hhead Hall.
  - simpl; auto.
  - simpl in Hinc |- *. destruct Hinc as [Hha Hinc]. split; [exact Hha|].
    apply IH; auto.
    + specialize (Hall 0). rewrite Znth0_cons in Hall. apply Hall.
      rewrite Zlength_cons. pose proof (Zlength_nonneg xs). lia.
    + intros i Hi. specialize (Hall (i+1)).
      rewrite Znth_cons in Hall by lia.
      replace (i+1-1) with i in Hall by lia.
      apply Hall. rewrite Zlength_cons. lia.
Qed.
Lemma increasing_snoc__schedule_append : forall xs last,
  increasing xs ->
  (forall i, 0 <= i < Zlength xs -> Znth i xs 0 <= last) ->
  increasing (xs ++ [last]).
Proof.
  intros [|a xs] last Hinc Hall; simpl in *; auto.
  apply increasing_aux_snoc__schedule_append; auto.
  - specialize (Hall 0). rewrite Znth0_cons in Hall. apply Hall.
    rewrite Zlength_cons. pose proof (Zlength_nonneg xs). lia.
  - intros i Hi. specialize (Hall (i+1)). rewrite Znth_cons in Hall by lia.
    replace (i+1-1) with i in Hall by lia.
    apply Hall. rewrite Zlength_cons. lia.
Qed.
Lemma tap_completion_facts__schedule_append : forall water owners starts tap ready,
  TapCompletion water owners starts tap ready ->
  0 <= ready /\
  (forall i, 0 <= i < Zlength water -> Znth i owners 0 = tap ->
    Znth i starts 0 + Znth i water 0 <= ready) /\
  (ready = 0 \/ exists i, 0 <= i < Zlength water /\
    Znth i owners 0 = tap /\ Znth i starts 0 + Znth i water 0 = ready).
Proof.
  intros water owners starts tap ready H.
  unfold TapCompletion, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in H.
  destruct H as [[[i [[Hi Hbound] Heq]] Hzero]|[Hbound Heq]].
  - split; [exact Hzero|]. split.
    + intros j Hj Htap. rewrite <- Heq. apply Hbound. split; auto.
    + right. exists i.
      change (0 <= i < Zlength water /\ Znth i owners 0 = tap) in Hi.
      split; [exact (proj1 Hi)|]. split; [exact (proj2 Hi)|exact Heq].
  - subst ready. split; [lia|]. split.
    + intros i Hi Htap. apply Hbound. split; auto.
    + left; reflexivity.
Qed.
Lemma water_schedule_snoc__schedule_append :
  forall water owners starts m ready chosen duration,
  WaterSchedule water m owners starts ->
  0 <= chosen < m -> 0 < duration ->
  (forall tap, 0 <= tap < m ->
    TapCompletion water owners starts tap (Znth tap ready 0)) ->
  (forall tap, 0 <= tap < m -> Znth chosen ready 0 <= Znth tap ready 0) ->
  (forall i, 0 <= i < Zlength water -> Znth i starts 0 <= Znth chosen ready 0) ->
  WaterSchedule (water ++ [duration]) m (owners ++ [chosen])
    (starts ++ [Znth chosen ready 0]).
Proof.
  intros water owners starts m ready chosen duration
    [Ho [Hs [Hinc Hschedule]]] Hchosen Hduration Hcompletion Hminimum Hstart.
  pose proof (Zlength_nonneg water) as Hlength.
  pose proof (tap_completion_facts__schedule_append _ _ _ _ _
    (Hcompletion chosen Hchosen)) as [Hnonneg [Hupper Hattain]].
  unfold WaterSchedule. split.
  { rewrite !Zlength_app_cons; lia. }
  split.
  { rewrite !Zlength_app_cons; lia. }
  split.
  { apply increasing_snoc__schedule_append; auto. intros i Hi. apply Hstart; lia. }
  intros i Hi. rewrite Zlength_app_cons in Hi.
  destruct (Z.eq_dec i (Zlength water)) as [Heq|Hneq].
  - subst i.
    rewrite <- Ho, nth_snoc_last__schedule_append, Ho.
    rewrite <- Hs, nth_snoc_last__schedule_append, Hs.
    split; [exact Hchosen|]. split; [exact Hnonneg|]. split.
    + intros j Hj Hjowner.
      rewrite app_Znth1 in Hjowner by lia.
      rewrite !app_Znth1 by lia.
      apply Hupper; auto.
    + split.
      * destruct Hattain as [Hz|[j [Hj [Hjo Hje]]]].
        -- left; exact Hz.
        -- right. exists j. rewrite !app_Znth1 by lia. auto.
      * intros tap Htap.
        destruct (Z.eq_dec (Znth chosen ready 0) 0) as [Hz|Hz]; [left; exact Hz|].
        pose proof (tap_completion_facts__schedule_append _ _ _ _ _
          (Hcompletion tap Htap)) as [Htzero [Htupper Htattain]].
        specialize (Hminimum tap Htap).
        destruct Htattain as [Ht|[j [Hj [Hjo Hje]]]]; [lia|].
        right. exists j. rewrite !app_Znth1 by lia. repeat split; auto; lia.
  - assert (Hio : 0 <= i < Zlength water) by lia.
    rewrite !app_Znth1 by lia.
    destruct (Hschedule i Hio) as [Hoi [Hsi [Hno [Himm Hbusy]]]].
    split; [exact Hoi|]. split; [exact Hsi|]. split.
    + intros j Hj Hjo. rewrite app_Znth1 in Hjo by lia.
      rewrite !app_Znth1 by lia. apply Hno; auto.
    + split.
      * destruct Himm as [Hz|[j [Hj [Hjo Hje]]]]; [left; exact Hz|].
        right. exists j. rewrite !app_Znth1 by lia. auto.
      * intros tap Htap. destruct (Hbusy tap Htap) as [Hz|[j [Hj [Hjo Hje]]]];
          [left; exact Hz|].
        right. exists j. rewrite !app_Znth1 by lia. auto.
Qed.
Lemma tap_completion_snoc__schedule_append :
  forall water owners starts ready m chosen duration tap,
  Zlength owners = Zlength water -> Zlength starts = Zlength water ->
  0 <= chosen < m -> 0 < duration -> 0 <= tap < m ->
  (forall t, 0 <= t < m ->
    TapCompletion water owners starts t (Znth t ready 0)) ->
  TapCompletion (water ++ [duration]) (owners ++ [chosen])
    (starts ++ [Znth chosen ready 0]) tap
    (if Z.eq_dec tap chosen then Znth chosen ready 0 + duration else Znth tap ready 0).
Proof.
  intros water owners starts ready m chosen duration tap Ho Hs Hchosen Hduration Htap Hcompletion.
  pose proof (Zlength_nonneg water) as Hlength.
  pose proof (tap_completion_facts__schedule_append _ _ _ _ _
    (Hcompletion tap Htap)) as [Hnonneg [Hupper Hattain]].
  destruct (Z.eq_dec tap chosen) as [Heq|Hneq].
  - subst tap. unfold TapCompletion, max_value_of_subset_with_default,
      max_value_of_subset, max_object_of_subset.
    left. split; [|lia]. exists (Zlength water). split.
    + split.
      * rewrite Zlength_app_cons. split; [lia|].
        rewrite <- Ho, nth_snoc_last__schedule_append. reflexivity.
      * intros i [Hi Howner]. rewrite Zlength_app_cons in Hi.
        destruct (Z.eq_dec i (Zlength water)) as [Hiend|Hinot].
        -- subst i. rewrite nth_snoc_last__schedule_append.
           rewrite <- Hs, nth_snoc_last__schedule_append. lia.
        -- assert (Hio : 0 <= i < Zlength water) by lia.
           rewrite app_Znth1 in Howner by lia.
           rewrite !app_Znth1 by lia.
           rewrite nth_snoc_last__schedule_append.
           rewrite <- Hs, nth_snoc_last__schedule_append.
           specialize (Hupper i Hio Howner). lia.
    + rewrite nth_snoc_last__schedule_append.
      rewrite <- Hs, nth_snoc_last__schedule_append. reflexivity.
  - unfold TapCompletion, max_value_of_subset_with_default,
      max_value_of_subset, max_object_of_subset.
    assert (Htransport : forall i,
      0 <= i < Zlength (water ++ [duration]) ->
      Znth i (owners ++ [chosen]) 0 = tap ->
      0 <= i < Zlength water /\ Znth i owners 0 = tap).
    { intros i Hi Howner. rewrite Zlength_app_cons in Hi.
      destruct (Z.eq_dec i (Zlength water)) as [Heq|Hne].
      - subst i. rewrite <- Ho, nth_snoc_last__schedule_append in Howner. congruence.
      - assert (Hio : 0 <= i < Zlength water) by lia.
        rewrite app_Znth1 in Howner by lia. auto. }
    destruct Hattain as [Hz|[i [Hi [Howner Heq]]]].
    + right. split; [|lia]. intros j [Hj Hjo].
      destruct (Htransport j Hj Hjo) as [Hjold Hjowner].
      rewrite !app_Znth1 by lia. specialize (Hupper j Hjold Hjowner). lia.
    + left. split; [|exact Hnonneg]. exists i. split.
      * split.
        -- split; [rewrite Zlength_app_cons; lia|]. rewrite app_Znth1 by lia. exact Howner.
        -- intros j [Hj Hjo].
           destruct (Htransport j Hj Hjo) as [Hjold Hjowner].
           rewrite !app_Znth1 by lia.
           specialize (Hupper j Hjold Hjowner). lia.
      * rewrite !app_Znth1 by lia. exact Heq.
Qed.
Lemma water_prefix_extend__schedule_append :
  forall water m processed ready best,
  0 <= processed < Zlength water -> Zlength ready = m ->
  0 <= best < m -> 0 < Znth processed water 0 ->
  (forall tap, 0 <= tap < m -> Znth best ready 0 <= Znth tap ready 0) ->
  WaterQueuePrefix water m processed ready ->
  WaterQueuePrefix water m (processed+1)
    (replace_Znth best (Znth best ready 0 + Znth processed water 0) ready).
Proof.
  intros water m processed ready best Hprocessed Hready Hbest Hduration Hminimum
    [owners [starts [Hschedule Hcompletion]]].
  assert (Hprefixlen : Zlength (sublist 0 processed water) = processed)
    by (rewrite Zlength_sublist by lia; lia).
  assert (Hprefixnext : sublist 0 (processed+1) water =
    sublist 0 processed water ++ [Znth processed water 0]).
  { rewrite (sublist_split 0 (processed+1) processed water) by lia.
    rewrite (sublist_single 0 processed water) by lia. reflexivity. }
  destruct Hschedule as [Ho [Hs [Hinc Hschedule]]].
  assert (Hold : WaterSchedule (sublist 0 processed water) m owners starts)
    by (unfold WaterSchedule; split; [exact Ho|]; split; [exact Hs|];
        split; [exact Hinc|exact Hschedule]).
  unfold WaterQueuePrefix. rewrite Hprefixnext.
  exists (owners ++ [best]), (starts ++ [Znth best ready 0]). split.
  - apply water_schedule_snoc__schedule_append with (ready:=ready); auto.
    + intros tap Htap. exact (proj1 (Hcompletion tap Htap)).
    + intros i Hi. apply (proj2 (Hcompletion best Hbest)); lia.
  - intros tap Htap. split.
    + pose proof (tap_completion_snoc__schedule_append
        (sublist 0 processed water) owners starts ready m best
        (Znth processed water 0) tap Ho Hs Hbest Hduration Htap
        (fun t Ht => proj1 (Hcompletion t Ht))) as Hnew.
      destruct (Z.eq_dec tap best) as [Heq|Hneq].
      * subst tap. rewrite Znth_replace_Znth_Same by lia. exact Hnew.
      * rewrite Znth_replace_Znth_Diff by lia. exact Hnew.
    + intros i Hi. destruct (Z.eq_dec i processed) as [Heq|Hneq].
      * subst i. replace processed with (Zlength starts) at 1 by lia.
        rewrite nth_snoc_last__schedule_append.
        destruct (Z.eq_dec tap best) as [Htap_eq|Htap_neq].
        -- subst tap. rewrite Znth_replace_Znth_Same by lia. lia.
        -- rewrite Znth_replace_Znth_Diff by lia. apply Hminimum; auto.
      * assert (Hio : 0 <= i < processed) by lia.
        rewrite app_Znth1 by lia.
        pose proof (proj2 (Hcompletion tap Htap) i Hio) as Hbound.
        destruct (Z.eq_dec tap best) as [Htap_eq|Htap_neq].
        -- subst tap. rewrite Znth_replace_Znth_Same by lia. lia.
        -- rewrite Znth_replace_Znth_Diff by lia. exact Hbound.
Qed.
Lemma water_prefix_zero__initialization :
  forall water m ready,
    (forall tap, 0 <= tap < m -> Znth tap ready 0 = 0) ->
    WaterQueuePrefix water m 0 ready.
Proof.
  intros water m ready Hzero.
  unfold WaterQueuePrefix.
  exists [], [].
  rewrite Zsublist_nil by lia.
  split.
  - unfold WaterSchedule.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact I |].
    intros i Hi. change (0 <= i < 0) in Hi. lia.
  - intros tap Htap. split.
    + unfold TapCompletion, max_value_of_subset_with_default.
      right. split.
      * intros i Hi. destruct Hi as [Hi _].
        change (0 <= i < 0) in Hi. lia.
      * rewrite Hzero by exact Htap. reflexivity.
    + intros i Hi. lia.
Qed.
