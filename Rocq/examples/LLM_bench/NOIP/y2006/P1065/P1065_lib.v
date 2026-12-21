From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* The j-th occurrence of a job selects that job's j-th operation. *)
Definition JobOccurrences (order : list Z) (job count : Z) : Z :=
  Zlength (filter (Z.eqb job) (sublist 0 count order)).

Definition machine_of (order : list Z) (machines : list (list Z)) (i : Z) : Z :=
  let job := Znth i order 0 in
  Znth (JobOccurrences order job i) (Znth (job - 1) machines []) 0 - 1.

Definition duration_of (order : list Z) (durations : list (list Z)) (i : Z) : Z :=
  let job := Znth i order 0 in
  Znth (JobOccurrences order job i) (Znth (job - 1) durations []) 0.

(* Start times refer to indices in the supplied scheduling order. A candidate
   slot is constrained only by operations that precede it in that order. *)
Definition FeasibleStart (order : list Z) (machines durations : list (list Z))
    (starts : Z -> Z) (i start : Z) : Prop :=
  0 <= start /\
  (forall h, 0 <= h < i -> Znth h order 0 = Znth i order 0 ->
    starts h + duration_of order durations h <= start) /\
  (forall h, 0 <= h < i -> machine_of order machines h = machine_of order machines i ->
    starts h + duration_of order durations h <= start \/
    start + duration_of order durations i <= starts h).

Definition GreedySchedule (order : list Z) (machines durations : list (list Z))
    (count : Z) (starts : Z -> Z) : Prop :=
  forall i, 0 <= i < count ->
    min_value_of_subset Z.le (FeasibleStart order machines durations starts i)
      (fun start => start) (starts i).

(* Zero is the completion time of the empty schedule. *)
Definition CompletionTime (order : list Z) (durations : list (list Z))
    (count : Z) (starts : Z -> Z) (result : Z) : Prop :=
  max_value_of_subset Z.le
    (fun finish => finish = 0 \/
      exists i, 0 <= i < count /\ finish = starts i + duration_of order durations i)
    (fun finish => finish) result.

Definition ScheduleResult (order : list Z) (machines durations : list (list Z))
    (count result : Z) : Prop :=
  exists starts, GreedySchedule order machines durations count starts /\
    CompletionTime order durations count starts result.

(* A valid finish in the machine calendar has an entirely idle preceding window. *)
Definition AvailableFinish (events : list (list Z))
    (machine ready duration finish : Z) : Prop :=
  ready <= finish - duration /\
  (forall t, finish - duration <= t < finish ->
    Znth t (Znth machine events []) 0 = 0).

Definition EarliestFinish (events : list (list Z))
    (machine ready duration finish : Z) : Prop :=
  min_value_of_subset Z.le (AvailableFinish events machine ready duration)
    (fun t => t) finish.

(* The search has ruled out every finish through time, and the maximal idle
   suffix of the scanned period has exactly run entries. *)
Definition SlotSearchProgress (events : list (list Z))
    (machine ready duration time run : Z) : Prop :=
  (forall finish, finish <= time ->
    ~ AvailableFinish events machine ready duration finish) /\
  (forall t, time - run <= t < time ->
    Znth t (Znth machine events []) 0 = 0) /\
  (ready < time - run -> Znth (time - run - 1) (Znth machine events []) 0 <> 0).

(* Reserving a half-open interval changes precisely its entries in one machine. *)
Definition ReservedInterval (before after : list (list Z))
    (machine start finish : Z) : Prop :=
  (forall r t, 0 <= r < 20 -> 0 <= t < 8000 ->
    r = machine -> start <= t < finish -> Znth t (Znth r after []) 0 = 1) /\
  (forall r t, 0 <= r < 20 -> 0 <= t < 8000 ->
    (r <> machine \/ t < start \/ finish <= t) ->
    Znth t (Znth r after []) 0 = Znth t (Znth r before []) 0).

(* Memory contents encode the already fixed starts of the scheduled prefix.
   For each job, the counters give its scheduled occurrence count and finish. *)
Definition SchedulingProgress (order : list Z) (machines durations : list (list Z))
    (count job_count machine_count makespan : Z)
    (next_operations job_finishes : list Z) (events : list (list Z)) : Prop :=
  exists starts,
    GreedySchedule order machines durations count starts /\
    CompletionTime order durations count starts makespan /\
    (forall job, 0 <= job < job_count ->
      Znth job next_operations 0 = JobOccurrences order (job + 1) count /\
      max_value_of_subset Z.le
        (fun finish => finish = 0 \/
          exists i, 0 <= i < count /\ Znth i order 0 = job + 1 /\
            finish = starts i + duration_of order durations i)
        (fun finish => finish) (Znth job job_finishes 0)) /\
    (forall machine t, 0 <= machine < machine_count -> 0 <= t < 8000 ->
      (Znth t (Znth machine events []) 0 = 0 \/
       Znth t (Znth machine events []) 0 = 1) /\
      (Znth t (Znth machine events []) 0 = 1 <->
       exists i, 0 <= i < count /\ machine_of order machines i = machine /\
         starts i <= t < starts i + duration_of order durations i)).

From Stdlib Require Import Lia.
Lemma minimum_identity__schedule_step (P : Z -> Prop) v :
  min_value_of_subset Z.le P (fun x => x) v <->
  P v /\ forall x, P x -> v <= x.
Proof.
  unfold min_value_of_subset, min_object_of_subset.
  split.
  - intros [a [Ha E]]. cbn in E. now subst a.
  - intros H. now exists v.
Qed.
Lemma maximum_identity__schedule_step (P : Z -> Prop) v :
  max_value_of_subset Z.le P (fun x => x) v <->
  P v /\ forall x, P x -> x <= v.
Proof.
  unfold max_value_of_subset, max_object_of_subset.
  split.
  - intros [a [Ha E]]. cbn in E. now subst a.
  - intros H. now exists v.
Qed.
Lemma job_occurrences_succ__schedule_step orders job step :
  0 <= step < Zlength orders ->
  JobOccurrences orders job (step + 1) =
  JobOccurrences orders job step + (if Z.eqb job (Znth step orders 0) then 1 else 0).
Proof.
  intros Hstep. unfold JobOccurrences.
  rewrite (sublist_split 0 (step + 1) step orders) by lia.
  rewrite (sublist_single 0 step orders) by lia.
  rewrite filter_app, Zlength_app. cbn [filter].
  destruct (job =? Znth step orders 0); [rewrite Zlength_cons |]; rewrite Zlength_nil; lia.
Qed.
Lemma scheduling_step__schedule_step orders machines durations
    step jobs machine_count makespan ops finishes events after job finish :
  0 <= step < Zlength orders ->
  0 <= job < jobs ->
  jobs <= Zlength ops -> jobs <= Zlength finishes ->
  0 <= machine_count <= 20 ->
  Znth step orders 0 = job + 1 ->
  0 <= machine_of orders machines step < machine_count ->
  (forall i, 0 <= i <= step -> 0 < duration_of orders durations i) ->
  finish <= 8000 ->
  EarliestFinish events (machine_of orders machines step) (Znth job finishes 0)
    (duration_of orders durations step) finish ->
  ReservedInterval events after (machine_of orders machines step)
    (finish - duration_of orders durations step) finish ->
  SchedulingProgress orders machines durations step jobs machine_count makespan
    ops finishes events ->
  SchedulingProgress orders machines durations (step+1) jobs machine_count (Z.max makespan finish)
    (replace_Znth job (Znth job ops 0 + 1) ops) (replace_Znth job finish finishes) after.
Proof.
  intros Hstep Hjob Hops Hfinishlen Hmc Hjobid Hmachine Hdurations Htime
    Hearliest [Hreserved Hunchanged] [starts [Hgreedy [Hmax [Hjobs Hcalendar]]]].
  pose proof (Hdurations step ltac:(lia)) as Hduration.
  set (machine := machine_of orders machines step) in *.
  set (duration := duration_of orders durations step) in *.
  set (start := finish - duration) in *.
  unfold EarliestFinish in Hearliest.
  apply minimum_identity__schedule_step in Hearliest.
  destruct Hearliest as [[Hready Hfree] Hminimum].
  pose proof (proj2 (Hjobs job Hjob)) as Hjobmax.
  apply maximum_identity__schedule_step in Hjobmax.
  destruct Hjobmax as [Hjobattain Hjobbound].
  assert (Hstart : 0 <= start) by (specialize (Hjobbound 0 (or_introl eq_refl)); lia).
  set (updated := fun i => if Z.eq_dec i step then start else starts i).
  assert (Hold : forall i, i < step -> updated i = starts i).
  { intros i Hi. unfold updated. destruct (Z.eq_dec i step); congruence || lia. }
  assert (Hnew : updated step = start).
  { unfold updated. now destruct (Z.eq_dec step step). }
  exists updated. split.
  - intros i Hi.
    apply minimum_identity__schedule_step.
    destruct (Z.eq_dec i step) as [-> | Hne].
    + rewrite Hnew. split.
      * split; [exact Hstart |]. split.
        -- intros h Hh Hsame. rewrite Hold by lia.
           specialize (Hjobbound (starts h + duration_of orders durations h)).
           assert ((starts h + duration_of orders durations h = 0 \/
                    exists j, 0 <= j < step /\ Znth j orders 0 = job + 1 /\
                      starts h + duration_of orders durations h = starts j + duration_of orders durations j)).
           { right. exists h. rewrite <- Hjobid. auto. }
           specialize (Hjobbound H). lia.
        -- intros h Hh Hsame. rewrite Hold by lia.
           destruct (Z_le_gt_dec (starts h + duration_of orders durations h) start) as [Hd|Hd].
           { now left. }
           right. destruct (Z_le_gt_dec (start + duration) (starts h)) as [He|He]; [exact He|].
           exfalso. set (t := Z.max start (starts h)).
           assert (Ht : start <= t < finish /\ starts h <= t < starts h + duration_of orders durations h).
           { unfold t. pose proof (Hgreedy h Hh) as Hg.
             apply minimum_identity__schedule_step in Hg.
             destruct Hg as [[Hhstart _] _].
             pose proof (Hdurations h ltac:(lia)) as HhDuration.
             pose proof (Z.le_max_l start (starts h)).
             pose proof (Z.le_max_r start (starts h)).
             destruct (Z_le_gt_dec start (starts h));
               [rewrite Z.max_r by lia | rewrite Z.max_l by lia]; unfold start in *; lia. }
           destruct (Hcalendar machine t Hmachine ltac:(lia)) as [_ Hoccupied].
           assert (Znth t (Znth machine events []) 0 = 1).
           { apply Hoccupied. exists h. split; [exact Hh|]. split; [exact Hsame|tauto]. }
           specialize (Hfree t ltac:(lia)). congruence.
      * intros candidate [Hcand [Hjobbefore Hmachinebefore]].
        apply (proj2 (Z.add_le_mono_r _ _ duration)). replace (start + duration) with finish by (unfold start; lia).
        destruct (Z_le_gt_dec finish (candidate + duration)); [assumption|].
        apply Hminimum. unfold AvailableFinish.
        replace (candidate + duration - duration) with candidate by lia.
        split.
        -- destruct Hjobattain as [E | [h [Hh [Hsame E]]]]; [lia|].
           rewrite <- Hjobid in Hsame.
           specialize (Hjobbefore h Hh Hsame). rewrite Hold in Hjobbefore by lia. lia.
        -- intros t Ht.
           destruct (Hcalendar machine t Hmachine ltac:(lia)) as [[Hz|Ho] Hoccupied]; [exact Hz|].
           apply Hoccupied in Ho. destruct Ho as [h [Hh [Hsame Hinterval]]].
           specialize (Hmachinebefore h Hh Hsame). rewrite Hold in Hmachinebefore by lia.
           destruct Hmachinebefore; lia.
    + assert (Hil : i < step) by lia.
      rewrite Hold by lia.
      assert (Hfeasible : forall s, FeasibleStart orders machines durations updated i s <->
            FeasibleStart orders machines durations starts i s).
      { intros s. unfold FeasibleStart.
        split; intros [Hs [Hj Hm]]; split; [exact Hs | | exact Hs |].
        - split.
          + intros h Hh E. specialize (Hj h Hh E). rewrite Hold in Hj by lia. exact Hj.
          + intros h Hh E. specialize (Hm h Hh E). rewrite Hold in Hm by lia. exact Hm.
        - split.
          + intros h Hh E. rewrite Hold by lia. apply Hj; assumption.
          + intros h Hh E. rewrite Hold by lia. apply Hm; assumption. }
      pose proof (Hgreedy i ltac:(lia)) as Hg.
      apply minimum_identity__schedule_step in Hg. destruct Hg as [Hfe Hb].
      split; [now apply Hfeasible | intros x Hx; apply Hb; now apply Hfeasible].
  - split.
    + unfold CompletionTime in *.
      apply maximum_identity__schedule_step in Hmax.
      apply maximum_identity__schedule_step.
      destruct Hmax as [Hattain Hbound]. split.
      * destruct (Z_le_gt_dec finish makespan) as [Hle|Hgt].
        -- rewrite Z.max_l by lia.
           destruct Hattain as [Hz | [i [Hi E]]]; [now left|].
           right. exists i. rewrite Hold by lia. split; [lia|exact E].
        -- rewrite Z.max_r by lia.
           right. exists step. rewrite Hnew. split; [lia | unfold start; lia].
      * intros x [->|[i [Hi E]]].
        -- transitivity makespan; [apply Hbound; now left|apply Z.le_max_l].
        -- destruct (Z.eq_dec i step) as [->|Hne].
           ++ rewrite Hnew in E. replace x with finish by (unfold start in *; lia).
              apply Z.le_max_r.
           ++ rewrite Hold in E by lia. transitivity makespan; [|apply Z.le_max_l].
              apply Hbound. right. exists i. split; [lia|exact E].
    + split.
      * intros j Hj. destruct (Hjobs j Hj) as [Hocc Hfm].
        apply maximum_identity__schedule_step in Hfm. destruct Hfm as [Hattain Hbound].
        rewrite job_occurrences_succ__schedule_step by exact Hstep.
        rewrite Hjobid.
        destruct (Z.eq_dec j job) as [->|Hne].
        -- rewrite Z.eqb_refl, !Znth_replace_Znth_Same by lia.
           split; [lia|]. apply maximum_identity__schedule_step.
           split.
           ++ right. exists step. rewrite Hnew. repeat split; lia.
           ++ intros x [->|[i [Hi [E Ex]]]].
              ** transitivity (Znth job finishes 0); [apply Hbound; now left|lia].
              ** destruct (Z.eq_dec i step) as [->|Hni].
                 --- rewrite Hnew in Ex; unfold start in Ex; lia.
                 --- rewrite Hold in Ex by lia.
                     transitivity (Znth job finishes 0); [|lia].
                     apply Hbound. right. exists i. repeat split; try lia.
        -- replace (j + 1 =? job + 1) with false by (symmetry; apply Z.eqb_neq; lia).
           rewrite !Znth_replace_Znth_Diff by lia.
           split; [lia|]. apply maximum_identity__schedule_step.
           split.
           ++ destruct Hattain as [Hz | [i [Hi [E Ex]]]]; [now left|].
              right. exists i. rewrite Hold by lia. repeat split; try lia; assumption.
           ++ intros x [->|[i [Hi [E Ex]]]]; [apply Hbound; now left|].
              assert (i < step) by (destruct (Z.eq_dec i step) as [->|]; lia).
              apply Hbound. right. exists i. rewrite Hold in Ex by lia.
              repeat split; try lia; assumption.
      * intros r t Hr Ht.
        destruct (Z.eq_dec r machine) as [Er | Er].
        -- destruct (Z_le_gt_dec start t) as [Hs|Hs]; [destruct (Z_lt_ge_dec t finish) as [Hf|Hf]|].
           ++ rewrite Hreserved by lia. split; [now right|].
              split; intros _; [|reflexivity].
              exists step. rewrite Hnew. repeat split; unfold start in *; lia.
           ++ rewrite Hunchanged by (try lia; right; right; lia).
              destruct (Hcalendar r t Hr Ht) as [Hbinary Hocc]. split; [exact Hbinary|].
              rewrite Hocc. split.
              ** intros [i [Hi [E Hinterval]]]. exists i. rewrite Hold by lia. repeat split; try lia; assumption.
              ** intros [i [Hi [E Hinterval]]]. destruct (Z.eq_dec i step) as [->|Hne].
                 --- rewrite Hnew in Hinterval. unfold start in Hinterval. lia.
                 --- exists i. rewrite Hold in Hinterval by lia. repeat split; try lia; assumption.
           ++ rewrite Hunchanged by (try lia; right; left; lia).
              destruct (Hcalendar r t Hr Ht) as [Hbinary Hocc]. split; [exact Hbinary|].
              rewrite Hocc. split.
              ** intros [i [Hi [E Hinterval]]]. exists i. rewrite Hold by lia. repeat split; try lia; assumption.
              ** intros [i [Hi [E Hinterval]]]. destruct (Z.eq_dec i step) as [->|Hne].
                 --- rewrite Hnew in Hinterval. lia.
                 --- exists i. rewrite Hold in Hinterval by lia. repeat split; try lia; assumption.
        -- rewrite Hunchanged by (try lia; now left).
           destruct (Hcalendar r t Hr Ht) as [Hbinary Hocc]. split; [exact Hbinary|].
           rewrite Hocc. split.
           ++ intros [i [Hi [E Hinterval]]]. exists i. rewrite Hold by lia. repeat split; try lia; assumption.
           ++ intros [i [Hi [E Hinterval]]]. destruct (Z.eq_dec i step) as [->|Hne].
              ** exfalso. apply Er. symmetry. exact E.
              ** exists i. rewrite Hold in Hinterval by lia. repeat split; try lia; assumption.
Qed.
Lemma nth_default__reserve : forall (rows : list (list Z)) i (d : list Z),
    0 <= i < Zlength rows -> Znth i rows d = Znth i rows [].
Proof.
  intros rows i d H.
  unfold Znth.
  apply nth_indep.
  rewrite Zlength_correct in H.
  lia.
Qed.
Lemma reserve_cell__reserve : forall before after machine start time,
    0 <= machine < 20 -> 0 <= start <= time -> time < 8000 ->
    Zlength after = 20 -> Zlength (Znth machine after []) = 8000 ->
    ReservedInterval before after machine start time ->
    ReservedInterval before
      (replace_Znth machine (replace_Znth time 1 (Znth machine after [])) after)
      machine start (time + 1).
Proof.
  intros before after machine start time Hmachine Hstart Htime Hrows Hcols [Hset Hkeep].
  split.
  - intros r t Hr Ht -> Hrange.
    rewrite Znth_replace_Znth_Same by lia.
    destruct (Z.eq_dec t time) as [-> | Hdiff].
    + apply Znth_replace_Znth_Same. lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hset; lia.
  - intros r t Hr Ht Houtside.
    destruct (Z.eq_dec r machine) as [-> | Hdiff].
    + rewrite Znth_replace_Znth_Same by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hkeep; lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hkeep; lia.
Qed.
Lemma slot_search_zero_default__slot_search :
  forall (events : list (list Z)) machine time default,
    0 <= machine ->
    Znth time (Znth machine events default) 0 = 0 ->
    Znth time (Znth machine events []) 0 = 0.
Proof.
  intros events machine time default Hmachine Hzero.
  destruct (Z_lt_ge_dec machine (Zlength events)) as [Hinside | Houtside].
  - rewrite <- (Znth_indep events machine default []) by lia.
    exact Hzero.
  - assert (Hrow : Znth machine events [] = []).
    { unfold Znth. apply nth_overflow.
      rewrite Zlength_correct in Houtside. lia. }
    rewrite Hrow. unfold Znth. destruct (Z.to_nat time); reflexivity.
Qed.
Lemma slot_search_idle_step__slot_search :
  forall events machine ready duration time run,
    0 <= run ->
    run + 1 < duration ->
    Znth time (Znth machine events []) 0 = 0 ->
    SlotSearchProgress events machine ready duration time run ->
    SlotSearchProgress events machine ready duration (time + 1) (run + 1).
Proof.
  intros events machine ready duration time run Hrun Hduration Hzero
    [Hsmaller [Hidle Hpreceding]].
  unfold SlotSearchProgress.
  replace (time + 1 - (run + 1)) with (time - run) by lia.
  split.
  - intros finish Hfinish Hav.
    destruct (Z_le_gt_dec finish time) as [Hbefore | Hnow].
    + exact (Hsmaller finish Hbefore Hav).
    + destruct Hav as [Hready Hall].
      apply (Hpreceding ltac:(lia)).
      exact (Hall (time - run - 1) ltac:(lia)).
  - split; [|exact Hpreceding].
    intros t Ht.
    destruct (Z.eq_dec t time) as [-> | Hneq]; [exact Hzero | apply Hidle; lia].
Qed.
Lemma slot_search_busy_step__slot_search :
  forall events machine ready duration time run,
    0 < duration ->
    Znth time (Znth machine events []) 0 <> 0 ->
    SlotSearchProgress events machine ready duration time run ->
    SlotSearchProgress events machine ready duration (time + 1) 0.
Proof.
  intros events machine ready duration time run Hduration Hbusy [Hsmaller _].
  unfold SlotSearchProgress.
  split.
  - intros finish Hfinish Hav.
    destruct (Z_le_gt_dec finish time) as [Hbefore | Hnow].
    + exact (Hsmaller finish Hbefore Hav).
    + apply Hbusy. apply (proj2 Hav). lia.
  - split.
    + intros t Ht. lia.
    + intros _. replace (time + 1 - 0 - 1) with time by lia. exact Hbusy.
Qed.
Lemma slot_search_found__slot_search :
  forall events machine ready duration time run,
    duration = run + 1 ->
    run <= time - ready ->
    Znth time (Znth machine events []) 0 = 0 ->
    SlotSearchProgress events machine ready duration time run ->
    EarliestFinish events machine ready duration (time + 1).
Proof.
  intros events machine ready duration time run Hduration Hready Hzero
    [Hsmaller [Hidle _]].
  unfold EarliestFinish, min_value_of_subset, min_object_of_subset.
  exists (time + 1).
  split; [|reflexivity].
  split.
  - unfold AvailableFinish. split; [lia|].
    intros t Ht.
    destruct (Z.eq_dec t time) as [-> | Hneq]; [exact Hzero | apply Hidle; lia].
  - intros finish Hav.
    destruct (Z_le_gt_dec finish time) as [Hbefore | Hnow].
    + exfalso. exact (Hsmaller finish Hbefore Hav).
    + lia.
Qed.
Lemma schedule_window_after_makespan__schedule_exit :
  forall orders machines durations count jobs machine_count makespan ops finishes
    events machine ready duration,
    SchedulingProgress orders machines durations count jobs machine_count
      makespan ops finishes events ->
    0 <= machine < machine_count ->
    ready <= makespan ->
    0 <= makespan ->
    makespan + duration <= 8000 ->
    AvailableFinish events machine ready duration (makespan + duration).
Proof.
  intros orders machines durations count jobs machine_count makespan ops
    finishes events machine ready duration Hprogress Hmachine Hready
    Hmakespan Hhorizon.
  destruct Hprogress as [starts [_ [Hcompletion [_ Hcalendar]]]].
  unfold AvailableFinish.
  replace (makespan + duration - duration) with makespan by lia.
  split; [exact Hready |].
  intros t Hwindow.
  specialize (Hcalendar machine t Hmachine ltac:(lia)).
  destruct Hcalendar as [[Hidle | Hbusy] Hoccupied]; [exact Hidle |].
  apply Hoccupied in Hbusy.
  destruct Hbusy as [i [Hprefix [_ Hspan]]].
  destruct Hcompletion as [finish [[_ Hmaximum] Hequal]].
  specialize (Hmaximum (starts i + duration_of orders durations i)
    ltac:(right; exists i; auto)).
  cbn in Hmaximum, Hequal.
  lia.
Qed.
