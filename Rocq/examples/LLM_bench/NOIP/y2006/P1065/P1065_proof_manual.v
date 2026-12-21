From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1065 Require Import P1065_goal.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1065 Require Import P1065_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1065.P1065_lib.
Local Open Scope sac.

Lemma proof_of_find_earliest_finish_entail_wit_1_split_goal_1 : find_earliest_finish_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SlotSearchProgress.
  split.
  - intros finish Hfinish Havailable.
    unfold AvailableFinish in Havailable.
    destruct Havailable as [Hready _].
    lia.
  - split; intros; lia.
Qed.

Lemma proof_of_find_earliest_finish_entail_wit_1 : find_earliest_finish_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_earliest_finish_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_find_earliest_finish_entail_wit_2_1_split_goal_1 : find_earliest_finish_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply slot_search_idle_step__slot_search.
  - lia.
  - lia.
  - eapply slot_search_zero_default__slot_search; eassumption.
  - assumption.
Qed.

Lemma proof_of_find_earliest_finish_entail_wit_2_1 : find_earliest_finish_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_earliest_finish_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_find_earliest_finish_entail_wit_2_2 : find_earliest_finish_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength busy 20 8000 events).
  Intros_p Hrows.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
    eapply slot_search_busy_step__slot_search with (run := run); try eassumption; try lia.
    match goal with
    | H : Znth time (Znth machine events ?default) 0 <> 0 |- _ =>
        rewrite <- (Znth_indep events machine default (@nil Z)) by lia;
        exact H
    end.
Qed.

Lemma proof_of_find_earliest_finish_return_wit_1_split_goal_1 : find_earliest_finish_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exfalso.
  unfold SlotSearchProgress in *.
  match goal with
  | H : (forall finish, finish <= time -> _ ) /\ _,
    Hav : AvailableFinish events machine ready duration latest_finish |- _ =>
      exact ((proj1 H) latest_finish ltac:(lia) Hav)
  end.
Qed.

Lemma proof_of_find_earliest_finish_return_wit_1 : find_earliest_finish_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_earliest_finish_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_find_earliest_finish_return_wit_2_split_goal_1 : find_earliest_finish_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (run + 1) with duration by lia.
  eapply slot_search_found__slot_search with (run := run).
  - lia.
  - lia.
  - eapply slot_search_zero_default__slot_search; eassumption.
  - assumption.
Qed.

Lemma proof_of_find_earliest_finish_return_wit_2 : find_earliest_finish_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_find_earliest_finish_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_reserve_machine_time_entail_wit_1_split_goal_1 : reserve_machine_time_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ReservedInterval. split; intros; [lia | reflexivity].
Qed.

Lemma proof_of_reserve_machine_time_entail_wit_1 : reserve_machine_time_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reserve_machine_time_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_reserve_machine_time_entail_wit_2 : reserve_machine_time_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (table := replace_Znth machine
    (replace_Znth time 1 (Znth machine after (@inhabitant (list Z) _))) after).
  prop_apply_p (IntArray2.full_Zlength busy 20 8000 table).
  Intros_p Hrows_new.
  assert (Hrows : Zlength after = 20).
  { unfold table in Hrows_new. now rewrite Zlength_replace_Znth in Hrows_new. }
  assert (Hdefault : Znth machine after (@inhabitant (list Z) _) = Znth machine after nil).
  { apply nth_default__reserve. lia. }
  add_pure (Zlength (Znth machine table nil) = 8000) as Hcols_new.
  {
    assert (Hindex : 0 <= machine < 20) by lia.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i busy machine 20 8000 table Hindex).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr busy 8000 machine) 8000
      (Znth machine table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  assert (Hcols : Zlength (Znth machine after nil) = 8000).
  {
    unfold table in Hcols_new.
    rewrite Znth_replace_Znth_Same, Zlength_replace_Znth, Hdefault in Hcols_new by lia.
    exact Hcols_new.
  }
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    unfold table. rewrite Hdefault.
    apply reserve_cell__reserve; try lia; assumption.
Qed.

Lemma proof_of_reserve_machine_time_return_wit_1_split_goal_1 : reserve_machine_time_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace finish with time by lia. assumption.
Qed.

Lemma proof_of_reserve_machine_time_return_wit_1 : reserve_machine_time_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_reserve_machine_time_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_schedule_job_operations_safety_wit_4_split_goal_1 : schedule_job_operations_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  lia.
Qed.

Lemma proof_of_schedule_job_operations_safety_wit_4_split_goal_2 : schedule_job_operations_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial.
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  lia.
Qed.

Lemma proof_of_schedule_job_operations_safety_wit_4 : schedule_job_operations_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_schedule_job_operations_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_schedule_job_operations_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_1_split_goal_1 : schedule_job_operations_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SchedulingProgress.
  exists (fun _ => 0).
  split.
  - unfold GreedySchedule. intros i Hi. lia.
  - split.
    + unfold CompletionTime.
      exists 0. split; [| reflexivity].
      split; [left; reflexivity |].
      intros b [-> | (i & Hi & _)]; lia.
    + split.
      * intros job Hjob.
        destruct (PreH7 job Hjob) as [Hops Hfinish].
        split.
        -- rewrite Hops. unfold JobOccurrences.
           rewrite Zsublist_nil by lia. reflexivity.
        -- rewrite Hfinish.
           exists 0. split; [| reflexivity].
           split; [left; reflexivity |].
           intros b [-> | (i & Hi & _)]; lia.
      * intros machine t Hmachine Ht.
        assert (Hzero : Znth t (Znth machine initial_events nil) 0 = 0).
        { destruct (Z_lt_ge_dec machine (Zlength initial_events)) as [Hin | Hout].
          - rewrite (Znth_indep initial_events machine nil (@inhabitant (list Z) _)) by lia.
            apply PreH8. lia.
          - assert (Houtside : (length initial_events <= Z.to_nat machine)%nat).
            { rewrite Zlength_correct in Hout. lia. }
            assert (Hnil : Znth machine initial_events nil = nil).
            { unfold Znth. rewrite nth_overflow by exact Houtside. reflexivity. }
            rewrite Hnil. unfold Znth. destruct (Z.to_nat t); reflexivity. }
        split; [left; exact Hzero |].
        split.
        -- rewrite Hzero. discriminate.
        -- intros (i & Hi & _). lia.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_1 : schedule_job_operations_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_1_split_goal_1.


Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_1 : schedule_job_operations_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  unfold CompletionTime in Hcompletion.
  destruct Hcompletion as (global & [_ Hupper] & ->).
  destruct Hfinish as (finish & [Hfinish _] & ->).
  apply Hupper.
  destruct Hfinish as [-> | (i & Hi & _ & ->)]; [left | right; exists i]; auto.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_2 : schedule_job_operations_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  destruct Hfinish as (finish & [_ Hupper] & ->).
  apply Hupper. left. reflexivity.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_3 : schedule_job_operations_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  assert (Hop_nonnegative : 0 <= Znth (Znth step orders 0 - 1) ops 0).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    unfold JobOccurrences. apply Zlength_nonneg. }
  assert (Hop_upper : Znth (Znth step orders 0 - 1) ops 0 < machine_count).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    exact Hocc. }
  destruct (PreH11 (Znth step orders 0 - 1) (Znth (Znth step orders 0 - 1) ops 0) ltac:(repeat split; lia)) as [[[Hmachine_lo Hmachine_hi] Hduration_lo] Hduration_hi].
  exact Hduration_hi.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_4 : schedule_job_operations_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  assert (Hop_nonnegative : 0 <= Znth (Znth step orders 0 - 1) ops 0).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    unfold JobOccurrences. apply Zlength_nonneg. }
  assert (Hop_upper : Znth (Znth step orders 0 - 1) ops 0 < machine_count).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    exact Hocc. }
  destruct (PreH11 (Znth step orders 0 - 1) (Znth (Znth step orders 0 - 1) ops 0) ltac:(repeat split; lia)) as [[[Hmachine_lo Hmachine_hi] Hduration_lo] Hduration_hi].
  exact Hduration_lo.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_5 : schedule_job_operations_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  assert (Hop_nonnegative : 0 <= Znth (Znth step orders 0 - 1) ops 0).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    unfold JobOccurrences. apply Zlength_nonneg. }
  assert (Hop_upper : Znth (Znth step orders 0 - 1) ops 0 < machine_count).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    exact Hocc. }
  destruct (PreH11 (Znth step orders 0 - 1) (Znth (Znth step orders 0 - 1) ops 0) ltac:(repeat split; lia)) as [[[Hmachine_lo Hmachine_hi] Hduration_lo] Hduration_hi].
  exact Hmachine_hi.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_6 : schedule_job_operations_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  assert (Hop_nonnegative : 0 <= Znth (Znth step orders 0 - 1) ops 0).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    unfold JobOccurrences. apply Zlength_nonneg. }
  assert (Hop_upper : Znth (Znth step orders 0 - 1) ops 0 < machine_count).
  { rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
    exact Hocc. }
  destruct (PreH11 (Znth step orders 0 - 1) (Znth (Znth step orders 0 - 1) ops 0) ltac:(repeat split; lia)) as [[[Hmachine_lo Hmachine_hi] Hduration_lo] Hduration_hi].
  exact Hmachine_lo.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_7 : schedule_job_operations_entail_wit_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  rewrite Hop. replace (Znth step orders 0 - 1 + 1) with (Znth step orders 0) by lia.
  exact Hocc.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_8 : schedule_job_operations_entail_wit_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  pose proof (PreH12) as Hprogress.
  destruct Hprogress as [starts [_ [Hcompletion [Hjobs _]]]].
  destruct (Hjobs (Znth step orders 0 - 1) ltac:(lia)) as [Hop Hfinish].
  rewrite Hop. unfold JobOccurrences. apply Zlength_nonneg.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_9 : schedule_job_operations_entail_wit_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  lia.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2_split_goal_10 : schedule_job_operations_entail_wit_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (PreH10 step ltac:(lia)) as [[Hjob_lo Hjob_hi] Hocc].
  lia.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_2 : schedule_job_operations_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_6.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_7.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_8.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_9.
  - Goal_apply proof_of_schedule_job_operations_entail_wit_2_split_goal_10.


Qed.

Lemma proof_of_schedule_job_operations_entail_wit_3_1 : schedule_job_operations_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength order 400 orders).
  Intros_p Horder.
  prop_apply_p (IntArray2.full_Zlength machines 20 20 machine_table).
  Intros_p Hmachines.
  prop_apply_p (IntArray2.full_Zlength durations 20 20 duration_table).
  Intros_p Hdurations.
  prop_apply_p (IntArray.full_Zlength next_operation 20
    (replace_Znth job (Znth job ops 0 + 1) ops)).
  Intros_p Hops.
  prop_apply_p (IntArray.full_Zlength job_finish 20
    (replace_Znth job retval finishes)).
  Intros_p Hfinishes.
  rewrite Zlength_replace_Znth in Hops, Hfinishes.
  assert (Htotal : machine_count * job_count <= 400) by nia.
  Exists (replace_Znth job (Znth job ops 0 + 1) ops)
    (replace_Znth job retval finishes) after.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  assert (Hjobid : Znth step orders 0 = job + 1) by lia.
  assert (Hocc : Znth job ops 0 = JobOccurrences orders (job + 1) step).
  {
    match goal with H : SchedulingProgress _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [starts [_ [_ [Hjobs _]]]];
      exact (proj1 (Hjobs job ltac:(lia)))
    end.
  }
  assert (Hmachine : Znth (Znth job ops 0)
    (Znth job machine_table (@inhabitant (list Z) _)) 0 - 1 =
    machine_of orders machine_table step).
  {
    unfold machine_of. rewrite Hjobid.
    replace (job + 1 - 1) with job by lia.
    rewrite <- Hocc.
    rewrite (Znth_indep machine_table job (@inhabitant (list Z) _) []) by lia.
    reflexivity.
  }
  assert (Hduration : Znth (Znth job ops 0)
    (Znth job duration_table (@inhabitant (list Z) _)) 0 =
    duration_of orders duration_table step).
  {
    unfold duration_of. rewrite Hjobid.
    replace (job + 1 - 1) with job by lia.
    rewrite <- Hocc.
    rewrite (Znth_indep duration_table job (@inhabitant (list Z) _) []) by lia.
    reflexivity.
  }
  match goal with H : EarliestFinish _ _ _ _ _, R : ReservedInterval _ _ _ _ _ |- _ =>
    rewrite Hmachine, Hduration in H, R
  end.
  assert (Hmaxeq : Z.max makespan retval = retval) by lia.
  pose proof (scheduling_step__schedule_step orders machine_table duration_table
    step job_count machine_count makespan ops finishes events after job retval) as Hupdate.
  rewrite Hmaxeq in Hupdate.
  apply Hupdate; try solve [eassumption | lia | nia].
  intros i Hi.
  match goal with H : forall k : Z, 0 <= k < _ -> _ |- _ =>
    specialize (H i ltac:(lia)); destruct H as [[Hjoblo Hjobhi] Hophi]
  end.
  assert (Hoplo : 0 <= JobOccurrences orders (Znth i orders 0) i).
  { unfold JobOccurrences. rewrite Zlength_correct. lia. }
  unfold duration_of.
  rewrite (Znth_indep duration_table (Znth i orders 0 - 1) [] (@inhabitant (list Z) _)) by lia.
  match goal with H : forall j op : Z, _ -> _ |- _ =>
    specialize (H (Znth i orders 0 - 1) (JobOccurrences orders (Znth i orders 0) i) ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_schedule_job_operations_entail_wit_3_2 : schedule_job_operations_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength order 400 orders).
  Intros_p Horder.
  prop_apply_p (IntArray2.full_Zlength machines 20 20 machine_table).
  Intros_p Hmachines.
  prop_apply_p (IntArray2.full_Zlength durations 20 20 duration_table).
  Intros_p Hdurations.
  prop_apply_p (IntArray.full_Zlength next_operation 20
    (replace_Znth job (Znth job ops 0 + 1) ops)).
  Intros_p Hops.
  prop_apply_p (IntArray.full_Zlength job_finish 20
    (replace_Znth job retval finishes)).
  Intros_p Hfinishes.
  rewrite Zlength_replace_Znth in Hops, Hfinishes.
  assert (Htotal : machine_count * job_count <= 400) by nia.
  Exists (replace_Znth job (Znth job ops 0 + 1) ops)
    (replace_Znth job retval finishes) after.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  assert (Hjobid : Znth step orders 0 = job + 1) by lia.
  assert (Hocc : Znth job ops 0 = JobOccurrences orders (job + 1) step).
  {
    match goal with H : SchedulingProgress _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [starts [_ [_ [Hjobs _]]]];
      exact (proj1 (Hjobs job ltac:(lia)))
    end.
  }
  assert (Hmachine : Znth (Znth job ops 0)
    (Znth job machine_table (@inhabitant (list Z) _)) 0 - 1 =
    machine_of orders machine_table step).
  {
    unfold machine_of. rewrite Hjobid.
    replace (job + 1 - 1) with job by lia.
    rewrite <- Hocc.
    rewrite (Znth_indep machine_table job (@inhabitant (list Z) _) []) by lia.
    reflexivity.
  }
  assert (Hduration : Znth (Znth job ops 0)
    (Znth job duration_table (@inhabitant (list Z) _)) 0 =
    duration_of orders duration_table step).
  {
    unfold duration_of. rewrite Hjobid.
    replace (job + 1 - 1) with job by lia.
    rewrite <- Hocc.
    rewrite (Znth_indep duration_table job (@inhabitant (list Z) _) []) by lia.
    reflexivity.
  }
  match goal with H : EarliestFinish _ _ _ _ _, R : ReservedInterval _ _ _ _ _ |- _ =>
    rewrite Hmachine, Hduration in H, R
  end.
  assert (Hmaxeq : Z.max makespan retval = makespan) by lia.
  pose proof (scheduling_step__schedule_step orders machine_table duration_table
    step job_count machine_count makespan ops finishes events after job retval) as Hupdate.
  rewrite Hmaxeq in Hupdate.
  apply Hupdate; try solve [eassumption | lia | nia].
  intros i Hi.
  match goal with H : forall k : Z, 0 <= k < _ -> _ |- _ =>
    specialize (H i ltac:(lia)); destruct H as [[Hjoblo Hjobhi] Hophi]
  end.
  assert (Hoplo : 0 <= JobOccurrences orders (Znth i orders 0) i).
  { unfold JobOccurrences. rewrite Zlength_correct. lia. }
  unfold duration_of.
  rewrite (Znth_indep duration_table (Znth i orders 0 - 1) [] (@inhabitant (list Z) _)) by lia.
  match goal with H : forall j op : Z, _ -> _ |- _ =>
    specialize (H (Znth i orders 0 - 1) (JobOccurrences orders (Znth i orders 0) i) ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_schedule_job_operations_return_wit_1_split_goal_1 : schedule_job_operations_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  match goal with
  | H : SchedulingProgress _ _ _ ?step _ _ _ _ _ _ |-
      ScheduleResult _ _ _ ?total _ =>
      replace total with step by lia;
      destruct H as [starts [Hgreedy [Hcompletion _]]];
      exists starts; split; assumption
  end.
Qed.

Lemma proof_of_schedule_job_operations_return_wit_1 : schedule_job_operations_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_schedule_job_operations_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_schedule_job_operations_partial_solve_wit_6_pure_split_goal_1 : schedule_job_operations_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  dump_pre_spatial.
  eapply schedule_window_after_makespan__schedule_exit;
    [eassumption | lia | lia | lia |].
  match goal with
  | H : ?step < ?machines * ?jobs |- _ =>
      assert (step < 400) by nia
  end.
  lia.
Qed.

Lemma proof_of_schedule_job_operations_partial_solve_wit_6_pure : schedule_job_operations_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_schedule_job_operations_partial_solve_wit_6_pure_split_goal_1.
Qed.
