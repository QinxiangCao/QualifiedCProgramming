From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1065 Require Import P1065_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1065 Require Import P1065_c_program_spec.
Import P1065_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1065.P1065_lib.
Local Open Scope sac_scope.

(*----- Function find_earliest_finish -----*)

Definition find_earliest_finish_safety_wit_1 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= ready)) (PreH4 : (1 <= duration)) (PreH5 : (duration <= 20)) (PreH6 : ((ready + duration ) <= latest_finish)) (PreH7 : (latest_finish <= 8000)) (PreH8 : (AvailableFinish events machine ready duration latest_finish )),
  ((( &( "run" ) )) # Int  |->_)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_earliest_finish_safety_wit_2 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  (PreH1 : (time < latest_finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= ready)) (PreH5 : (1 <= duration)) (PreH6 : (duration <= 20)) (PreH7 : ((ready + duration ) <= latest_finish)) (PreH8 : (latest_finish <= 8000)) (PreH9 : (ready <= time)) (PreH10 : (time <= latest_finish)) (PreH11 : (0 <= run)) (PreH12 : (run < duration)) (PreH13 : (run <= (time - ready ))) (PreH14 : (AvailableFinish events machine ready duration latest_finish )) (PreH15 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_earliest_finish_safety_wit_3 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ ((run + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (run + 1 )) ”
.

Definition find_earliest_finish_safety_wit_4 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_earliest_finish_safety_wit_5 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) = duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> (run + 1 ))
|--
  “ ((time + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (time + 1 )) ”
.

Definition find_earliest_finish_safety_wit_6 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) = duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> (run + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_earliest_finish_safety_wit_7 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) <> 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> run)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_earliest_finish_safety_wit_8 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) <> duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> (run + 1 ))
|--
  “ ((time + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (time + 1 )) ”
.

Definition find_earliest_finish_safety_wit_9 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) <> duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> (run + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_earliest_finish_safety_wit_10 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) <> 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> 0)
|--
  “ ((time + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (time + 1 )) ”
.

Definition find_earliest_finish_safety_wit_11 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) <> 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "ready" ) )) # Int  |-> ready)
  **  ((( &( "duration" ) )) # Int  |-> duration)
  **  ((( &( "latest_finish" ) )) # Int  |-> latest_finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  ((( &( "run" ) )) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_earliest_finish_entail_wit_1 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= ready)) (PreH4 : (1 <= duration)) (PreH5 : (duration <= 20)) (PreH6 : ((ready + duration ) <= latest_finish)) (PreH7 : (latest_finish <= 8000)) (PreH8 : (AvailableFinish events machine ready duration latest_finish )),
  (IntArray2.full busy 20 8000 events )
|--
  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= ready) ”
  &&  “ (1 <= duration) ”
  &&  “ (duration <= 20) ”
  &&  “ ((ready + duration ) <= latest_finish) ”
  &&  “ (latest_finish <= 8000) ”
  &&  “ (ready <= ready) ”
  &&  “ (ready <= latest_finish) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < duration) ”
  &&  “ (0 <= (ready - ready )) ”
  &&  “ (AvailableFinish events machine ready duration latest_finish ) ”
  &&  “ (SlotSearchProgress events machine ready duration ready 0 ) ”
  &&  (IntArray2.full busy 20 8000 events )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= ready)) (PreH4 : (1 <= duration)) (PreH5 : (duration <= 20)) (PreH6 : ((ready + duration ) <= latest_finish)) (PreH7 : (latest_finish <= 8000)) (PreH8 : (AvailableFinish events machine ready duration latest_finish )),
  TT && emp 
|--
  “ (SlotSearchProgress events machine ready duration ready 0 ) ”
  &&  emp
).

Definition find_earliest_finish_entail_wit_1_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= ready)) (PreH4 : (1 <= duration)) (PreH5 : (duration <= 20)) (PreH6 : ((ready + duration ) <= latest_finish)) (PreH7 : (latest_finish <= 8000)) (PreH8 : (AvailableFinish events machine ready duration latest_finish )),
  (SlotSearchProgress events machine ready duration ready 0 )
.

Definition find_earliest_finish_entail_wit_2_1 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) <> duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
|--
  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= ready) ”
  &&  “ (1 <= duration) ”
  &&  “ (duration <= 20) ”
  &&  “ ((ready + duration ) <= latest_finish) ”
  &&  “ (latest_finish <= 8000) ”
  &&  “ (ready <= (time + 1 )) ”
  &&  “ ((time + 1 ) <= latest_finish) ”
  &&  “ (0 <= (run + 1 )) ”
  &&  “ ((run + 1 ) < duration) ”
  &&  “ ((run + 1 ) <= ((time + 1 ) - ready )) ”
  &&  “ (AvailableFinish events machine ready duration latest_finish ) ”
  &&  “ (SlotSearchProgress events machine ready duration (time + 1 ) (run + 1 ) ) ”
  &&  (IntArray2.full busy 20 8000 events )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) <> duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  TT && emp 
|--
  “ (SlotSearchProgress events machine ready duration (time + 1 ) (run + 1 ) ) ”
  &&  emp
).

Definition find_earliest_finish_entail_wit_2_1_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) <> duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (SlotSearchProgress events machine ready duration (time + 1 ) (run + 1 ) )
.

Definition find_earliest_finish_entail_wit_2_2 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) <> 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
|--
  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= ready) ”
  &&  “ (1 <= duration) ”
  &&  “ (duration <= 20) ”
  &&  “ ((ready + duration ) <= latest_finish) ”
  &&  “ (latest_finish <= 8000) ”
  &&  “ (ready <= (time + 1 )) ”
  &&  “ ((time + 1 ) <= latest_finish) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < duration) ”
  &&  “ (0 <= ((time + 1 ) - ready )) ”
  &&  “ (AvailableFinish events machine ready duration latest_finish ) ”
  &&  “ (SlotSearchProgress events machine ready duration (time + 1 ) 0 ) ”
  &&  (IntArray2.full busy 20 8000 events )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) <> 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  TT && emp 
|--
  “ (SlotSearchProgress events machine ready duration (time + 1 ) 0 ) ”
  &&  emp
).

Definition find_earliest_finish_entail_wit_2_2_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) <> 0)) (PreH2 : (time < latest_finish)) (PreH3 : (0 <= machine)) (PreH4 : (machine < 20)) (PreH5 : (0 <= ready)) (PreH6 : (1 <= duration)) (PreH7 : (duration <= 20)) (PreH8 : ((ready + duration ) <= latest_finish)) (PreH9 : (latest_finish <= 8000)) (PreH10 : (ready <= time)) (PreH11 : (time <= latest_finish)) (PreH12 : (0 <= run)) (PreH13 : (run < duration)) (PreH14 : (run <= (time - ready ))) (PreH15 : (AvailableFinish events machine ready duration latest_finish )) (PreH16 : (SlotSearchProgress events machine ready duration time run )),
  (SlotSearchProgress events machine ready duration (time + 1 ) 0 )
.

Definition find_earliest_finish_return_wit_1 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  (PreH1 : (time >= latest_finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= ready)) (PreH5 : (1 <= duration)) (PreH6 : (duration <= 20)) (PreH7 : ((ready + duration ) <= latest_finish)) (PreH8 : (latest_finish <= 8000)) (PreH9 : (ready <= time)) (PreH10 : (time <= latest_finish)) (PreH11 : (0 <= run)) (PreH12 : (run < duration)) (PreH13 : (run <= (time - ready ))) (PreH14 : (AvailableFinish events machine ready duration latest_finish )) (PreH15 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
|--
  “ ((ready + duration ) <= latest_finish) ”
  &&  “ (latest_finish <= latest_finish) ”
  &&  “ (EarliestFinish events machine ready duration latest_finish ) ”
  &&  (IntArray2.full busy 20 8000 events )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  (PreH1 : (time >= latest_finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= ready)) (PreH5 : (1 <= duration)) (PreH6 : (duration <= 20)) (PreH7 : ((ready + duration ) <= latest_finish)) (PreH8 : (latest_finish <= 8000)) (PreH9 : (ready <= time)) (PreH10 : (time <= latest_finish)) (PreH11 : (0 <= run)) (PreH12 : (run < duration)) (PreH13 : (run <= (time - ready ))) (PreH14 : (AvailableFinish events machine ready duration latest_finish )) (PreH15 : (SlotSearchProgress events machine ready duration time run )),
  TT && emp 
|--
  “ (EarliestFinish events machine ready duration latest_finish ) ”
  &&  emp
).

Definition find_earliest_finish_return_wit_1_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  (PreH1 : (time >= latest_finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= ready)) (PreH5 : (1 <= duration)) (PreH6 : (duration <= 20)) (PreH7 : ((ready + duration ) <= latest_finish)) (PreH8 : (latest_finish <= 8000)) (PreH9 : (ready <= time)) (PreH10 : (time <= latest_finish)) (PreH11 : (0 <= run)) (PreH12 : (run < duration)) (PreH13 : (run <= (time - ready ))) (PreH14 : (AvailableFinish events machine ready duration latest_finish )) (PreH15 : (SlotSearchProgress events machine ready duration time run )),
  (EarliestFinish events machine ready duration latest_finish )
.

Definition find_earliest_finish_return_wit_2 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) = duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
|--
  “ ((ready + duration ) <= (time + 1 )) ”
  &&  “ ((time + 1 ) <= latest_finish) ”
  &&  “ (EarliestFinish events machine ready duration (time + 1 ) ) ”
  &&  (IntArray2.full busy 20 8000 events )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) = duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  TT && emp 
|--
  “ (EarliestFinish events machine ready (run + 1 ) (time + 1 ) ) ”
  &&  emp
).

Definition find_earliest_finish_return_wit_2_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : ((run + 1 ) = duration)) (PreH2 : (((@Znth Z) (time) ((Znth machine events inhabitant)) (0)) = 0)) (PreH3 : (time < latest_finish)) (PreH4 : (0 <= machine)) (PreH5 : (machine < 20)) (PreH6 : (0 <= ready)) (PreH7 : (1 <= duration)) (PreH8 : (duration <= 20)) (PreH9 : ((ready + duration ) <= latest_finish)) (PreH10 : (latest_finish <= 8000)) (PreH11 : (ready <= time)) (PreH12 : (time <= latest_finish)) (PreH13 : (0 <= run)) (PreH14 : (run < duration)) (PreH15 : (run <= (time - ready ))) (PreH16 : (AvailableFinish events machine ready duration latest_finish )) (PreH17 : (SlotSearchProgress events machine ready duration time run )),
  (EarliestFinish events machine ready (run + 1 ) (time + 1 ) )
.

Definition find_earliest_finish_partial_solve_wit_1 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (ready: Z) (duration: Z) (latest_finish: Z) (time: Z) (run: Z)  `(Inhabited (@list Z)) (PreH1 : (time < latest_finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= ready)) (PreH5 : (1 <= duration)) (PreH6 : (duration <= 20)) (PreH7 : ((ready + duration ) <= latest_finish)) (PreH8 : (latest_finish <= 8000)) (PreH9 : (ready <= time)) (PreH10 : (time <= latest_finish)) (PreH11 : (0 <= run)) (PreH12 : (run < duration)) (PreH13 : (run <= (time - ready ))) (PreH14 : (AvailableFinish events machine ready duration latest_finish )) (PreH15 : (SlotSearchProgress events machine ready duration time run )),
  (IntArray2.full busy 20 8000 events )
|--
  “ (time < latest_finish) ”
  &&  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= ready) ”
  &&  “ (1 <= duration) ”
  &&  “ (duration <= 20) ”
  &&  “ ((ready + duration ) <= latest_finish) ”
  &&  “ (latest_finish <= 8000) ”
  &&  “ (ready <= time) ”
  &&  “ (time <= latest_finish) ”
  &&  “ (0 <= run) ”
  &&  “ (run < duration) ”
  &&  “ (run <= (time - ready )) ”
  &&  “ (AvailableFinish events machine ready duration latest_finish ) ”
  &&  “ (SlotSearchProgress events machine ready duration time run ) ”
  &&  ((((busy + (machine * (8000 * sizeof(INT)))) + (time * sizeof(INT)))) # Int  |-> ((@Znth Z) (time) ((Znth machine events inhabitant)) (0)))
  **  (IntArray.missing_i (busy + (machine * (8000 * sizeof(INT)))) time 0 8000 (Znth machine events inhabitant) )
  **  (IntArray2.missing_i busy machine 0 20 8000 events )
.

(*----- Function reserve_machine_time -----*)

Definition reserve_machine_time_safety_wit_1 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "time" ) )) # Int  |-> time)
  **  (IntArray2.full busy 20 8000 after )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reserve_machine_time_safety_wit_2 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  `(Inhabited (@list Z)) (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (IntArray2.full busy 20 8000 ((@replace_Znth (@list Z)) (machine) (((@replace_Znth Z) (time) (1) ((Znth machine after inhabitant)))) (after)) )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "time" ) )) # Int  |-> time)
|--
  “ ((time + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (time + 1 )) ”
.

Definition reserve_machine_time_safety_wit_3 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  `(Inhabited (@list Z)) (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (IntArray2.full busy 20 8000 ((@replace_Znth (@list Z)) (machine) (((@replace_Znth Z) (time) (1) ((Znth machine after inhabitant)))) (after)) )
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "machine" ) )) # Int  |-> machine)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "time" ) )) # Int  |-> time)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition reserve_machine_time_entail_wit_1 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= start)) (PreH4 : (start <= finish)) (PreH5 : (finish <= 8000)),
  (IntArray2.full busy 20 8000 events )
|--
  EX (after: (@list (@list Z))) ,
  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= start) ”
  &&  “ (start <= finish) ”
  &&  “ (finish <= 8000) ”
  &&  “ (ReservedInterval events after machine start start ) ”
  &&  (IntArray2.full busy 20 8000 after )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (start: Z) (finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= start)) (PreH4 : (start <= finish)) (PreH5 : (finish <= 8000)),
  TT && emp 
|--
  “ (ReservedInterval events events machine start start ) ”
  &&  emp
).

Definition reserve_machine_time_entail_wit_1_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (start: Z) (finish: Z)  (PreH1 : (0 <= machine)) (PreH2 : (machine < 20)) (PreH3 : (0 <= start)) (PreH4 : (start <= finish)) (PreH5 : (finish <= 8000)),
  (ReservedInterval events events machine start start )
.

Definition reserve_machine_time_entail_wit_2 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  `(Inhabited (@list Z)) (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (IntArray2.full busy 20 8000 ((@replace_Znth (@list Z)) (machine) (((@replace_Znth Z) (time) (1) ((Znth machine after inhabitant)))) (after)) )
|--
  EX (after_2: (@list (@list Z))) ,
  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= (time + 1 )) ”
  &&  “ ((time + 1 ) <= finish) ”
  &&  “ (finish <= 8000) ”
  &&  “ (ReservedInterval events after_2 machine start (time + 1 ) ) ”
  &&  (IntArray2.full busy 20 8000 after_2 )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  `(Inhabited (@list Z)) (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  TT && emp 
|--
  “ (ReservedInterval events ((@replace_Znth (@list Z)) (machine) (((@replace_Znth Z) (time) (1) ((Znth machine after inhabitant)))) (after)) machine start (time + 1 ) ) ”
  &&  emp
).

Definition reserve_machine_time_entail_wit_2_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  `(Inhabited (@list Z)) (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (ReservedInterval events ((@replace_Znth (@list Z)) (machine) (((@replace_Znth Z) (time) (1) ((Znth machine after inhabitant)))) (after)) machine start (time + 1 ) )
.

Definition reserve_machine_time_return_wit_1 :=
(
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  (PreH1 : (time >= finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (IntArray2.full busy 20 8000 after )
|--
  EX (after_2: (@list (@list Z))) ,
  “ (ReservedInterval events after_2 machine start finish ) ”
  &&  (IntArray2.full busy 20 8000 after_2 )
) \/
(
forall (events: (@list (@list Z))) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  (PreH1 : (time >= finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  TT && emp 
|--
  “ (ReservedInterval events after machine start finish ) ”
  &&  emp
).

Definition reserve_machine_time_return_wit_1_split_goal_1 :=
forall (events: (@list (@list Z))) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  (PreH1 : (time >= finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (ReservedInterval events after machine start finish )
.

Definition reserve_machine_time_partial_solve_wit_1 :=
forall (events: (@list (@list Z))) (busy: Z) (machine: Z) (start: Z) (finish: Z) (after: (@list (@list Z))) (time: Z)  `(Inhabited (@list Z)) (PreH1 : (time < finish)) (PreH2 : (0 <= machine)) (PreH3 : (machine < 20)) (PreH4 : (0 <= start)) (PreH5 : (start <= time)) (PreH6 : (time <= finish)) (PreH7 : (finish <= 8000)) (PreH8 : (ReservedInterval events after machine start time )),
  (IntArray2.full busy 20 8000 after )
|--
  “ (time < finish) ”
  &&  “ (0 <= machine) ”
  &&  “ (machine < 20) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= time) ”
  &&  “ (time <= finish) ”
  &&  “ (finish <= 8000) ”
  &&  “ (ReservedInterval events after machine start time ) ”
  &&  ((((busy + (machine * (8000 * sizeof(INT)))) + (time * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (busy + (machine * (8000 * sizeof(INT)))) time 0 8000 (Znth machine after inhabitant) )
  **  (IntArray2.missing_i busy machine 0 20 8000 after )
.

(*----- Function schedule_job_operations -----*)

Definition schedule_job_operations_safety_wit_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (initial_ops: (@list Z)) (initial_finishes: (@list Z)) (initial_events: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= machine_count)) (PreH2 : (machine_count < 20)) (PreH3 : (1 <= job_count)) (PreH4 : (job_count < 20)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH6 : forall (job : Z), forall (op : Z), (((((0 <= job) /\ (job < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth job machine_table inhabitant) 0)) /\ ((Znth op (Znth job machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth job duration_table inhabitant) 0))) /\ ((Znth op (Znth job duration_table inhabitant) 0) <= 20)))) (PreH7 : forall (job : Z), (((0 <= job) /\ (job < job_count)) -> ((((@Znth Z) (job) (initial_ops) (0)) = 0) /\ (((@Znth Z) (job) (initial_finishes) (0)) = 0)))) (PreH8 : forall (r : Z), forall (t : Z), (((((0 <= r) /\ (r < machine_count)) /\ (0 <= t)) /\ (t < 8000)) -> ((Znth t (Znth r initial_events inhabitant) 0) = 0))),
  ((( &( "makespan" ) )) # Int  |->_)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 initial_ops )
  **  (IntArray.full job_finish 20 initial_finishes )
  **  (IntArray2.full busy 20 8000 initial_events )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition schedule_job_operations_safety_wit_2 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (initial_ops: (@list Z)) (initial_finishes: (@list Z)) (initial_events: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= machine_count)) (PreH2 : (machine_count < 20)) (PreH3 : (1 <= job_count)) (PreH4 : (job_count < 20)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH6 : forall (job : Z), forall (op : Z), (((((0 <= job) /\ (job < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth job machine_table inhabitant) 0)) /\ ((Znth op (Znth job machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth job duration_table inhabitant) 0))) /\ ((Znth op (Znth job duration_table inhabitant) 0) <= 20)))) (PreH7 : forall (job : Z), (((0 <= job) /\ (job < job_count)) -> ((((@Znth Z) (job) (initial_ops) (0)) = 0) /\ (((@Znth Z) (job) (initial_finishes) (0)) = 0)))) (PreH8 : forall (r : Z), forall (t : Z), (((((0 <= r) /\ (r < machine_count)) /\ (0 <= t)) /\ (t < 8000)) -> ((Znth t (Znth r initial_events inhabitant) 0) = 0))),
  ((( &( "step" ) )) # Int  |->_)
  **  ((( &( "makespan" ) )) # Int  |-> 0)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 initial_ops )
  **  (IntArray.full job_finish 20 initial_finishes )
  **  (IntArray2.full busy 20 8000 initial_events )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition schedule_job_operations_safety_wit_3 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= machine_count)) (PreH2 : (machine_count < 20)) (PreH3 : (1 <= job_count)) (PreH4 : (job_count < 20)) (PreH5 : (0 <= step)) (PreH6 : (step <= (machine_count * job_count ))) (PreH7 : (0 <= makespan)) (PreH8 : (makespan <= (20 * step ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH10 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH11 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ ((machine_count * job_count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (machine_count * job_count )) ”
.

Definition schedule_job_operations_safety_wit_4 :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  ((( &( "job" ) )) # Int  |->_)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (((Znth step orders 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth step orders 0) - 1 )) ”
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  ((( &( "job" ) )) # Int  |->_)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (((Znth step orders 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth step orders 0) - 1 )) ”
).

Definition schedule_job_operations_safety_wit_4_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  ((( &( "job" ) )) # Int  |->_)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (((Znth step orders 0) - 1 ) <= INT_MAX) ”
.

Definition schedule_job_operations_safety_wit_4_split_goal_2 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  ((( &( "job" ) )) # Int  |->_)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ ((INT_MIN) <= ((Znth step orders 0) - 1 )) ”
.

Definition schedule_job_operations_safety_wit_5 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  ((( &( "job" ) )) # Int  |->_)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition schedule_job_operations_safety_wit_6 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |->_)
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 )) ”
.

Definition schedule_job_operations_safety_wit_7 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |->_)
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition schedule_job_operations_safety_wit_8 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |->_)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ ((makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
.

Definition schedule_job_operations_safety_wit_9 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH2 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH3 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH4 : (step < (machine_count * job_count ))) (PreH5 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH6 : (0 <= job)) (PreH7 : (job < job_count)) (PreH8 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH9 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH10 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH11 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH14 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH15 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH16 : (1 <= machine_count)) (PreH17 : (machine_count < 20)) (PreH18 : (1 <= job_count)) (PreH19 : (job_count < 20)) (PreH20 : (0 <= step)) (PreH21 : (step <= (machine_count * job_count ))) (PreH22 : (0 <= makespan)) (PreH23 : (makespan <= (20 * step ))) (PreH24 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH25 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH26 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full busy 20 8000 events )
  **  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |-> retval)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ ((retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
.

Definition schedule_job_operations_safety_wit_10 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH2 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH3 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH4 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH5 : (step < (machine_count * job_count ))) (PreH6 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH7 : (0 <= job)) (PreH8 : (job < job_count)) (PreH9 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH10 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH11 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH12 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH13 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH14 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH15 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH16 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH17 : (1 <= machine_count)) (PreH18 : (machine_count < 20)) (PreH19 : (1 <= job_count)) (PreH20 : (job_count < 20)) (PreH21 : (0 <= step)) (PreH22 : (step <= (machine_count * job_count ))) (PreH23 : (0 <= makespan)) (PreH24 : (makespan <= (20 * step ))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH26 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH27 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full busy 20 8000 after )
  **  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |-> retval)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ (((Znth job ops 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth job ops 0) + 1 )) ”
.

Definition schedule_job_operations_safety_wit_11 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH2 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH3 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH4 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH5 : (step < (machine_count * job_count ))) (PreH6 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH7 : (0 <= job)) (PreH8 : (job < job_count)) (PreH9 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH10 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH11 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH12 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH13 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH14 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH15 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH16 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH17 : (1 <= machine_count)) (PreH18 : (machine_count < 20)) (PreH19 : (1 <= job_count)) (PreH20 : (job_count < 20)) (PreH21 : (0 <= step)) (PreH22 : (step <= (machine_count * job_count ))) (PreH23 : (0 <= makespan)) (PreH24 : (makespan <= (20 * step ))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH26 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH27 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full busy 20 8000 after )
  **  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |-> retval)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition schedule_job_operations_safety_wit_12 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval > makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 ((@replace_Znth Z) (job) (retval) (finishes)) )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "makespan" ) )) # Int  |-> retval)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition schedule_job_operations_safety_wit_13 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval > makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 ((@replace_Znth Z) (job) (retval) (finishes)) )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "makespan" ) )) # Int  |-> retval)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition schedule_job_operations_safety_wit_14 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval <= makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 ((@replace_Znth Z) (job) (retval) (finishes)) )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition schedule_job_operations_safety_wit_15 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval <= makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 ((@replace_Znth Z) (job) (retval) (finishes)) )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition schedule_job_operations_entail_wit_1 :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (initial_ops: (@list Z)) (initial_finishes: (@list Z)) (initial_events: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= machine_count)) (PreH2 : (machine_count < 20)) (PreH3 : (1 <= job_count)) (PreH4 : (job_count < 20)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH6 : forall (job : Z), forall (op : Z), (((((0 <= job) /\ (job < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth job machine_table inhabitant) 0)) /\ ((Znth op (Znth job machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth job duration_table inhabitant) 0))) /\ ((Znth op (Znth job duration_table inhabitant) 0) <= 20)))) (PreH7 : forall (job : Z), (((0 <= job) /\ (job < job_count)) -> ((((@Znth Z) (job) (initial_ops) (0)) = 0) /\ (((@Znth Z) (job) (initial_finishes) (0)) = 0)))) (PreH8 : forall (r : Z), forall (t : Z), (((((0 <= r) /\ (r < machine_count)) /\ (0 <= t)) /\ (t < 8000)) -> ((Znth t (Znth r initial_events inhabitant) 0) = 0))),
  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 initial_ops )
  **  (IntArray.full job_finish 20 initial_finishes )
  **  (IntArray2.full busy 20 8000 initial_events )
|--
  EX (ops: (@list Z))  (finishes: (@list Z))  (events: (@list (@list Z))) ,
  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (machine_count * job_count )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (20 * 0 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table 0 job_count machine_count 0 ops finishes events ) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (initial_ops: (@list Z)) (initial_finishes: (@list Z)) (initial_events: (@list (@list Z))) (machine_count: Z) (job_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= machine_count)) (PreH2 : (machine_count < 20)) (PreH3 : (1 <= job_count)) (PreH4 : (job_count < 20)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH6 : forall (job : Z), forall (op : Z), (((((0 <= job) /\ (job < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth job machine_table inhabitant) 0)) /\ ((Znth op (Znth job machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth job duration_table inhabitant) 0))) /\ ((Znth op (Znth job duration_table inhabitant) 0) <= 20)))) (PreH7 : forall (job : Z), (((0 <= job) /\ (job < job_count)) -> ((((@Znth Z) (job) (initial_ops) (0)) = 0) /\ (((@Znth Z) (job) (initial_finishes) (0)) = 0)))) (PreH8 : forall (r : Z), forall (t : Z), (((((0 <= r) /\ (r < machine_count)) /\ (0 <= t)) /\ (t < 8000)) -> ((Znth t (Znth r initial_events inhabitant) 0) = 0))),
  TT && emp 
|--
  “ (SchedulingProgress orders machine_table duration_table 0 job_count machine_count 0 initial_ops initial_finishes initial_events ) ”
  &&  emp
).

Definition schedule_job_operations_entail_wit_1_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (initial_ops: (@list Z)) (initial_finishes: (@list Z)) (initial_events: (@list (@list Z))) (machine_count: Z) (job_count: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= machine_count)) (PreH2 : (machine_count < 20)) (PreH3 : (1 <= job_count)) (PreH4 : (job_count < 20)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH6 : forall (job : Z), forall (op : Z), (((((0 <= job) /\ (job < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth job machine_table inhabitant) 0)) /\ ((Znth op (Znth job machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth job duration_table inhabitant) 0))) /\ ((Znth op (Znth job duration_table inhabitant) 0) <= 20)))) (PreH7 : forall (job : Z), (((0 <= job) /\ (job < job_count)) -> ((((@Znth Z) (job) (initial_ops) (0)) = 0) /\ (((@Znth Z) (job) (initial_finishes) (0)) = 0)))) (PreH8 : forall (r : Z), forall (t : Z), (((((0 <= r) /\ (r < machine_count)) /\ (0 <= t)) /\ (t < 8000)) -> ((Znth t (Znth r initial_events inhabitant) 0) = 0))),
  (SchedulingProgress orders machine_table duration_table 0 job_count machine_count 0 initial_ops initial_finishes initial_events )
.

Definition schedule_job_operations_entail_wit_2 :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  EX (ops_2: (@list Z))  (finishes_2: (@list Z))  (events_2: (@list (@list Z))) ,
  “ (step < (machine_count * job_count )) ”
  &&  “ (((Znth step orders 0) - 1 ) = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= ((Znth step orders 0) - 1 )) ”
  &&  “ (((Znth step orders 0) - 1 ) < job_count) ”
  &&  “ (0 <= ((@Znth Z) (((Znth step orders 0) - 1 )) (ops_2) (0))) ”
  &&  “ (((@Znth Z) (((Znth step orders 0) - 1 )) (ops_2) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops_2) (0)) (Znth ((Znth step orders 0) - 1 ) machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops_2) (0)) (Znth ((Znth step orders 0) - 1 ) machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops_2) (0)) (Znth ((Znth step orders 0) - 1 ) duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops_2) (0)) (Znth ((Znth step orders 0) - 1 ) duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (((Znth step orders 0) - 1 )) (finishes_2) (0))) ”
  &&  “ (((@Znth Z) (((Znth step orders 0) - 1 )) (finishes_2) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops_2 finishes_2 events_2 ) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops_2 )
  **  (IntArray.full job_finish 20 finishes_2 )
  **  (IntArray2.full busy 20 8000 events_2 )
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  TT && emp 
|--
  “ (((@Znth Z) (((Znth step orders 0) - 1 )) (finishes) (0)) <= makespan) ”
  &&  “ (0 <= ((@Znth Z) (((Znth step orders 0) - 1 )) (finishes) (0))) ”
  &&  “ ((Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) duration_table inhabitant) 0) <= 20) ”
  &&  “ (1 <= (Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) machine_table inhabitant) 0)) ”
  &&  “ (((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) < machine_count) ”
  &&  “ (0 <= ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0))) ”
  &&  “ (((Znth step orders 0) - 1 ) < job_count) ”
  &&  “ (0 <= ((Znth step orders 0) - 1 )) ”
  &&  emp
).

Definition schedule_job_operations_entail_wit_2_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (((@Znth Z) (((Znth step orders 0) - 1 )) (finishes) (0)) <= makespan)
.

Definition schedule_job_operations_entail_wit_2_split_goal_2 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (0 <= ((@Znth Z) (((Znth step orders 0) - 1 )) (finishes) (0)))
.

Definition schedule_job_operations_entail_wit_2_split_goal_3 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  ((Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) duration_table inhabitant) 0) <= 20)
.

Definition schedule_job_operations_entail_wit_2_split_goal_4 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (1 <= (Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) duration_table inhabitant) 0))
.

Definition schedule_job_operations_entail_wit_2_split_goal_5 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  ((Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) machine_table inhabitant) 0) <= machine_count)
.

Definition schedule_job_operations_entail_wit_2_split_goal_6 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (1 <= (Znth ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) (Znth ((Znth step orders 0) - 1 ) machine_table inhabitant) 0))
.

Definition schedule_job_operations_entail_wit_2_split_goal_7 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)) < machine_count)
.

Definition schedule_job_operations_entail_wit_2_split_goal_8 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (0 <= ((@Znth Z) (((Znth step orders 0) - 1 )) (ops) (0)))
.

Definition schedule_job_operations_entail_wit_2_split_goal_9 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (((Znth step orders 0) - 1 ) < job_count)
.

Definition schedule_job_operations_entail_wit_2_split_goal_10 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (0 <= ((Znth step orders 0) - 1 ))
.

Definition schedule_job_operations_entail_wit_3_1 :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval > makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 ((@replace_Znth Z) (job) (retval) (finishes)) )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full order 400 orders )
|--
  EX (ops_2: (@list Z))  (finishes_2: (@list Z))  (events_2: (@list (@list Z))) ,
  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= (machine_count * job_count )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= (20 * (step + 1 ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table (step + 1 ) job_count machine_count retval ops_2 finishes_2 events_2 ) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops_2 )
  **  (IntArray.full job_finish 20 finishes_2 )
  **  (IntArray2.full busy 20 8000 events_2 )
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval > makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  TT && emp 
|--
  “ (SchedulingProgress orders machine_table duration_table (step + 1 ) job_count machine_count retval ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) ((@replace_Znth Z) (job) (retval) (finishes)) after ) ”
  &&  emp
).

Definition schedule_job_operations_entail_wit_3_1_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval > makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (SchedulingProgress orders machine_table duration_table (step + 1 ) job_count machine_count retval ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) ((@replace_Znth Z) (job) (retval) (finishes)) after )
.

Definition schedule_job_operations_entail_wit_3_2 :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval <= makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 ((@replace_Znth Z) (job) (retval) (finishes)) )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full order 400 orders )
|--
  EX (ops_2: (@list Z))  (finishes_2: (@list Z))  (events_2: (@list (@list Z))) ,
  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * (step + 1 ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table (step + 1 ) job_count machine_count makespan ops_2 finishes_2 events_2 ) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops_2 )
  **  (IntArray.full job_finish 20 finishes_2 )
  **  (IntArray2.full busy 20 8000 events_2 )
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval <= makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  TT && emp 
|--
  “ (SchedulingProgress orders machine_table duration_table (step + 1 ) job_count machine_count makespan ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) ((@replace_Znth Z) (job) (retval) (finishes)) after ) ”
  &&  emp
).

Definition schedule_job_operations_entail_wit_3_2_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (retval <= makespan)) (PreH2 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH3 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH4 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH5 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH6 : (step < (machine_count * job_count ))) (PreH7 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH8 : (0 <= job)) (PreH9 : (job < job_count)) (PreH10 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH11 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH14 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH15 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH16 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH17 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH18 : (1 <= machine_count)) (PreH19 : (machine_count < 20)) (PreH20 : (1 <= job_count)) (PreH21 : (job_count < 20)) (PreH22 : (0 <= step)) (PreH23 : (step <= (machine_count * job_count ))) (PreH24 : (0 <= makespan)) (PreH25 : (makespan <= (20 * step ))) (PreH26 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH27 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH28 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (SchedulingProgress orders machine_table duration_table (step + 1 ) job_count machine_count makespan ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) ((@replace_Znth Z) (job) (retval) (finishes)) after )
.

Definition schedule_job_operations_return_wit_1 :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step >= (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  EX (ops_2: (@list Z))  (finishes_2: (@list Z))  (events_2: (@list (@list Z))) ,
  “ (ScheduleResult orders machine_table duration_table (machine_count * job_count ) makespan ) ”
  &&  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops_2 )
  **  (IntArray.full job_finish 20 finishes_2 )
  **  (IntArray2.full busy 20 8000 events_2 )
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step >= (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  TT && emp 
|--
  “ (ScheduleResult orders machine_table duration_table (machine_count * job_count ) makespan ) ”
  &&  emp
).

Definition schedule_job_operations_return_wit_1_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step >= (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (ScheduleResult orders machine_table duration_table (machine_count * job_count ) makespan )
.

Definition schedule_job_operations_partial_solve_wit_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (1 <= machine_count)) (PreH3 : (machine_count < 20)) (PreH4 : (1 <= job_count)) (PreH5 : (job_count < 20)) (PreH6 : (0 <= step)) (PreH7 : (step <= (machine_count * job_count ))) (PreH8 : (0 <= makespan)) (PreH9 : (makespan <= (20 * step ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH11 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH12 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (step < (machine_count * job_count )) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (((order + (step * sizeof(INT)))) # Int  |-> (Znth step orders 0))
  **  (IntArray.missing_i order step 0 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
.

Definition schedule_job_operations_partial_solve_wit_2 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (((next_operation + (job * sizeof(INT)))) # Int  |-> (Znth job ops 0))
  **  (IntArray.missing_i next_operation job 0 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
.

Definition schedule_job_operations_partial_solve_wit_3 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  ((((machines + (job * (20 * sizeof(INT)))) + ((Znth job ops 0) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)))
  **  (IntArray.missing_i (machines + (job * (20 * sizeof(INT)))) (Znth job ops 0) 0 20 (Znth job machine_table inhabitant) )
  **  (IntArray2.missing_i machines job 0 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
.

Definition schedule_job_operations_partial_solve_wit_4 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  ((((durations + (job * (20 * sizeof(INT)))) + ((Znth job ops 0) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray.missing_i (durations + (job * (20 * sizeof(INT)))) (Znth job ops 0) 0 20 (Znth job duration_table inhabitant) )
  **  (IntArray2.missing_i durations job 0 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
.

Definition schedule_job_operations_partial_solve_wit_5 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (((job_finish + (job * sizeof(INT)))) # Int  |-> (Znth job finishes 0))
  **  (IntArray.missing_i job_finish job 0 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full busy 20 8000 events )
.

Definition schedule_job_operations_partial_solve_wit_6_pure :=
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |->_)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (AvailableFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) ) ”
) \/
(
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (makespan <= INT_MAX)) (PreH2 : (job <= INT_MAX)) (PreH3 : (job_count <= INT_MAX)) (PreH4 : (machine_count <= INT_MAX)) (PreH5 : (step <= INT_MAX)) (PreH6 : ((Znth job ops 0) <= INT_MAX)) (PreH7 : ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) <= INT_MAX)) (PreH8 : (((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) <= INT_MAX)) (PreH9 : (makespan >= INT_MIN)) (PreH10 : (job >= INT_MIN)) (PreH11 : (job_count >= INT_MIN)) (PreH12 : (machine_count >= INT_MIN)) (PreH13 : (step >= INT_MIN)) (PreH14 : ((Znth job ops 0) >= INT_MIN)) (PreH15 : ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) >= INT_MIN)) (PreH16 : (((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) >= INT_MIN)) (PreH17 : (step < (machine_count * job_count ))) (PreH18 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH19 : (0 <= job)) (PreH20 : (job < job_count)) (PreH21 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH22 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH23 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH24 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH25 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH26 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH27 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH28 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH29 : (1 <= machine_count)) (PreH30 : (machine_count < 20)) (PreH31 : (1 <= job_count)) (PreH32 : (job_count < 20)) (PreH33 : (0 <= step)) (PreH34 : (step <= (machine_count * job_count ))) (PreH35 : (0 <= makespan)) (PreH36 : (makespan <= (20 * step ))) (PreH37 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH38 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH39 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |->_)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (AvailableFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) ) ”
).

Definition schedule_job_operations_partial_solve_wit_6_pure_split_goal_1 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (makespan <= INT_MAX)) (PreH2 : (job <= INT_MAX)) (PreH3 : (job_count <= INT_MAX)) (PreH4 : (machine_count <= INT_MAX)) (PreH5 : (step <= INT_MAX)) (PreH6 : ((Znth job ops 0) <= INT_MAX)) (PreH7 : ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) <= INT_MAX)) (PreH8 : (((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) <= INT_MAX)) (PreH9 : (makespan >= INT_MIN)) (PreH10 : (job >= INT_MIN)) (PreH11 : (job_count >= INT_MIN)) (PreH12 : (machine_count >= INT_MIN)) (PreH13 : (step >= INT_MIN)) (PreH14 : ((Znth job ops 0) >= INT_MIN)) (PreH15 : ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) >= INT_MIN)) (PreH16 : (((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) >= INT_MIN)) (PreH17 : (step < (machine_count * job_count ))) (PreH18 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH19 : (0 <= job)) (PreH20 : (job < job_count)) (PreH21 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH22 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH23 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH24 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH25 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH26 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH27 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH28 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH29 : (1 <= machine_count)) (PreH30 : (machine_count < 20)) (PreH31 : (1 <= job_count)) (PreH32 : (job_count < 20)) (PreH33 : (0 <= step)) (PreH34 : (step <= (machine_count * job_count ))) (PreH35 : (0 <= makespan)) (PreH36 : (makespan <= (20 * step ))) (PreH37 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH38 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH39 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 finishes )
  **  ((( &( "finish" ) )) # Int  |->_)
  **  (IntArray2.full durations 20 20 duration_table )
  **  ((( &( "duration" ) )) # Int  |-> ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)))
  **  (IntArray2.full machines 20 20 machine_table )
  **  ((( &( "machine" ) )) # Int  |-> (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ))
  **  (IntArray.full next_operation 20 ops )
  **  ((( &( "operation" ) )) # Int  |-> (Znth job ops 0))
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "machine_count" ) )) # Int  |-> machine_count)
  **  ((( &( "job_count" ) )) # Int  |-> job_count)
  **  ((( &( "job" ) )) # Int  |-> job)
  **  ((( &( "makespan" ) )) # Int  |-> makespan)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "machines" ) )) # Ptr  |-> machines)
  **  ((( &( "durations" ) )) # Ptr  |-> durations)
  **  ((( &( "next_operation" ) )) # Ptr  |-> next_operation)
  **  ((( &( "job_finish" ) )) # Ptr  |-> job_finish)
  **  ((( &( "busy" ) )) # Ptr  |-> busy)
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (AvailableFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) ) ”
.

Definition schedule_job_operations_partial_solve_wit_6_aux :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z)  `(Inhabited (@list Z)) (PreH1 : (step < (machine_count * job_count ))) (PreH2 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH3 : (0 <= job)) (PreH4 : (job < job_count)) (PreH5 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH6 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH7 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH8 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH9 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH10 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH11 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH12 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH13 : (1 <= machine_count)) (PreH14 : (machine_count < 20)) (PreH15 : (1 <= job_count)) (PreH16 : (job_count < 20)) (PreH17 : (0 <= step)) (PreH18 : (step <= (machine_count * job_count ))) (PreH19 : (0 <= makespan)) (PreH20 : (makespan <= (20 * step ))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH22 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH23 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
  **  (IntArray2.full busy 20 8000 events )
|--
  “ (0 <= (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) < 20) ”
  &&  “ (0 <= (Znth job finishes 0)) ”
  &&  “ (1 <= ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0))) ”
  &&  “ (((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) <= 20) ”
  &&  “ (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
  &&  “ ((makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= 8000) ”
  &&  “ (AvailableFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) ) ”
  &&  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (IntArray2.full busy 20 8000 events )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
.

Definition schedule_job_operations_partial_solve_wit_6 := schedule_job_operations_partial_solve_wit_6_pure -> schedule_job_operations_partial_solve_wit_6_aux.

Definition schedule_job_operations_partial_solve_wit_7 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH2 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH3 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH4 : (step < (machine_count * job_count ))) (PreH5 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH6 : (0 <= job)) (PreH7 : (job < job_count)) (PreH8 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH9 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH10 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH11 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH12 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH13 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH14 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH15 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH16 : (1 <= machine_count)) (PreH17 : (machine_count < 20)) (PreH18 : (1 <= job_count)) (PreH19 : (job_count < 20)) (PreH20 : (0 <= step)) (PreH21 : (step <= (machine_count * job_count ))) (PreH22 : (0 <= makespan)) (PreH23 : (makespan <= (20 * step ))) (PreH24 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH25 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH26 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full busy 20 8000 events )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
|--
  “ (0 <= (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 )) ”
  &&  “ ((((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) < 20) ”
  &&  “ (0 <= (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
  &&  “ ((retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval) ”
  &&  “ (retval <= 8000) ”
  &&  “ (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval) ”
  &&  “ (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
  &&  “ (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval ) ”
  &&  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (IntArray2.full busy 20 8000 events )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
.

Definition schedule_job_operations_partial_solve_wit_8 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH2 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH3 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH4 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH5 : (step < (machine_count * job_count ))) (PreH6 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH7 : (0 <= job)) (PreH8 : (job < job_count)) (PreH9 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH10 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH11 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH12 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH13 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH14 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH15 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH16 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH17 : (1 <= machine_count)) (PreH18 : (machine_count < 20)) (PreH19 : (1 <= job_count)) (PreH20 : (job_count < 20)) (PreH21 : (0 <= step)) (PreH22 : (step <= (machine_count * job_count ))) (PreH23 : (0 <= makespan)) (PreH24 : (makespan <= (20 * step ))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH26 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH27 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray2.full busy 20 8000 after )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full next_operation 20 ops )
  **  (IntArray.full order 400 orders )
|--
  “ (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval ) ”
  &&  “ (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval) ”
  &&  “ (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
  &&  “ (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval ) ”
  &&  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (((next_operation + (job * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i next_operation job 0 20 ops )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full order 400 orders )
.

Definition schedule_job_operations_partial_solve_wit_9 :=
forall (orders: (@list Z)) (machine_table: (@list (@list Z))) (duration_table: (@list (@list Z))) (machine_count: Z) (job_count: Z) (order: Z) (machines: Z) (durations: Z) (next_operation: Z) (job_finish: Z) (busy: Z) (ops: (@list Z)) (finishes: (@list Z)) (events: (@list (@list Z))) (step: Z) (job: Z) (makespan: Z) (retval: Z) (after: (@list (@list Z)))  `(Inhabited (@list Z)) (PreH1 : (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval )) (PreH2 : (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval)) (PreH3 : (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ))) (PreH4 : (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval )) (PreH5 : (step < (machine_count * job_count ))) (PreH6 : (job = (((@Znth Z) (step) (orders) (0)) - 1 ))) (PreH7 : (0 <= job)) (PreH8 : (job < job_count)) (PreH9 : (0 <= ((@Znth Z) (job) (ops) (0)))) (PreH10 : (((@Znth Z) (job) (ops) (0)) < machine_count)) (PreH11 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0))) (PreH12 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count)) (PreH13 : (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0))) (PreH14 : ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20)) (PreH15 : (0 <= ((@Znth Z) (job) (finishes) (0)))) (PreH16 : (((@Znth Z) (job) (finishes) (0)) <= makespan)) (PreH17 : (1 <= machine_count)) (PreH18 : (machine_count < 20)) (PreH19 : (1 <= job_count)) (PreH20 : (job_count < 20)) (PreH21 : (0 <= step)) (PreH22 : (step <= (machine_count * job_count ))) (PreH23 : (0 <= makespan)) (PreH24 : (makespan <= (20 * step ))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count)))) (PreH26 : forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20)))) (PreH27 : (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events )),
  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray.full job_finish 20 finishes )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full order 400 orders )
|--
  “ (ReservedInterval events after (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (retval - ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) retval ) ”
  &&  “ (((Znth job finishes 0) + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) ) <= retval) ”
  &&  “ (retval <= (makespan + ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) )) ”
  &&  “ (EarliestFinish events (((@Znth Z) ((Znth job ops 0)) ((Znth job machine_table inhabitant)) (0)) - 1 ) (Znth job finishes 0) ((@Znth Z) ((Znth job ops 0)) ((Znth job duration_table inhabitant)) (0)) retval ) ”
  &&  “ (step < (machine_count * job_count )) ”
  &&  “ (job = (((@Znth Z) (step) (orders) (0)) - 1 )) ”
  &&  “ (0 <= job) ”
  &&  “ (job < job_count) ”
  &&  “ (0 <= ((@Znth Z) (job) (ops) (0))) ”
  &&  “ (((@Znth Z) (job) (ops) (0)) < machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job machine_table inhabitant) 0) <= machine_count) ”
  &&  “ (1 <= (Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0)) ”
  &&  “ ((Znth ((@Znth Z) (job) (ops) (0)) (Znth job duration_table inhabitant) 0) <= 20) ”
  &&  “ (0 <= ((@Znth Z) (job) (finishes) (0))) ”
  &&  “ (((@Znth Z) (job) (finishes) (0)) <= makespan) ”
  &&  “ (1 <= machine_count) ”
  &&  “ (machine_count < 20) ”
  &&  “ (1 <= job_count) ”
  &&  “ (job_count < 20) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= (machine_count * job_count )) ”
  &&  “ (0 <= makespan) ”
  &&  “ (makespan <= (20 * step )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (machine_count * job_count ))) -> (((1 <= ((@Znth Z) (i) (orders) (0))) /\ (((@Znth Z) (i) (orders) (0)) <= job_count)) /\ ((JobOccurrences (orders) (((@Znth Z) (i) (orders) (0))) (i)) < machine_count))) ”
  &&  “ forall (j : Z), forall (op : Z), (((((0 <= j) /\ (j < job_count)) /\ (0 <= op)) /\ (op < machine_count)) -> ((((1 <= (Znth op (Znth j machine_table inhabitant) 0)) /\ ((Znth op (Znth j machine_table inhabitant) 0) <= machine_count)) /\ (1 <= (Znth op (Znth j duration_table inhabitant) 0))) /\ ((Znth op (Znth j duration_table inhabitant) 0) <= 20))) ”
  &&  “ (SchedulingProgress orders machine_table duration_table step job_count machine_count makespan ops finishes events ) ”
  &&  (((job_finish + (job * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i job_finish job 0 20 finishes )
  **  (IntArray.full next_operation 20 ((@replace_Znth Z) (job) (((Znth job ops 0) + 1 )) (ops)) )
  **  (IntArray2.full busy 20 8000 after )
  **  (IntArray2.full durations 20 20 duration_table )
  **  (IntArray2.full machines 20 20 machine_table )
  **  (IntArray.full order 400 orders )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_find_earliest_finish_safety_wit_1 : find_earliest_finish_safety_wit_1.
Axiom proof_of_find_earliest_finish_safety_wit_2 : find_earliest_finish_safety_wit_2.
Axiom proof_of_find_earliest_finish_safety_wit_3 : find_earliest_finish_safety_wit_3.
Axiom proof_of_find_earliest_finish_safety_wit_4 : find_earliest_finish_safety_wit_4.
Axiom proof_of_find_earliest_finish_safety_wit_5 : find_earliest_finish_safety_wit_5.
Axiom proof_of_find_earliest_finish_safety_wit_6 : find_earliest_finish_safety_wit_6.
Axiom proof_of_find_earliest_finish_safety_wit_7 : find_earliest_finish_safety_wit_7.
Axiom proof_of_find_earliest_finish_safety_wit_8 : find_earliest_finish_safety_wit_8.
Axiom proof_of_find_earliest_finish_safety_wit_9 : find_earliest_finish_safety_wit_9.
Axiom proof_of_find_earliest_finish_safety_wit_10 : find_earliest_finish_safety_wit_10.
Axiom proof_of_find_earliest_finish_safety_wit_11 : find_earliest_finish_safety_wit_11.
Axiom proof_of_find_earliest_finish_entail_wit_1 : find_earliest_finish_entail_wit_1.
Axiom proof_of_find_earliest_finish_entail_wit_2_1 : find_earliest_finish_entail_wit_2_1.
Axiom proof_of_find_earliest_finish_entail_wit_2_2 : find_earliest_finish_entail_wit_2_2.
Axiom proof_of_find_earliest_finish_return_wit_1 : find_earliest_finish_return_wit_1.
Axiom proof_of_find_earliest_finish_return_wit_2 : find_earliest_finish_return_wit_2.
Axiom proof_of_find_earliest_finish_partial_solve_wit_1 : find_earliest_finish_partial_solve_wit_1.
Axiom proof_of_reserve_machine_time_safety_wit_1 : reserve_machine_time_safety_wit_1.
Axiom proof_of_reserve_machine_time_safety_wit_2 : reserve_machine_time_safety_wit_2.
Axiom proof_of_reserve_machine_time_safety_wit_3 : reserve_machine_time_safety_wit_3.
Axiom proof_of_reserve_machine_time_entail_wit_1 : reserve_machine_time_entail_wit_1.
Axiom proof_of_reserve_machine_time_entail_wit_2 : reserve_machine_time_entail_wit_2.
Axiom proof_of_reserve_machine_time_return_wit_1 : reserve_machine_time_return_wit_1.
Axiom proof_of_reserve_machine_time_partial_solve_wit_1 : reserve_machine_time_partial_solve_wit_1.
Axiom proof_of_schedule_job_operations_safety_wit_1 : schedule_job_operations_safety_wit_1.
Axiom proof_of_schedule_job_operations_safety_wit_2 : schedule_job_operations_safety_wit_2.
Axiom proof_of_schedule_job_operations_safety_wit_3 : schedule_job_operations_safety_wit_3.
Axiom proof_of_schedule_job_operations_safety_wit_4 : schedule_job_operations_safety_wit_4.
Axiom proof_of_schedule_job_operations_safety_wit_5 : schedule_job_operations_safety_wit_5.
Axiom proof_of_schedule_job_operations_safety_wit_6 : schedule_job_operations_safety_wit_6.
Axiom proof_of_schedule_job_operations_safety_wit_7 : schedule_job_operations_safety_wit_7.
Axiom proof_of_schedule_job_operations_safety_wit_8 : schedule_job_operations_safety_wit_8.
Axiom proof_of_schedule_job_operations_safety_wit_9 : schedule_job_operations_safety_wit_9.
Axiom proof_of_schedule_job_operations_safety_wit_10 : schedule_job_operations_safety_wit_10.
Axiom proof_of_schedule_job_operations_safety_wit_11 : schedule_job_operations_safety_wit_11.
Axiom proof_of_schedule_job_operations_safety_wit_12 : schedule_job_operations_safety_wit_12.
Axiom proof_of_schedule_job_operations_safety_wit_13 : schedule_job_operations_safety_wit_13.
Axiom proof_of_schedule_job_operations_safety_wit_14 : schedule_job_operations_safety_wit_14.
Axiom proof_of_schedule_job_operations_safety_wit_15 : schedule_job_operations_safety_wit_15.
Axiom proof_of_schedule_job_operations_entail_wit_1 : schedule_job_operations_entail_wit_1.
Axiom proof_of_schedule_job_operations_entail_wit_2 : schedule_job_operations_entail_wit_2.
Axiom proof_of_schedule_job_operations_entail_wit_3_1 : schedule_job_operations_entail_wit_3_1.
Axiom proof_of_schedule_job_operations_entail_wit_3_2 : schedule_job_operations_entail_wit_3_2.
Axiom proof_of_schedule_job_operations_return_wit_1 : schedule_job_operations_return_wit_1.
Axiom proof_of_schedule_job_operations_partial_solve_wit_1 : schedule_job_operations_partial_solve_wit_1.
Axiom proof_of_schedule_job_operations_partial_solve_wit_2 : schedule_job_operations_partial_solve_wit_2.
Axiom proof_of_schedule_job_operations_partial_solve_wit_3 : schedule_job_operations_partial_solve_wit_3.
Axiom proof_of_schedule_job_operations_partial_solve_wit_4 : schedule_job_operations_partial_solve_wit_4.
Axiom proof_of_schedule_job_operations_partial_solve_wit_5 : schedule_job_operations_partial_solve_wit_5.
Axiom proof_of_schedule_job_operations_partial_solve_wit_6_pure : schedule_job_operations_partial_solve_wit_6_pure.
Axiom proof_of_schedule_job_operations_partial_solve_wit_6 : schedule_job_operations_partial_solve_wit_6.
Axiom proof_of_schedule_job_operations_partial_solve_wit_7 : schedule_job_operations_partial_solve_wit_7.
Axiom proof_of_schedule_job_operations_partial_solve_wit_8 : schedule_job_operations_partial_solve_wit_8.
Axiom proof_of_schedule_job_operations_partial_solve_wit_9 : schedule_job_operations_partial_solve_wit_9.

End VC_Correct.
