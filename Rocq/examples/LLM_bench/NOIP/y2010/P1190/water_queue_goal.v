From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1190 Require Import water_queue_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1190 Require Import water_queue_c_program_spec.
Import water_queue_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1190.water_queue_lib.
Local Open Scope sac_scope.

(*----- Function water_queue -----*)

Definition water_queue_safety_wit_1 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))),
  ((( &( "tap" ) )) # Int  |->_)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  (IntArray.full water n w )
  **  (IntArray.undef_full finish m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_queue_safety_wit_2 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap z )
  **  (IntArray.undef_seg finish tap m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_queue_safety_wit_3 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  (IntArray.seg finish 0 (tap + 1 ) ((@app Z) (z) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg finish (tap + 1 ) m )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_4 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  (IntArray.seg finish 0 (tap + 1 ) ((@app Z) (z) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg finish (tap + 1 ) m )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_5 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  ((( &( "student" ) )) # Int  |->_)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap z )
  **  (IntArray.undef_seg finish tap m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_queue_safety_wit_6 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (student < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student <= n)) (PreH9 : (tap = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH12 : (WaterQueuePrefix w m student f )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_queue_safety_wit_7 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (student < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student <= n)) (PreH9 : (tap = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH12 : (WaterQueuePrefix w m student f )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_8 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : ((Znth tap f 0) < (Znth best f 0))) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= student)) (PreH9 : (student < n)) (PreH10 : (1 <= tap)) (PreH11 : (tap <= m)) (PreH12 : (0 <= best)) (PreH13 : (best < tap)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH17 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_9 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : ((Znth tap f 0) < (Znth best f 0))) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= student)) (PreH9 : (student < n)) (PreH10 : (1 <= tap)) (PreH11 : (tap <= m)) (PreH12 : (0 <= best)) (PreH13 : (best < tap)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH17 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_10 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : ((Znth tap f 0) >= (Znth best f 0))) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= student)) (PreH9 : (student < n)) (PreH10 : (1 <= tap)) (PreH11 : (tap <= m)) (PreH12 : (0 <= best)) (PreH13 : (best < tap)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH17 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_11 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : ((Znth tap f 0) >= (Znth best f 0))) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= student)) (PreH9 : (student < n)) (PreH10 : (1 <= tap)) (PreH11 : (tap <= m)) (PreH12 : (0 <= best)) (PreH13 : (best < tap)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH17 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_12 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth best f 0) + (Znth student w 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth best f 0) + (Znth student w 0) )) ”
) \/
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth best f 0) + (Znth student w 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth best f 0) + (Znth student w 0) )) ”
).

Definition water_queue_safety_wit_12_split_goal_1 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth best f 0) + (Znth student w 0) ) <= INT_MAX) ”
.

Definition water_queue_safety_wit_12_split_goal_2 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth best f 0) + (Znth student w 0) )) ”
.

Definition water_queue_safety_wit_13 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m ((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)) )
  **  (IntArray.full water n w )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((student + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (student + 1 )) ”
.

Definition water_queue_safety_wit_14 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m ((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)) )
  **  (IntArray.full water n w )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_15 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (student >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student <= n)) (PreH9 : (tap = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH12 : (WaterQueuePrefix w m student f )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_queue_safety_wit_16 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (student >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student <= n)) (PreH9 : (tap = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH12 : (WaterQueuePrefix w m student f )),
  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_queue_safety_wit_17 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> (Znth tap f 0))
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_18 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> (Znth tap f 0))
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_19 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> (Znth tap f 0))
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_20 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> (Znth tap f 0))
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_21 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) <= answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_22 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) <= answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_safety_wit_23 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) <= answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
|--
  “ ((tap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tap + 1 )) ”
.

Definition water_queue_safety_wit_24 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) <= answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_queue_entail_wit_1 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (m <= n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))),
  ((( &( "tap" ) )) # Int  |-> 0)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  (IntArray.full water n w )
  **  (IntArray.undef_full finish m )
|--
  EX (z: (@list Z))  (tap: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0)) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap z )
  **  (IntArray.undef_seg finish tap m )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = 0)) ”
  &&  emp
).

Definition water_queue_entail_wit_1_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = 0))
.

Definition water_queue_entail_wit_2 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  (IntArray.seg finish 0 (tap + 1 ) ((@app Z) (z) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg finish (tap + 1 ) m )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  (IntArray.full water n w )
|--
  EX (z_2: (@list Z))  (tap_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap_2)) -> (((@Znth Z) (k) (z_2) (0)) = 0)) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap_2 z_2 )
  **  (IntArray.undef_seg finish tap_2 m )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (z) (((@cons Z) (0) ((@nil Z))))))) = ((tap + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (tap + 1 ))) -> (((@Znth Z) (k) (((@app Z) (z) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  emp
).

Definition water_queue_entail_wit_2_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (z) (((@cons Z) (0) ((@nil Z))))))) = ((tap + 1 ) - 0 ))) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k < (tap + 1 ))) -> (((@Znth Z) (k) (((@app Z) (z) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition water_queue_entail_wit_3 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  ((( &( "student" ) )) # Int  |-> 0)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap z )
  **  (IntArray.undef_seg finish tap m )
|--
  EX (f: (@list Z))  (student: Z)  (tap_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student) ”
  &&  “ (student <= n) ”
  &&  “ (tap_2 = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student )))) ”
  &&  “ (WaterQueuePrefix w m student f ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (((@Zlength Z) (z)) = (tap - 0 ))) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  TT && emp 
|--
  “ (WaterQueuePrefix w m 0 z ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (z) (0))) /\ (((@Znth Z) (k) (z) (0)) <= (100 * 0 )))) ”
  &&  emp
).

Definition water_queue_entail_wit_3_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (((@Zlength Z) (z)) = (tap - 0 ))) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  (WaterQueuePrefix w m 0 z )
.

Definition water_queue_entail_wit_3_split_goal_2 :=
forall (w: (@list Z)) (n: Z) (m: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (((@Zlength Z) (z)) = (tap - 0 ))) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (z) (0))) /\ (((@Znth Z) (k) (z) (0)) <= (100 * 0 ))))
.

Definition water_queue_entail_wit_4 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (student < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student <= n)) (PreH9 : (tap = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH12 : (WaterQueuePrefix w m student f )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> 1)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  EX (f_2: (@list Z))  (student_2: Z)  (tap_2: Z)  (best: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student_2) ”
  &&  “ (student_2 < n) ”
  &&  “ (1 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best < tap_2) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f_2) (0))) /\ (((@Znth Z) (k) (f_2) (0)) <= (100 * student_2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap_2)) -> (((@Znth Z) (best) (f_2) (0)) <= ((@Znth Z) (k) (f_2) (0)))) ”
  &&  “ (WaterQueuePrefix w m student_2 f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (student < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student <= n)) (PreH11 : (tap = m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH14 : (WaterQueuePrefix w m student f )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> (((@Znth Z) (0) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  emp
).

Definition water_queue_entail_wit_4_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (student < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student <= n)) (PreH11 : (tap = m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH14 : (WaterQueuePrefix w m student f )),
  forall (k : Z), (((0 <= k) /\ (k < 1)) -> (((@Znth Z) (0) (f) (0)) <= ((@Znth Z) (k) (f) (0))))
.

Definition water_queue_entail_wit_5_1 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : ((Znth tap f 0) < (Znth best f 0))) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= student)) (PreH9 : (student < n)) (PreH10 : (1 <= tap)) (PreH11 : (tap <= m)) (PreH12 : (0 <= best)) (PreH13 : (best < tap)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH17 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  ((( &( "best" ) )) # Int  |-> tap)
  **  (IntArray.full water n w )
|--
  EX (f_2: (@list Z))  (student_2: Z)  (tap_2: Z)  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student_2) ”
  &&  “ (student_2 < n) ”
  &&  “ (1 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 < tap_2) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f_2) (0))) /\ (((@Znth Z) (k) (f_2) (0)) <= (100 * student_2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap_2)) -> (((@Znth Z) (best_2) (f_2) (0)) <= ((@Znth Z) (k) (f_2) (0)))) ”
  &&  “ (WaterQueuePrefix w m student_2 f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (((@Zlength Z) (f)) = m)) (PreH3 : ((Znth tap f 0) < (Znth best f 0))) (PreH4 : (tap < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 10000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (m <= n)) (PreH10 : (0 <= student)) (PreH11 : (student < n)) (PreH12 : (1 <= tap)) (PreH13 : (tap <= m)) (PreH14 : (0 <= best)) (PreH15 : (best < tap)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH19 : (WaterQueuePrefix w m student f )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (tap + 1 ))) -> (((@Znth Z) (tap) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  emp
).

Definition water_queue_entail_wit_5_1_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (((@Zlength Z) (f)) = m)) (PreH3 : ((Znth tap f 0) < (Znth best f 0))) (PreH4 : (tap < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 10000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (m <= n)) (PreH10 : (0 <= student)) (PreH11 : (student < n)) (PreH12 : (1 <= tap)) (PreH13 : (tap <= m)) (PreH14 : (0 <= best)) (PreH15 : (best < tap)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH19 : (WaterQueuePrefix w m student f )),
  forall (k : Z), (((0 <= k) /\ (k < (tap + 1 ))) -> (((@Znth Z) (tap) (f) (0)) <= ((@Znth Z) (k) (f) (0))))
.

Definition water_queue_entail_wit_5_2 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : ((Znth tap f 0) >= (Znth best f 0))) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= student)) (PreH9 : (student < n)) (PreH10 : (1 <= tap)) (PreH11 : (tap <= m)) (PreH12 : (0 <= best)) (PreH13 : (best < tap)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH17 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full water n w )
|--
  EX (f_2: (@list Z))  (student_2: Z)  (tap_2: Z)  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student_2) ”
  &&  “ (student_2 < n) ”
  &&  “ (1 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 < tap_2) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f_2) (0))) /\ (((@Znth Z) (k) (f_2) (0)) <= (100 * student_2 )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap_2)) -> (((@Znth Z) (best_2) (f_2) (0)) <= ((@Znth Z) (k) (f_2) (0)))) ”
  &&  “ (WaterQueuePrefix w m student_2 f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
.

Definition water_queue_entail_wit_6 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m ((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)) )
  **  (IntArray.full water n w )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> (student + 1 ))
  **  ((( &( "tap" ) )) # Int  |-> tap)
|--
  EX (f_2: (@list Z))  (student_2: Z)  (tap_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student_2) ”
  &&  “ (student_2 <= n) ”
  &&  “ (tap_2 = m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f_2) (0))) /\ (((@Znth Z) (k) (f_2) (0)) <= (100 * student_2 )))) ”
  &&  “ (WaterQueuePrefix w m student_2 f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)))) = m)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student < n)) (PreH11 : (1 <= tap)) (PreH12 : (tap <= m)) (PreH13 : (0 <= best)) (PreH14 : (best < tap)) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH18 : (WaterQueuePrefix w m student f )),
  TT && emp 
|--
  “ (WaterQueuePrefix w m (student + 1 ) ((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f))) (0)) <= (100 * (student + 1 ) )))) ”
  &&  emp
).

Definition water_queue_entail_wit_6_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)))) = m)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student < n)) (PreH11 : (1 <= tap)) (PreH12 : (tap <= m)) (PreH13 : (0 <= best)) (PreH14 : (best < tap)) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH18 : (WaterQueuePrefix w m student f )),
  (WaterQueuePrefix w m (student + 1 ) ((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)) )
.

Definition water_queue_entail_wit_6_split_goal_2 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (((@Zlength Z) (w)) = n)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f)))) = m)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student < n)) (PreH11 : (1 <= tap)) (PreH12 : (tap <= m)) (PreH13 : (0 <= best)) (PreH14 : (best < tap)) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH18 : (WaterQueuePrefix w m student f )),
  forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (best) (((Znth best f 0) + (Znth student w 0) )) (f))) (0)) <= (100 * (student + 1 ) ))))
.

Definition water_queue_entail_wit_7 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (student >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student <= n)) (PreH9 : (tap = m)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH12 : (WaterQueuePrefix w m student f )),
  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "tap" ) )) # Int  |-> 0)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  EX (f_2: (@list Z))  (tap_2: Z)  (student_2: Z)  (answer: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (student_2 = n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f_2) (0))) /\ (((@Znth Z) (k) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap_2)) -> (((@Znth Z) (k) (f_2) (0)) <= answer)) ”
  &&  “ (answer = 0) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (student >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student <= n)) (PreH11 : (tap = m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH14 : (WaterQueuePrefix w m student f )),
  TT && emp 
|--
  “ (WaterQueuePrefix w m n f ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (f) (0)) <= 0)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n )))) ”
  &&  emp
).

Definition water_queue_entail_wit_7_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (student >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student <= n)) (PreH11 : (tap = m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH14 : (WaterQueuePrefix w m student f )),
  (WaterQueuePrefix w m n f )
.

Definition water_queue_entail_wit_7_split_goal_2 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (student >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student <= n)) (PreH11 : (tap = m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH14 : (WaterQueuePrefix w m student f )),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (f) (0)) <= 0))
.

Definition water_queue_entail_wit_7_split_goal_3 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (student: Z) (tap: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (student >= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= student)) (PreH10 : (student <= n)) (PreH11 : (tap = m)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH14 : (WaterQueuePrefix w m student f )),
  forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))
.

Definition water_queue_entail_wit_8_1 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < m)) -> ((0 <= ((@Znth Z) (k_3) (f) (0))) /\ (((@Znth Z) (k_3) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < tap)) -> (((@Znth Z) (k_3) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> (Znth tap f 0))
  **  (IntArray.full water n w )
|--
  (EX (f_2: (@list Z))  (tap_2: Z)  (student_2: Z)  (answer_2: Z)  (k_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (student_2 = n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < m)) -> ((0 <= ((@Znth Z) (k_3) (f_2) (0))) /\ (((@Znth Z) (k_3) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < tap_2)) -> (((@Znth Z) (k_3) (f_2) (0)) <= answer_2)) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 < tap_2) ”
  &&  “ (answer_2 = ((@Znth Z) (k_2) (f_2) (0))) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
  ||
  (EX (f_2: (@list Z))  (tap_3: Z)  (student_3: Z)  (answer_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_3) ”
  &&  “ (tap_3 <= m) ”
  &&  “ (student_3 = n) ”
  &&  “ (0 <= answer_3) ”
  &&  “ (answer_3 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < m)) -> ((0 <= ((@Znth Z) (k_3) (f_2) (0))) /\ (((@Znth Z) (k_3) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < tap_3)) -> (((@Znth Z) (k_3) (f_2) (0)) <= answer_3)) ”
  &&  “ (answer_3 = 0) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_3)
  **  ((( &( "student" ) )) # Int  |-> student_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_3)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
.

Definition water_queue_entail_wit_8_2 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> (Znth tap f 0))
  **  (IntArray.full water n w )
|--
  (EX (f_2: (@list Z))  (tap_2: Z)  (student_2: Z)  (answer_2: Z)  (k: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (student_2 = n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f_2) (0))) /\ (((@Znth Z) (k_2) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap_2)) -> (((@Znth Z) (k_2) (f_2) (0)) <= answer_2)) ”
  &&  “ (0 <= k) ”
  &&  “ (k < tap_2) ”
  &&  “ (answer_2 = ((@Znth Z) (k) (f_2) (0))) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
  ||
  (EX (f_2: (@list Z))  (tap_3: Z)  (student_3: Z)  (answer_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_3) ”
  &&  “ (tap_3 <= m) ”
  &&  “ (student_3 = n) ”
  &&  “ (0 <= answer_3) ”
  &&  “ (answer_3 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f_2) (0))) /\ (((@Znth Z) (k_2) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap_3)) -> (((@Znth Z) (k_2) (f_2) (0)) <= answer_3)) ”
  &&  “ (answer_3 = 0) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_3)
  **  ((( &( "student" ) )) # Int  |-> student_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_3)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
.

Definition water_queue_entail_wit_8_3 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) <= answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < m)) -> ((0 <= ((@Znth Z) (k_3) (f) (0))) /\ (((@Znth Z) (k_3) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < tap)) -> (((@Znth Z) (k_3) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
|--
  (EX (f_2: (@list Z))  (tap_2: Z)  (student_2: Z)  (answer_2: Z)  (k_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (student_2 = n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < m)) -> ((0 <= ((@Znth Z) (k_3) (f_2) (0))) /\ (((@Znth Z) (k_3) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < tap_2)) -> (((@Znth Z) (k_3) (f_2) (0)) <= answer_2)) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 < tap_2) ”
  &&  “ (answer_2 = ((@Znth Z) (k_2) (f_2) (0))) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
  ||
  (EX (f_2: (@list Z))  (tap_3: Z)  (student_3: Z)  (answer_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_3) ”
  &&  “ (tap_3 <= m) ”
  &&  “ (student_3 = n) ”
  &&  “ (0 <= answer_3) ”
  &&  “ (answer_3 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < m)) -> ((0 <= ((@Znth Z) (k_3) (f_2) (0))) /\ (((@Znth Z) (k_3) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_3 : Z), (((0 <= k_3) /\ (k_3 < tap_3)) -> (((@Znth Z) (k_3) (f_2) (0)) <= answer_3)) ”
  &&  “ (answer_3 = 0) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_3)
  **  ((( &( "student" ) )) # Int  |-> student_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_3)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
.

Definition water_queue_entail_wit_8_4 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) <= answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> (tap + 1 ))
  **  ((( &( "student" ) )) # Int  |-> student)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full water n w )
|--
  (EX (f_2: (@list Z))  (tap_2: Z)  (student_2: Z)  (answer_2: Z)  (k: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_2) ”
  &&  “ (tap_2 <= m) ”
  &&  “ (student_2 = n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f_2) (0))) /\ (((@Znth Z) (k_2) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap_2)) -> (((@Znth Z) (k_2) (f_2) (0)) <= answer_2)) ”
  &&  “ (0 <= k) ”
  &&  “ (k < tap_2) ”
  &&  “ (answer_2 = ((@Znth Z) (k) (f_2) (0))) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_2)
  **  ((( &( "student" ) )) # Int  |-> student_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
  ||
  (EX (f_2: (@list Z))  (tap_3: Z)  (student_3: Z)  (answer_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap_3) ”
  &&  “ (tap_3 <= m) ”
  &&  “ (student_3 = n) ”
  &&  “ (0 <= answer_3) ”
  &&  “ (answer_3 <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f_2) (0))) /\ (((@Znth Z) (k_2) (f_2) (0)) <= (100 * n )))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap_3)) -> (((@Znth Z) (k_2) (f_2) (0)) <= answer_3)) ”
  &&  “ (answer_3 = 0) ”
  &&  “ (WaterQueuePrefix w m n f_2 ) ”
  &&  ((( &( "water" ) )) # Ptr  |-> water)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "finish" ) )) # Ptr  |-> finish)
  **  ((( &( "tap" ) )) # Int  |-> tap_3)
  **  ((( &( "student" ) )) # Int  |-> student_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_3)
  **  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 ))
.

Definition water_queue_return_wit_1 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : (student = n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (100 * n ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH15 : (0 <= k)) (PreH16 : (k < tap)) (PreH17 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH18 : (WaterQueuePrefix w m n f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  EX (f_2: (@list Z)) ,
  “ (WaterQueueSpec w m answer ) ”
  &&  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (student = n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= (100 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH16 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH17 : (0 <= k)) (PreH18 : (k < tap)) (PreH19 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH20 : (WaterQueuePrefix w m n f )),
  TT && emp 
|--
  “ (WaterQueueSpec w m answer ) ”
  &&  emp
).

Definition water_queue_return_wit_1_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (student = n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= (100 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH16 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH17 : (0 <= k)) (PreH18 : (k < tap)) (PreH19 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH20 : (WaterQueuePrefix w m n f )),
  (WaterQueueSpec w m answer )
.

Definition water_queue_return_wit_2 :=
(
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : (student = n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (100 * n ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH15 : (answer = 0)) (PreH16 : (WaterQueuePrefix w m n f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  EX (f_2: (@list Z)) ,
  “ (WaterQueueSpec w m answer ) ”
  &&  (IntArray.full water n w )
  **  (IntArray.full finish m f_2 )
) \/
(
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (student = n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= (100 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH17 : (answer = 0)) (PreH18 : (WaterQueuePrefix w m n f )),
  TT && emp 
|--
  “ (WaterQueueSpec w m 0 ) ”
  &&  emp
).

Definition water_queue_return_wit_2_split_goal_1 :=
forall (w: (@list Z)) (n: Z) (m: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (f)) = m)) (PreH2 : (((@Zlength Z) (w)) = n)) (PreH3 : (tap >= m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 10000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (m <= n)) (PreH9 : (0 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (student = n)) (PreH12 : (0 <= answer)) (PreH13 : (answer <= (100 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH17 : (answer = 0)) (PreH18 : (WaterQueuePrefix w m n f )),
  (WaterQueueSpec w m 0 )
.

Definition water_queue_partial_solve_wit_1 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (z: (@list Z)) (tap: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0))),
  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap z )
  **  (IntArray.undef_seg finish tap m )
|--
  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (z) (0)) = 0)) ”
  &&  (((finish + (tap * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg finish (tap + 1 ) m )
  **  (IntArray.full water n w )
  **  (IntArray.seg finish 0 tap z )
.

Definition water_queue_partial_solve_wit_2 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student) ”
  &&  “ (student < n) ”
  &&  “ (1 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best < tap) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  “ (WaterQueuePrefix w m student f ) ”
  &&  (((finish + (tap * sizeof(INT)))) # Int  |-> (Znth tap f 0))
  **  (IntArray.missing_i finish tap 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_3 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  (IntArray.full water n w )
|--
  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student) ”
  &&  “ (student < n) ”
  &&  “ (1 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best < tap) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  “ (WaterQueuePrefix w m student f ) ”
  &&  (((finish + (best * sizeof(INT)))) # Int  |-> (Znth best f 0))
  **  (IntArray.missing_i finish best 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_4 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (tap >= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student) ”
  &&  “ (student < n) ”
  &&  “ (1 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best < tap) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  “ (WaterQueuePrefix w m student f ) ”
  &&  (((finish + (best * sizeof(INT)))) # Int  |-> (Znth best f 0))
  **  (IntArray.missing_i finish best 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_5 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full finish m f )
  **  (IntArray.full water n w )
|--
  “ (tap >= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student) ”
  &&  “ (student < n) ”
  &&  “ (1 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best < tap) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  “ (WaterQueuePrefix w m student f ) ”
  &&  (((water + (student * sizeof(INT)))) # Int  |-> (Znth student w 0))
  **  (IntArray.missing_i water student 0 n w )
  **  (IntArray.full finish m f )
.

Definition water_queue_partial_solve_wit_6 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (student: Z) (tap: Z) (best: Z)  (PreH1 : (tap >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= student)) (PreH8 : (student < n)) (PreH9 : (1 <= tap)) (PreH10 : (tap <= m)) (PreH11 : (0 <= best)) (PreH12 : (best < tap)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0))))) (PreH16 : (WaterQueuePrefix w m student f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (tap >= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= student) ”
  &&  “ (student < n) ”
  &&  “ (1 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (0 <= best) ”
  &&  “ (best < tap) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * student )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (best) (f) (0)) <= ((@Znth Z) (k) (f) (0)))) ”
  &&  “ (WaterQueuePrefix w m student f ) ”
  &&  (((finish + (best * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i finish best 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_7 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : (student = n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (100 * n ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH15 : (0 <= k)) (PreH16 : (k < tap)) (PreH17 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH18 : (WaterQueuePrefix w m n f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (student = n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n )))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer)) ”
  &&  “ (0 <= k) ”
  &&  “ (k < tap) ”
  &&  “ (answer = ((@Znth Z) (k) (f) (0))) ”
  &&  “ (WaterQueuePrefix w m n f ) ”
  &&  (((finish + (tap * sizeof(INT)))) # Int  |-> (Znth tap f 0))
  **  (IntArray.missing_i finish tap 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_8 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : (tap < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (m <= n)) (PreH7 : (0 <= tap)) (PreH8 : (tap <= m)) (PreH9 : (student = n)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (100 * n ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH15 : (answer = 0)) (PreH16 : (WaterQueuePrefix w m n f )),
  (IntArray.full water n w )
  **  (IntArray.full finish m f )
|--
  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (student = n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer)) ”
  &&  “ (answer = 0) ”
  &&  “ (WaterQueuePrefix w m n f ) ”
  &&  (((finish + (tap * sizeof(INT)))) # Int  |-> (Znth tap f 0))
  **  (IntArray.missing_i finish tap 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_9 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z) (k: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer))) (PreH16 : (0 <= k)) (PreH17 : (k < tap)) (PreH18 : (answer = ((@Znth Z) (k) (f) (0)))) (PreH19 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  (IntArray.full water n w )
|--
  “ ((Znth tap f 0) > answer) ”
  &&  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (student = n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < m)) -> ((0 <= ((@Znth Z) (k_2) (f) (0))) /\ (((@Znth Z) (k_2) (f) (0)) <= (100 * n )))) ”
  &&  “ forall (k_2 : Z), (((0 <= k_2) /\ (k_2 < tap)) -> (((@Znth Z) (k_2) (f) (0)) <= answer)) ”
  &&  “ (0 <= k) ”
  &&  “ (k < tap) ”
  &&  “ (answer = ((@Znth Z) (k) (f) (0))) ”
  &&  “ (WaterQueuePrefix w m n f ) ”
  &&  (((finish + (tap * sizeof(INT)))) # Int  |-> (Znth tap f 0))
  **  (IntArray.missing_i finish tap 0 m f )
  **  (IntArray.full water n w )
.

Definition water_queue_partial_solve_wit_10 :=
forall (w: (@list Z)) (water: Z) (n: Z) (m: Z) (finish: Z) (f: (@list Z)) (tap: Z) (student: Z) (answer: Z)  (PreH1 : ((Znth tap f 0) > answer)) (PreH2 : (tap < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (m <= n)) (PreH8 : (0 <= tap)) (PreH9 : (tap <= m)) (PreH10 : (student = n)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (100 * n ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n ))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer))) (PreH16 : (answer = 0)) (PreH17 : (WaterQueuePrefix w m n f )),
  (IntArray.full finish m f )
  **  (IntArray.full water n w )
|--
  “ ((Znth tap f 0) > answer) ”
  &&  “ (tap < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= tap) ”
  &&  “ (tap <= m) ”
  &&  “ (student = n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (100 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (f) (0))) /\ (((@Znth Z) (k) (f) (0)) <= (100 * n )))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < tap)) -> (((@Znth Z) (k) (f) (0)) <= answer)) ”
  &&  “ (answer = 0) ”
  &&  “ (WaterQueuePrefix w m n f ) ”
  &&  (((finish + (tap * sizeof(INT)))) # Int  |-> (Znth tap f 0))
  **  (IntArray.missing_i finish tap 0 m f )
  **  (IntArray.full water n w )
.

Module Type VC_Correct.


Axiom proof_of_water_queue_safety_wit_1 : water_queue_safety_wit_1.
Axiom proof_of_water_queue_safety_wit_2 : water_queue_safety_wit_2.
Axiom proof_of_water_queue_safety_wit_3 : water_queue_safety_wit_3.
Axiom proof_of_water_queue_safety_wit_4 : water_queue_safety_wit_4.
Axiom proof_of_water_queue_safety_wit_5 : water_queue_safety_wit_5.
Axiom proof_of_water_queue_safety_wit_6 : water_queue_safety_wit_6.
Axiom proof_of_water_queue_safety_wit_7 : water_queue_safety_wit_7.
Axiom proof_of_water_queue_safety_wit_8 : water_queue_safety_wit_8.
Axiom proof_of_water_queue_safety_wit_9 : water_queue_safety_wit_9.
Axiom proof_of_water_queue_safety_wit_10 : water_queue_safety_wit_10.
Axiom proof_of_water_queue_safety_wit_11 : water_queue_safety_wit_11.
Axiom proof_of_water_queue_safety_wit_12 : water_queue_safety_wit_12.
Axiom proof_of_water_queue_safety_wit_13 : water_queue_safety_wit_13.
Axiom proof_of_water_queue_safety_wit_14 : water_queue_safety_wit_14.
Axiom proof_of_water_queue_safety_wit_15 : water_queue_safety_wit_15.
Axiom proof_of_water_queue_safety_wit_16 : water_queue_safety_wit_16.
Axiom proof_of_water_queue_safety_wit_17 : water_queue_safety_wit_17.
Axiom proof_of_water_queue_safety_wit_18 : water_queue_safety_wit_18.
Axiom proof_of_water_queue_safety_wit_19 : water_queue_safety_wit_19.
Axiom proof_of_water_queue_safety_wit_20 : water_queue_safety_wit_20.
Axiom proof_of_water_queue_safety_wit_21 : water_queue_safety_wit_21.
Axiom proof_of_water_queue_safety_wit_22 : water_queue_safety_wit_22.
Axiom proof_of_water_queue_safety_wit_23 : water_queue_safety_wit_23.
Axiom proof_of_water_queue_safety_wit_24 : water_queue_safety_wit_24.
Axiom proof_of_water_queue_entail_wit_1 : water_queue_entail_wit_1.
Axiom proof_of_water_queue_entail_wit_2 : water_queue_entail_wit_2.
Axiom proof_of_water_queue_entail_wit_3 : water_queue_entail_wit_3.
Axiom proof_of_water_queue_entail_wit_4 : water_queue_entail_wit_4.
Axiom proof_of_water_queue_entail_wit_5_1 : water_queue_entail_wit_5_1.
Axiom proof_of_water_queue_entail_wit_5_2 : water_queue_entail_wit_5_2.
Axiom proof_of_water_queue_entail_wit_6 : water_queue_entail_wit_6.
Axiom proof_of_water_queue_entail_wit_7 : water_queue_entail_wit_7.
Axiom proof_of_water_queue_entail_wit_8_1 : water_queue_entail_wit_8_1.
Axiom proof_of_water_queue_entail_wit_8_2 : water_queue_entail_wit_8_2.
Axiom proof_of_water_queue_entail_wit_8_3 : water_queue_entail_wit_8_3.
Axiom proof_of_water_queue_entail_wit_8_4 : water_queue_entail_wit_8_4.
Axiom proof_of_water_queue_return_wit_1 : water_queue_return_wit_1.
Axiom proof_of_water_queue_return_wit_2 : water_queue_return_wit_2.
Axiom proof_of_water_queue_partial_solve_wit_1 : water_queue_partial_solve_wit_1.
Axiom proof_of_water_queue_partial_solve_wit_2 : water_queue_partial_solve_wit_2.
Axiom proof_of_water_queue_partial_solve_wit_3 : water_queue_partial_solve_wit_3.
Axiom proof_of_water_queue_partial_solve_wit_4 : water_queue_partial_solve_wit_4.
Axiom proof_of_water_queue_partial_solve_wit_5 : water_queue_partial_solve_wit_5.
Axiom proof_of_water_queue_partial_solve_wit_6 : water_queue_partial_solve_wit_6.
Axiom proof_of_water_queue_partial_solve_wit_7 : water_queue_partial_solve_wit_7.
Axiom proof_of_water_queue_partial_solve_wit_8 : water_queue_partial_solve_wit_8.
Axiom proof_of_water_queue_partial_solve_wit_9 : water_queue_partial_solve_wit_9.
Axiom proof_of_water_queue_partial_solve_wit_10 : water_queue_partial_solve_wit_10.

End VC_Correct.
