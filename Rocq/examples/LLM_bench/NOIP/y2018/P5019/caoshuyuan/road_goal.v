From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan Require Import road_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan Require Import road_c_program_spec.
Import road_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan.road_lib.
Local Open Scope sac_scope.

(*----- Function minimum_days -----*)

Definition minimum_days_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (depth: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  ((( &( "days" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  (IntArray.full depth n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_days_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (depth: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full depth n l )
  **  ((( &( "days" ) )) # Int64  |-> (Znth 0 l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_days_safety_wit_3 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition minimum_days_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_days_safety_wit_5 :=
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) )) ”
).

Definition minimum_days_safety_wit_5_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) <= INT64_MAX) ”
.

Definition minimum_days_safety_wit_5_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((INT64_MIN) <= (days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) )) ”
.

Definition minimum_days_safety_wit_6 :=
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ (((Znth i l 0) - (Znth (i - 1 ) l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i l 0) - (Znth (i - 1 ) l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ (((Znth i l 0) - (Znth (i - 1 ) l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i l 0) - (Znth (i - 1 ) l 0) )) ”
).

Definition minimum_days_safety_wit_6_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ (((Znth i l 0) - (Znth (i - 1 ) l 0) ) <= INT_MAX) ”
.

Definition minimum_days_safety_wit_6_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((INT_MIN) <= ((Znth i l 0) - (Znth (i - 1 ) l 0) )) ”
.

Definition minimum_days_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition minimum_days_safety_wit_8 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_days_safety_wit_9 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> (days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minimum_days_safety_wit_10 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> (days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_days_safety_wit_11 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) <= (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minimum_days_safety_wit_12 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) <= (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "days" ) )) # Int64  |-> days)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_days_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (depth: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  (IntArray.full depth n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= (Znth 0 l 0)) ”
  &&  “ ((Znth 0 l 0) <= (10000 * 1 )) ”
  &&  “ ((Znth 0 l 0) = (RoadPotential (((@sublist Z) (0) (1) (l))))) ”
  &&  (IntArray.full depth n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  TT && emp 
|--
  “ ((Znth 0 l 0) = (RoadPotential (((@sublist Z) (0) (1) (l))))) ”
  &&  “ ((Znth 0 l 0) <= (10000 * 1 )) ”
  &&  “ (0 <= (Znth 0 l 0)) ”
  &&  emp
).

Definition minimum_days_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  ((Znth 0 l 0) = (RoadPotential (((@sublist Z) (0) (1) (l)))))
.

Definition minimum_days_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  ((Znth 0 l 0) <= (10000 * 1 ))
.

Definition minimum_days_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  (0 <= (Znth 0 l 0))
.

Definition minimum_days_entail_wit_2_1 :=
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= (days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) )) ”
  &&  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) <= (10000 * (i + 1 ) )) ”
  &&  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) = (RoadPotential (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full depth n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) = (RoadPotential (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) <= (10000 * (i + 1 ) )) ”
  &&  emp
).

Definition minimum_days_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) = (RoadPotential (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition minimum_days_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  ((days + ((Znth i l 0) - (Znth (i - 1 ) l 0) ) ) <= (10000 * (i + 1 ) ))
.

Definition minimum_days_entail_wit_2_2 :=
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) <= (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= days) ”
  &&  “ (days <= (10000 * (i + 1 ) )) ”
  &&  “ (days = (RoadPotential (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full depth n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) <= (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (days = (RoadPotential (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition minimum_days_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) <= (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (days = (RoadPotential (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition minimum_days_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ (MinimumRoadDays l days ) ”
  &&  (IntArray.full depth n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (MinimumRoadDays l days ) ”
  &&  emp
).

Definition minimum_days_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (days: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (MinimumRoadDays l days )
.

Definition minimum_days_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (depth: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))),
  (IntArray.full depth n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  (((depth + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i depth 0 0 n l )
.

Definition minimum_days_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= days) ”
  &&  “ (days <= (10000 * i )) ”
  &&  “ (days = (RoadPotential (((@sublist Z) (0) (i) (l))))) ”
  &&  (((depth + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i depth i 0 n l )
.

Definition minimum_days_partial_solve_wit_3 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH8 : (0 <= days)) (PreH9 : (days <= (10000 * i ))) (PreH10 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= days) ”
  &&  “ (days <= (10000 * i )) ”
  &&  “ (days = (RoadPotential (((@sublist Z) (0) (i) (l))))) ”
  &&  (((depth + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) l 0))
  **  (IntArray.missing_i depth (i - 1 ) 0 n l )
.

Definition minimum_days_partial_solve_wit_4 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ ((Znth i l 0) > (Znth (i - 1 ) l 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= days) ”
  &&  “ (days <= (10000 * i )) ”
  &&  “ (days = (RoadPotential (((@sublist Z) (0) (i) (l))))) ”
  &&  (((depth + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i depth i 0 n l )
.

Definition minimum_days_partial_solve_wit_5 :=
forall (l: (@list Z)) (n: Z) (depth: Z) (i: Z) (days: Z)  (PreH1 : ((Znth i l 0) > (Znth (i - 1 ) l 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000)))) (PreH9 : (0 <= days)) (PreH10 : (days <= (10000 * i ))) (PreH11 : (days = (RoadPotential (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full depth n l )
|--
  “ ((Znth i l 0) > (Znth (i - 1 ) l 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (l) (0))) /\ (((@Znth Z) (j) (l) (0)) <= 10000))) ”
  &&  “ (0 <= days) ”
  &&  “ (days <= (10000 * i )) ”
  &&  “ (days = (RoadPotential (((@sublist Z) (0) (i) (l))))) ”
  &&  (((depth + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) l 0))
  **  (IntArray.missing_i depth (i - 1 ) 0 n l )
.

Module Type VC_Correct.


Axiom proof_of_minimum_days_safety_wit_1 : minimum_days_safety_wit_1.
Axiom proof_of_minimum_days_safety_wit_2 : minimum_days_safety_wit_2.
Axiom proof_of_minimum_days_safety_wit_3 : minimum_days_safety_wit_3.
Axiom proof_of_minimum_days_safety_wit_4 : minimum_days_safety_wit_4.
Axiom proof_of_minimum_days_safety_wit_5 : minimum_days_safety_wit_5.
Axiom proof_of_minimum_days_safety_wit_6 : minimum_days_safety_wit_6.
Axiom proof_of_minimum_days_safety_wit_7 : minimum_days_safety_wit_7.
Axiom proof_of_minimum_days_safety_wit_8 : minimum_days_safety_wit_8.
Axiom proof_of_minimum_days_safety_wit_9 : minimum_days_safety_wit_9.
Axiom proof_of_minimum_days_safety_wit_10 : minimum_days_safety_wit_10.
Axiom proof_of_minimum_days_safety_wit_11 : minimum_days_safety_wit_11.
Axiom proof_of_minimum_days_safety_wit_12 : minimum_days_safety_wit_12.
Axiom proof_of_minimum_days_entail_wit_1 : minimum_days_entail_wit_1.
Axiom proof_of_minimum_days_entail_wit_2_1 : minimum_days_entail_wit_2_1.
Axiom proof_of_minimum_days_entail_wit_2_2 : minimum_days_entail_wit_2_2.
Axiom proof_of_minimum_days_return_wit_1 : minimum_days_return_wit_1.
Axiom proof_of_minimum_days_partial_solve_wit_1 : minimum_days_partial_solve_wit_1.
Axiom proof_of_minimum_days_partial_solve_wit_2 : minimum_days_partial_solve_wit_2.
Axiom proof_of_minimum_days_partial_solve_wit_3 : minimum_days_partial_solve_wit_3.
Axiom proof_of_minimum_days_partial_solve_wit_4 : minimum_days_partial_solve_wit_4.
Axiom proof_of_minimum_days_partial_solve_wit_5 : minimum_days_partial_solve_wit_5.

End VC_Correct.
