From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019 Require Import P5019_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019 Require Import P5019_c_program_spec.
Import P5019_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib.
Local Open Scope sac_scope.

(*----- Function P5019 -----*)

Definition P5019_safety_wit_1 :=
forall (input: (@list Z)) (depth: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (10000)) input )),
  ((( &( "previous" ) )) # Int  |->_)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5019_safety_wit_2 :=
forall (input: (@list Z)) (depth: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (10000)) input )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5019_safety_wit_3 :=
forall (input: (@list Z)) (depth: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (10000)) input )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "previous" ) )) # Int  |-> 0)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5019_safety_wit_4 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (i = 0)) (PreH9 : (previous = 0)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (10000 * i ))) (PreH12 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.ge (10000)) input )),
  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full depth n input )
|--
  “ False ”
.

Definition P5019_safety_wit_5 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + ((Znth i input 0) - previous ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + ((Znth i input 0) - previous ) )) ”
) \/
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + ((Znth i input 0) - previous ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + ((Znth i input 0) - previous ) )) ”
).

Definition P5019_safety_wit_5_split_goal_1 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + ((Znth i input 0) - previous ) ) <= INT_MAX) ”
.

Definition P5019_safety_wit_5_split_goal_2 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (answer + ((Znth i input 0) - previous ) )) ”
.

Definition P5019_safety_wit_6 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth i input 0) - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i input 0) - previous )) ”
.

Definition P5019_safety_wit_7 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + ((Znth i input 0) - previous ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + ((Znth i input 0) - previous ) )) ”
.

Definition P5019_safety_wit_8 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth i input 0) - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i input 0) - previous )) ”
.

Definition P5019_safety_wit_9 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> (answer + ((Znth i input 0) - previous ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P5019_safety_wit_10 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> (answer + ((Znth i input 0) - previous ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5019_safety_wit_11 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> (answer + ((Znth i input 0) - previous ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P5019_safety_wit_12 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> (answer + ((Znth i input 0) - previous ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5019_safety_wit_13 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P5019_safety_wit_14 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5019_safety_wit_15 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P5019_safety_wit_16 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i input 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5019_entail_wit_1 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10000) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) (0) (input)) 0 ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (IntArray.full depth n input )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (10000)) input )),
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Z) (0) (0) (input)) 0 ) ”
  &&  emp
).

Definition P5019_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : ((@Forall Z) (Z.le (0)) input )) (PreH4 : ((@Forall Z) (Z.ge (10000)) input )),
  (MinimumRoadDays ((@sublist Z) (0) (0) (input)) 0 )
.

Definition P5019_entail_wit_2_1 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) <= 10000) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0)) ”
  &&  “ (0 <= (answer + ((Znth i input 0) - previous ) )) ”
  &&  “ ((answer + ((Znth i input 0) - previous ) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) (answer + ((Znth i input 0) - previous ) ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (IntArray.full depth n input )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) (answer + ((Znth i input 0) - previous ) ) ) ”
  &&  “ ((answer + ((Znth i input 0) - previous ) ) <= (10000 * (i + 1 ) )) ”
  &&  “ ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0)) ”
  &&  “ ((Znth i input 0) <= 10000) ”
  &&  emp
).

Definition P5019_entail_wit_2_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) (answer + ((Znth i input 0) - previous ) ) )
.

Definition P5019_entail_wit_2_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  ((answer + ((Znth i input 0) - previous ) ) <= (10000 * (i + 1 ) ))
.

Definition P5019_entail_wit_2_1_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0))
.

Definition P5019_entail_wit_2_1_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  ((Znth i input 0) <= 10000)
.

Definition P5019_entail_wit_2_2 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) <= 10000) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0)) ”
  &&  “ (0 <= (answer + ((Znth i input 0) - previous ) )) ”
  &&  “ ((answer + ((Znth i input 0) - previous ) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) (answer + ((Znth i input 0) - previous ) ) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (IntArray.full depth n input )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Z) (0) ((0 + 1 )) (input)) (answer + ((Znth 0 input 0) - 0 ) ) ) ”
  &&  “ ((answer + ((Znth 0 input 0) - 0 ) ) <= (10000 * (0 + 1 ) )) ”
  &&  “ ((Znth 0 input 0) <= 10000) ”
  &&  emp
).

Definition P5019_entail_wit_2_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (MinimumRoadDays ((@sublist Z) (0) ((0 + 1 )) (input)) (answer + ((Znth 0 input 0) - 0 ) ) )
.

Definition P5019_entail_wit_2_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  ((answer + ((Znth 0 input 0) - 0 ) ) <= (10000 * (0 + 1 ) ))
.

Definition P5019_entail_wit_2_2_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) > previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  ((Znth 0 input 0) <= 10000)
.

Definition P5019_entail_wit_2_3 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) <= 10000) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0)) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (10000 * (i + 1 ) )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) answer ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (IntArray.full depth n input )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) answer ) ”
  &&  “ ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0)) ”
  &&  “ (0 <= (Znth i input 0)) ”
  &&  emp
).

Definition P5019_entail_wit_2_3_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) answer )
.

Definition P5019_entail_wit_2_3_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0))
.

Definition P5019_entail_wit_2_3_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (0 < i)) (PreH10 : (previous = (Znth (i - 1 ) input 0))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (0 <= (Znth i input 0))
.

Definition P5019_entail_wit_2_4 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth i input 0)) ”
  &&  “ ((Znth i input 0) <= 10000) ”
  &&  “ (0 < (i + 1 )) ”
  &&  “ ((Znth i input 0) = (Znth ((i + 1 ) - 1 ) input 0)) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (10000 * (i + 1 ) )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) ((i + 1 )) (input)) answer ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (IntArray.full depth n input )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  TT && emp 
|--
  “ (MinimumRoadDays ((@sublist Z) (0) ((0 + 1 )) (input)) answer ) ”
  &&  “ (0 <= (Znth 0 input 0)) ”
  &&  emp
).

Definition P5019_entail_wit_2_4_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (MinimumRoadDays ((@sublist Z) (0) ((0 + 1 )) (input)) answer )
.

Definition P5019_entail_wit_2_4_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : ((Znth i input 0) <= previous)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= previous)) (PreH8 : (previous <= 10000)) (PreH9 : (i = 0)) (PreH10 : (previous = 0)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (10000 * i ))) (PreH13 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH14 : ((@Forall Z) (Z.le (0)) input )) (PreH15 : ((@Forall Z) (Z.ge (10000)) input )),
  (0 <= (Znth 0 input 0))
.

Definition P5019_return_wit_1 :=
(
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (0 < i)) (PreH9 : (previous = (Znth (i - 1 ) input 0))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (10000 * i ))) (PreH12 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (MinimumRoadDays input answer ) ”
  &&  (IntArray.full depth n input )
) \/
(
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (0 < i)) (PreH9 : (previous = (Znth (i - 1 ) input 0))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (10000 * i ))) (PreH12 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.ge (10000)) input )),
  TT && emp 
|--
  “ (MinimumRoadDays input answer ) ”
  &&  emp
).

Definition P5019_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (0 < i)) (PreH9 : (previous = (Znth (i - 1 ) input 0))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (10000 * i ))) (PreH12 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.ge (10000)) input )),
  (MinimumRoadDays input answer )
.

Definition P5019_partial_solve_wit_1 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (0 < i)) (PreH9 : (previous = (Znth (i - 1 ) input 0))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (10000 * i ))) (PreH12 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous <= 10000) ”
  &&  “ (0 < i) ”
  &&  “ (previous = (Znth (i - 1 ) input 0)) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (10000 * i )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (((depth + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i depth i 0 n input )
.

Definition P5019_partial_solve_wit_2 :=
forall (input: (@list Z)) (depth: Z) (n: Z) (i: Z) (previous: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= previous)) (PreH7 : (previous <= 10000)) (PreH8 : (i = 0)) (PreH9 : (previous = 0)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (10000 * i ))) (PreH12 : (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer )) (PreH13 : ((@Forall Z) (Z.le (0)) input )) (PreH14 : ((@Forall Z) (Z.ge (10000)) input )),
  (IntArray.full depth n input )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= previous) ”
  &&  “ (previous <= 10000) ”
  &&  “ (i = 0) ”
  &&  “ (previous = 0) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (10000 * i )) ”
  &&  “ (MinimumRoadDays ((@sublist Z) (0) (i) (input)) answer ) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (((depth + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i depth i 0 n input )
.

Module Type VC_Correct.


Axiom proof_of_P5019_safety_wit_1 : P5019_safety_wit_1.
Axiom proof_of_P5019_safety_wit_2 : P5019_safety_wit_2.
Axiom proof_of_P5019_safety_wit_3 : P5019_safety_wit_3.
Axiom proof_of_P5019_safety_wit_4 : P5019_safety_wit_4.
Axiom proof_of_P5019_safety_wit_5 : P5019_safety_wit_5.
Axiom proof_of_P5019_safety_wit_6 : P5019_safety_wit_6.
Axiom proof_of_P5019_safety_wit_7 : P5019_safety_wit_7.
Axiom proof_of_P5019_safety_wit_8 : P5019_safety_wit_8.
Axiom proof_of_P5019_safety_wit_9 : P5019_safety_wit_9.
Axiom proof_of_P5019_safety_wit_10 : P5019_safety_wit_10.
Axiom proof_of_P5019_safety_wit_11 : P5019_safety_wit_11.
Axiom proof_of_P5019_safety_wit_12 : P5019_safety_wit_12.
Axiom proof_of_P5019_safety_wit_13 : P5019_safety_wit_13.
Axiom proof_of_P5019_safety_wit_14 : P5019_safety_wit_14.
Axiom proof_of_P5019_safety_wit_15 : P5019_safety_wit_15.
Axiom proof_of_P5019_safety_wit_16 : P5019_safety_wit_16.
Axiom proof_of_P5019_entail_wit_1 : P5019_entail_wit_1.
Axiom proof_of_P5019_entail_wit_2_1 : P5019_entail_wit_2_1.
Axiom proof_of_P5019_entail_wit_2_2 : P5019_entail_wit_2_2.
Axiom proof_of_P5019_entail_wit_2_3 : P5019_entail_wit_2_3.
Axiom proof_of_P5019_entail_wit_2_4 : P5019_entail_wit_2_4.
Axiom proof_of_P5019_return_wit_1 : P5019_return_wit_1.
Axiom proof_of_P5019_partial_solve_wit_1 : P5019_partial_solve_wit_1.
Axiom proof_of_P5019_partial_solve_wit_2 : P5019_partial_solve_wit_2.

End VC_Correct.
