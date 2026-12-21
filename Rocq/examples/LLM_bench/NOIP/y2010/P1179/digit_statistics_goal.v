From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1179 Require Import digit_statistics_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1179 Require Import digit_statistics_c_program_spec.
Import digit_statistics_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1179.digit_statistics_lib.
Local Open Scope sac_scope.

(*----- Function count_twos -----*)

Definition count_twos_safety_wit_1 :=
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100000)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_twos_safety_wit_2 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (0 <= x_2)) (PreH2 : (x_2 <= 100000)) (PreH3 : (0 <= count)) (PreH4 : (count <= 6)) (PreH5 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_twos_safety_wit_3 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100000)) (PreH4 : (0 <= count)) (PreH5 : (count <= 6)) (PreH6 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((x_2 <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition count_twos_safety_wit_4 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100000)) (PreH4 : (0 <= count)) (PreH5 : (count <= 6)) (PreH6 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition count_twos_safety_wit_5 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100000)) (PreH4 : (0 <= count)) (PreH5 : (count <= 6)) (PreH6 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_twos_safety_wit_6 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition count_twos_safety_wit_7 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_twos_safety_wit_8 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((x_2 <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition count_twos_safety_wit_9 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition count_twos_safety_wit_10 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((x_2 <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition count_twos_safety_wit_11 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition count_twos_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100000)),
  TT && emp 
|--
  “ (0 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 6) ”
  &&  “ ((0 + (DecimalTwos (x)) ) = (DecimalTwos (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100000)),
  TT && emp 
|--
  “ ((0 + (DecimalTwos (x)) ) = (DecimalTwos (x))) ”
  &&  emp
).

Definition count_twos_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100000)),
  ((0 + (DecimalTwos (x)) ) = (DecimalTwos (x)))
.

Definition count_twos_entail_wit_2_1 :=
(
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  TT && emp 
|--
  “ (0 <= (x_2 ÷ 10 )) ”
  &&  “ ((x_2 ÷ 10 ) <= 100000) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= 6) ”
  &&  “ (((count + 1 ) + (DecimalTwos ((x_2 ÷ 10 ))) ) = (DecimalTwos (x))) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  TT && emp 
|--
  “ (((count + 1 ) + (DecimalTwos ((x_2 ÷ 10 ))) ) = (DecimalTwos (x))) ”
  &&  “ ((count + 1 ) <= 6) ”
  &&  “ ((x_2 ÷ 10 ) <= 100000) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  emp
).

Definition count_twos_entail_wit_2_1_split_goal_1 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  (((count + 1 ) + (DecimalTwos ((x_2 ÷ 10 ))) ) = (DecimalTwos (x)))
.

Definition count_twos_entail_wit_2_1_split_goal_2 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((count + 1 ) <= 6)
.

Definition count_twos_entail_wit_2_1_split_goal_3 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((x_2 ÷ 10 ) <= 100000)
.

Definition count_twos_entail_wit_2_1_split_goal_4 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) = 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  (0 <= (x_2 ÷ 10 ))
.

Definition count_twos_entail_wit_2_2 :=
(
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  TT && emp 
|--
  “ (0 <= (x_2 ÷ 10 )) ”
  &&  “ ((x_2 ÷ 10 ) <= 100000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 6) ”
  &&  “ ((count + (DecimalTwos ((x_2 ÷ 10 ))) ) = (DecimalTwos (x))) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  TT && emp 
|--
  “ ((count + (DecimalTwos ((x_2 ÷ 10 ))) ) = (DecimalTwos (x))) ”
  &&  “ ((x_2 ÷ 10 ) <= 100000) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  emp
).

Definition count_twos_entail_wit_2_2_split_goal_1 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((count + (DecimalTwos ((x_2 ÷ 10 ))) ) = (DecimalTwos (x)))
.

Definition count_twos_entail_wit_2_2_split_goal_2 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  ((x_2 ÷ 10 ) <= 100000)
.

Definition count_twos_entail_wit_2_2_split_goal_3 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : ((x_2 % ( 10 ) ) <> 2)) (PreH2 : (x_2 > 0)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= 100000)) (PreH5 : (0 <= count)) (PreH6 : (count <= 6)) (PreH7 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  (0 <= (x_2 ÷ 10 ))
.

Definition count_twos_return_wit_1 :=
(
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (x_2 <= 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100000)) (PreH4 : (0 <= count)) (PreH5 : (count <= 6)) (PreH6 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  TT && emp 
|--
  “ (count = (DecimalTwos (x))) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 6) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (x_2 <= 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100000)) (PreH4 : (0 <= count)) (PreH5 : (count <= 6)) (PreH6 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  TT && emp 
|--
  “ (count = (DecimalTwos (x))) ”
  &&  emp
).

Definition count_twos_return_wit_1_split_goal_1 :=
forall (x: Z) (x_2: Z) (count: Z)  (PreH1 : (x_2 <= 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100000)) (PreH4 : (0 <= count)) (PreH5 : (count <= 6)) (PreH6 : ((count + (DecimalTwos (x_2)) ) = (DecimalTwos (x)))),
  (count = (DecimalTwos (x)))
.

(*----- Function digit_statistics -----*)

Definition digit_statistics_safety_wit_1 :=
forall (left: Z) (right: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= right)) (PreH3 : (right <= 100000)),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition digit_statistics_safety_wit_2 :=
forall (left: Z) (right: Z) (value: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (DecimalTwos (value)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 6)) (PreH4 : (value <= right)) (PreH5 : (1 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= 100000)) (PreH8 : (left <= value)) (PreH9 : (value <= (right + 1 ))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (6 * (value - left ) ))) (PreH12 : (DigitStatistics left (value - 1 ) answer )),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + retval )) ”
.

Definition digit_statistics_safety_wit_3 :=
forall (left: Z) (right: Z) (value: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (DecimalTwos (value)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 6)) (PreH4 : (value <= right)) (PreH5 : (1 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= 100000)) (PreH8 : (left <= value)) (PreH9 : (value <= (right + 1 ))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (6 * (value - left ) ))) (PreH12 : (DigitStatistics left (value - 1 ) answer )),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ ((value + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value + 1 )) ”
.

Definition digit_statistics_safety_wit_4 :=
forall (left: Z) (right: Z) (value: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (DecimalTwos (value)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 6)) (PreH4 : (value <= right)) (PreH5 : (1 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= 100000)) (PreH8 : (left <= value)) (PreH9 : (value <= (right + 1 ))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (6 * (value - left ) ))) (PreH12 : (DigitStatistics left (value - 1 ) answer )),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition digit_statistics_entail_wit_1 :=
(
forall (left: Z) (right: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= right)) (PreH3 : (right <= 100000)),
  TT && emp 
|--
  “ (1 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= 100000) ”
  &&  “ (left <= left) ”
  &&  “ (left <= (right + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (6 * (left - left ) )) ”
  &&  “ (DigitStatistics left (left - 1 ) 0 ) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= right)) (PreH3 : (right <= 100000)),
  TT && emp 
|--
  “ (DigitStatistics left (left - 1 ) 0 ) ”
  &&  emp
).

Definition digit_statistics_entail_wit_1_split_goal_1 :=
forall (left: Z) (right: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= right)) (PreH3 : (right <= 100000)),
  (DigitStatistics left (left - 1 ) 0 )
.

Definition digit_statistics_entail_wit_2 :=
(
forall (left: Z) (right: Z) (value: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (DecimalTwos (value)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 6)) (PreH4 : (value <= right)) (PreH5 : (1 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= 100000)) (PreH8 : (left <= value)) (PreH9 : (value <= (right + 1 ))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (6 * (value - left ) ))) (PreH12 : (DigitStatistics left (value - 1 ) answer )),
  TT && emp 
|--
  “ (1 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= 100000) ”
  &&  “ (left <= (value + 1 )) ”
  &&  “ ((value + 1 ) <= (right + 1 )) ”
  &&  “ (0 <= (answer + retval )) ”
  &&  “ ((answer + retval ) <= (6 * ((value + 1 ) - left ) )) ”
  &&  “ (DigitStatistics left ((value + 1 ) - 1 ) (answer + retval ) ) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z) (value: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (DecimalTwos (value)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 6)) (PreH4 : (value <= right)) (PreH5 : (1 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= 100000)) (PreH8 : (left <= value)) (PreH9 : (value <= (right + 1 ))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (6 * (value - left ) ))) (PreH12 : (DigitStatistics left (value - 1 ) answer )),
  TT && emp 
|--
  “ (DigitStatistics left ((value + 1 ) - 1 ) (answer + retval ) ) ”
  &&  emp
).

Definition digit_statistics_entail_wit_2_split_goal_1 :=
forall (left: Z) (right: Z) (value: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (DecimalTwos (value)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 6)) (PreH4 : (value <= right)) (PreH5 : (1 <= left)) (PreH6 : (left <= right)) (PreH7 : (right <= 100000)) (PreH8 : (left <= value)) (PreH9 : (value <= (right + 1 ))) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (6 * (value - left ) ))) (PreH12 : (DigitStatistics left (value - 1 ) answer )),
  (DigitStatistics left ((value + 1 ) - 1 ) (answer + retval ) )
.

Definition digit_statistics_return_wit_1 :=
(
forall (left: Z) (right: Z) (value: Z) (answer: Z)  (PreH1 : (value > right)) (PreH2 : (1 <= left)) (PreH3 : (left <= right)) (PreH4 : (right <= 100000)) (PreH5 : (left <= value)) (PreH6 : (value <= (right + 1 ))) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (6 * (value - left ) ))) (PreH9 : (DigitStatistics left (value - 1 ) answer )),
  TT && emp 
|--
  “ (DigitStatistics left right answer ) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z) (value: Z) (answer: Z)  (PreH1 : (value > right)) (PreH2 : (1 <= left)) (PreH3 : (left <= right)) (PreH4 : (right <= 100000)) (PreH5 : (left <= value)) (PreH6 : (value <= (right + 1 ))) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (6 * (value - left ) ))) (PreH9 : (DigitStatistics left (value - 1 ) answer )),
  TT && emp 
|--
  “ (DigitStatistics left right answer ) ”
  &&  emp
).

Definition digit_statistics_return_wit_1_split_goal_1 :=
forall (left: Z) (right: Z) (value: Z) (answer: Z)  (PreH1 : (value > right)) (PreH2 : (1 <= left)) (PreH3 : (left <= right)) (PreH4 : (right <= 100000)) (PreH5 : (left <= value)) (PreH6 : (value <= (right + 1 ))) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (6 * (value - left ) ))) (PreH9 : (DigitStatistics left (value - 1 ) answer )),
  (DigitStatistics left right answer )
.

Definition digit_statistics_partial_solve_wit_1 :=
forall (left: Z) (right: Z) (value: Z) (answer: Z)  (PreH1 : (value <= right)) (PreH2 : (1 <= left)) (PreH3 : (left <= right)) (PreH4 : (right <= 100000)) (PreH5 : (left <= value)) (PreH6 : (value <= (right + 1 ))) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (6 * (value - left ) ))) (PreH9 : (DigitStatistics left (value - 1 ) answer )),
  TT && emp 
|--
  “ (0 <= value) ”
  &&  “ (value <= 100000) ”
  &&  “ (value <= right) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= 100000) ”
  &&  “ (left <= value) ”
  &&  “ (value <= (right + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (6 * (value - left ) )) ”
  &&  “ (DigitStatistics left (value - 1 ) answer ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_count_twos_safety_wit_1 : count_twos_safety_wit_1.
Axiom proof_of_count_twos_safety_wit_2 : count_twos_safety_wit_2.
Axiom proof_of_count_twos_safety_wit_3 : count_twos_safety_wit_3.
Axiom proof_of_count_twos_safety_wit_4 : count_twos_safety_wit_4.
Axiom proof_of_count_twos_safety_wit_5 : count_twos_safety_wit_5.
Axiom proof_of_count_twos_safety_wit_6 : count_twos_safety_wit_6.
Axiom proof_of_count_twos_safety_wit_7 : count_twos_safety_wit_7.
Axiom proof_of_count_twos_safety_wit_8 : count_twos_safety_wit_8.
Axiom proof_of_count_twos_safety_wit_9 : count_twos_safety_wit_9.
Axiom proof_of_count_twos_safety_wit_10 : count_twos_safety_wit_10.
Axiom proof_of_count_twos_safety_wit_11 : count_twos_safety_wit_11.
Axiom proof_of_count_twos_entail_wit_1 : count_twos_entail_wit_1.
Axiom proof_of_count_twos_entail_wit_2_1 : count_twos_entail_wit_2_1.
Axiom proof_of_count_twos_entail_wit_2_2 : count_twos_entail_wit_2_2.
Axiom proof_of_count_twos_return_wit_1 : count_twos_return_wit_1.
Axiom proof_of_digit_statistics_safety_wit_1 : digit_statistics_safety_wit_1.
Axiom proof_of_digit_statistics_safety_wit_2 : digit_statistics_safety_wit_2.
Axiom proof_of_digit_statistics_safety_wit_3 : digit_statistics_safety_wit_3.
Axiom proof_of_digit_statistics_safety_wit_4 : digit_statistics_safety_wit_4.
Axiom proof_of_digit_statistics_entail_wit_1 : digit_statistics_entail_wit_1.
Axiom proof_of_digit_statistics_entail_wit_2 : digit_statistics_entail_wit_2.
Axiom proof_of_digit_statistics_return_wit_1 : digit_statistics_return_wit_1.
Axiom proof_of_digit_statistics_partial_solve_wit_1 : digit_statistics_partial_solve_wit_1.

End VC_Correct.
