From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7960 Require Import p7960_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7960 Require Import p7960_c_program_spec.
Import p7960_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7960.p7960_lib.
Local Open Scope sac_scope.

(*----- Function has_seven_digit -----*)

Definition has_seven_digit_safety_wit_1 :=
forall (value: Z) (value_2: Z)  (PreH1 : (0 <= value_2)) (PreH2 : (value_2 <= 10000000)) (PreH3 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_seven_digit_safety_wit_2 :=
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 > 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ ((value_2 <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition has_seven_digit_safety_wit_3 :=
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 > 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition has_seven_digit_safety_wit_4 :=
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 > 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition has_seven_digit_safety_wit_5 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) = 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition has_seven_digit_safety_wit_6 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ ((value_2 <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition has_seven_digit_safety_wit_7 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition has_seven_digit_safety_wit_8 :=
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 <= 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  ((( &( "value" ) )) # Int  |-> value_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition has_seven_digit_entail_wit_1 :=
(
forall (value: Z)  (PreH1 : (0 <= value)) (PreH2 : (value <= 10000000)),
  TT && emp 
|--
  “ (0 <= value) ”
  &&  “ (value <= 10000000) ”
  &&  “ (RemainingDigitsContainSeven value value ) ”
  &&  emp
) \/
(
forall (value: Z)  (PreH1 : (0 <= value)) (PreH2 : (value <= 10000000)),
  TT && emp 
|--
  “ (RemainingDigitsContainSeven value value ) ”
  &&  emp
).

Definition has_seven_digit_entail_wit_1_split_goal_1 :=
forall (value: Z)  (PreH1 : (0 <= value)) (PreH2 : (value <= 10000000)),
  (RemainingDigitsContainSeven value value )
.

Definition has_seven_digit_entail_wit_2 :=
(
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  TT && emp 
|--
  “ (0 <= (value_2 ÷ 10 )) ”
  &&  “ ((value_2 ÷ 10 ) <= 10000000) ”
  &&  “ (RemainingDigitsContainSeven value (value_2 ÷ 10 ) ) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  TT && emp 
|--
  “ (RemainingDigitsContainSeven value (value_2 ÷ 10 ) ) ”
  &&  “ ((value_2 ÷ 10 ) <= 10000000) ”
  &&  “ (0 <= (value_2 ÷ 10 )) ”
  &&  emp
).

Definition has_seven_digit_entail_wit_2_split_goal_1 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  (RemainingDigitsContainSeven value (value_2 ÷ 10 ) )
.

Definition has_seven_digit_entail_wit_2_split_goal_2 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  ((value_2 ÷ 10 ) <= 10000000)
.

Definition has_seven_digit_entail_wit_2_split_goal_3 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) <> 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  (0 <= (value_2 ÷ 10 ))
.

Definition has_seven_digit_return_wit_1 :=
(
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 <= 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((ContainsDecimalSeven value )) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 <= 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  TT && emp 
|--
  “ ~((ContainsDecimalSeven value )) ”
  &&  emp
).

Definition has_seven_digit_return_wit_1_split_goal_1 :=
forall (value: Z) (value_2: Z)  (PreH1 : (value_2 <= 0)) (PreH2 : (0 <= value_2)) (PreH3 : (value_2 <= 10000000)) (PreH4 : (RemainingDigitsContainSeven value value_2 )),
  ~((ContainsDecimalSeven value ))
.

Definition has_seven_digit_return_wit_2 :=
(
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) = 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (ContainsDecimalSeven value ) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) = 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  TT && emp 
|--
  “ (ContainsDecimalSeven value ) ”
  &&  emp
).

Definition has_seven_digit_return_wit_2_split_goal_1 :=
forall (value: Z) (value_2: Z)  (PreH1 : ((value_2 % ( 10 ) ) = 7)) (PreH2 : (value_2 > 0)) (PreH3 : (0 <= value_2)) (PreH4 : (value_2 <= 10000000)) (PreH5 : (RemainingDigitsContainSeven value value_2 )),
  (ContainsDecimalSeven value )
.

(*----- Function build_number_answers -----*)

Definition build_number_answers_safety_wit_1 :=
forall (before_flags: (@list Z)) (before_answers: (@list Z)) (forbidden: Z) (answers: Z)  (PreH1 : forall (number : Z), (((1 <= number) /\ (number <= 10000000)) -> (((@Znth Z) (number) (before_flags) (0)) = 0))),
  ((( &( "seed" ) )) # Int  |->_)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 before_flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_2 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : (1 <= seed)) (PreH2 : (seed <= 10000001)) (PreH3 : (SieveAfterEarlierDivisors flags seed )),
  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (10000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000000) ”
.

Definition build_number_answers_safety_wit_3 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_number_answers_safety_wit_4 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (ContainsDecimalSeven seed )) (PreH3 : ((Znth seed flags 0) = 0)) (PreH4 : (seed <= 10000000)) (PreH5 : (1 <= seed)) (PreH6 : (seed <= 10000001)) (PreH7 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_number_answers_safety_wit_5 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((ContainsDecimalSeven seed ))) (PreH3 : ((Znth seed flags 0) = 0)) (PreH4 : (seed <= 10000000)) (PreH5 : (1 <= seed)) (PreH6 : (seed <= 10000001)) (PreH7 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_number_answers_safety_wit_6 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (ContainsDecimalSeven seed )) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ False ”
.

Definition build_number_answers_safety_wit_7 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((ContainsDecimalSeven seed ))) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ False ”
.

Definition build_number_answers_safety_wit_8 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (1 <= seed)) (PreH2 : (seed <= 10000000)) (PreH3 : (seed <= multiple)) (PreH4 : (multiple <= (10000000 + seed ))) (PreH5 : ((multiple % ( seed ) ) = 0)) (PreH6 : (ContainsDecimalSeven seed )) (PreH7 : (SieveDuringMultiples flags seed multiple )),
  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "multiple" ) )) # Int  |-> multiple)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (10000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000000) ”
.

Definition build_number_answers_safety_wit_9 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "multiple" ) )) # Int  |-> multiple)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_10 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (IntArray.full forbidden 10000001 ((@replace_Znth Z) (multiple) (1) (flags)) )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "multiple" ) )) # Int  |-> multiple)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ ((multiple + seed ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (multiple + seed )) ”
.

Definition build_number_answers_safety_wit_11 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ ((seed + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (seed + 1 )) ”
.

Definition build_number_answers_safety_wit_12 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_13 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((ContainsDecimalSeven seed ))) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ ((seed + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (seed + 1 )) ”
.

Definition build_number_answers_safety_wit_14 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((ContainsDecimalSeven seed ))) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_15 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : ((Znth seed flags 0) <> 0)) (PreH2 : (seed <= 10000000)) (PreH3 : (1 <= seed)) (PreH4 : (seed <= 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ ((seed + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (seed + 1 )) ”
.

Definition build_number_answers_safety_wit_16 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : ((Znth seed flags 0) <> 0)) (PreH2 : (seed <= 10000000)) (PreH3 : (1 <= seed)) (PreH4 : (seed <= 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_17 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  ((( &( "next_reportable" ) )) # Int  |->_)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (10000001 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000001) ”
.

Definition build_number_answers_safety_wit_18 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  ((( &( "number" ) )) # Int  |->_)
  **  ((( &( "next_reportable" ) )) # Int  |-> 10000001)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (10000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000000) ”
.

Definition build_number_answers_safety_wit_19 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : (0 <= number)) (PreH2 : (number <= 10000000)) (PreH3 : (seed = 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH5 : (NextReportableNumber number next_reportable )) (PreH6 : (CompletedAnswerSuffix built_answers number )),
  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> next_reportable)
  **  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_20 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : (number >= 1)) (PreH2 : (0 <= number)) (PreH3 : (number <= 10000000)) (PreH4 : (seed = 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH6 : (NextReportableNumber number next_reportable )) (PreH7 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> next_reportable)
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_number_answers_safety_wit_21 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> next_reportable)
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition build_number_answers_safety_wit_22 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> next_reportable)
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_23 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full answers 10000001 ((@replace_Znth Z) (number) ((-1)) (built_answers)) )
  **  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> next_reportable)
|--
  “ ((number - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (number - 1 )) ”
.

Definition build_number_answers_safety_wit_24 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full answers 10000001 ((@replace_Znth Z) (number) ((-1)) (built_answers)) )
  **  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> next_reportable)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_safety_wit_25 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full answers 10000001 ((@replace_Znth Z) (number) (next_reportable) (built_answers)) )
  **  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> number)
|--
  “ ((number - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (number - 1 )) ”
.

Definition build_number_answers_safety_wit_26 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full answers 10000001 ((@replace_Znth Z) (number) (next_reportable) (built_answers)) )
  **  (IntArray.full forbidden 10000001 flags )
  **  ((( &( "number" ) )) # Int  |-> number)
  **  ((( &( "forbidden" ) )) # Ptr  |-> forbidden)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "seed" ) )) # Int  |-> seed)
  **  ((( &( "next_reportable" ) )) # Int  |-> number)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_number_answers_entail_wit_1 :=
(
forall (before_flags: (@list Z)) (before_answers: (@list Z)) (forbidden: Z) (answers: Z)  (PreH1 : forall (number : Z), (((1 <= number) /\ (number <= 10000000)) -> (((@Znth Z) (number) (before_flags) (0)) = 0))),
  (IntArray.full forbidden 10000001 before_flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags: (@list Z)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags 1 ) ”
  &&  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
) \/
(
forall (before_flags: (@list Z))  (PreH1 : forall (number : Z), (((1 <= number) /\ (number <= 10000000)) -> (((@Znth Z) (number) (before_flags) (0)) = 0))),
  TT && emp 
|--
  “ (SieveAfterEarlierDivisors before_flags 1 ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_1_split_goal_1 :=
forall (before_flags: (@list Z))  (PreH1 : forall (number : Z), (((1 <= number) /\ (number <= 10000000)) -> (((@Znth Z) (number) (before_flags) (0)) = 0))),
  (SieveAfterEarlierDivisors before_flags 1 )
.

Definition build_number_answers_entail_wit_2 :=
(
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ContainsDecimalSeven seed )) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= seed) ”
  &&  “ (seed <= 10000000) ”
  &&  “ (seed <= seed) ”
  &&  “ (seed <= (10000000 + seed )) ”
  &&  “ ((seed % ( seed ) ) = 0) ”
  &&  “ (ContainsDecimalSeven seed ) ”
  &&  “ (SieveDuringMultiples flags_2 seed seed ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 before_answers )
) \/
(
forall (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ContainsDecimalSeven seed )) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  TT && emp 
|--
  “ (SieveDuringMultiples flags seed seed ) ”
  &&  “ ((seed % ( seed ) ) = 0) ”
  &&  emp
).

Definition build_number_answers_entail_wit_2_split_goal_1 :=
forall (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ContainsDecimalSeven seed )) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (SieveDuringMultiples flags seed seed )
.

Definition build_number_answers_entail_wit_2_split_goal_2 :=
forall (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ContainsDecimalSeven seed )) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  ((seed % ( seed ) ) = 0)
.

Definition build_number_answers_entail_wit_3 :=
(
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (IntArray.full forbidden 10000001 ((@replace_Znth Z) (multiple) (1) (flags)) )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= seed) ”
  &&  “ (seed <= 10000000) ”
  &&  “ (seed <= (multiple + seed )) ”
  &&  “ ((multiple + seed ) <= (10000000 + seed )) ”
  &&  “ (((multiple + seed ) % ( seed ) ) = 0) ”
  &&  “ (ContainsDecimalSeven seed ) ”
  &&  “ (SieveDuringMultiples flags_2 seed (multiple + seed ) ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 before_answers )
) \/
(
forall (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  TT && emp 
|--
  “ (SieveDuringMultiples ((@replace_Znth Z) (multiple) (1) (flags)) seed (multiple + seed ) ) ”
  &&  “ (((multiple + seed ) % ( seed ) ) = 0) ”
  &&  emp
).

Definition build_number_answers_entail_wit_3_split_goal_1 :=
forall (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (SieveDuringMultiples ((@replace_Znth Z) (multiple) (1) (flags)) seed (multiple + seed ) )
.

Definition build_number_answers_entail_wit_3_split_goal_2 :=
forall (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (((multiple + seed ) % ( seed ) ) = 0)
.

Definition build_number_answers_entail_wit_4_1 :=
(
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= (seed + 1 )) ”
  &&  “ ((seed + 1 ) <= 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags_2 (seed + 1 ) ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 before_answers )
) \/
(
forall (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  TT && emp 
|--
  “ (SieveAfterEarlierDivisors flags (seed + 1 ) ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_4_1_split_goal_1 :=
forall (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (SieveAfterEarlierDivisors flags (seed + 1 ) )
.

Definition build_number_answers_entail_wit_4_2 :=
(
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((ContainsDecimalSeven seed ))) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= (seed + 1 )) ”
  &&  “ ((seed + 1 ) <= 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags_2 (seed + 1 ) ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 before_answers )
) \/
(
forall (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((ContainsDecimalSeven seed ))) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  TT && emp 
|--
  “ (SieveAfterEarlierDivisors flags (seed + 1 ) ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_4_2_split_goal_1 :=
forall (flags: (@list Z)) (seed: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((ContainsDecimalSeven seed ))) (PreH4 : ((Znth seed flags 0) = 0)) (PreH5 : (seed <= 10000000)) (PreH6 : (1 <= seed)) (PreH7 : (seed <= 10000001)) (PreH8 : (SieveAfterEarlierDivisors flags seed )),
  (SieveAfterEarlierDivisors flags (seed + 1 ) )
.

Definition build_number_answers_entail_wit_4_3 :=
(
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : ((Znth seed flags 0) <> 0)) (PreH2 : (seed <= 10000000)) (PreH3 : (1 <= seed)) (PreH4 : (seed <= 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= (seed + 1 )) ”
  &&  “ ((seed + 1 ) <= 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags_2 (seed + 1 ) ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 before_answers )
) \/
(
forall (flags: (@list Z)) (seed: Z)  (PreH1 : ((Znth seed flags 0) <> 0)) (PreH2 : (seed <= 10000000)) (PreH3 : (1 <= seed)) (PreH4 : (seed <= 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags seed )),
  TT && emp 
|--
  “ (SieveAfterEarlierDivisors flags (seed + 1 ) ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_4_3_split_goal_1 :=
forall (flags: (@list Z)) (seed: Z)  (PreH1 : ((Znth seed flags 0) <> 0)) (PreH2 : (seed <= 10000000)) (PreH3 : (1 <= seed)) (PreH4 : (seed <= 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags seed )),
  (SieveAfterEarlierDivisors flags (seed + 1 ) )
.

Definition build_number_answers_entail_wit_5 :=
(
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  EX (flags_2: (@list Z))  (built_answers: (@list Z)) ,
  “ (0 <= 10000000) ”
  &&  “ (10000000 <= 10000000) ”
  &&  “ (seed = 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags_2 10000001 ) ”
  &&  “ (NextReportableNumber 10000000 10000001 ) ”
  &&  “ (CompletedAnswerSuffix built_answers 10000000 ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 built_answers )
) \/
(
forall (before_answers: (@list Z)) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  TT && emp 
|--
  “ (CompletedAnswerSuffix before_answers 10000000 ) ”
  &&  “ (NextReportableNumber 10000000 10000001 ) ”
  &&  “ (SieveAfterEarlierDivisors flags 10000001 ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_5_split_goal_1 :=
forall (before_answers: (@list Z)) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  (CompletedAnswerSuffix before_answers 10000000 )
.

Definition build_number_answers_entail_wit_5_split_goal_2 :=
forall (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  (NextReportableNumber 10000000 10000001 )
.

Definition build_number_answers_entail_wit_5_split_goal_3 :=
forall (flags: (@list Z)) (seed: Z)  (PreH1 : (seed > 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  (SieveAfterEarlierDivisors flags 10000001 )
.

Definition build_number_answers_entail_wit_6_1 :=
(
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full answers 10000001 ((@replace_Znth Z) (number) ((-1)) (built_answers)) )
  **  (IntArray.full forbidden 10000001 flags )
|--
  EX (flags_2: (@list Z))  (built_answers_2: (@list Z)) ,
  “ (0 <= (number - 1 )) ”
  &&  “ ((number - 1 ) <= 10000000) ”
  &&  “ (seed = 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags_2 10000001 ) ”
  &&  “ (NextReportableNumber (number - 1 ) next_reportable ) ”
  &&  “ (CompletedAnswerSuffix built_answers_2 (number - 1 ) ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 built_answers_2 )
) \/
(
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  TT && emp 
|--
  “ (CompletedAnswerSuffix ((@replace_Znth Z) (number) ((-1)) (built_answers)) (number - 1 ) ) ”
  &&  “ (NextReportableNumber (number - 1 ) next_reportable ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_6_1_split_goal_1 :=
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (CompletedAnswerSuffix ((@replace_Znth Z) (number) ((-1)) (built_answers)) (number - 1 ) )
.

Definition build_number_answers_entail_wit_6_1_split_goal_2 :=
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (NextReportableNumber (number - 1 ) next_reportable )
.

Definition build_number_answers_entail_wit_6_2 :=
(
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full answers 10000001 ((@replace_Znth Z) (number) (next_reportable) (built_answers)) )
  **  (IntArray.full forbidden 10000001 flags )
|--
  EX (flags_2: (@list Z))  (built_answers_2: (@list Z)) ,
  “ (0 <= (number - 1 )) ”
  &&  “ ((number - 1 ) <= 10000000) ”
  &&  “ (seed = 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags_2 10000001 ) ”
  &&  “ (NextReportableNumber (number - 1 ) number ) ”
  &&  “ (CompletedAnswerSuffix built_answers_2 (number - 1 ) ) ”
  &&  (IntArray.full forbidden 10000001 flags_2 )
  **  (IntArray.full answers 10000001 built_answers_2 )
) \/
(
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  TT && emp 
|--
  “ (CompletedAnswerSuffix ((@replace_Znth Z) (number) (next_reportable) (built_answers)) (number - 1 ) ) ”
  &&  “ (NextReportableNumber (number - 1 ) number ) ”
  &&  emp
).

Definition build_number_answers_entail_wit_6_2_split_goal_1 :=
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (CompletedAnswerSuffix ((@replace_Znth Z) (number) (next_reportable) (built_answers)) (number - 1 ) )
.

Definition build_number_answers_entail_wit_6_2_split_goal_2 :=
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (NextReportableNumber (number - 1 ) number )
.

Definition build_number_answers_return_wit_1 :=
(
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : (number < 1)) (PreH2 : (0 <= number)) (PreH3 : (number <= 10000000)) (PreH4 : (seed = 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH6 : (NextReportableNumber number next_reportable )) (PreH7 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 built_answers )
|--
  EX (after_flags: (@list Z))  (after_answers: (@list Z)) ,
  “ (CompletedAnswerSuffix after_answers 0 ) ”
  &&  (IntArray.full forbidden 10000001 after_flags )
  **  (IntArray.full answers 10000001 after_answers )
) \/
(
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : (number < 1)) (PreH2 : (0 <= number)) (PreH3 : (number <= 10000000)) (PreH4 : (seed = 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH6 : (NextReportableNumber number next_reportable )) (PreH7 : (CompletedAnswerSuffix built_answers number )),
  TT && emp 
|--
  “ (CompletedAnswerSuffix built_answers 0 ) ”
  &&  emp
).

Definition build_number_answers_return_wit_1_split_goal_1 :=
forall (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : (number < 1)) (PreH2 : (0 <= number)) (PreH3 : (number <= 10000000)) (PreH4 : (seed = 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH6 : (NextReportableNumber number next_reportable )) (PreH7 : (CompletedAnswerSuffix built_answers number )),
  (CompletedAnswerSuffix built_answers 0 )
.

Definition build_number_answers_partial_solve_wit_1 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : (seed <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000001)) (PreH4 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (seed <= 10000000) ”
  &&  “ (1 <= seed) ”
  &&  “ (seed <= 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags seed ) ”
  &&  (((forbidden + (seed * sizeof(INT)))) # Int  |-> (Znth seed flags 0))
  **  (IntArray.missing_i forbidden seed 0 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
.

Definition build_number_answers_partial_solve_wit_2 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z)  (PreH1 : ((Znth seed flags 0) = 0)) (PreH2 : (seed <= 10000000)) (PreH3 : (1 <= seed)) (PreH4 : (seed <= 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags seed )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (0 <= seed) ”
  &&  “ (seed <= 10000000) ”
  &&  “ ((Znth seed flags 0) = 0) ”
  &&  “ (seed <= 10000000) ”
  &&  “ (1 <= seed) ”
  &&  “ (seed <= 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags seed ) ”
  &&  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
.

Definition build_number_answers_partial_solve_wit_3 :=
forall (before_answers: (@list Z)) (forbidden: Z) (answers: Z) (flags: (@list Z)) (seed: Z) (multiple: Z)  (PreH1 : (multiple <= 10000000)) (PreH2 : (1 <= seed)) (PreH3 : (seed <= 10000000)) (PreH4 : (seed <= multiple)) (PreH5 : (multiple <= (10000000 + seed ))) (PreH6 : ((multiple % ( seed ) ) = 0)) (PreH7 : (ContainsDecimalSeven seed )) (PreH8 : (SieveDuringMultiples flags seed multiple )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
|--
  “ (multiple <= 10000000) ”
  &&  “ (1 <= seed) ”
  &&  “ (seed <= 10000000) ”
  &&  “ (seed <= multiple) ”
  &&  “ (multiple <= (10000000 + seed )) ”
  &&  “ ((multiple % ( seed ) ) = 0) ”
  &&  “ (ContainsDecimalSeven seed ) ”
  &&  “ (SieveDuringMultiples flags seed multiple ) ”
  &&  (((forbidden + (multiple * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i forbidden multiple 0 10000001 flags )
  **  (IntArray.full answers 10000001 before_answers )
.

Definition build_number_answers_partial_solve_wit_4 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : (number >= 1)) (PreH2 : (0 <= number)) (PreH3 : (number <= 10000000)) (PreH4 : (seed = 10000001)) (PreH5 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH6 : (NextReportableNumber number next_reportable )) (PreH7 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ (number >= 1) ”
  &&  “ (0 <= number) ”
  &&  “ (number <= 10000000) ”
  &&  “ (seed = 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags 10000001 ) ”
  &&  “ (NextReportableNumber number next_reportable ) ”
  &&  “ (CompletedAnswerSuffix built_answers number ) ”
  &&  (((forbidden + (number * sizeof(INT)))) # Int  |-> (Znth number flags 0))
  **  (IntArray.missing_i forbidden number 0 10000001 flags )
  **  (IntArray.full answers 10000001 built_answers )
.

Definition build_number_answers_partial_solve_wit_5 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) <> 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ ((Znth number flags 0) <> 0) ”
  &&  “ (number >= 1) ”
  &&  “ (0 <= number) ”
  &&  “ (number <= 10000000) ”
  &&  “ (seed = 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags 10000001 ) ”
  &&  “ (NextReportableNumber number next_reportable ) ”
  &&  “ (CompletedAnswerSuffix built_answers number ) ”
  &&  (((answers + (number * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answers number 0 10000001 built_answers )
  **  (IntArray.full forbidden 10000001 flags )
.

Definition build_number_answers_partial_solve_wit_6 :=
forall (forbidden: Z) (answers: Z) (flags: (@list Z)) (built_answers: (@list Z)) (number: Z) (seed: Z) (next_reportable: Z)  (PreH1 : ((Znth number flags 0) = 0)) (PreH2 : (number >= 1)) (PreH3 : (0 <= number)) (PreH4 : (number <= 10000000)) (PreH5 : (seed = 10000001)) (PreH6 : (SieveAfterEarlierDivisors flags 10000001 )) (PreH7 : (NextReportableNumber number next_reportable )) (PreH8 : (CompletedAnswerSuffix built_answers number )),
  (IntArray.full forbidden 10000001 flags )
  **  (IntArray.full answers 10000001 built_answers )
|--
  “ ((Znth number flags 0) = 0) ”
  &&  “ (number >= 1) ”
  &&  “ (0 <= number) ”
  &&  “ (number <= 10000000) ”
  &&  “ (seed = 10000001) ”
  &&  “ (SieveAfterEarlierDivisors flags 10000001 ) ”
  &&  “ (NextReportableNumber number next_reportable ) ”
  &&  “ (CompletedAnswerSuffix built_answers number ) ”
  &&  (((answers + (number * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i answers number 0 10000001 built_answers )
  **  (IntArray.full forbidden 10000001 flags )
.

(*----- Function number_game_answer -----*)

Definition number_game_answer_return_wit_1 :=
(
forall (built_answers: (@list Z)) (answers: Z) (number: Z)  (PreH1 : (1 <= number)) (PreH2 : (number <= 10000000)) (PreH3 : (CompletedAnswerSuffix built_answers 0 )),
  (IntArray.full answers 10000001 built_answers )
|--
  “ (NumberGameAnswer number (Znth number built_answers 0) ) ”
  &&  (IntArray.full answers 10000001 built_answers )
) \/
(
forall (built_answers: (@list Z)) (number: Z)  (PreH1 : (1 <= number)) (PreH2 : (number <= 10000000)) (PreH3 : (CompletedAnswerSuffix built_answers 0 )),
  TT && emp 
|--
  “ (NumberGameAnswer number (Znth number built_answers 0) ) ”
  &&  emp
).

Definition number_game_answer_return_wit_1_split_goal_1 :=
forall (built_answers: (@list Z)) (number: Z)  (PreH1 : (1 <= number)) (PreH2 : (number <= 10000000)) (PreH3 : (CompletedAnswerSuffix built_answers 0 )),
  (NumberGameAnswer number (Znth number built_answers 0) )
.

Definition number_game_answer_partial_solve_wit_1 :=
forall (built_answers: (@list Z)) (answers: Z) (number: Z)  (PreH1 : (1 <= number)) (PreH2 : (number <= 10000000)) (PreH3 : (CompletedAnswerSuffix built_answers 0 )),
  (IntArray.full answers 10000001 built_answers )
|--
  “ (1 <= number) ”
  &&  “ (number <= 10000000) ”
  &&  “ (CompletedAnswerSuffix built_answers 0 ) ”
  &&  (((answers + (number * sizeof(INT)))) # Int  |-> (Znth number built_answers 0))
  **  (IntArray.missing_i answers number 0 10000001 built_answers )
.

Module Type VC_Correct.


Axiom proof_of_has_seven_digit_safety_wit_1 : has_seven_digit_safety_wit_1.
Axiom proof_of_has_seven_digit_safety_wit_2 : has_seven_digit_safety_wit_2.
Axiom proof_of_has_seven_digit_safety_wit_3 : has_seven_digit_safety_wit_3.
Axiom proof_of_has_seven_digit_safety_wit_4 : has_seven_digit_safety_wit_4.
Axiom proof_of_has_seven_digit_safety_wit_5 : has_seven_digit_safety_wit_5.
Axiom proof_of_has_seven_digit_safety_wit_6 : has_seven_digit_safety_wit_6.
Axiom proof_of_has_seven_digit_safety_wit_7 : has_seven_digit_safety_wit_7.
Axiom proof_of_has_seven_digit_safety_wit_8 : has_seven_digit_safety_wit_8.
Axiom proof_of_has_seven_digit_entail_wit_1 : has_seven_digit_entail_wit_1.
Axiom proof_of_has_seven_digit_entail_wit_2 : has_seven_digit_entail_wit_2.
Axiom proof_of_has_seven_digit_return_wit_1 : has_seven_digit_return_wit_1.
Axiom proof_of_has_seven_digit_return_wit_2 : has_seven_digit_return_wit_2.
Axiom proof_of_build_number_answers_safety_wit_1 : build_number_answers_safety_wit_1.
Axiom proof_of_build_number_answers_safety_wit_2 : build_number_answers_safety_wit_2.
Axiom proof_of_build_number_answers_safety_wit_3 : build_number_answers_safety_wit_3.
Axiom proof_of_build_number_answers_safety_wit_4 : build_number_answers_safety_wit_4.
Axiom proof_of_build_number_answers_safety_wit_5 : build_number_answers_safety_wit_5.
Axiom proof_of_build_number_answers_safety_wit_6 : build_number_answers_safety_wit_6.
Axiom proof_of_build_number_answers_safety_wit_7 : build_number_answers_safety_wit_7.
Axiom proof_of_build_number_answers_safety_wit_8 : build_number_answers_safety_wit_8.
Axiom proof_of_build_number_answers_safety_wit_9 : build_number_answers_safety_wit_9.
Axiom proof_of_build_number_answers_safety_wit_10 : build_number_answers_safety_wit_10.
Axiom proof_of_build_number_answers_safety_wit_11 : build_number_answers_safety_wit_11.
Axiom proof_of_build_number_answers_safety_wit_12 : build_number_answers_safety_wit_12.
Axiom proof_of_build_number_answers_safety_wit_13 : build_number_answers_safety_wit_13.
Axiom proof_of_build_number_answers_safety_wit_14 : build_number_answers_safety_wit_14.
Axiom proof_of_build_number_answers_safety_wit_15 : build_number_answers_safety_wit_15.
Axiom proof_of_build_number_answers_safety_wit_16 : build_number_answers_safety_wit_16.
Axiom proof_of_build_number_answers_safety_wit_17 : build_number_answers_safety_wit_17.
Axiom proof_of_build_number_answers_safety_wit_18 : build_number_answers_safety_wit_18.
Axiom proof_of_build_number_answers_safety_wit_19 : build_number_answers_safety_wit_19.
Axiom proof_of_build_number_answers_safety_wit_20 : build_number_answers_safety_wit_20.
Axiom proof_of_build_number_answers_safety_wit_21 : build_number_answers_safety_wit_21.
Axiom proof_of_build_number_answers_safety_wit_22 : build_number_answers_safety_wit_22.
Axiom proof_of_build_number_answers_safety_wit_23 : build_number_answers_safety_wit_23.
Axiom proof_of_build_number_answers_safety_wit_24 : build_number_answers_safety_wit_24.
Axiom proof_of_build_number_answers_safety_wit_25 : build_number_answers_safety_wit_25.
Axiom proof_of_build_number_answers_safety_wit_26 : build_number_answers_safety_wit_26.
Axiom proof_of_build_number_answers_entail_wit_1 : build_number_answers_entail_wit_1.
Axiom proof_of_build_number_answers_entail_wit_2 : build_number_answers_entail_wit_2.
Axiom proof_of_build_number_answers_entail_wit_3 : build_number_answers_entail_wit_3.
Axiom proof_of_build_number_answers_entail_wit_4_1 : build_number_answers_entail_wit_4_1.
Axiom proof_of_build_number_answers_entail_wit_4_2 : build_number_answers_entail_wit_4_2.
Axiom proof_of_build_number_answers_entail_wit_4_3 : build_number_answers_entail_wit_4_3.
Axiom proof_of_build_number_answers_entail_wit_5 : build_number_answers_entail_wit_5.
Axiom proof_of_build_number_answers_entail_wit_6_1 : build_number_answers_entail_wit_6_1.
Axiom proof_of_build_number_answers_entail_wit_6_2 : build_number_answers_entail_wit_6_2.
Axiom proof_of_build_number_answers_return_wit_1 : build_number_answers_return_wit_1.
Axiom proof_of_build_number_answers_partial_solve_wit_1 : build_number_answers_partial_solve_wit_1.
Axiom proof_of_build_number_answers_partial_solve_wit_2 : build_number_answers_partial_solve_wit_2.
Axiom proof_of_build_number_answers_partial_solve_wit_3 : build_number_answers_partial_solve_wit_3.
Axiom proof_of_build_number_answers_partial_solve_wit_4 : build_number_answers_partial_solve_wit_4.
Axiom proof_of_build_number_answers_partial_solve_wit_5 : build_number_answers_partial_solve_wit_5.
Axiom proof_of_build_number_answers_partial_solve_wit_6 : build_number_answers_partial_solve_wit_6.
Axiom proof_of_number_game_answer_return_wit_1 : number_game_answer_return_wit_1.
Axiom proof_of_number_game_answer_partial_solve_wit_1 : number_game_answer_partial_solve_wit_1.

End VC_Correct.
