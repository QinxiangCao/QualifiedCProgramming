From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2010 Require Import paldates_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2010 Require Import paldates_c_program_spec.
Import paldates_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2010.paldates_lib.
Local Open Scope sac_scope.

(*----- Function reverse_year -----*)

Definition reverse_year_safety_wit_1 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) )) ”
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) )) ”
).

Definition reverse_year_safety_wit_1_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) <= INT_MAX) ”
.

Definition reverse_year_safety_wit_1_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((INT_MIN) <= (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) )) ”
.

Definition reverse_year_safety_wit_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((year <> (INT_MIN)) \/ (1000 <> (-1))) ”
  &&  “ (1000 <> 0) ”
.

Definition reverse_year_safety_wit_3 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) )) ”
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) )) ”
).

Definition reverse_year_safety_wit_3_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) <= INT_MAX) ”
.

Definition reverse_year_safety_wit_3_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((INT_MIN) <= ((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) )) ”
.

Definition reverse_year_safety_wit_4 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year ÷ 100 ) % ( 10 ) ) * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((year ÷ 100 ) % ( 10 ) ) * 10 )) ”
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year ÷ 100 ) % ( 10 ) ) * 10 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((year ÷ 100 ) % ( 10 ) ) * 10 )) ”
).

Definition reverse_year_safety_wit_4_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year ÷ 100 ) % ( 10 ) ) * 10 ) <= INT_MAX) ”
.

Definition reverse_year_safety_wit_4_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((INT_MIN) <= (((year ÷ 100 ) % ( 10 ) ) * 10 )) ”
.

Definition reverse_year_safety_wit_5 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((year ÷ 100 ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition reverse_year_safety_wit_6 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((year <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition reverse_year_safety_wit_7 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) )) ”
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) )) ”
).

Definition reverse_year_safety_wit_7_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) <= INT_MAX) ”
.

Definition reverse_year_safety_wit_7_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((INT_MIN) <= (((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) )) ”
.

Definition reverse_year_safety_wit_8 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year ÷ 10 ) % ( 10 ) ) * 100 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((year ÷ 10 ) % ( 10 ) ) * 100 )) ”
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year ÷ 10 ) % ( 10 ) ) * 100 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((year ÷ 10 ) % ( 10 ) ) * 100 )) ”
).

Definition reverse_year_safety_wit_8_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((((year ÷ 10 ) % ( 10 ) ) * 100 ) <= INT_MAX) ”
.

Definition reverse_year_safety_wit_8_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((INT_MIN) <= (((year ÷ 10 ) % ( 10 ) ) * 100 )) ”
.

Definition reverse_year_safety_wit_9 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((year ÷ 10 ) <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition reverse_year_safety_wit_10 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((year <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition reverse_year_safety_wit_11 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((year % ( 10 ) ) * 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((year % ( 10 ) ) * 1000 )) ”
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((year % ( 10 ) ) * 1000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((year % ( 10 ) ) * 1000 )) ”
).

Definition reverse_year_safety_wit_11_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (((year % ( 10 ) ) * 1000 ) <= INT_MAX) ”
.

Definition reverse_year_safety_wit_11_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((INT_MIN) <= ((year % ( 10 ) ) * 1000 )) ”
.

Definition reverse_year_safety_wit_12 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ ((year <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition reverse_year_safety_wit_13 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition reverse_year_safety_wit_14 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition reverse_year_safety_wit_15 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition reverse_year_safety_wit_16 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition reverse_year_safety_wit_17 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition reverse_year_safety_wit_18 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition reverse_year_safety_wit_19 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition reverse_year_safety_wit_20 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition reverse_year_safety_wit_21 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((( &( "year" ) )) # Int  |-> year)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition reverse_year_return_wit_1 :=
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  TT && emp 
|--
  “ (0 <= (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) )) ”
  &&  “ ((((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) <= 9999) ”
  &&  “ (FourDigitReverse year (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) ) ”
  &&  emp
) \/
(
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  TT && emp 
|--
  “ (FourDigitReverse year (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) ) ”
  &&  “ ((((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) <= 9999) ”
  &&  “ (0 <= (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) )) ”
  &&  emp
).

Definition reverse_year_return_wit_1_split_goal_1 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  (FourDigitReverse year (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) )
.

Definition reverse_year_return_wit_1_split_goal_2 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  ((((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ) <= 9999)
.

Definition reverse_year_return_wit_1_split_goal_3 :=
forall (year: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)),
  (0 <= (((((year % ( 10 ) ) * 1000 ) + (((year ÷ 10 ) % ( 10 ) ) * 100 ) ) + (((year ÷ 100 ) % ( 10 ) ) * 10 ) ) + (year ÷ 1000 ) ))
.

(*----- Function days_in_month -----*)

Definition days_in_month_safety_wit_1 :=
forall (year: Z) (month: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)) (PreH3 : (1 <= month)) (PreH4 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition days_in_month_safety_wit_2 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 2)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (1 <= month)) (PreH5 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ ((year <> (INT_MIN)) \/ (400 <> (-1))) ”
  &&  “ (400 <> 0) ”
.

Definition days_in_month_safety_wit_3 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 2)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (1 <= month)) (PreH5 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (400 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 400) ”
.

Definition days_in_month_safety_wit_4 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 2)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (1 <= month)) (PreH5 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition days_in_month_safety_wit_5 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) = 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (29 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 29) ”
.

Definition days_in_month_safety_wit_6 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) <> 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ ((year <> (INT_MIN)) \/ (4 <> (-1))) ”
  &&  “ (4 <> 0) ”
.

Definition days_in_month_safety_wit_7 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) <> 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition days_in_month_safety_wit_8 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) <> 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition days_in_month_safety_wit_9 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) = 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ ((year <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition days_in_month_safety_wit_10 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) = 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition days_in_month_safety_wit_11 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) = 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition days_in_month_safety_wit_12 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) <> 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (29 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 29) ”
.

Definition days_in_month_safety_wit_13 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) <> 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (28 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 28) ”
.

Definition days_in_month_safety_wit_14 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) = 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (28 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 28) ”
.

Definition days_in_month_safety_wit_15 :=
forall (year: Z) (month: Z)  (PreH1 : (month <> 2)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (1 <= month)) (PreH5 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition days_in_month_safety_wit_16 :=
forall (year: Z) (month: Z)  (PreH1 : (month <> 4)) (PreH2 : (month <> 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition days_in_month_safety_wit_17 :=
forall (year: Z) (month: Z)  (PreH1 : (month <> 6)) (PreH2 : (month <> 4)) (PreH3 : (month <> 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition days_in_month_safety_wit_18 :=
forall (year: Z) (month: Z)  (PreH1 : (month <> 9)) (PreH2 : (month <> 6)) (PreH3 : (month <> 4)) (PreH4 : (month <> 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”
.

Definition days_in_month_safety_wit_19 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 9)) (PreH2 : (month <> 6)) (PreH3 : (month <> 4)) (PreH4 : (month <> 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (30 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 30) ”
.

Definition days_in_month_safety_wit_20 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 4)) (PreH2 : (month <> 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (30 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 30) ”
.

Definition days_in_month_safety_wit_21 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 6)) (PreH2 : (month <> 4)) (PreH3 : (month <> 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (30 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 30) ”
.

Definition days_in_month_safety_wit_22 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (30 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 30) ”
.

Definition days_in_month_safety_wit_23 :=
forall (year: Z) (month: Z)  (PreH1 : (month <> 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
|--
  “ (31 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 31) ”
.

Definition days_in_month_return_wit_1 :=
(
forall (year: Z) (month: Z)  (PreH1 : (month <> 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  TT && emp 
|--
  “ (31 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 31) ”
  &&  “ (31 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : (month <> 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  TT && emp 
|--
  “ (31 = (MonthDays (year) (month))) ”
  &&  emp
).

Definition days_in_month_return_wit_1_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : (month <> 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  (31 = (MonthDays (year) (month)))
.

Definition days_in_month_return_wit_2 :=
(
forall (year: Z) (month: Z)  (PreH1 : (month = 9)) (PreH2 : (month <> 6)) (PreH3 : (month <> 4)) (PreH4 : (month <> 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 30) ”
  &&  “ (30 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : (month = 9)) (PreH2 : (month <> 6)) (PreH3 : (month <> 4)) (PreH4 : (month <> 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (9))) ”
  &&  emp
).

Definition days_in_month_return_wit_2_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 9)) (PreH2 : (month <> 6)) (PreH3 : (month <> 4)) (PreH4 : (month <> 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  (30 = (MonthDays (year) (9)))
.

Definition days_in_month_return_wit_3 :=
(
forall (year: Z) (month: Z)  (PreH1 : (month = 4)) (PreH2 : (month <> 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 30) ”
  &&  “ (30 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : (month = 4)) (PreH2 : (month <> 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (4))) ”
  &&  emp
).

Definition days_in_month_return_wit_3_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 4)) (PreH2 : (month <> 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  (30 = (MonthDays (year) (4)))
.

Definition days_in_month_return_wit_4 :=
(
forall (year: Z) (month: Z)  (PreH1 : (month = 6)) (PreH2 : (month <> 4)) (PreH3 : (month <> 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 30) ”
  &&  “ (30 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : (month = 6)) (PreH2 : (month <> 4)) (PreH3 : (month <> 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (6))) ”
  &&  emp
).

Definition days_in_month_return_wit_4_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 6)) (PreH2 : (month <> 4)) (PreH3 : (month <> 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  (30 = (MonthDays (year) (6)))
.

Definition days_in_month_return_wit_5 :=
(
forall (year: Z) (month: Z)  (PreH1 : (month = 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 30) ”
  &&  “ (30 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : (month = 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  TT && emp 
|--
  “ (30 = (MonthDays (year) (11))) ”
  &&  emp
).

Definition days_in_month_return_wit_5_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : (month = 11)) (PreH2 : (month <> 9)) (PreH3 : (month <> 6)) (PreH4 : (month <> 4)) (PreH5 : (month <> 2)) (PreH6 : (1000 <= year)) (PreH7 : (year <= 9999)) (PreH8 : (1 <= month)) (PreH9 : (month <= 12)),
  (30 = (MonthDays (year) (11)))
.

Definition days_in_month_return_wit_6 :=
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) <> 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  TT && emp 
|--
  “ (28 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 28) ”
  &&  “ (28 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) <> 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  TT && emp 
|--
  “ (28 = (MonthDays (year) (2))) ”
  &&  emp
).

Definition days_in_month_return_wit_6_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 4 ) ) <> 0)) (PreH2 : ((year % ( 400 ) ) <> 0)) (PreH3 : (month = 2)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (1 <= month)) (PreH7 : (month <= 12)),
  (28 = (MonthDays (year) (2)))
.

Definition days_in_month_return_wit_7 :=
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) = 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  TT && emp 
|--
  “ (28 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 28) ”
  &&  “ (28 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) = 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  TT && emp 
|--
  “ (28 = (MonthDays (year) (2))) ”
  &&  emp
).

Definition days_in_month_return_wit_7_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) = 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  (28 = (MonthDays (year) (2)))
.

Definition days_in_month_return_wit_8 :=
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) <> 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  TT && emp 
|--
  “ (29 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 29) ”
  &&  “ (29 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) <> 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  TT && emp 
|--
  “ (29 = (MonthDays (year) (2))) ”
  &&  emp
).

Definition days_in_month_return_wit_8_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 100 ) ) <> 0)) (PreH2 : ((year % ( 4 ) ) = 0)) (PreH3 : ((year % ( 400 ) ) <> 0)) (PreH4 : (month = 2)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 9999)) (PreH7 : (1 <= month)) (PreH8 : (month <= 12)),
  (29 = (MonthDays (year) (2)))
.

Definition days_in_month_return_wit_9 :=
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) = 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  TT && emp 
|--
  “ (29 = (MonthDays (year) (month))) ”
  &&  “ (28 <= 29) ”
  &&  “ (29 <= 31) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) = 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  TT && emp 
|--
  “ (29 = (MonthDays (year) (2))) ”
  &&  emp
).

Definition days_in_month_return_wit_9_split_goal_1 :=
forall (year: Z) (month: Z)  (PreH1 : ((year % ( 400 ) ) = 0)) (PreH2 : (month = 2)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (1 <= month)) (PreH6 : (month <= 12)),
  (29 = (MonthDays (year) (2)))
.

(*----- Function valid_month_day -----*)

Definition valid_month_day_safety_wit_1 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (1000 <= year)) (PreH2 : (year <= 9999)) (PreH3 : (0 <= month)) (PreH4 : (month <= 99)) (PreH5 : (0 <= day)) (PreH6 : (day <= 99)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition valid_month_day_safety_wit_2 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month >= 1)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (0 <= month)) (PreH5 : (month <= 99)) (PreH6 : (0 <= day)) (PreH7 : (day <= 99)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition valid_month_day_safety_wit_3 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month <= 12)) (PreH2 : (month >= 1)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (0 <= month)) (PreH6 : (month <= 99)) (PreH7 : (0 <= day)) (PreH8 : (day <= 99)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition valid_month_day_safety_wit_4 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month > 12)) (PreH2 : (month >= 1)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (0 <= month)) (PreH6 : (month <= 99)) (PreH7 : (0 <= day)) (PreH8 : (day <= 99)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition valid_month_day_safety_wit_5 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month < 1)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (0 <= month)) (PreH5 : (month <= 99)) (PreH6 : (0 <= day)) (PreH7 : (day <= 99)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition valid_month_day_safety_wit_6 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (day < 1)) (PreH2 : (month <= 12)) (PreH3 : (month >= 1)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (0 <= month)) (PreH7 : (month <= 99)) (PreH8 : (0 <= day)) (PreH9 : (day <= 99)),
  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition valid_month_day_safety_wit_7 :=
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day > retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  ((( &( "limit" ) )) # Int  |-> retval)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition valid_month_day_safety_wit_8 :=
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day <= retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  ((( &( "limit" ) )) # Int  |-> retval)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "month" ) )) # Int  |-> month)
  **  ((( &( "day" ) )) # Int  |-> day)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition valid_month_day_return_wit_1 :=
(
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day <= retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  TT && emp 
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day <= retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  TT && emp 
|--
  “ ((1 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
).

Definition valid_month_day_return_wit_1_split_goal_1 :=
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day <= retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  ((1 = 1) <-> (MonthDayValid year month day ))
.

Definition valid_month_day_return_wit_2 :=
(
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day > retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  TT && emp 
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day > retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  TT && emp 
|--
  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
).

Definition valid_month_day_return_wit_2_split_goal_1 :=
forall (year: Z) (month: Z) (day: Z) (retval: Z)  (PreH1 : (day > retval)) (PreH2 : (retval = (MonthDays (year) (month)))) (PreH3 : (28 <= retval)) (PreH4 : (retval <= 31)) (PreH5 : (day >= 1)) (PreH6 : (month <= 12)) (PreH7 : (month >= 1)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 9999)) (PreH10 : (0 <= month)) (PreH11 : (month <= 99)) (PreH12 : (0 <= day)) (PreH13 : (day <= 99)),
  ((0 = 1) <-> (MonthDayValid year month day ))
.

Definition valid_month_day_return_wit_3 :=
(
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month > 12)) (PreH2 : (month >= 1)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (0 <= month)) (PreH6 : (month <= 99)) (PreH7 : (0 <= day)) (PreH8 : (day <= 99)),
  TT && emp 
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month > 12)) (PreH2 : (month >= 1)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (0 <= month)) (PreH6 : (month <= 99)) (PreH7 : (0 <= day)) (PreH8 : (day <= 99)),
  TT && emp 
|--
  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
).

Definition valid_month_day_return_wit_3_split_goal_1 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month > 12)) (PreH2 : (month >= 1)) (PreH3 : (1000 <= year)) (PreH4 : (year <= 9999)) (PreH5 : (0 <= month)) (PreH6 : (month <= 99)) (PreH7 : (0 <= day)) (PreH8 : (day <= 99)),
  ((0 = 1) <-> (MonthDayValid year month day ))
.

Definition valid_month_day_return_wit_4 :=
(
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month < 1)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (0 <= month)) (PreH5 : (month <= 99)) (PreH6 : (0 <= day)) (PreH7 : (day <= 99)),
  TT && emp 
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month < 1)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (0 <= month)) (PreH5 : (month <= 99)) (PreH6 : (0 <= day)) (PreH7 : (day <= 99)),
  TT && emp 
|--
  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
).

Definition valid_month_day_return_wit_4_split_goal_1 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (month < 1)) (PreH2 : (1000 <= year)) (PreH3 : (year <= 9999)) (PreH4 : (0 <= month)) (PreH5 : (month <= 99)) (PreH6 : (0 <= day)) (PreH7 : (day <= 99)),
  ((0 = 1) <-> (MonthDayValid year month day ))
.

Definition valid_month_day_return_wit_5 :=
(
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (day < 1)) (PreH2 : (month <= 12)) (PreH3 : (month >= 1)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (0 <= month)) (PreH7 : (month <= 99)) (PreH8 : (0 <= day)) (PreH9 : (day <= 99)),
  TT && emp 
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
) \/
(
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (day < 1)) (PreH2 : (month <= 12)) (PreH3 : (month >= 1)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (0 <= month)) (PreH7 : (month <= 99)) (PreH8 : (0 <= day)) (PreH9 : (day <= 99)),
  TT && emp 
|--
  “ ((0 = 1) <-> (MonthDayValid year month day )) ”
  &&  emp
).

Definition valid_month_day_return_wit_5_split_goal_1 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (day < 1)) (PreH2 : (month <= 12)) (PreH3 : (month >= 1)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (0 <= month)) (PreH7 : (month <= 99)) (PreH8 : (0 <= day)) (PreH9 : (day <= 99)),
  ((0 = 1) <-> (MonthDayValid year month day ))
.

Definition valid_month_day_partial_solve_wit_1 :=
forall (year: Z) (month: Z) (day: Z)  (PreH1 : (day >= 1)) (PreH2 : (month <= 12)) (PreH3 : (month >= 1)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 9999)) (PreH6 : (0 <= month)) (PreH7 : (month <= 99)) (PreH8 : (0 <= day)) (PreH9 : (day <= 99)),
  TT && emp 
|--
  “ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  “ (1 <= month) ”
  &&  “ (month <= 12) ”
  &&  “ (day >= 1) ”
  &&  “ (month <= 12) ”
  &&  “ (month >= 1) ”
  &&  “ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  “ (0 <= month) ”
  &&  “ (month <= 99) ”
  &&  “ (0 <= day) ”
  &&  “ (day <= 99) ”
  &&  emp
.

(*----- Function count_palindromic_dates -----*)

Definition count_palindromic_dates_safety_wit_1 :=
forall (first: Z) (last: Z)  (PreH1 : (10000101 <= first)) (PreH2 : (first <= last)) (PreH3 : (last <= 99991231)) (PreH4 : (GregorianDate first )) (PreH5 : (GregorianDate last )),
  ((( &( "year" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (1000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000) ”
.

Definition count_palindromic_dates_safety_wit_2 :=
forall (first: Z) (last: Z)  (PreH1 : (10000101 <= first)) (PreH2 : (first <= last)) (PreH3 : (last <= 99991231)) (PreH4 : (GregorianDate first )) (PreH5 : (GregorianDate last )),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "year" ) )) # Int  |-> 1000)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_palindromic_dates_safety_wit_3 :=
forall (first: Z) (last: Z) (year: Z) (count: Z)  (PreH1 : (10000101 <= first)) (PreH2 : (first <= last)) (PreH3 : (last <= 99991231)) (PreH4 : (1000 <= year)) (PreH5 : (year <= 10000)) (PreH6 : (0 <= count)) (PreH7 : (count <= (year - 1000 ))) (PreH8 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (9999 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9999) ”
.

Definition count_palindromic_dates_safety_wit_4 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 9999)) (PreH3 : (FourDigitReverse year retval )) (PreH4 : (year <= 9999)) (PreH5 : (10000101 <= first)) (PreH6 : (first <= last)) (PreH7 : (last <= 99991231)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 10000)) (PreH10 : (0 <= count)) (PreH11 : (count <= (year - 1000 ))) (PreH12 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |->_)
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (((year * 10000 ) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((year * 10000 ) + retval )) ”
.

Definition count_palindromic_dates_safety_wit_5 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 9999)) (PreH3 : (FourDigitReverse year retval )) (PreH4 : (year <= 9999)) (PreH5 : (10000101 <= first)) (PreH6 : (first <= last)) (PreH7 : (last <= 99991231)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 10000)) (PreH10 : (0 <= count)) (PreH11 : (count <= (year - 1000 ))) (PreH12 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |->_)
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((year * 10000 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (year * 10000 )) ”
.

Definition count_palindromic_dates_safety_wit_6 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 9999)) (PreH3 : (FourDigitReverse year retval )) (PreH4 : (year <= 9999)) (PreH5 : (10000101 <= first)) (PreH6 : (first <= last)) (PreH7 : (last <= 99991231)) (PreH8 : (1000 <= year)) (PreH9 : (year <= 10000)) (PreH10 : (0 <= count)) (PreH11 : (count <= (year - 1000 ))) (PreH12 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |->_)
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (10000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000) ”
.

Definition count_palindromic_dates_safety_wit_7 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) <= last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "month" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((retval <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition count_palindromic_dates_safety_wit_8 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) <= last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "month" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition count_palindromic_dates_safety_wit_9 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) <= last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "day" ) )) # Int  |->_)
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((retval <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition count_palindromic_dates_safety_wit_10 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) <= last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "day" ) )) # Int  |->_)
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition count_palindromic_dates_safety_wit_11 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH4 : (((year * 10000 ) + retval ) <= last)) (PreH5 : (first <= ((year * 10000 ) + retval ))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 9999)) (PreH8 : (FourDigitReverse year retval )) (PreH9 : (year <= 9999)) (PreH10 : (10000101 <= first)) (PreH11 : (first <= last)) (PreH12 : (last <= 99991231)) (PreH13 : (1000 <= year)) (PreH14 : (year <= 10000)) (PreH15 : (0 <= count)) (PreH16 : (count <= (year - 1000 ))) (PreH17 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |-> retval_2)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_palindromic_dates_safety_wit_12 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |-> retval_2)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition count_palindromic_dates_safety_wit_13 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |-> retval_2)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_palindromic_dates_safety_wit_14 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((year + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (year + 1 )) ”
.

Definition count_palindromic_dates_safety_wit_15 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_palindromic_dates_safety_wit_16 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((year + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (year + 1 )) ”
.

Definition count_palindromic_dates_safety_wit_17 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_palindromic_dates_safety_wit_18 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (first > ((year * 10000 ) + retval ))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 9999)) (PreH4 : (FourDigitReverse year retval )) (PreH5 : (year <= 9999)) (PreH6 : (10000101 <= first)) (PreH7 : (first <= last)) (PreH8 : (last <= 99991231)) (PreH9 : (1000 <= year)) (PreH10 : (year <= 10000)) (PreH11 : (0 <= count)) (PreH12 : (count <= (year - 1000 ))) (PreH13 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((year + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (year + 1 )) ”
.

Definition count_palindromic_dates_safety_wit_19 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (first > ((year * 10000 ) + retval ))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 9999)) (PreH4 : (FourDigitReverse year retval )) (PreH5 : (year <= 9999)) (PreH6 : (10000101 <= first)) (PreH7 : (first <= last)) (PreH8 : (last <= 99991231)) (PreH9 : (1000 <= year)) (PreH10 : (year <= 10000)) (PreH11 : (0 <= count)) (PreH12 : (count <= (year - 1000 ))) (PreH13 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_palindromic_dates_safety_wit_20 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) > last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((year + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (year + 1 )) ”
.

Definition count_palindromic_dates_safety_wit_21 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) > last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_palindromic_dates_entail_wit_1 :=
(
forall (first: Z) (last: Z)  (PreH1 : (10000101 <= first)) (PreH2 : (first <= last)) (PreH3 : (last <= 99991231)) (PreH4 : (GregorianDate first )) (PreH5 : (GregorianDate last )),
  TT && emp 
|--
  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= 1000) ”
  &&  “ (1000 <= 10000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (1000 - 1000 )) ”
  &&  “ (0 = (PalindromicDateCount (first) (last) (1000))) ”
  &&  emp
) \/
(
forall (first: Z) (last: Z)  (PreH1 : (10000101 <= first)) (PreH2 : (first <= last)) (PreH3 : (last <= 99991231)) (PreH4 : (GregorianDate first )) (PreH5 : (GregorianDate last )),
  TT && emp 
|--
  “ (0 = (PalindromicDateCount (first) (last) (1000))) ”
  &&  emp
).

Definition count_palindromic_dates_entail_wit_1_split_goal_1 :=
forall (first: Z) (last: Z)  (PreH1 : (10000101 <= first)) (PreH2 : (first <= last)) (PreH3 : (last <= 99991231)) (PreH4 : (GregorianDate first )) (PreH5 : (GregorianDate last )),
  (0 = (PalindromicDateCount (first) (last) (1000)))
.

Definition count_palindromic_dates_entail_wit_2_1 :=
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= (year + 1 )) ”
  &&  “ ((year + 1 ) <= 10000) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= ((year + 1 ) - 1000 )) ”
  &&  “ ((count + 1 ) = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
) \/
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ ((count + 1 ) = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
).

Definition count_palindromic_dates_entail_wit_2_1_split_goal_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((count + 1 ) = (PalindromicDateCount (first) (last) ((year + 1 ))))
.

Definition count_palindromic_dates_entail_wit_2_2 :=
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= (year + 1 )) ”
  &&  “ ((year + 1 ) <= 10000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= ((year + 1 ) - 1000 )) ”
  &&  “ (count = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
) \/
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (count = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
).

Definition count_palindromic_dates_entail_wit_2_2_split_goal_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 1)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 = 1) <-> (MonthDayValid year (retval ÷ 100 ) (retval % ( 100 ) ) ))) (PreH5 : (((year * 10000 ) + retval ) <= last)) (PreH6 : (first <= ((year * 10000 ) + retval ))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 9999)) (PreH9 : (FourDigitReverse year retval )) (PreH10 : (year <= 9999)) (PreH11 : (10000101 <= first)) (PreH12 : (first <= last)) (PreH13 : (last <= 99991231)) (PreH14 : (1000 <= year)) (PreH15 : (year <= 10000)) (PreH16 : (0 <= count)) (PreH17 : (count <= (year - 1000 ))) (PreH18 : (count = (PalindromicDateCount (first) (last) (year)))),
  (count = (PalindromicDateCount (first) (last) ((year + 1 ))))
.

Definition count_palindromic_dates_entail_wit_2_3 :=
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (first > ((year * 10000 ) + retval ))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 9999)) (PreH4 : (FourDigitReverse year retval )) (PreH5 : (year <= 9999)) (PreH6 : (10000101 <= first)) (PreH7 : (first <= last)) (PreH8 : (last <= 99991231)) (PreH9 : (1000 <= year)) (PreH10 : (year <= 10000)) (PreH11 : (0 <= count)) (PreH12 : (count <= (year - 1000 ))) (PreH13 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= (year + 1 )) ”
  &&  “ ((year + 1 ) <= 10000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= ((year + 1 ) - 1000 )) ”
  &&  “ (count = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
) \/
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (first > ((year * 10000 ) + retval ))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 9999)) (PreH4 : (FourDigitReverse year retval )) (PreH5 : (year <= 9999)) (PreH6 : (10000101 <= first)) (PreH7 : (first <= last)) (PreH8 : (last <= 99991231)) (PreH9 : (1000 <= year)) (PreH10 : (year <= 10000)) (PreH11 : (0 <= count)) (PreH12 : (count <= (year - 1000 ))) (PreH13 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (count = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
).

Definition count_palindromic_dates_entail_wit_2_3_split_goal_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (first > ((year * 10000 ) + retval ))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 9999)) (PreH4 : (FourDigitReverse year retval )) (PreH5 : (year <= 9999)) (PreH6 : (10000101 <= first)) (PreH7 : (first <= last)) (PreH8 : (last <= 99991231)) (PreH9 : (1000 <= year)) (PreH10 : (year <= 10000)) (PreH11 : (0 <= count)) (PreH12 : (count <= (year - 1000 ))) (PreH13 : (count = (PalindromicDateCount (first) (last) (year)))),
  (count = (PalindromicDateCount (first) (last) ((year + 1 ))))
.

Definition count_palindromic_dates_entail_wit_2_4 :=
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) > last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= (year + 1 )) ”
  &&  “ ((year + 1 ) <= 10000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= ((year + 1 ) - 1000 )) ”
  &&  “ (count = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
) \/
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) > last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (count = (PalindromicDateCount (first) (last) ((year + 1 )))) ”
  &&  emp
).

Definition count_palindromic_dates_entail_wit_2_4_split_goal_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) > last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  (count = (PalindromicDateCount (first) (last) ((year + 1 ))))
.

Definition count_palindromic_dates_return_wit_1 :=
(
forall (first: Z) (last: Z) (year: Z) (count: Z)  (PreH1 : (year > 9999)) (PreH2 : (10000101 <= first)) (PreH3 : (first <= last)) (PreH4 : (last <= 99991231)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 10000)) (PreH7 : (0 <= count)) (PreH8 : (count <= (year - 1000 ))) (PreH9 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (Spec first last count ) ”
  &&  emp
) \/
(
forall (first: Z) (last: Z) (year: Z) (count: Z)  (PreH1 : (year > 9999)) (PreH2 : (10000101 <= first)) (PreH3 : (first <= last)) (PreH4 : (last <= 99991231)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 10000)) (PreH7 : (0 <= count)) (PreH8 : (count <= (year - 1000 ))) (PreH9 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (Spec first last count ) ”
  &&  emp
).

Definition count_palindromic_dates_return_wit_1_split_goal_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z)  (PreH1 : (year > 9999)) (PreH2 : (10000101 <= first)) (PreH3 : (first <= last)) (PreH4 : (last <= 99991231)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 10000)) (PreH7 : (0 <= count)) (PreH8 : (count <= (year - 1000 ))) (PreH9 : (count = (PalindromicDateCount (first) (last) (year)))),
  (Spec first last count )
.

Definition count_palindromic_dates_partial_solve_wit_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z)  (PreH1 : (year <= 9999)) (PreH2 : (10000101 <= first)) (PreH3 : (first <= last)) (PreH4 : (last <= 99991231)) (PreH5 : (1000 <= year)) (PreH6 : (year <= 10000)) (PreH7 : (0 <= count)) (PreH8 : (count <= (year - 1000 ))) (PreH9 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  “ (year <= 9999) ”
  &&  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= year) ”
  &&  “ (year <= 10000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (year - 1000 )) ”
  &&  “ (count = (PalindromicDateCount (first) (last) (year))) ”
  &&  emp
.

Definition count_palindromic_dates_partial_solve_wit_2_pure :=
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) <= last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |->_)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((retval % ( 100 ) ) <= 99) ”
  &&  “ (0 <= (retval % ( 100 ) )) ”
  &&  “ ((retval ÷ 100 ) <= 99) ”
  &&  “ (0 <= (retval ÷ 100 )) ”
) \/
(
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (count <= INT_MAX)) (PreH2 : (year <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (first <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (((year * 10000 ) + retval ) <= INT_MAX)) (PreH7 : ((retval ÷ 100 ) <= INT_MAX)) (PreH8 : ((retval % ( 100 ) ) <= INT_MAX)) (PreH9 : (count >= INT_MIN)) (PreH10 : (year >= INT_MIN)) (PreH11 : (last >= INT_MIN)) (PreH12 : (first >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (((year * 10000 ) + retval ) >= INT_MIN)) (PreH15 : ((retval ÷ 100 ) >= INT_MIN)) (PreH16 : ((retval % ( 100 ) ) >= INT_MIN)) (PreH17 : (((year * 10000 ) + retval ) <= last)) (PreH18 : (first <= ((year * 10000 ) + retval ))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 9999)) (PreH21 : (FourDigitReverse year retval )) (PreH22 : (year <= 9999)) (PreH23 : (10000101 <= first)) (PreH24 : (first <= last)) (PreH25 : (last <= 99991231)) (PreH26 : (1000 <= year)) (PreH27 : (year <= 10000)) (PreH28 : (0 <= count)) (PreH29 : (count <= (year - 1000 ))) (PreH30 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |->_)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= (retval ÷ 100 )) ”
  &&  “ ((retval ÷ 100 ) <= 99) ”
  &&  “ (0 <= (retval % ( 100 ) )) ”
  &&  “ ((retval % ( 100 ) ) <= 99) ”
).

Definition count_palindromic_dates_partial_solve_wit_2_pure_split_goal_1 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (count <= INT_MAX)) (PreH2 : (year <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (first <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (((year * 10000 ) + retval ) <= INT_MAX)) (PreH7 : ((retval ÷ 100 ) <= INT_MAX)) (PreH8 : ((retval % ( 100 ) ) <= INT_MAX)) (PreH9 : (count >= INT_MIN)) (PreH10 : (year >= INT_MIN)) (PreH11 : (last >= INT_MIN)) (PreH12 : (first >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (((year * 10000 ) + retval ) >= INT_MIN)) (PreH15 : ((retval ÷ 100 ) >= INT_MIN)) (PreH16 : ((retval % ( 100 ) ) >= INT_MIN)) (PreH17 : (((year * 10000 ) + retval ) <= last)) (PreH18 : (first <= ((year * 10000 ) + retval ))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 9999)) (PreH21 : (FourDigitReverse year retval )) (PreH22 : (year <= 9999)) (PreH23 : (10000101 <= first)) (PreH24 : (first <= last)) (PreH25 : (last <= 99991231)) (PreH26 : (1000 <= year)) (PreH27 : (year <= 10000)) (PreH28 : (0 <= count)) (PreH29 : (count <= (year - 1000 ))) (PreH30 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |->_)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= (retval ÷ 100 )) ”
.

Definition count_palindromic_dates_partial_solve_wit_2_pure_split_goal_2 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (count <= INT_MAX)) (PreH2 : (year <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (first <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (((year * 10000 ) + retval ) <= INT_MAX)) (PreH7 : ((retval ÷ 100 ) <= INT_MAX)) (PreH8 : ((retval % ( 100 ) ) <= INT_MAX)) (PreH9 : (count >= INT_MIN)) (PreH10 : (year >= INT_MIN)) (PreH11 : (last >= INT_MIN)) (PreH12 : (first >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (((year * 10000 ) + retval ) >= INT_MIN)) (PreH15 : ((retval ÷ 100 ) >= INT_MIN)) (PreH16 : ((retval % ( 100 ) ) >= INT_MIN)) (PreH17 : (((year * 10000 ) + retval ) <= last)) (PreH18 : (first <= ((year * 10000 ) + retval ))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 9999)) (PreH21 : (FourDigitReverse year retval )) (PreH22 : (year <= 9999)) (PreH23 : (10000101 <= first)) (PreH24 : (first <= last)) (PreH25 : (last <= 99991231)) (PreH26 : (1000 <= year)) (PreH27 : (year <= 10000)) (PreH28 : (0 <= count)) (PreH29 : (count <= (year - 1000 ))) (PreH30 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |->_)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((retval ÷ 100 ) <= 99) ”
.

Definition count_palindromic_dates_partial_solve_wit_2_pure_split_goal_3 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (count <= INT_MAX)) (PreH2 : (year <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (first <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (((year * 10000 ) + retval ) <= INT_MAX)) (PreH7 : ((retval ÷ 100 ) <= INT_MAX)) (PreH8 : ((retval % ( 100 ) ) <= INT_MAX)) (PreH9 : (count >= INT_MIN)) (PreH10 : (year >= INT_MIN)) (PreH11 : (last >= INT_MIN)) (PreH12 : (first >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (((year * 10000 ) + retval ) >= INT_MIN)) (PreH15 : ((retval ÷ 100 ) >= INT_MIN)) (PreH16 : ((retval % ( 100 ) ) >= INT_MIN)) (PreH17 : (((year * 10000 ) + retval ) <= last)) (PreH18 : (first <= ((year * 10000 ) + retval ))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 9999)) (PreH21 : (FourDigitReverse year retval )) (PreH22 : (year <= 9999)) (PreH23 : (10000101 <= first)) (PreH24 : (first <= last)) (PreH25 : (last <= 99991231)) (PreH26 : (1000 <= year)) (PreH27 : (year <= 10000)) (PreH28 : (0 <= count)) (PreH29 : (count <= (year - 1000 ))) (PreH30 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |->_)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= (retval % ( 100 ) )) ”
.

Definition count_palindromic_dates_partial_solve_wit_2_pure_split_goal_4 :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (count <= INT_MAX)) (PreH2 : (year <= INT_MAX)) (PreH3 : (last <= INT_MAX)) (PreH4 : (first <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (((year * 10000 ) + retval ) <= INT_MAX)) (PreH7 : ((retval ÷ 100 ) <= INT_MAX)) (PreH8 : ((retval % ( 100 ) ) <= INT_MAX)) (PreH9 : (count >= INT_MIN)) (PreH10 : (year >= INT_MIN)) (PreH11 : (last >= INT_MIN)) (PreH12 : (first >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (((year * 10000 ) + retval ) >= INT_MIN)) (PreH15 : ((retval ÷ 100 ) >= INT_MIN)) (PreH16 : ((retval % ( 100 ) ) >= INT_MIN)) (PreH17 : (((year * 10000 ) + retval ) <= last)) (PreH18 : (first <= ((year * 10000 ) + retval ))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 9999)) (PreH21 : (FourDigitReverse year retval )) (PreH22 : (year <= 9999)) (PreH23 : (10000101 <= first)) (PreH24 : (first <= last)) (PreH25 : (last <= 99991231)) (PreH26 : (1000 <= year)) (PreH27 : (year <= 10000)) (PreH28 : (0 <= count)) (PreH29 : (count <= (year - 1000 ))) (PreH30 : (count = (PalindromicDateCount (first) (last) (year)))),
  ((( &( "valid" ) )) # Int  |->_)
  **  ((( &( "day" ) )) # Int  |-> (retval % ( 100 ) ))
  **  ((( &( "month" ) )) # Int  |-> (retval ÷ 100 ))
  **  ((( &( "date" ) )) # Int  |-> ((year * 10000 ) + retval ))
  **  ((( &( "reversed" ) )) # Int  |-> retval)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "year" ) )) # Int  |-> year)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((retval % ( 100 ) ) <= 99) ”
.

Definition count_palindromic_dates_partial_solve_wit_2_aux :=
forall (first: Z) (last: Z) (year: Z) (count: Z) (retval: Z)  (PreH1 : (((year * 10000 ) + retval ) <= last)) (PreH2 : (first <= ((year * 10000 ) + retval ))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 9999)) (PreH5 : (FourDigitReverse year retval )) (PreH6 : (year <= 9999)) (PreH7 : (10000101 <= first)) (PreH8 : (first <= last)) (PreH9 : (last <= 99991231)) (PreH10 : (1000 <= year)) (PreH11 : (year <= 10000)) (PreH12 : (0 <= count)) (PreH13 : (count <= (year - 1000 ))) (PreH14 : (count = (PalindromicDateCount (first) (last) (year)))),
  TT && emp 
|--
  “ (1000 <= year) ”
  &&  “ (year <= 9999) ”
  &&  “ (0 <= (retval ÷ 100 )) ”
  &&  “ ((retval ÷ 100 ) <= 99) ”
  &&  “ (0 <= (retval % ( 100 ) )) ”
  &&  “ ((retval % ( 100 ) ) <= 99) ”
  &&  “ (((year * 10000 ) + retval ) <= last) ”
  &&  “ (first <= ((year * 10000 ) + retval )) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 9999) ”
  &&  “ (FourDigitReverse year retval ) ”
  &&  “ (year <= 9999) ”
  &&  “ (10000101 <= first) ”
  &&  “ (first <= last) ”
  &&  “ (last <= 99991231) ”
  &&  “ (1000 <= year) ”
  &&  “ (year <= 10000) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (year - 1000 )) ”
  &&  “ (count = (PalindromicDateCount (first) (last) (year))) ”
  &&  emp
.

Definition count_palindromic_dates_partial_solve_wit_2 := count_palindromic_dates_partial_solve_wit_2_pure -> count_palindromic_dates_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_reverse_year_safety_wit_1 : reverse_year_safety_wit_1.
Axiom proof_of_reverse_year_safety_wit_2 : reverse_year_safety_wit_2.
Axiom proof_of_reverse_year_safety_wit_3 : reverse_year_safety_wit_3.
Axiom proof_of_reverse_year_safety_wit_4 : reverse_year_safety_wit_4.
Axiom proof_of_reverse_year_safety_wit_5 : reverse_year_safety_wit_5.
Axiom proof_of_reverse_year_safety_wit_6 : reverse_year_safety_wit_6.
Axiom proof_of_reverse_year_safety_wit_7 : reverse_year_safety_wit_7.
Axiom proof_of_reverse_year_safety_wit_8 : reverse_year_safety_wit_8.
Axiom proof_of_reverse_year_safety_wit_9 : reverse_year_safety_wit_9.
Axiom proof_of_reverse_year_safety_wit_10 : reverse_year_safety_wit_10.
Axiom proof_of_reverse_year_safety_wit_11 : reverse_year_safety_wit_11.
Axiom proof_of_reverse_year_safety_wit_12 : reverse_year_safety_wit_12.
Axiom proof_of_reverse_year_safety_wit_13 : reverse_year_safety_wit_13.
Axiom proof_of_reverse_year_safety_wit_14 : reverse_year_safety_wit_14.
Axiom proof_of_reverse_year_safety_wit_15 : reverse_year_safety_wit_15.
Axiom proof_of_reverse_year_safety_wit_16 : reverse_year_safety_wit_16.
Axiom proof_of_reverse_year_safety_wit_17 : reverse_year_safety_wit_17.
Axiom proof_of_reverse_year_safety_wit_18 : reverse_year_safety_wit_18.
Axiom proof_of_reverse_year_safety_wit_19 : reverse_year_safety_wit_19.
Axiom proof_of_reverse_year_safety_wit_20 : reverse_year_safety_wit_20.
Axiom proof_of_reverse_year_safety_wit_21 : reverse_year_safety_wit_21.
Axiom proof_of_reverse_year_return_wit_1 : reverse_year_return_wit_1.
Axiom proof_of_days_in_month_safety_wit_1 : days_in_month_safety_wit_1.
Axiom proof_of_days_in_month_safety_wit_2 : days_in_month_safety_wit_2.
Axiom proof_of_days_in_month_safety_wit_3 : days_in_month_safety_wit_3.
Axiom proof_of_days_in_month_safety_wit_4 : days_in_month_safety_wit_4.
Axiom proof_of_days_in_month_safety_wit_5 : days_in_month_safety_wit_5.
Axiom proof_of_days_in_month_safety_wit_6 : days_in_month_safety_wit_6.
Axiom proof_of_days_in_month_safety_wit_7 : days_in_month_safety_wit_7.
Axiom proof_of_days_in_month_safety_wit_8 : days_in_month_safety_wit_8.
Axiom proof_of_days_in_month_safety_wit_9 : days_in_month_safety_wit_9.
Axiom proof_of_days_in_month_safety_wit_10 : days_in_month_safety_wit_10.
Axiom proof_of_days_in_month_safety_wit_11 : days_in_month_safety_wit_11.
Axiom proof_of_days_in_month_safety_wit_12 : days_in_month_safety_wit_12.
Axiom proof_of_days_in_month_safety_wit_13 : days_in_month_safety_wit_13.
Axiom proof_of_days_in_month_safety_wit_14 : days_in_month_safety_wit_14.
Axiom proof_of_days_in_month_safety_wit_15 : days_in_month_safety_wit_15.
Axiom proof_of_days_in_month_safety_wit_16 : days_in_month_safety_wit_16.
Axiom proof_of_days_in_month_safety_wit_17 : days_in_month_safety_wit_17.
Axiom proof_of_days_in_month_safety_wit_18 : days_in_month_safety_wit_18.
Axiom proof_of_days_in_month_safety_wit_19 : days_in_month_safety_wit_19.
Axiom proof_of_days_in_month_safety_wit_20 : days_in_month_safety_wit_20.
Axiom proof_of_days_in_month_safety_wit_21 : days_in_month_safety_wit_21.
Axiom proof_of_days_in_month_safety_wit_22 : days_in_month_safety_wit_22.
Axiom proof_of_days_in_month_safety_wit_23 : days_in_month_safety_wit_23.
Axiom proof_of_days_in_month_return_wit_1 : days_in_month_return_wit_1.
Axiom proof_of_days_in_month_return_wit_2 : days_in_month_return_wit_2.
Axiom proof_of_days_in_month_return_wit_3 : days_in_month_return_wit_3.
Axiom proof_of_days_in_month_return_wit_4 : days_in_month_return_wit_4.
Axiom proof_of_days_in_month_return_wit_5 : days_in_month_return_wit_5.
Axiom proof_of_days_in_month_return_wit_6 : days_in_month_return_wit_6.
Axiom proof_of_days_in_month_return_wit_7 : days_in_month_return_wit_7.
Axiom proof_of_days_in_month_return_wit_8 : days_in_month_return_wit_8.
Axiom proof_of_days_in_month_return_wit_9 : days_in_month_return_wit_9.
Axiom proof_of_valid_month_day_safety_wit_1 : valid_month_day_safety_wit_1.
Axiom proof_of_valid_month_day_safety_wit_2 : valid_month_day_safety_wit_2.
Axiom proof_of_valid_month_day_safety_wit_3 : valid_month_day_safety_wit_3.
Axiom proof_of_valid_month_day_safety_wit_4 : valid_month_day_safety_wit_4.
Axiom proof_of_valid_month_day_safety_wit_5 : valid_month_day_safety_wit_5.
Axiom proof_of_valid_month_day_safety_wit_6 : valid_month_day_safety_wit_6.
Axiom proof_of_valid_month_day_safety_wit_7 : valid_month_day_safety_wit_7.
Axiom proof_of_valid_month_day_safety_wit_8 : valid_month_day_safety_wit_8.
Axiom proof_of_valid_month_day_return_wit_1 : valid_month_day_return_wit_1.
Axiom proof_of_valid_month_day_return_wit_2 : valid_month_day_return_wit_2.
Axiom proof_of_valid_month_day_return_wit_3 : valid_month_day_return_wit_3.
Axiom proof_of_valid_month_day_return_wit_4 : valid_month_day_return_wit_4.
Axiom proof_of_valid_month_day_return_wit_5 : valid_month_day_return_wit_5.
Axiom proof_of_valid_month_day_partial_solve_wit_1 : valid_month_day_partial_solve_wit_1.
Axiom proof_of_count_palindromic_dates_safety_wit_1 : count_palindromic_dates_safety_wit_1.
Axiom proof_of_count_palindromic_dates_safety_wit_2 : count_palindromic_dates_safety_wit_2.
Axiom proof_of_count_palindromic_dates_safety_wit_3 : count_palindromic_dates_safety_wit_3.
Axiom proof_of_count_palindromic_dates_safety_wit_4 : count_palindromic_dates_safety_wit_4.
Axiom proof_of_count_palindromic_dates_safety_wit_5 : count_palindromic_dates_safety_wit_5.
Axiom proof_of_count_palindromic_dates_safety_wit_6 : count_palindromic_dates_safety_wit_6.
Axiom proof_of_count_palindromic_dates_safety_wit_7 : count_palindromic_dates_safety_wit_7.
Axiom proof_of_count_palindromic_dates_safety_wit_8 : count_palindromic_dates_safety_wit_8.
Axiom proof_of_count_palindromic_dates_safety_wit_9 : count_palindromic_dates_safety_wit_9.
Axiom proof_of_count_palindromic_dates_safety_wit_10 : count_palindromic_dates_safety_wit_10.
Axiom proof_of_count_palindromic_dates_safety_wit_11 : count_palindromic_dates_safety_wit_11.
Axiom proof_of_count_palindromic_dates_safety_wit_12 : count_palindromic_dates_safety_wit_12.
Axiom proof_of_count_palindromic_dates_safety_wit_13 : count_palindromic_dates_safety_wit_13.
Axiom proof_of_count_palindromic_dates_safety_wit_14 : count_palindromic_dates_safety_wit_14.
Axiom proof_of_count_palindromic_dates_safety_wit_15 : count_palindromic_dates_safety_wit_15.
Axiom proof_of_count_palindromic_dates_safety_wit_16 : count_palindromic_dates_safety_wit_16.
Axiom proof_of_count_palindromic_dates_safety_wit_17 : count_palindromic_dates_safety_wit_17.
Axiom proof_of_count_palindromic_dates_safety_wit_18 : count_palindromic_dates_safety_wit_18.
Axiom proof_of_count_palindromic_dates_safety_wit_19 : count_palindromic_dates_safety_wit_19.
Axiom proof_of_count_palindromic_dates_safety_wit_20 : count_palindromic_dates_safety_wit_20.
Axiom proof_of_count_palindromic_dates_safety_wit_21 : count_palindromic_dates_safety_wit_21.
Axiom proof_of_count_palindromic_dates_entail_wit_1 : count_palindromic_dates_entail_wit_1.
Axiom proof_of_count_palindromic_dates_entail_wit_2_1 : count_palindromic_dates_entail_wit_2_1.
Axiom proof_of_count_palindromic_dates_entail_wit_2_2 : count_palindromic_dates_entail_wit_2_2.
Axiom proof_of_count_palindromic_dates_entail_wit_2_3 : count_palindromic_dates_entail_wit_2_3.
Axiom proof_of_count_palindromic_dates_entail_wit_2_4 : count_palindromic_dates_entail_wit_2_4.
Axiom proof_of_count_palindromic_dates_return_wit_1 : count_palindromic_dates_return_wit_1.
Axiom proof_of_count_palindromic_dates_partial_solve_wit_1 : count_palindromic_dates_partial_solve_wit_1.
Axiom proof_of_count_palindromic_dates_partial_solve_wit_2_pure : count_palindromic_dates_partial_solve_wit_2_pure.
Axiom proof_of_count_palindromic_dates_partial_solve_wit_2 : count_palindromic_dates_partial_solve_wit_2.

End VC_Correct.
