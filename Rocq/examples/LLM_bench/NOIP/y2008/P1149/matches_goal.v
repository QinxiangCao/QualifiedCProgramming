From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1149 Require Import matches_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1149 Require Import matches_c_program_spec.
Import matches_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1149.matches_lib.
Local Open Scope sac_scope.

(*----- Function match_digit -----*)

Definition match_digit_safety_wit_1 :=
forall (digit: Z)  (PreH1 : (0 <= digit)) (PreH2 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_digit_safety_wit_2 :=
forall (digit: Z)  (PreH1 : (digit = 1)) (PreH2 : (0 <= digit)) (PreH3 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition match_digit_safety_wit_3 :=
forall (digit: Z)  (PreH1 : (digit <> 1)) (PreH2 : (0 <= digit)) (PreH3 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition match_digit_safety_wit_4 :=
forall (digit: Z)  (PreH1 : (digit = 7)) (PreH2 : (digit <> 1)) (PreH3 : (0 <= digit)) (PreH4 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition match_digit_safety_wit_5 :=
forall (digit: Z)  (PreH1 : (digit <> 7)) (PreH2 : (digit <> 1)) (PreH3 : (0 <= digit)) (PreH4 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition match_digit_safety_wit_6 :=
forall (digit: Z)  (PreH1 : (digit = 4)) (PreH2 : (digit <> 7)) (PreH3 : (digit <> 1)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition match_digit_safety_wit_7 :=
forall (digit: Z)  (PreH1 : (digit <> 4)) (PreH2 : (digit <> 7)) (PreH3 : (digit <> 1)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition match_digit_safety_wit_8 :=
forall (digit: Z)  (PreH1 : (digit <> 2)) (PreH2 : (digit <> 4)) (PreH3 : (digit <> 7)) (PreH4 : (digit <> 1)) (PreH5 : (0 <= digit)) (PreH6 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition match_digit_safety_wit_9 :=
forall (digit: Z)  (PreH1 : (digit <> 3)) (PreH2 : (digit <> 2)) (PreH3 : (digit <> 4)) (PreH4 : (digit <> 7)) (PreH5 : (digit <> 1)) (PreH6 : (0 <= digit)) (PreH7 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition match_digit_safety_wit_10 :=
forall (digit: Z)  (PreH1 : (digit = 3)) (PreH2 : (digit <> 2)) (PreH3 : (digit <> 4)) (PreH4 : (digit <> 7)) (PreH5 : (digit <> 1)) (PreH6 : (0 <= digit)) (PreH7 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition match_digit_safety_wit_11 :=
forall (digit: Z)  (PreH1 : (digit = 2)) (PreH2 : (digit <> 4)) (PreH3 : (digit <> 7)) (PreH4 : (digit <> 1)) (PreH5 : (0 <= digit)) (PreH6 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition match_digit_safety_wit_12 :=
forall (digit: Z)  (PreH1 : (digit = 5)) (PreH2 : (digit <> 3)) (PreH3 : (digit <> 2)) (PreH4 : (digit <> 4)) (PreH5 : (digit <> 7)) (PreH6 : (digit <> 1)) (PreH7 : (0 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition match_digit_safety_wit_13 :=
forall (digit: Z)  (PreH1 : (digit <> 5)) (PreH2 : (digit <> 3)) (PreH3 : (digit <> 2)) (PreH4 : (digit <> 4)) (PreH5 : (digit <> 7)) (PreH6 : (digit <> 1)) (PreH7 : (0 <= digit)) (PreH8 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition match_digit_safety_wit_14 :=
forall (digit: Z)  (PreH1 : (digit = 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition match_digit_safety_wit_15 :=
forall (digit: Z)  (PreH1 : (digit <> 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  ((( &( "digit" ) )) # Int  |-> digit)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition match_digit_return_wit_1 :=
(
forall (digit: Z)  (PreH1 : (digit <> 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  TT && emp 
|--
  “ (6 = (DigitCost (digit))) ”
  &&  “ (2 <= 6) ”
  &&  “ (6 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit <> 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  TT && emp 
|--
  “ (6 = (DigitCost (digit))) ”
  &&  emp
).

Definition match_digit_return_wit_1_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit <> 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  (6 = (DigitCost (digit)))
.

Definition match_digit_return_wit_2 :=
(
forall (digit: Z)  (PreH1 : (digit = 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  TT && emp 
|--
  “ (7 = (DigitCost (digit))) ”
  &&  “ (2 <= 7) ”
  &&  “ (7 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  TT && emp 
|--
  “ (7 = (DigitCost (8))) ”
  &&  emp
).

Definition match_digit_return_wit_2_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 8)) (PreH2 : (digit <> 5)) (PreH3 : (digit <> 3)) (PreH4 : (digit <> 2)) (PreH5 : (digit <> 4)) (PreH6 : (digit <> 7)) (PreH7 : (digit <> 1)) (PreH8 : (0 <= digit)) (PreH9 : (digit <= 9)),
  (7 = (DigitCost (8)))
.

Definition match_digit_return_wit_3 :=
(
forall (digit: Z)  (PreH1 : (digit = 3)) (PreH2 : (digit <> 2)) (PreH3 : (digit <> 4)) (PreH4 : (digit <> 7)) (PreH5 : (digit <> 1)) (PreH6 : (0 <= digit)) (PreH7 : (digit <= 9)),
  TT && emp 
|--
  “ (5 = (DigitCost (digit))) ”
  &&  “ (2 <= 5) ”
  &&  “ (5 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 3)) (PreH2 : (digit <> 2)) (PreH3 : (digit <> 4)) (PreH4 : (digit <> 7)) (PreH5 : (digit <> 1)) (PreH6 : (0 <= digit)) (PreH7 : (digit <= 9)),
  TT && emp 
|--
  “ (5 = (DigitCost (3))) ”
  &&  emp
).

Definition match_digit_return_wit_3_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 3)) (PreH2 : (digit <> 2)) (PreH3 : (digit <> 4)) (PreH4 : (digit <> 7)) (PreH5 : (digit <> 1)) (PreH6 : (0 <= digit)) (PreH7 : (digit <= 9)),
  (5 = (DigitCost (3)))
.

Definition match_digit_return_wit_4 :=
(
forall (digit: Z)  (PreH1 : (digit = 2)) (PreH2 : (digit <> 4)) (PreH3 : (digit <> 7)) (PreH4 : (digit <> 1)) (PreH5 : (0 <= digit)) (PreH6 : (digit <= 9)),
  TT && emp 
|--
  “ (5 = (DigitCost (digit))) ”
  &&  “ (2 <= 5) ”
  &&  “ (5 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 2)) (PreH2 : (digit <> 4)) (PreH3 : (digit <> 7)) (PreH4 : (digit <> 1)) (PreH5 : (0 <= digit)) (PreH6 : (digit <= 9)),
  TT && emp 
|--
  “ (5 = (DigitCost (2))) ”
  &&  emp
).

Definition match_digit_return_wit_4_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 2)) (PreH2 : (digit <> 4)) (PreH3 : (digit <> 7)) (PreH4 : (digit <> 1)) (PreH5 : (0 <= digit)) (PreH6 : (digit <= 9)),
  (5 = (DigitCost (2)))
.

Definition match_digit_return_wit_5 :=
(
forall (digit: Z)  (PreH1 : (digit = 5)) (PreH2 : (digit <> 3)) (PreH3 : (digit <> 2)) (PreH4 : (digit <> 4)) (PreH5 : (digit <> 7)) (PreH6 : (digit <> 1)) (PreH7 : (0 <= digit)) (PreH8 : (digit <= 9)),
  TT && emp 
|--
  “ (5 = (DigitCost (digit))) ”
  &&  “ (2 <= 5) ”
  &&  “ (5 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 5)) (PreH2 : (digit <> 3)) (PreH3 : (digit <> 2)) (PreH4 : (digit <> 4)) (PreH5 : (digit <> 7)) (PreH6 : (digit <> 1)) (PreH7 : (0 <= digit)) (PreH8 : (digit <= 9)),
  TT && emp 
|--
  “ (5 = (DigitCost (5))) ”
  &&  emp
).

Definition match_digit_return_wit_5_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 5)) (PreH2 : (digit <> 3)) (PreH3 : (digit <> 2)) (PreH4 : (digit <> 4)) (PreH5 : (digit <> 7)) (PreH6 : (digit <> 1)) (PreH7 : (0 <= digit)) (PreH8 : (digit <= 9)),
  (5 = (DigitCost (5)))
.

Definition match_digit_return_wit_6 :=
(
forall (digit: Z)  (PreH1 : (digit = 4)) (PreH2 : (digit <> 7)) (PreH3 : (digit <> 1)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)),
  TT && emp 
|--
  “ (4 = (DigitCost (digit))) ”
  &&  “ (2 <= 4) ”
  &&  “ (4 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 4)) (PreH2 : (digit <> 7)) (PreH3 : (digit <> 1)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)),
  TT && emp 
|--
  “ (4 = (DigitCost (4))) ”
  &&  emp
).

Definition match_digit_return_wit_6_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 4)) (PreH2 : (digit <> 7)) (PreH3 : (digit <> 1)) (PreH4 : (0 <= digit)) (PreH5 : (digit <= 9)),
  (4 = (DigitCost (4)))
.

Definition match_digit_return_wit_7 :=
(
forall (digit: Z)  (PreH1 : (digit = 7)) (PreH2 : (digit <> 1)) (PreH3 : (0 <= digit)) (PreH4 : (digit <= 9)),
  TT && emp 
|--
  “ (3 = (DigitCost (digit))) ”
  &&  “ (2 <= 3) ”
  &&  “ (3 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 7)) (PreH2 : (digit <> 1)) (PreH3 : (0 <= digit)) (PreH4 : (digit <= 9)),
  TT && emp 
|--
  “ (3 = (DigitCost (7))) ”
  &&  emp
).

Definition match_digit_return_wit_7_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 7)) (PreH2 : (digit <> 1)) (PreH3 : (0 <= digit)) (PreH4 : (digit <= 9)),
  (3 = (DigitCost (7)))
.

Definition match_digit_return_wit_8 :=
(
forall (digit: Z)  (PreH1 : (digit = 1)) (PreH2 : (0 <= digit)) (PreH3 : (digit <= 9)),
  TT && emp 
|--
  “ (2 = (DigitCost (digit))) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 7) ”
  &&  emp
) \/
(
forall (digit: Z)  (PreH1 : (digit = 1)) (PreH2 : (0 <= digit)) (PreH3 : (digit <= 9)),
  TT && emp 
|--
  “ (2 = (DigitCost (1))) ”
  &&  emp
).

Definition match_digit_return_wit_8_split_goal_1 :=
forall (digit: Z)  (PreH1 : (digit = 1)) (PreH2 : (0 <= digit)) (PreH3 : (digit <= 9)),
  (2 = (DigitCost (1)))
.

(*----- Function match_equations -----*)

Definition match_equations_safety_wit_1 :=
forall (n: Z) (cost: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  (IntArray.undef_full cost 19999 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition match_equations_safety_wit_2 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)) (PreH3 : (0 <= i)) (PreH4 : (i <= 19999)) (PreH5 : (((@Zlength Z) (q)) = i)) (PreH6 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (19999 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 19999) ”
.

Definition match_equations_safety_wit_3 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i < 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition match_equations_safety_wit_4 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ”
) \/
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ”
).

Definition match_equations_safety_wit_4_split_goal_1 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval ) <= INT_MAX) ”
.

Definition match_equations_safety_wit_4_split_goal_2 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ ((INT_MIN) <= ((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ”
.

Definition match_equations_safety_wit_5 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ ((i <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition match_equations_safety_wit_6 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition match_equations_safety_wit_7 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ ((i <> (INT_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition match_equations_safety_wit_8 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition match_equations_safety_wit_9 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition match_equations_safety_wit_10 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_equations_safety_wit_11 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition match_equations_safety_wit_12 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_equations_safety_wit_13 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition match_equations_safety_wit_14 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition match_equations_safety_wit_15 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)) (PreH3 : (i = 19999)) (PreH4 : (0 <= a)) (PreH5 : (a <= 10000)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (a * 10000 ))) (PreH8 : (MatchPrefixCount n a 0 answer )) (PreH9 : (((@Zlength Z) (q)) = 19999)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full cost 19999 q )
|--
  “ (10000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000) ”
.

Definition match_equations_safety_wit_16 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (answer: Z)  (PreH1 : (a < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a <= 10000)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (a * 10000 ))) (PreH9 : (MatchPrefixCount n a 0 answer )) (PreH10 : (((@Zlength Z) (q)) = 19999)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full cost 19999 q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition match_equations_safety_wit_17 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)) (PreH3 : (i = 19999)) (PreH4 : (0 <= a)) (PreH5 : (a < 10000)) (PreH6 : (0 <= b)) (PreH7 : (b <= 10000)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= ((a * 10000 ) + b ))) (PreH10 : (MatchPrefixCount n a b answer )) (PreH11 : (((@Zlength Z) (q)) = 19999)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full cost 19999 q )
|--
  “ (10000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10000) ”
.

Definition match_equations_safety_wit_18 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 )) ”
) \/
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 )) ”
).

Definition match_equations_safety_wit_18_split_goal_1 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <= INT_MAX) ”
.

Definition match_equations_safety_wit_18_split_goal_2 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 )) ”
.

Definition match_equations_safety_wit_19 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) )) ”
) \/
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) )) ”
).

Definition match_equations_safety_wit_19_split_goal_1 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) <= INT_MAX) ”
.

Definition match_equations_safety_wit_19_split_goal_2 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) )) ”
.

Definition match_equations_safety_wit_20 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((a + b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + b )) ”
.

Definition match_equations_safety_wit_21 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth a q 0) + (Znth b q 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth a q 0) + (Znth b q 0) )) ”
) \/
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth a q 0) + (Znth b q 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth a q 0) + (Znth b q 0) )) ”
).

Definition match_equations_safety_wit_21_split_goal_1 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth a q 0) + (Znth b q 0) ) <= INT_MAX) ”
.

Definition match_equations_safety_wit_21_split_goal_2 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= ((Znth a q 0) + (Znth b q 0) )) ”
.

Definition match_equations_safety_wit_22 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition match_equations_safety_wit_23 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |-> ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition match_equations_safety_wit_24 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |-> ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_equations_safety_wit_25 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |-> ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
|--
  “ ((b + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + 1 )) ”
.

Definition match_equations_safety_wit_26 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |-> ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> (answer + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_equations_safety_wit_27 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <> n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |-> ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((b + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + 1 )) ”
.

Definition match_equations_safety_wit_28 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <> n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
  **  ((( &( "used" ) )) # Int  |-> ((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_equations_safety_wit_29 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full cost 19999 q )
|--
  “ ((a + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + 1 )) ”
.

Definition match_equations_safety_wit_30 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cost" ) )) # Ptr  |-> cost)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full cost 19999 q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_equations_entail_wit_1 :=
(
forall (n: Z) (cost: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)),
  (IntArray.undef_full cost 19999 )
|--
  EX (q: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 19999) ”
  &&  “ (((@Zlength Z) (q)) = 0) ”
  &&  “ ((10 <= 0) -> ((((0 <= (0 ÷ 10 )) /\ ((0 ÷ 10 ) < 0)) /\ (0 <= (0 % ( 10 ) ))) /\ ((0 % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.seg cost 0 0 q )
  **  (IntArray.undef_seg cost 0 19999 )
) \/
(
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((DecimalCost j ((@Znth Z) (j) ((@nil Z)) (0)) ) /\ (2 <= ((@Znth Z) (j) ((@nil Z)) (0)))) /\ (((@Znth Z) (j) ((@nil Z)) (0)) <= (7 * (j + 1 ) )))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition match_equations_entail_wit_1_split_goal_1 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)),
  forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((DecimalCost j ((@Znth Z) (j) ((@nil Z)) (0)) ) /\ (2 <= ((@Znth Z) (j) ((@nil Z)) (0)))) /\ (((@Znth Z) (j) ((@nil Z)) (0)) <= (7 * (j + 1 ) ))))
.

Definition match_equations_entail_wit_1_split_goal_2 :=
forall (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 24)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition match_equations_entail_wit_2_1 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 19999) ”
  &&  “ (((@Zlength Z) (q_2)) = (i + 1 )) ”
  &&  “ ((10 <= (i + 1 )) -> ((((0 <= ((i + 1 ) ÷ 10 )) /\ (((i + 1 ) ÷ 10 ) < (i + 1 ))) /\ (0 <= ((i + 1 ) % ( 10 ) ))) /\ (((i + 1 ) % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.seg cost 0 (i + 1 ) q_2 )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((DecimalCost j ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z)))))) (0)) ) /\ (2 <= ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z)))))) (0)) <= (7 * (j + 1 ) )))) ”
  &&  “ ((10 <= (i + 1 )) -> ((((0 <= ((i + 1 ) ÷ 10 )) /\ (((i + 1 ) ÷ 10 ) < (i + 1 ))) /\ (0 <= ((i + 1 ) % ( 10 ) ))) /\ (((i + 1 ) % ( 10 ) ) <= 9))) ”
  &&  “ (((@Zlength Z) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition match_equations_entail_wit_2_1_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((DecimalCost j ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z)))))) (0)) ) /\ (2 <= ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z)))))) (0)) <= (7 * (j + 1 ) ))))
.

Definition match_equations_entail_wit_2_1_split_goal_2 :=
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((10 <= (i + 1 )) -> ((((0 <= ((i + 1 ) ÷ 10 )) /\ (((i + 1 ) ÷ 10 ) < (i + 1 ))) /\ (0 <= ((i + 1 ) % ( 10 ) ))) /\ (((i + 1 ) % ( 10 ) ) <= 9)))
.

Definition match_equations_entail_wit_2_1_split_goal_3 :=
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (((@Zlength Z) (((@app Z) (q) (((@cons Z) (retval) ((@nil Z))))))) = (i + 1 ))
.

Definition match_equations_entail_wit_2_2 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 (i + 1 ) ((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z))))) )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 19999) ”
  &&  “ (((@Zlength Z) (q_2)) = (i + 1 )) ”
  &&  “ ((10 <= (i + 1 )) -> ((((0 <= ((i + 1 ) ÷ 10 )) /\ (((i + 1 ) ÷ 10 ) < (i + 1 ))) /\ (0 <= ((i + 1 ) % ( 10 ) ))) /\ (((i + 1 ) % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.seg cost 0 (i + 1 ) q_2 )
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((DecimalCost j ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z)))))) (0)) ) /\ (2 <= ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z)))))) (0)) <= (7 * (j + 1 ) )))) ”
  &&  “ ((10 <= (i + 1 )) -> ((((0 <= ((i + 1 ) ÷ 10 )) /\ (((i + 1 ) ÷ 10 ) < (i + 1 ))) /\ (0 <= ((i + 1 ) % ( 10 ) ))) /\ (((i + 1 ) % ( 10 ) ) <= 9))) ”
  &&  “ (((@Zlength Z) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition match_equations_entail_wit_2_2_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((DecimalCost j ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z)))))) (0)) ) /\ (2 <= ((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (j) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z)))))) (0)) <= (7 * (j + 1 ) ))))
.

Definition match_equations_entail_wit_2_2_split_goal_2 :=
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  ((10 <= (i + 1 )) -> ((((0 <= ((i + 1 ) ÷ 10 )) /\ (((i + 1 ) ÷ 10 ) < (i + 1 ))) /\ (0 <= ((i + 1 ) % ( 10 ) ))) /\ (((i + 1 ) % ( 10 ) ) <= 9)))
.

Definition match_equations_entail_wit_2_2_split_goal_3 :=
forall (n: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (((@Zlength Z) (((@app Z) (q) (((@cons Z) (((Znth ((i ÷ 10 ) - 0 ) q 0) + retval )) ((@nil Z))))))) = (i + 1 ))
.

Definition match_equations_entail_wit_3 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * 10000 )) ”
  &&  “ (MatchPrefixCount n 0 0 0 ) ”
  &&  “ (((@Zlength Z) (q_2)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.full cost 19999 q_2 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  “ (MatchPrefixCount n 0 0 0 ) ”
  &&  emp
).

Definition match_equations_entail_wit_3_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))
.

Definition match_equations_entail_wit_3_split_goal_2 :=
forall (n: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 19999)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (0 <= i)) (PreH5 : (i <= 19999)) (PreH6 : (((@Zlength Z) (q)) = i)) (PreH7 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (MatchPrefixCount n 0 0 0 )
.

Definition match_equations_entail_wit_4 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (answer: Z)  (PreH1 : (a < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a <= 10000)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (a * 10000 ))) (PreH9 : (MatchPrefixCount n a 0 answer )) (PreH10 : (((@Zlength Z) (q)) = 19999)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= a) ”
  &&  “ (a < 10000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((a * 10000 ) + 0 )) ”
  &&  “ (MatchPrefixCount n a 0 answer ) ”
  &&  “ (((@Zlength Z) (q_2)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.full cost 19999 q_2 )
.

Definition match_equations_entail_wit_5_1 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= a) ”
  &&  “ (a < 10000) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 10000) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= ((a * 10000 ) + (b + 1 ) )) ”
  &&  “ (MatchPrefixCount n a (b + 1 ) (answer + 1 ) ) ”
  &&  “ (((@Zlength Z) (q_2)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.full cost 19999 q_2 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ (MatchPrefixCount n a (b + 1 ) (answer + 1 ) ) ”
  &&  emp
).

Definition match_equations_entail_wit_5_1_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) = n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (MatchPrefixCount n a (b + 1 ) (answer + 1 ) )
.

Definition match_equations_entail_wit_5_2 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <> n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= a) ”
  &&  “ (a < 10000) ”
  &&  “ (0 <= (b + 1 )) ”
  &&  “ ((b + 1 ) <= 10000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((a * 10000 ) + (b + 1 ) )) ”
  &&  “ (MatchPrefixCount n a (b + 1 ) answer ) ”
  &&  “ (((@Zlength Z) (q_2)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.full cost 19999 q_2 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <> n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ (MatchPrefixCount n a (b + 1 ) answer ) ”
  &&  emp
).

Definition match_equations_entail_wit_5_2_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (((((Znth a q 0) + (Znth b q 0) ) + (Znth (a + b ) q 0) ) + 4 ) <> n)) (PreH2 : (b < 10000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (i = 19999)) (PreH6 : (0 <= a)) (PreH7 : (a < 10000)) (PreH8 : (0 <= b)) (PreH9 : (b <= 10000)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= ((a * 10000 ) + b ))) (PreH12 : (MatchPrefixCount n a b answer )) (PreH13 : (((@Zlength Z) (q)) = 19999)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (MatchPrefixCount n a (b + 1 ) answer )
.

Definition match_equations_entail_wit_6 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  EX (q_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= (a + 1 )) ”
  &&  “ ((a + 1 ) <= 10000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((a + 1 ) * 10000 )) ”
  &&  “ (MatchPrefixCount n (a + 1 ) 0 answer ) ”
  &&  “ (((@Zlength Z) (q_2)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q_2) (0)) ) /\ (2 <= ((@Znth Z) (j) (q_2) (0)))) /\ (((@Znth Z) (j) (q_2) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.full cost 19999 q_2 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ (MatchPrefixCount n (a + 1 ) 0 answer ) ”
  &&  emp
).

Definition match_equations_entail_wit_6_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (MatchPrefixCount n (a + 1 ) 0 answer )
.

Definition match_equations_return_wit_1 :=
(
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (answer: Z)  (PreH1 : (a >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a <= 10000)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (a * 10000 ))) (PreH9 : (MatchPrefixCount n a 0 answer )) (PreH10 : (((@Zlength Z) (q)) = 19999)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  EX (q_2: (@list Z)) ,
  “ (MatchSpec n answer ) ”
  &&  “ (((@Zlength Z) (q_2)) = 19999) ”
  &&  (IntArray.full cost 19999 q_2 )
) \/
(
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (answer: Z)  (PreH1 : (a >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a <= 10000)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (a * 10000 ))) (PreH9 : (MatchPrefixCount n a 0 answer )) (PreH10 : (((@Zlength Z) (q)) = 19999)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  TT && emp 
|--
  “ (MatchSpec n answer ) ”
  &&  emp
).

Definition match_equations_return_wit_1_split_goal_1 :=
forall (n: Z) (q: (@list Z)) (i: Z) (a: Z) (answer: Z)  (PreH1 : (a >= 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a <= 10000)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (a * 10000 ))) (PreH9 : (MatchPrefixCount n a 0 answer )) (PreH10 : (((@Zlength Z) (q)) = 19999)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (MatchSpec n answer )
.

Definition match_equations_partial_solve_wit_1 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (0 <= i) ”
  &&  “ (i <= 9) ”
  &&  “ (i < 10) ”
  &&  “ (i < 19999) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 19999) ”
  &&  “ (((@Zlength Z) (q)) = i) ”
  &&  “ ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
.

Definition match_equations_partial_solve_wit_2 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost (i)))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i < 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (retval = (DigitCost (i))) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= 7) ”
  &&  “ (i < 10) ”
  &&  “ (i < 19999) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 19999) ”
  &&  “ (((@Zlength Z) (q)) = i) ”
  &&  “ ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (((cost + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
  **  (IntArray.seg cost 0 i q )
.

Definition match_equations_partial_solve_wit_3 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (i >= 10) ”
  &&  “ (i < 19999) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 19999) ”
  &&  “ (((@Zlength Z) (q)) = i) ”
  &&  “ ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (((cost + ((i ÷ 10 ) * sizeof(INT)))) # Int  |-> (Znth ((i ÷ 10 ) - 0 ) q 0))
  **  (IntArray.missing_i cost (i ÷ 10 ) 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
.

Definition match_equations_partial_solve_wit_4 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (i < 19999)) (PreH3 : (1 <= n)) (PreH4 : (n <= 24)) (PreH5 : (0 <= i)) (PreH6 : (i <= 19999)) (PreH7 : (((@Zlength Z) (q)) = i)) (PreH8 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (0 <= (i % ( 10 ) )) ”
  &&  “ ((i % ( 10 ) ) <= 9) ”
  &&  “ (i >= 10) ”
  &&  “ (i < 19999) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 19999) ”
  &&  “ (((@Zlength Z) (q)) = i) ”
  &&  “ ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
.

Definition match_equations_partial_solve_wit_5 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (retval: Z)  (PreH1 : (retval = (DigitCost ((i % ( 10 ) ))))) (PreH2 : (2 <= retval)) (PreH3 : (retval <= 7)) (PreH4 : (i >= 10)) (PreH5 : (i < 19999)) (PreH6 : (1 <= n)) (PreH7 : (n <= 24)) (PreH8 : (0 <= i)) (PreH9 : (i <= 19999)) (PreH10 : (((@Zlength Z) (q)) = i)) (PreH11 : ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.seg cost 0 i q )
  **  (IntArray.undef_seg cost i 19999 )
|--
  “ (retval = (DigitCost ((i % ( 10 ) )))) ”
  &&  “ (2 <= retval) ”
  &&  “ (retval <= 7) ”
  &&  “ (i >= 10) ”
  &&  “ (i < 19999) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 19999) ”
  &&  “ (((@Zlength Z) (q)) = i) ”
  &&  “ ((10 <= i) -> ((((0 <= (i ÷ 10 )) /\ ((i ÷ 10 ) < i)) /\ (0 <= (i % ( 10 ) ))) /\ ((i % ( 10 ) ) <= 9))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (((cost + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cost (i + 1 ) 19999 )
  **  (IntArray.seg cost 0 i q )
.

Definition match_equations_partial_solve_wit_6 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  “ (b < 10000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= a) ”
  &&  “ (a < 10000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((a * 10000 ) + b )) ”
  &&  “ (MatchPrefixCount n a b answer ) ”
  &&  “ (((@Zlength Z) (q)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (((cost + (a * sizeof(INT)))) # Int  |-> (Znth a q 0))
  **  (IntArray.missing_i cost a 0 19999 q )
.

Definition match_equations_partial_solve_wit_7 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  “ (b < 10000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= a) ”
  &&  “ (a < 10000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((a * 10000 ) + b )) ”
  &&  “ (MatchPrefixCount n a b answer ) ”
  &&  “ (((@Zlength Z) (q)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (((cost + (b * sizeof(INT)))) # Int  |-> (Znth b q 0))
  **  (IntArray.missing_i cost b 0 19999 q )
.

Definition match_equations_partial_solve_wit_8 :=
forall (n: Z) (cost: Z) (q: (@list Z)) (i: Z) (a: Z) (b: Z) (answer: Z)  (PreH1 : (b < 10000)) (PreH2 : (1 <= n)) (PreH3 : (n <= 24)) (PreH4 : (i = 19999)) (PreH5 : (0 <= a)) (PreH6 : (a < 10000)) (PreH7 : (0 <= b)) (PreH8 : (b <= 10000)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= ((a * 10000 ) + b ))) (PreH11 : (MatchPrefixCount n a b answer )) (PreH12 : (((@Zlength Z) (q)) = 19999)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) ))))),
  (IntArray.full cost 19999 q )
|--
  “ (b < 10000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 24) ”
  &&  “ (i = 19999) ”
  &&  “ (0 <= a) ”
  &&  “ (a < 10000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((a * 10000 ) + b )) ”
  &&  “ (MatchPrefixCount n a b answer ) ”
  &&  “ (((@Zlength Z) (q)) = 19999) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 19999)) -> (((DecimalCost j ((@Znth Z) (j) (q) (0)) ) /\ (2 <= ((@Znth Z) (j) (q) (0)))) /\ (((@Znth Z) (j) (q) (0)) <= (7 * (j + 1 ) )))) ”
  &&  (((cost + ((a + b ) * sizeof(INT)))) # Int  |-> (Znth (a + b ) q 0))
  **  (IntArray.missing_i cost (a + b ) 0 19999 q )
.

Module Type VC_Correct.


Axiom proof_of_match_digit_safety_wit_1 : match_digit_safety_wit_1.
Axiom proof_of_match_digit_safety_wit_2 : match_digit_safety_wit_2.
Axiom proof_of_match_digit_safety_wit_3 : match_digit_safety_wit_3.
Axiom proof_of_match_digit_safety_wit_4 : match_digit_safety_wit_4.
Axiom proof_of_match_digit_safety_wit_5 : match_digit_safety_wit_5.
Axiom proof_of_match_digit_safety_wit_6 : match_digit_safety_wit_6.
Axiom proof_of_match_digit_safety_wit_7 : match_digit_safety_wit_7.
Axiom proof_of_match_digit_safety_wit_8 : match_digit_safety_wit_8.
Axiom proof_of_match_digit_safety_wit_9 : match_digit_safety_wit_9.
Axiom proof_of_match_digit_safety_wit_10 : match_digit_safety_wit_10.
Axiom proof_of_match_digit_safety_wit_11 : match_digit_safety_wit_11.
Axiom proof_of_match_digit_safety_wit_12 : match_digit_safety_wit_12.
Axiom proof_of_match_digit_safety_wit_13 : match_digit_safety_wit_13.
Axiom proof_of_match_digit_safety_wit_14 : match_digit_safety_wit_14.
Axiom proof_of_match_digit_safety_wit_15 : match_digit_safety_wit_15.
Axiom proof_of_match_digit_return_wit_1 : match_digit_return_wit_1.
Axiom proof_of_match_digit_return_wit_2 : match_digit_return_wit_2.
Axiom proof_of_match_digit_return_wit_3 : match_digit_return_wit_3.
Axiom proof_of_match_digit_return_wit_4 : match_digit_return_wit_4.
Axiom proof_of_match_digit_return_wit_5 : match_digit_return_wit_5.
Axiom proof_of_match_digit_return_wit_6 : match_digit_return_wit_6.
Axiom proof_of_match_digit_return_wit_7 : match_digit_return_wit_7.
Axiom proof_of_match_digit_return_wit_8 : match_digit_return_wit_8.
Axiom proof_of_match_equations_safety_wit_1 : match_equations_safety_wit_1.
Axiom proof_of_match_equations_safety_wit_2 : match_equations_safety_wit_2.
Axiom proof_of_match_equations_safety_wit_3 : match_equations_safety_wit_3.
Axiom proof_of_match_equations_safety_wit_4 : match_equations_safety_wit_4.
Axiom proof_of_match_equations_safety_wit_5 : match_equations_safety_wit_5.
Axiom proof_of_match_equations_safety_wit_6 : match_equations_safety_wit_6.
Axiom proof_of_match_equations_safety_wit_7 : match_equations_safety_wit_7.
Axiom proof_of_match_equations_safety_wit_8 : match_equations_safety_wit_8.
Axiom proof_of_match_equations_safety_wit_9 : match_equations_safety_wit_9.
Axiom proof_of_match_equations_safety_wit_10 : match_equations_safety_wit_10.
Axiom proof_of_match_equations_safety_wit_11 : match_equations_safety_wit_11.
Axiom proof_of_match_equations_safety_wit_12 : match_equations_safety_wit_12.
Axiom proof_of_match_equations_safety_wit_13 : match_equations_safety_wit_13.
Axiom proof_of_match_equations_safety_wit_14 : match_equations_safety_wit_14.
Axiom proof_of_match_equations_safety_wit_15 : match_equations_safety_wit_15.
Axiom proof_of_match_equations_safety_wit_16 : match_equations_safety_wit_16.
Axiom proof_of_match_equations_safety_wit_17 : match_equations_safety_wit_17.
Axiom proof_of_match_equations_safety_wit_18 : match_equations_safety_wit_18.
Axiom proof_of_match_equations_safety_wit_19 : match_equations_safety_wit_19.
Axiom proof_of_match_equations_safety_wit_20 : match_equations_safety_wit_20.
Axiom proof_of_match_equations_safety_wit_21 : match_equations_safety_wit_21.
Axiom proof_of_match_equations_safety_wit_22 : match_equations_safety_wit_22.
Axiom proof_of_match_equations_safety_wit_23 : match_equations_safety_wit_23.
Axiom proof_of_match_equations_safety_wit_24 : match_equations_safety_wit_24.
Axiom proof_of_match_equations_safety_wit_25 : match_equations_safety_wit_25.
Axiom proof_of_match_equations_safety_wit_26 : match_equations_safety_wit_26.
Axiom proof_of_match_equations_safety_wit_27 : match_equations_safety_wit_27.
Axiom proof_of_match_equations_safety_wit_28 : match_equations_safety_wit_28.
Axiom proof_of_match_equations_safety_wit_29 : match_equations_safety_wit_29.
Axiom proof_of_match_equations_safety_wit_30 : match_equations_safety_wit_30.
Axiom proof_of_match_equations_entail_wit_1 : match_equations_entail_wit_1.
Axiom proof_of_match_equations_entail_wit_2_1 : match_equations_entail_wit_2_1.
Axiom proof_of_match_equations_entail_wit_2_2 : match_equations_entail_wit_2_2.
Axiom proof_of_match_equations_entail_wit_3 : match_equations_entail_wit_3.
Axiom proof_of_match_equations_entail_wit_4 : match_equations_entail_wit_4.
Axiom proof_of_match_equations_entail_wit_5_1 : match_equations_entail_wit_5_1.
Axiom proof_of_match_equations_entail_wit_5_2 : match_equations_entail_wit_5_2.
Axiom proof_of_match_equations_entail_wit_6 : match_equations_entail_wit_6.
Axiom proof_of_match_equations_return_wit_1 : match_equations_return_wit_1.
Axiom proof_of_match_equations_partial_solve_wit_1 : match_equations_partial_solve_wit_1.
Axiom proof_of_match_equations_partial_solve_wit_2 : match_equations_partial_solve_wit_2.
Axiom proof_of_match_equations_partial_solve_wit_3 : match_equations_partial_solve_wit_3.
Axiom proof_of_match_equations_partial_solve_wit_4 : match_equations_partial_solve_wit_4.
Axiom proof_of_match_equations_partial_solve_wit_5 : match_equations_partial_solve_wit_5.
Axiom proof_of_match_equations_partial_solve_wit_6 : match_equations_partial_solve_wit_6.
Axiom proof_of_match_equations_partial_solve_wit_7 : match_equations_partial_solve_wit_7.
Axiom proof_of_match_equations_partial_solve_wit_8 : match_equations_partial_solve_wit_8.

End VC_Correct.
