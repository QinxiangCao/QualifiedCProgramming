From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18115 Require Import chord_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18115 Require Import chord_c_program_spec.
Import chord_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18115.chord_lib.
Local Open Scope sac_scope.

(*----- Function abs -----*)

Definition abs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition abs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  (x = (Zabs (x)))
.

Definition abs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((-x) = (Zabs (x)))
.

(*----- Function gcd -----*)

Definition gcd_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1999999998)) (PreH3 : (0 <= y)) (PreH4 : (y <= 1999999998)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gcd_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1999999998)) (PreH4 : (0 <= y)) (PreH5 : (y <= 1999999998)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x <> (INT_MIN)) \/ (y <> (-1))) ”
  &&  “ (y <> 0) ”
.

Definition gcd_return_wit_1 :=
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 1999999998)) (PreH5 : (0 <= y)) (PreH6 : (y <= 1999999998)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 1999999998)) (PreH5 : (0 <= y)) (PreH6 : (y <= 1999999998)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
).

Definition gcd_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 1999999998)) (PreH5 : (0 <= y)) (PreH6 : (y <= 1999999998)),
  (retval = (Zgcd (x) (y)))
.

Definition gcd_return_wit_2 :=
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 1999999998)) (PreH5 : (0 <= y)) (PreH6 : (y <= 1999999998)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 1999999998)) (PreH5 : (0 <= y)) (PreH6 : (y <= 1999999998)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (0))) ”
  &&  emp
).

Definition gcd_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 1999999998)) (PreH5 : (0 <= y)) (PreH6 : (y <= 1999999998)),
  (retval = (Zgcd (x) (0)))
.

Definition gcd_partial_solve_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1999999998)) (PreH4 : (0 <= y)) (PreH5 : (y <= 1999999998)),
  TT && emp 
|--
  “ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y = 0) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1999999998) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 1999999998) ”
  &&  emp
.

Definition gcd_partial_solve_wit_2_pure :=
(
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1999999998)) (PreH4 : (0 <= y)) (PreH5 : (y <= 1999999998)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x % ( y ) ) <= 1999999998) ”
  &&  “ (0 <= (x % ( y ) )) ”
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (y <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1999999998)) (PreH8 : (0 <= y)) (PreH9 : (y <= 1999999998)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= (x % ( y ) )) ”
  &&  “ ((x % ( y ) ) <= 1999999998) ”
).

Definition gcd_partial_solve_wit_2_pure_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (y <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1999999998)) (PreH8 : (0 <= y)) (PreH9 : (y <= 1999999998)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= (x % ( y ) )) ”
.

Definition gcd_partial_solve_wit_2_pure_split_goal_2 :=
forall (x: Z) (y: Z)  (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (x >= INT_MIN)) (PreH5 : (y <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1999999998)) (PreH8 : (0 <= y)) (PreH9 : (y <= 1999999998)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x % ( y ) ) <= 1999999998) ”
.

Definition gcd_partial_solve_wit_2_aux :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1999999998)) (PreH4 : (0 <= y)) (PreH5 : (y <= 1999999998)),
  TT && emp 
|--
  “ (0 <= y) ”
  &&  “ (y <= 1999999998) ”
  &&  “ (0 <= (x % ( y ) )) ”
  &&  “ ((x % ( y ) ) <= 1999999998) ”
  &&  “ (y <> 0) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1999999998) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 1999999998) ”
  &&  emp
.

Definition gcd_partial_solve_wit_2 := gcd_partial_solve_wit_2_pure -> gcd_partial_solve_wit_2_aux.

(*----- Function candidate_lcm -----*)

Definition candidate_lcm_safety_wit_1 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "extra" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (((divisor - (a % ( divisor ) ) ) <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition candidate_lcm_safety_wit_2 :=
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "extra" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((divisor - (a % ( divisor ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor - (a % ( divisor ) ) )) ”
) \/
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "extra" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((divisor - (a % ( divisor ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor - (a % ( divisor ) ) )) ”
).

Definition candidate_lcm_safety_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "extra" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((divisor - (a % ( divisor ) ) ) <= INT_MAX) ”
.

Definition candidate_lcm_safety_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "extra" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((INT_MIN) <= (divisor - (a % ( divisor ) ) )) ”
.

Definition candidate_lcm_safety_wit_3 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "extra" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((a <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition candidate_lcm_safety_wit_4 :=
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
) \/
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
).

Definition candidate_lcm_safety_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX) ”
.

Definition candidate_lcm_safety_wit_4_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((INT_MIN) <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
.

Definition candidate_lcm_safety_wit_5 :=
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
) \/
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
).

Definition candidate_lcm_safety_wit_5_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX) ”
.

Definition candidate_lcm_safety_wit_5_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((INT_MIN) <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
.

Definition candidate_lcm_safety_wit_6 :=
(
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) )) ”
) \/
(
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) )) ”
).

Definition candidate_lcm_safety_wit_6_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) <= INT64_MAX) ”
.

Definition candidate_lcm_safety_wit_6_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((INT64_MIN) <= (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) )) ”
.

Definition candidate_lcm_safety_wit_7 :=
(
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <> (INT_MIN)) \/ (retval <> (-1))) ”
  &&  “ (retval <> 0) ”
) \/
(
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <> (INT_MIN)) \/ (retval <> (-1))) ”
  &&  “ (retval <> 0) ”
).

Definition candidate_lcm_safety_wit_7_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <> (INT_MIN)) \/ (retval <> (-1))) ”
.

Definition candidate_lcm_safety_wit_7_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (retval <> 0) ”
.

Definition candidate_lcm_return_wit_1 :=
(
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  TT && emp 
|--
  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) = (aligned_lcm (a) (b) (divisor))) ”
  &&  “ (1 <= (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) )) ”
  &&  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) < 4000000000000000000) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  TT && emp 
|--
  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) < 4000000000000000000) ”
  &&  “ (1 <= (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) )) ”
  &&  “ ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) = (aligned_lcm (a) (b) (divisor))) ”
  &&  emp
).

Definition candidate_lcm_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) < 4000000000000000000)
.

Definition candidate_lcm_return_wit_1_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  (1 <= (((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ))
.

Definition candidate_lcm_return_wit_1_split_goal_3 :=
forall (a: Z) (b: Z) (divisor: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))))) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (1 <= divisor)) (PreH7 : (divisor <= 999999999)),
  ((((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ÷ retval ) * (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) ) = (aligned_lcm (a) (b) (divisor)))
.

Definition candidate_lcm_partial_solve_wit_1_pure :=
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
  &&  “ (0 <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
  &&  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
  &&  “ (0 <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
) \/
(
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (divisor <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (a <= INT_MAX)) (PreH4 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) <= INT_MAX)) (PreH5 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH6 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) >= INT_MIN)) (PreH11 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH12 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH13 : (1 <= a)) (PreH14 : (a <= 1000000000)) (PreH15 : (1 <= b)) (PreH16 : (b <= 1000000000)) (PreH17 : (1 <= divisor)) (PreH18 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (0 <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
  &&  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
  &&  “ (0 <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
  &&  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
).

Definition candidate_lcm_partial_solve_wit_1_pure_split_goal_1 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (divisor <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (a <= INT_MAX)) (PreH4 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) <= INT_MAX)) (PreH5 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH6 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) >= INT_MIN)) (PreH11 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH12 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH13 : (1 <= a)) (PreH14 : (a <= 1000000000)) (PreH15 : (1 <= b)) (PreH16 : (b <= 1000000000)) (PreH17 : (1 <= divisor)) (PreH18 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (0 <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
.

Definition candidate_lcm_partial_solve_wit_1_pure_split_goal_2 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (divisor <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (a <= INT_MAX)) (PreH4 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) <= INT_MAX)) (PreH5 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH6 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) >= INT_MIN)) (PreH11 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH12 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH13 : (1 <= a)) (PreH14 : (a <= 1000000000)) (PreH15 : (1 <= b)) (PreH16 : (b <= 1000000000)) (PreH17 : (1 <= divisor)) (PreH18 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
.

Definition candidate_lcm_partial_solve_wit_1_pure_split_goal_3 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (divisor <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (a <= INT_MAX)) (PreH4 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) <= INT_MAX)) (PreH5 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH6 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) >= INT_MIN)) (PreH11 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH12 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH13 : (1 <= a)) (PreH14 : (a <= 1000000000)) (PreH15 : (1 <= b)) (PreH16 : (b <= 1000000000)) (PreH17 : (1 <= divisor)) (PreH18 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ (0 <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
.

Definition candidate_lcm_partial_solve_wit_1_pure_split_goal_4 :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (divisor <= INT_MAX)) (PreH2 : (b <= INT_MAX)) (PreH3 : (a <= INT_MAX)) (PreH4 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) <= INT_MAX)) (PreH5 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH6 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (((divisor - (a % ( divisor ) ) ) % ( divisor ) ) >= INT_MIN)) (PreH11 : ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH12 : ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) >= INT_MIN)) (PreH13 : (1 <= a)) (PreH14 : (a <= 1000000000)) (PreH15 : (1 <= b)) (PreH16 : (b <= 1000000000)) (PreH17 : (1 <= divisor)) (PreH18 : (divisor <= 999999999)),
  ((( &( "second" ) )) # Int  |-> (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "first" ) )) # Int  |-> (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ))
  **  ((( &( "extra" ) )) # Int  |-> ((divisor - (a % ( divisor ) ) ) % ( divisor ) ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
|--
  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
.

Definition candidate_lcm_partial_solve_wit_1_aux :=
forall (a: Z) (b: Z) (divisor: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (1 <= divisor)) (PreH6 : (divisor <= 999999999)),
  TT && emp 
|--
  “ (0 <= (a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
  &&  “ ((a + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
  &&  “ (0 <= (b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) )) ”
  &&  “ ((b + ((divisor - (a % ( divisor ) ) ) % ( divisor ) ) ) <= 1999999998) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 999999999) ”
  &&  emp
.

Definition candidate_lcm_partial_solve_wit_1 := candidate_lcm_partial_solve_wit_1_pure -> candidate_lcm_partial_solve_wit_1_aux.

(*----- Function shortest_chord -----*)

Definition shortest_chord_safety_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <> b)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)),
  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((a - b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a - b )) ”
.

Definition shortest_chord_safety_wit_2 :=
(
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (((a ÷ retval_2 ) * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((a ÷ retval_2 ) * b )) ”
) \/
(
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (((a ÷ retval_2 ) * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((a ÷ retval_2 ) * b )) ”
).

Definition shortest_chord_safety_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (((a ÷ retval_2 ) * b ) <= INT64_MAX) ”
.

Definition shortest_chord_safety_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((INT64_MIN) <= ((a ÷ retval_2 ) * b )) ”
.

Definition shortest_chord_safety_wit_3 :=
(
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((a <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((a <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
).

Definition shortest_chord_safety_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((a <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
.

Definition shortest_chord_safety_wit_3_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (retval_2 <> 0) ”
.

Definition shortest_chord_safety_wit_4 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  ((( &( "divisor" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int64  |-> ((a ÷ retval_2 ) * b ))
  **  ((( &( "difference" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition shortest_chord_safety_wit_5 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : (1 <= a)) (PreH2 : (a <= 1000000000)) (PreH3 : (1 <= b)) (PreH4 : (b <= 1000000000)) (PreH5 : (a <> b)) (PreH6 : (difference = (Zabs ((a - b ))))) (PreH7 : (1 <= difference)) (PreH8 : (difference <= 999999999)) (PreH9 : (1 <= divisor)) (PreH10 : (divisor <= 31623)) (PreH11 : (1 <= answer)) (PreH12 : (answer <= 1000000000000000000)) (PreH13 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((divisor * divisor ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (divisor * divisor )) ”
.

Definition shortest_chord_safety_wit_6 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((divisor * divisor ) <= difference)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (a <> b)) (PreH7 : (difference = (Zabs ((a - b ))))) (PreH8 : (1 <= difference)) (PreH9 : (difference <= 999999999)) (PreH10 : (1 <= divisor)) (PreH11 : (divisor <= 31623)) (PreH12 : (1 <= answer)) (PreH13 : (answer <= 1000000000000000000)) (PreH14 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((difference <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition shortest_chord_safety_wit_7 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((divisor * divisor ) <= difference)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (a <> b)) (PreH7 : (difference = (Zabs ((a - b ))))) (PreH8 : (1 <= difference)) (PreH9 : (difference <= 999999999)) (PreH10 : (1 <= divisor)) (PreH11 : (divisor <= 31623)) (PreH12 : (1 <= answer)) (PreH13 : (answer <= 1000000000000000000)) (PreH14 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition shortest_chord_safety_wit_8 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval < answer)) (PreH2 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH3 : (1 <= retval)) (PreH4 : (retval < 4000000000000000000)) (PreH5 : ((difference % ( divisor ) ) = 0)) (PreH6 : ((divisor * divisor ) <= difference)) (PreH7 : (1 <= a)) (PreH8 : (a <= 1000000000)) (PreH9 : (1 <= b)) (PreH10 : (b <= 1000000000)) (PreH11 : (a <> b)) (PreH12 : (difference = (Zabs ((a - b ))))) (PreH13 : (1 <= difference)) (PreH14 : (difference <= 999999999)) (PreH15 : (1 <= divisor)) (PreH16 : (divisor <= 31623)) (PreH17 : (1 <= answer)) (PreH18 : (answer <= 1000000000000000000)) (PreH19 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ ((difference <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition shortest_chord_safety_wit_9 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval >= answer)) (PreH2 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH3 : (1 <= retval)) (PreH4 : (retval < 4000000000000000000)) (PreH5 : ((difference % ( divisor ) ) = 0)) (PreH6 : ((divisor * divisor ) <= difference)) (PreH7 : (1 <= a)) (PreH8 : (a <= 1000000000)) (PreH9 : (1 <= b)) (PreH10 : (b <= 1000000000)) (PreH11 : (a <> b)) (PreH12 : (difference = (Zabs ((a - b ))))) (PreH13 : (1 <= difference)) (PreH14 : (difference <= 999999999)) (PreH15 : (1 <= divisor)) (PreH16 : (divisor <= 31623)) (PreH17 : (1 <= answer)) (PreH18 : (answer <= 1000000000000000000)) (PreH19 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((difference <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition shortest_chord_safety_wit_10 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval_2)
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition shortest_chord_safety_wit_11 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition shortest_chord_safety_wit_12 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval_2)
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition shortest_chord_safety_wit_13 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition shortest_chord_safety_wit_14 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition shortest_chord_safety_wit_15 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition shortest_chord_safety_wit_16 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition shortest_chord_safety_wit_17 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition shortest_chord_safety_wit_18 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((difference % ( divisor ) ) <> 0)) (PreH2 : ((divisor * divisor ) <= difference)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (a <> b)) (PreH8 : (difference = (Zabs ((a - b ))))) (PreH9 : (1 <= difference)) (PreH10 : (difference <= 999999999)) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 31623)) (PreH13 : (1 <= answer)) (PreH14 : (answer <= 1000000000000000000)) (PreH15 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition shortest_chord_safety_wit_19 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((difference % ( divisor ) ) <> 0)) (PreH2 : ((divisor * divisor ) <= difference)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (a <> b)) (PreH8 : (difference = (Zabs ((a - b ))))) (PreH9 : (1 <= difference)) (PreH10 : (difference <= 999999999)) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 31623)) (PreH13 : (1 <= answer)) (PreH14 : (answer <= 1000000000000000000)) (PreH15 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition shortest_chord_entail_wit_1 :=
(
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (retval = (Zabs ((a - b )))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 999999999) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 31623) ”
  &&  “ (1 <= ((a ÷ retval_2 ) * b )) ”
  &&  “ (((a ÷ retval_2 ) * b ) <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b 1 ((a ÷ retval_2 ) * b ) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  TT && emp 
|--
  “ (ChordDivisorsCovered a b 1 ((a ÷ retval_2 ) * b ) ) ”
  &&  “ (((a ÷ retval_2 ) * b ) <= 1000000000000000000) ”
  &&  “ (1 <= ((a ÷ retval_2 ) * b )) ”
  &&  “ (retval <= 999999999) ”
  &&  “ (1 <= retval) ”
  &&  emp
).

Definition shortest_chord_entail_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  (ChordDivisorsCovered a b 1 ((a ÷ retval_2 ) * b ) )
.

Definition shortest_chord_entail_wit_1_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  (((a ÷ retval_2 ) * b ) <= 1000000000000000000)
.

Definition shortest_chord_entail_wit_1_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  (1 <= ((a ÷ retval_2 ) * b ))
.

Definition shortest_chord_entail_wit_1_split_goal_4 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  (retval <= 999999999)
.

Definition shortest_chord_entail_wit_1_split_goal_5 :=
forall (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zgcd (a) (b)))) (PreH2 : (retval = (Zabs ((a - b ))))) (PreH3 : (a <> b)) (PreH4 : (1 <= a)) (PreH5 : (a <= 1000000000)) (PreH6 : (1 <= b)) (PreH7 : (b <= 1000000000)),
  (1 <= retval)
.

Definition shortest_chord_entail_wit_2_1 :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 31623) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b (divisor + 1 ) retval_2 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordDivisorsCovered a b (divisor + 1 ) retval_2 ) ”
  &&  emp
).

Definition shortest_chord_entail_wit_2_1_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  (ChordDivisorsCovered a b (divisor + 1 ) retval_2 )
.

Definition shortest_chord_entail_wit_2_2 :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 31623) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b (divisor + 1 ) retval_2 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordDivisorsCovered a b (divisor + 1 ) retval_2 ) ”
  &&  emp
).

Definition shortest_chord_entail_wit_2_2_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  (ChordDivisorsCovered a b (divisor + 1 ) retval_2 )
.

Definition shortest_chord_entail_wit_2_3 :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 31623) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b (divisor + 1 ) retval ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordDivisorsCovered a b (divisor + 1 ) retval ) ”
  &&  emp
).

Definition shortest_chord_entail_wit_2_3_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= retval)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval < answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  (ChordDivisorsCovered a b (divisor + 1 ) retval )
.

Definition shortest_chord_entail_wit_2_4 :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 31623) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b (divisor + 1 ) answer ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordDivisorsCovered a b (divisor + 1 ) answer ) ”
  &&  emp
).

Definition shortest_chord_entail_wit_2_4_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= answer)) (PreH2 : (retval_2 = (aligned_lcm (a) (b) ((difference ÷ divisor ))))) (PreH3 : (1 <= retval_2)) (PreH4 : (retval_2 < 4000000000000000000)) (PreH5 : (retval >= answer)) (PreH6 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH7 : (1 <= retval)) (PreH8 : (retval < 4000000000000000000)) (PreH9 : ((difference % ( divisor ) ) = 0)) (PreH10 : ((divisor * divisor ) <= difference)) (PreH11 : (1 <= a)) (PreH12 : (a <= 1000000000)) (PreH13 : (1 <= b)) (PreH14 : (b <= 1000000000)) (PreH15 : (a <> b)) (PreH16 : (difference = (Zabs ((a - b ))))) (PreH17 : (1 <= difference)) (PreH18 : (difference <= 999999999)) (PreH19 : (1 <= divisor)) (PreH20 : (divisor <= 31623)) (PreH21 : (1 <= answer)) (PreH22 : (answer <= 1000000000000000000)) (PreH23 : (ChordDivisorsCovered a b divisor answer )),
  (ChordDivisorsCovered a b (divisor + 1 ) answer )
.

Definition shortest_chord_entail_wit_2_5 :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((difference % ( divisor ) ) <> 0)) (PreH2 : ((divisor * divisor ) <= difference)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (a <> b)) (PreH8 : (difference = (Zabs ((a - b ))))) (PreH9 : (1 <= difference)) (PreH10 : (difference <= 999999999)) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 31623)) (PreH13 : (1 <= answer)) (PreH14 : (answer <= 1000000000000000000)) (PreH15 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 31623) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b (divisor + 1 ) answer ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((difference % ( divisor ) ) <> 0)) (PreH2 : ((divisor * divisor ) <= difference)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (a <> b)) (PreH8 : (difference = (Zabs ((a - b ))))) (PreH9 : (1 <= difference)) (PreH10 : (difference <= 999999999)) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 31623)) (PreH13 : (1 <= answer)) (PreH14 : (answer <= 1000000000000000000)) (PreH15 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordDivisorsCovered a b (divisor + 1 ) answer ) ”
  &&  emp
).

Definition shortest_chord_entail_wit_2_5_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((difference % ( divisor ) ) <> 0)) (PreH2 : ((divisor * divisor ) <= difference)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (a <> b)) (PreH8 : (difference = (Zabs ((a - b ))))) (PreH9 : (1 <= difference)) (PreH10 : (difference <= 999999999)) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 31623)) (PreH13 : (1 <= answer)) (PreH14 : (answer <= 1000000000000000000)) (PreH15 : (ChordDivisorsCovered a b divisor answer )),
  (ChordDivisorsCovered a b (divisor + 1 ) answer )
.

Definition shortest_chord_return_wit_1 :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((divisor * divisor ) > difference)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (a <> b)) (PreH7 : (difference = (Zabs ((a - b ))))) (PreH8 : (1 <= difference)) (PreH9 : (difference <= 999999999)) (PreH10 : (1 <= divisor)) (PreH11 : (divisor <= 31623)) (PreH12 : (1 <= answer)) (PreH13 : (answer <= 1000000000000000000)) (PreH14 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordMinimum a b answer ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((divisor * divisor ) > difference)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (a <> b)) (PreH7 : (difference = (Zabs ((a - b ))))) (PreH8 : (1 <= difference)) (PreH9 : (difference <= 999999999)) (PreH10 : (1 <= divisor)) (PreH11 : (divisor <= 31623)) (PreH12 : (1 <= answer)) (PreH13 : (answer <= 1000000000000000000)) (PreH14 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (ChordMinimum a b answer ) ”
  &&  emp
).

Definition shortest_chord_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((divisor * divisor ) > difference)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)) (PreH6 : (a <> b)) (PreH7 : (difference = (Zabs ((a - b ))))) (PreH8 : (1 <= difference)) (PreH9 : (difference <= 999999999)) (PreH10 : (1 <= divisor)) (PreH11 : (divisor <= 31623)) (PreH12 : (1 <= answer)) (PreH13 : (answer <= 1000000000000000000)) (PreH14 : (ChordDivisorsCovered a b divisor answer )),
  (ChordMinimum a b answer )
.

Definition shortest_chord_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a = b)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)),
  TT && emp 
|--
  “ (ChordMinimum a b a ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a = b)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)),
  TT && emp 
|--
  “ (ChordMinimum a a a ) ”
  &&  emp
).

Definition shortest_chord_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a = b)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)),
  (ChordMinimum a a a )
.

Definition shortest_chord_partial_solve_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <> b)) (PreH2 : (1 <= a)) (PreH3 : (a <= 1000000000)) (PreH4 : (1 <= b)) (PreH5 : (b <= 1000000000)),
  TT && emp 
|--
  “ (INT_MIN < (a - b )) ”
  &&  “ ((a - b ) <= INT_MAX) ”
  &&  “ (a <> b) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp
.

Definition shortest_chord_partial_solve_wit_2 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs ((a - b ))))) (PreH2 : (a <> b)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)),
  TT && emp 
|--
  “ (0 <= a) ”
  &&  “ (a <= 1999999998) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 1999999998) ”
  &&  “ (retval = (Zabs ((a - b )))) ”
  &&  “ (a <> b) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp
.

Definition shortest_chord_partial_solve_wit_3 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z)  (PreH1 : ((difference % ( divisor ) ) = 0)) (PreH2 : ((divisor * divisor ) <= difference)) (PreH3 : (1 <= a)) (PreH4 : (a <= 1000000000)) (PreH5 : (1 <= b)) (PreH6 : (b <= 1000000000)) (PreH7 : (a <> b)) (PreH8 : (difference = (Zabs ((a - b ))))) (PreH9 : (1 <= difference)) (PreH10 : (difference <= 999999999)) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 31623)) (PreH13 : (1 <= answer)) (PreH14 : (answer <= 1000000000000000000)) (PreH15 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 999999999) ”
  &&  “ ((difference % ( divisor ) ) = 0) ”
  &&  “ ((divisor * divisor ) <= difference) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 31623) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b divisor answer ) ”
  &&  emp
.

Definition shortest_chord_partial_solve_wit_4_pure :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval < answer)) (PreH2 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH3 : (1 <= retval)) (PreH4 : (retval < 4000000000000000000)) (PreH5 : ((difference % ( divisor ) ) = 0)) (PreH6 : ((divisor * divisor ) <= difference)) (PreH7 : (1 <= a)) (PreH8 : (a <= 1000000000)) (PreH9 : (1 <= b)) (PreH10 : (b <= 1000000000)) (PreH11 : (a <> b)) (PreH12 : (difference = (Zabs ((a - b ))))) (PreH13 : (1 <= difference)) (PreH14 : (difference <= 999999999)) (PreH15 : (1 <= divisor)) (PreH16 : (divisor <= 31623)) (PreH17 : (1 <= answer)) (PreH18 : (answer <= 1000000000000000000)) (PreH19 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ ((difference ÷ divisor ) <= 999999999) ”
  &&  “ (1 <= (difference ÷ divisor )) ”
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <= INT64_MAX)) (PreH2 : (retval >= INT64_MIN)) (PreH3 : (divisor <= INT_MAX)) (PreH4 : (difference <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (difference >= INT_MIN)) (PreH9 : (b >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (retval < answer)) (PreH12 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH13 : (1 <= retval)) (PreH14 : (retval < 4000000000000000000)) (PreH15 : ((difference % ( divisor ) ) = 0)) (PreH16 : ((divisor * divisor ) <= difference)) (PreH17 : (1 <= a)) (PreH18 : (a <= 1000000000)) (PreH19 : (1 <= b)) (PreH20 : (b <= 1000000000)) (PreH21 : (a <> b)) (PreH22 : (difference = (Zabs ((a - b ))))) (PreH23 : (1 <= difference)) (PreH24 : (difference <= 999999999)) (PreH25 : (1 <= divisor)) (PreH26 : (divisor <= 31623)) (PreH27 : (1 <= answer)) (PreH28 : (answer <= 1000000000000000000)) (PreH29 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ (1 <= (difference ÷ divisor )) ”
  &&  “ ((difference ÷ divisor ) <= 999999999) ”
).

Definition shortest_chord_partial_solve_wit_4_pure_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <= INT64_MAX)) (PreH2 : (retval >= INT64_MIN)) (PreH3 : (divisor <= INT_MAX)) (PreH4 : (difference <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (difference >= INT_MIN)) (PreH9 : (b >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (retval < answer)) (PreH12 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH13 : (1 <= retval)) (PreH14 : (retval < 4000000000000000000)) (PreH15 : ((difference % ( divisor ) ) = 0)) (PreH16 : ((divisor * divisor ) <= difference)) (PreH17 : (1 <= a)) (PreH18 : (a <= 1000000000)) (PreH19 : (1 <= b)) (PreH20 : (b <= 1000000000)) (PreH21 : (a <> b)) (PreH22 : (difference = (Zabs ((a - b ))))) (PreH23 : (1 <= difference)) (PreH24 : (difference <= 999999999)) (PreH25 : (1 <= divisor)) (PreH26 : (divisor <= 31623)) (PreH27 : (1 <= answer)) (PreH28 : (answer <= 1000000000000000000)) (PreH29 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ (1 <= (difference ÷ divisor )) ”
.

Definition shortest_chord_partial_solve_wit_4_pure_split_goal_2 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval <= INT64_MAX)) (PreH2 : (retval >= INT64_MIN)) (PreH3 : (divisor <= INT_MAX)) (PreH4 : (difference <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (divisor >= INT_MIN)) (PreH8 : (difference >= INT_MIN)) (PreH9 : (b >= INT_MIN)) (PreH10 : (a >= INT_MIN)) (PreH11 : (retval < answer)) (PreH12 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH13 : (1 <= retval)) (PreH14 : (retval < 4000000000000000000)) (PreH15 : ((difference % ( divisor ) ) = 0)) (PreH16 : ((divisor * divisor ) <= difference)) (PreH17 : (1 <= a)) (PreH18 : (a <= 1000000000)) (PreH19 : (1 <= b)) (PreH20 : (b <= 1000000000)) (PreH21 : (a <> b)) (PreH22 : (difference = (Zabs ((a - b ))))) (PreH23 : (1 <= difference)) (PreH24 : (difference <= 999999999)) (PreH25 : (1 <= divisor)) (PreH26 : (divisor <= 31623)) (PreH27 : (1 <= answer)) (PreH28 : (answer <= 1000000000000000000)) (PreH29 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> retval)
|--
  “ ((difference ÷ divisor ) <= 999999999) ”
.

Definition shortest_chord_partial_solve_wit_4_aux :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval < answer)) (PreH2 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH3 : (1 <= retval)) (PreH4 : (retval < 4000000000000000000)) (PreH5 : ((difference % ( divisor ) ) = 0)) (PreH6 : ((divisor * divisor ) <= difference)) (PreH7 : (1 <= a)) (PreH8 : (a <= 1000000000)) (PreH9 : (1 <= b)) (PreH10 : (b <= 1000000000)) (PreH11 : (a <> b)) (PreH12 : (difference = (Zabs ((a - b ))))) (PreH13 : (1 <= difference)) (PreH14 : (difference <= 999999999)) (PreH15 : (1 <= divisor)) (PreH16 : (divisor <= 31623)) (PreH17 : (1 <= answer)) (PreH18 : (answer <= 1000000000000000000)) (PreH19 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= (difference ÷ divisor )) ”
  &&  “ ((difference ÷ divisor ) <= 999999999) ”
  &&  “ (retval < answer) ”
  &&  “ (retval = (aligned_lcm (a) (b) (divisor))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval < 4000000000000000000) ”
  &&  “ ((difference % ( divisor ) ) = 0) ”
  &&  “ ((divisor * divisor ) <= difference) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 31623) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b divisor answer ) ”
  &&  emp
.

Definition shortest_chord_partial_solve_wit_4 := shortest_chord_partial_solve_wit_4_pure -> shortest_chord_partial_solve_wit_4_aux.

Definition shortest_chord_partial_solve_wit_5_pure :=
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval >= answer)) (PreH2 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH3 : (1 <= retval)) (PreH4 : (retval < 4000000000000000000)) (PreH5 : ((difference % ( divisor ) ) = 0)) (PreH6 : ((divisor * divisor ) <= difference)) (PreH7 : (1 <= a)) (PreH8 : (a <= 1000000000)) (PreH9 : (1 <= b)) (PreH10 : (b <= 1000000000)) (PreH11 : (a <> b)) (PreH12 : (difference = (Zabs ((a - b ))))) (PreH13 : (1 <= difference)) (PreH14 : (difference <= 999999999)) (PreH15 : (1 <= divisor)) (PreH16 : (divisor <= 31623)) (PreH17 : (1 <= answer)) (PreH18 : (answer <= 1000000000000000000)) (PreH19 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((difference ÷ divisor ) <= 999999999) ”
  &&  “ (1 <= (difference ÷ divisor )) ”
) \/
(
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (retval <= INT64_MAX)) (PreH3 : (answer >= INT64_MIN)) (PreH4 : (retval >= INT64_MIN)) (PreH5 : (divisor <= INT_MAX)) (PreH6 : (difference <= INT_MAX)) (PreH7 : (b <= INT_MAX)) (PreH8 : (a <= INT_MAX)) (PreH9 : (divisor >= INT_MIN)) (PreH10 : (difference >= INT_MIN)) (PreH11 : (b >= INT_MIN)) (PreH12 : (a >= INT_MIN)) (PreH13 : (retval >= answer)) (PreH14 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH15 : (1 <= retval)) (PreH16 : (retval < 4000000000000000000)) (PreH17 : ((difference % ( divisor ) ) = 0)) (PreH18 : ((divisor * divisor ) <= difference)) (PreH19 : (1 <= a)) (PreH20 : (a <= 1000000000)) (PreH21 : (1 <= b)) (PreH22 : (b <= 1000000000)) (PreH23 : (a <> b)) (PreH24 : (difference = (Zabs ((a - b ))))) (PreH25 : (1 <= difference)) (PreH26 : (difference <= 999999999)) (PreH27 : (1 <= divisor)) (PreH28 : (divisor <= 31623)) (PreH29 : (1 <= answer)) (PreH30 : (answer <= 1000000000000000000)) (PreH31 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (1 <= (difference ÷ divisor )) ”
  &&  “ ((difference ÷ divisor ) <= 999999999) ”
).

Definition shortest_chord_partial_solve_wit_5_pure_split_goal_1 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (retval <= INT64_MAX)) (PreH3 : (answer >= INT64_MIN)) (PreH4 : (retval >= INT64_MIN)) (PreH5 : (divisor <= INT_MAX)) (PreH6 : (difference <= INT_MAX)) (PreH7 : (b <= INT_MAX)) (PreH8 : (a <= INT_MAX)) (PreH9 : (divisor >= INT_MIN)) (PreH10 : (difference >= INT_MIN)) (PreH11 : (b >= INT_MIN)) (PreH12 : (a >= INT_MIN)) (PreH13 : (retval >= answer)) (PreH14 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH15 : (1 <= retval)) (PreH16 : (retval < 4000000000000000000)) (PreH17 : ((difference % ( divisor ) ) = 0)) (PreH18 : ((divisor * divisor ) <= difference)) (PreH19 : (1 <= a)) (PreH20 : (a <= 1000000000)) (PreH21 : (1 <= b)) (PreH22 : (b <= 1000000000)) (PreH23 : (a <> b)) (PreH24 : (difference = (Zabs ((a - b ))))) (PreH25 : (1 <= difference)) (PreH26 : (difference <= 999999999)) (PreH27 : (1 <= divisor)) (PreH28 : (divisor <= 31623)) (PreH29 : (1 <= answer)) (PreH30 : (answer <= 1000000000000000000)) (PreH31 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (1 <= (difference ÷ divisor )) ”
.

Definition shortest_chord_partial_solve_wit_5_pure_split_goal_2 :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (retval <= INT64_MAX)) (PreH3 : (answer >= INT64_MIN)) (PreH4 : (retval >= INT64_MIN)) (PreH5 : (divisor <= INT_MAX)) (PreH6 : (difference <= INT_MAX)) (PreH7 : (b <= INT_MAX)) (PreH8 : (a <= INT_MAX)) (PreH9 : (divisor >= INT_MIN)) (PreH10 : (difference >= INT_MIN)) (PreH11 : (b >= INT_MIN)) (PreH12 : (a >= INT_MIN)) (PreH13 : (retval >= answer)) (PreH14 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH15 : (1 <= retval)) (PreH16 : (retval < 4000000000000000000)) (PreH17 : ((difference % ( divisor ) ) = 0)) (PreH18 : ((divisor * divisor ) <= difference)) (PreH19 : (1 <= a)) (PreH20 : (a <= 1000000000)) (PreH21 : (1 <= b)) (PreH22 : (b <= 1000000000)) (PreH23 : (a <> b)) (PreH24 : (difference = (Zabs ((a - b ))))) (PreH25 : (1 <= difference)) (PreH26 : (difference <= 999999999)) (PreH27 : (1 <= divisor)) (PreH28 : (divisor <= 31623)) (PreH29 : (1 <= answer)) (PreH30 : (answer <= 1000000000000000000)) (PreH31 : (ChordDivisorsCovered a b divisor answer )),
  ((( &( "value" ) )) # Int64  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "difference" ) )) # Int  |-> difference)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((difference ÷ divisor ) <= 999999999) ”
.

Definition shortest_chord_partial_solve_wit_5_aux :=
forall (a: Z) (b: Z) (difference: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval >= answer)) (PreH2 : (retval = (aligned_lcm (a) (b) (divisor)))) (PreH3 : (1 <= retval)) (PreH4 : (retval < 4000000000000000000)) (PreH5 : ((difference % ( divisor ) ) = 0)) (PreH6 : ((divisor * divisor ) <= difference)) (PreH7 : (1 <= a)) (PreH8 : (a <= 1000000000)) (PreH9 : (1 <= b)) (PreH10 : (b <= 1000000000)) (PreH11 : (a <> b)) (PreH12 : (difference = (Zabs ((a - b ))))) (PreH13 : (1 <= difference)) (PreH14 : (difference <= 999999999)) (PreH15 : (1 <= divisor)) (PreH16 : (divisor <= 31623)) (PreH17 : (1 <= answer)) (PreH18 : (answer <= 1000000000000000000)) (PreH19 : (ChordDivisorsCovered a b divisor answer )),
  TT && emp 
|--
  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= (difference ÷ divisor )) ”
  &&  “ ((difference ÷ divisor ) <= 999999999) ”
  &&  “ (retval >= answer) ”
  &&  “ (retval = (aligned_lcm (a) (b) (divisor))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval < 4000000000000000000) ”
  &&  “ ((difference % ( divisor ) ) = 0) ”
  &&  “ ((divisor * divisor ) <= difference) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (a <> b) ”
  &&  “ (difference = (Zabs ((a - b )))) ”
  &&  “ (1 <= difference) ”
  &&  “ (difference <= 999999999) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 31623) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= 1000000000000000000) ”
  &&  “ (ChordDivisorsCovered a b divisor answer ) ”
  &&  emp
.

Definition shortest_chord_partial_solve_wit_5 := shortest_chord_partial_solve_wit_5_pure -> shortest_chord_partial_solve_wit_5_aux.

Module Type VC_Correct.


Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_gcd_safety_wit_1 : gcd_safety_wit_1.
Axiom proof_of_gcd_safety_wit_2 : gcd_safety_wit_2.
Axiom proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Axiom proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Axiom proof_of_gcd_partial_solve_wit_1 : gcd_partial_solve_wit_1.
Axiom proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure.
Axiom proof_of_gcd_partial_solve_wit_2 : gcd_partial_solve_wit_2.
Axiom proof_of_candidate_lcm_safety_wit_1 : candidate_lcm_safety_wit_1.
Axiom proof_of_candidate_lcm_safety_wit_2 : candidate_lcm_safety_wit_2.
Axiom proof_of_candidate_lcm_safety_wit_3 : candidate_lcm_safety_wit_3.
Axiom proof_of_candidate_lcm_safety_wit_4 : candidate_lcm_safety_wit_4.
Axiom proof_of_candidate_lcm_safety_wit_5 : candidate_lcm_safety_wit_5.
Axiom proof_of_candidate_lcm_safety_wit_6 : candidate_lcm_safety_wit_6.
Axiom proof_of_candidate_lcm_safety_wit_7 : candidate_lcm_safety_wit_7.
Axiom proof_of_candidate_lcm_return_wit_1 : candidate_lcm_return_wit_1.
Axiom proof_of_candidate_lcm_partial_solve_wit_1_pure : candidate_lcm_partial_solve_wit_1_pure.
Axiom proof_of_candidate_lcm_partial_solve_wit_1 : candidate_lcm_partial_solve_wit_1.
Axiom proof_of_shortest_chord_safety_wit_1 : shortest_chord_safety_wit_1.
Axiom proof_of_shortest_chord_safety_wit_2 : shortest_chord_safety_wit_2.
Axiom proof_of_shortest_chord_safety_wit_3 : shortest_chord_safety_wit_3.
Axiom proof_of_shortest_chord_safety_wit_4 : shortest_chord_safety_wit_4.
Axiom proof_of_shortest_chord_safety_wit_5 : shortest_chord_safety_wit_5.
Axiom proof_of_shortest_chord_safety_wit_6 : shortest_chord_safety_wit_6.
Axiom proof_of_shortest_chord_safety_wit_7 : shortest_chord_safety_wit_7.
Axiom proof_of_shortest_chord_safety_wit_8 : shortest_chord_safety_wit_8.
Axiom proof_of_shortest_chord_safety_wit_9 : shortest_chord_safety_wit_9.
Axiom proof_of_shortest_chord_safety_wit_10 : shortest_chord_safety_wit_10.
Axiom proof_of_shortest_chord_safety_wit_11 : shortest_chord_safety_wit_11.
Axiom proof_of_shortest_chord_safety_wit_12 : shortest_chord_safety_wit_12.
Axiom proof_of_shortest_chord_safety_wit_13 : shortest_chord_safety_wit_13.
Axiom proof_of_shortest_chord_safety_wit_14 : shortest_chord_safety_wit_14.
Axiom proof_of_shortest_chord_safety_wit_15 : shortest_chord_safety_wit_15.
Axiom proof_of_shortest_chord_safety_wit_16 : shortest_chord_safety_wit_16.
Axiom proof_of_shortest_chord_safety_wit_17 : shortest_chord_safety_wit_17.
Axiom proof_of_shortest_chord_safety_wit_18 : shortest_chord_safety_wit_18.
Axiom proof_of_shortest_chord_safety_wit_19 : shortest_chord_safety_wit_19.
Axiom proof_of_shortest_chord_entail_wit_1 : shortest_chord_entail_wit_1.
Axiom proof_of_shortest_chord_entail_wit_2_1 : shortest_chord_entail_wit_2_1.
Axiom proof_of_shortest_chord_entail_wit_2_2 : shortest_chord_entail_wit_2_2.
Axiom proof_of_shortest_chord_entail_wit_2_3 : shortest_chord_entail_wit_2_3.
Axiom proof_of_shortest_chord_entail_wit_2_4 : shortest_chord_entail_wit_2_4.
Axiom proof_of_shortest_chord_entail_wit_2_5 : shortest_chord_entail_wit_2_5.
Axiom proof_of_shortest_chord_return_wit_1 : shortest_chord_return_wit_1.
Axiom proof_of_shortest_chord_return_wit_2 : shortest_chord_return_wit_2.
Axiom proof_of_shortest_chord_partial_solve_wit_1 : shortest_chord_partial_solve_wit_1.
Axiom proof_of_shortest_chord_partial_solve_wit_2 : shortest_chord_partial_solve_wit_2.
Axiom proof_of_shortest_chord_partial_solve_wit_3 : shortest_chord_partial_solve_wit_3.
Axiom proof_of_shortest_chord_partial_solve_wit_4_pure : shortest_chord_partial_solve_wit_4_pure.
Axiom proof_of_shortest_chord_partial_solve_wit_4 : shortest_chord_partial_solve_wit_4.
Axiom proof_of_shortest_chord_partial_solve_wit_5_pure : shortest_chord_partial_solve_wit_5_pure.
Axiom proof_of_shortest_chord_partial_solve_wit_5 : shortest_chord_partial_solve_wit_5.

End VC_Correct.
