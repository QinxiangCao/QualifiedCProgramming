From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1082 Require Import congruence_equation_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1082 Require Import congruence_equation_c_program_spec.
Import congruence_equation_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1082.congruence_equation_lib.
Local Open Scope sac_scope.

(*----- Function modular_product -----*)

Definition modular_product_safety_wit_1 :=
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "multiplier" ) )) # Int  |-> multiplier)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (((value * multiplier ) <> (INT64_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_product_safety_wit_2 :=
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "multiplier" ) )) # Int  |-> multiplier)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ ((value * multiplier ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (value * multiplier )) ”
.

Definition modular_product_return_wit_1 :=
(
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  TT && emp 
|--
  “ (0 <= (signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32))) ”
  &&  “ ((signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ ((signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)) = ((value * multiplier ) % ( modulus ) )) ”
  &&  emp
) \/
(
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  TT && emp 
|--
  “ ((signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)) = ((value * multiplier ) % ( modulus ) )) ”
  &&  “ ((signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (0 <= (signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32))) ”
  &&  emp
).

Definition modular_product_return_wit_1_split_goal_1 :=
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  ((signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)) = ((value * multiplier ) % ( modulus ) ))
.

Definition modular_product_return_wit_1_split_goal_2 :=
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  ((signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)) < modulus)
.

Definition modular_product_return_wit_1_split_goal_3 :=
forall (value: Z) (multiplier: Z) (modulus: Z)  (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= INT_MAX)) (PreH3 : (0 <= value)) (PreH4 : (value < modulus)) (PreH5 : (0 <= multiplier)) (PreH6 : (multiplier <= INT_MAX)),
  (0 <= (signed_last_nbits (((value * multiplier ) % ( modulus ) )) (32)))
.

(*----- Function modular_inverse -----*)

Definition modular_inverse_safety_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : ((Zgcd (a) (b)) = 1)),
  ((( &( "x0" ) )) # Int  |->_)
  **  ((( &( "r1" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> a)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_inverse_safety_wit_2 :=
forall (a: Z) (b: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : ((Zgcd (a) (b)) = 1)),
  ((( &( "x1" ) )) # Int  |->_)
  **  ((( &( "x0" ) )) # Int  |-> 1)
  **  ((( &( "r1" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> a)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_inverse_safety_wit_3 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : (0 < r0)) (PreH6 : (r0 <= 2000000000)) (PreH7 : (0 <= r1)) (PreH8 : (r1 <= 2000000000)) (PreH9 : ((Zgcd (r0) (r1)) = 1)) (PreH10 : (0 <= x0)) (PreH11 : (x0 < b)) (PreH12 : (0 <= x1)) (PreH13 : (x1 < b)) (PreH14 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH15 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_inverse_safety_wit_4 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 > 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ ((r0 <> (INT_MIN)) \/ (r1 <> (-1))) ”
  &&  “ (r1 <> 0) ”
.

Definition modular_inverse_safety_wit_5 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 > 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "next_r" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ ((r0 <> (INT_MIN)) \/ (r1 <> (-1))) ”
  &&  “ (r1 <> 0) ”
.

Definition modular_inverse_safety_wit_6 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "next_x" ) )) # Int  |->_)
  **  ((( &( "term" ) )) # Int  |-> retval)
  **  ((( &( "next_r" ) )) # Int  |-> (r0 % ( r1 ) ))
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ ((((x0 - retval ) + b ) <> (INT64_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition modular_inverse_safety_wit_7 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "next_x" ) )) # Int  |->_)
  **  ((( &( "term" ) )) # Int  |-> retval)
  **  ((( &( "next_r" ) )) # Int  |-> (r0 % ( r1 ) ))
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ (((x0 - retval ) + b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((x0 - retval ) + b )) ”
.

Definition modular_inverse_safety_wit_8 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "next_x" ) )) # Int  |->_)
  **  ((( &( "term" ) )) # Int  |-> retval)
  **  ((( &( "next_r" ) )) # Int  |-> (r0 % ( r1 ) ))
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ ((x0 - retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x0 - retval )) ”
.

Definition modular_inverse_entail_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : ((Zgcd (a) (b)) = 1)),
  TT && emp 
|--
  “ (2 <= a) ”
  &&  “ (a <= 2000000000) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 2000000000) ”
  &&  “ (0 < a) ”
  &&  “ (a <= 2000000000) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= 2000000000) ”
  &&  “ ((Zgcd (a) (b)) = 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < b) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < b) ”
  &&  “ (((a * 1 ) % ( b ) ) = (a % ( b ) )) ”
  &&  “ (((a * 0 ) % ( b ) ) = (b % ( b ) )) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : ((Zgcd (a) (b)) = 1)),
  TT && emp 
|--
  “ (((a * 0 ) % ( b ) ) = (b % ( b ) )) ”
  &&  “ (((a * 1 ) % ( b ) ) = (a % ( b ) )) ”
  &&  emp
).

Definition modular_inverse_entail_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : ((Zgcd (a) (b)) = 1)),
  (((a * 0 ) % ( b ) ) = (b % ( b ) ))
.

Definition modular_inverse_entail_wit_1_split_goal_2 :=
forall (a: Z) (b: Z)  (PreH1 : (2 <= a)) (PreH2 : (a <= 2000000000)) (PreH3 : (2 <= b)) (PreH4 : (b <= 2000000000)) (PreH5 : ((Zgcd (a) (b)) = 1)),
  (((a * 1 ) % ( b ) ) = (a % ( b ) ))
.

Definition modular_inverse_entail_wit_2 :=
(
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  TT && emp 
|--
  “ (2 <= a) ”
  &&  “ (a <= 2000000000) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 2000000000) ”
  &&  “ (0 < r1) ”
  &&  “ (r1 <= 2000000000) ”
  &&  “ (0 <= (r0 % ( r1 ) )) ”
  &&  “ ((r0 % ( r1 ) ) <= 2000000000) ”
  &&  “ ((Zgcd (r1) ((r0 % ( r1 ) ))) = 1) ”
  &&  “ (0 <= x1) ”
  &&  “ (x1 < b) ”
  &&  “ (0 <= (signed_last_nbits ((((x0 - retval ) + b ) % ( b ) )) (32))) ”
  &&  “ ((signed_last_nbits ((((x0 - retval ) + b ) % ( b ) )) (32)) < b) ”
  &&  “ (((a * x1 ) % ( b ) ) = (r1 % ( b ) )) ”
  &&  “ (((a * (signed_last_nbits ((((x0 - retval ) + b ) % ( b ) )) (32)) ) % ( b ) ) = ((r0 % ( r1 ) ) % ( b ) )) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  TT && emp 
|--
  “ (((a * (signed_last_nbits ((((x0 - ((x1 * (r0 ÷ r1 ) ) % ( b ) ) ) + b ) % ( b ) )) (32)) ) % ( b ) ) = ((r0 % ( r1 ) ) % ( b ) )) ”
  &&  “ ((signed_last_nbits ((((x0 - ((x1 * (r0 ÷ r1 ) ) % ( b ) ) ) + b ) % ( b ) )) (32)) < b) ”
  &&  “ (0 <= (signed_last_nbits ((((x0 - ((x1 * (r0 ÷ r1 ) ) % ( b ) ) ) + b ) % ( b ) )) (32))) ”
  &&  “ ((Zgcd (r1) ((r0 % ( r1 ) ))) = 1) ”
  &&  “ ((r0 % ( r1 ) ) <= 2000000000) ”
  &&  “ (0 <= (r0 % ( r1 ) )) ”
  &&  emp
).

Definition modular_inverse_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  (((a * (signed_last_nbits ((((x0 - ((x1 * (r0 ÷ r1 ) ) % ( b ) ) ) + b ) % ( b ) )) (32)) ) % ( b ) ) = ((r0 % ( r1 ) ) % ( b ) ))
.

Definition modular_inverse_entail_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((signed_last_nbits ((((x0 - ((x1 * (r0 ÷ r1 ) ) % ( b ) ) ) + b ) % ( b ) )) (32)) < b)
.

Definition modular_inverse_entail_wit_2_split_goal_3 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  (0 <= (signed_last_nbits ((((x0 - ((x1 * (r0 ÷ r1 ) ) % ( b ) ) ) + b ) % ( b ) )) (32)))
.

Definition modular_inverse_entail_wit_2_split_goal_4 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((Zgcd (r1) ((r0 % ( r1 ) ))) = 1)
.

Definition modular_inverse_entail_wit_2_split_goal_5 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((r0 % ( r1 ) ) <= 2000000000)
.

Definition modular_inverse_entail_wit_2_split_goal_6 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < b)) (PreH3 : (retval = ((x1 * (r0 ÷ r1 ) ) % ( b ) ))) (PreH4 : (r1 > 0)) (PreH5 : (2 <= a)) (PreH6 : (a <= 2000000000)) (PreH7 : (2 <= b)) (PreH8 : (b <= 2000000000)) (PreH9 : (0 < r0)) (PreH10 : (r0 <= 2000000000)) (PreH11 : (0 <= r1)) (PreH12 : (r1 <= 2000000000)) (PreH13 : ((Zgcd (r0) (r1)) = 1)) (PreH14 : (0 <= x0)) (PreH15 : (x0 < b)) (PreH16 : (0 <= x1)) (PreH17 : (x1 < b)) (PreH18 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH19 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  (0 <= (r0 % ( r1 ) ))
.

Definition modular_inverse_return_wit_1 :=
(
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 <= 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  TT && emp 
|--
  “ (LeastPositiveInverse a b x0 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 <= 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  TT && emp 
|--
  “ (LeastPositiveInverse a b x0 ) ”
  &&  emp
).

Definition modular_inverse_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 <= 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  (LeastPositiveInverse a b x0 )
.

Definition modular_inverse_partial_solve_wit_1_pure :=
(
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 > 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "term" ) )) # Int  |->_)
  **  ((( &( "next_r" ) )) # Int  |-> (r0 % ( r1 ) ))
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ ((r0 ÷ r1 ) <= INT_MAX) ”
  &&  “ (0 <= (r0 ÷ r1 )) ”
) \/
(
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (x1 <= INT_MAX)) (PreH2 : (x0 <= INT_MAX)) (PreH3 : (r1 <= INT_MAX)) (PreH4 : (r0 <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : ((r0 ÷ r1 ) <= INT_MAX)) (PreH8 : ((r0 % ( r1 ) ) <= INT_MAX)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (x0 >= INT_MIN)) (PreH11 : (r1 >= INT_MIN)) (PreH12 : (r0 >= INT_MIN)) (PreH13 : (b >= INT_MIN)) (PreH14 : (a >= INT_MIN)) (PreH15 : ((r0 ÷ r1 ) >= INT_MIN)) (PreH16 : ((r0 % ( r1 ) ) >= INT_MIN)) (PreH17 : (r1 > 0)) (PreH18 : (2 <= a)) (PreH19 : (a <= 2000000000)) (PreH20 : (2 <= b)) (PreH21 : (b <= 2000000000)) (PreH22 : (0 < r0)) (PreH23 : (r0 <= 2000000000)) (PreH24 : (0 <= r1)) (PreH25 : (r1 <= 2000000000)) (PreH26 : ((Zgcd (r0) (r1)) = 1)) (PreH27 : (0 <= x0)) (PreH28 : (x0 < b)) (PreH29 : (0 <= x1)) (PreH30 : (x1 < b)) (PreH31 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH32 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "term" ) )) # Int  |->_)
  **  ((( &( "next_r" ) )) # Int  |-> (r0 % ( r1 ) ))
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ (0 <= (r0 ÷ r1 )) ”
).

Definition modular_inverse_partial_solve_wit_1_pure_split_goal_1 :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (x1 <= INT_MAX)) (PreH2 : (x0 <= INT_MAX)) (PreH3 : (r1 <= INT_MAX)) (PreH4 : (r0 <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : ((r0 ÷ r1 ) <= INT_MAX)) (PreH8 : ((r0 % ( r1 ) ) <= INT_MAX)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (x0 >= INT_MIN)) (PreH11 : (r1 >= INT_MIN)) (PreH12 : (r0 >= INT_MIN)) (PreH13 : (b >= INT_MIN)) (PreH14 : (a >= INT_MIN)) (PreH15 : ((r0 ÷ r1 ) >= INT_MIN)) (PreH16 : ((r0 % ( r1 ) ) >= INT_MIN)) (PreH17 : (r1 > 0)) (PreH18 : (2 <= a)) (PreH19 : (a <= 2000000000)) (PreH20 : (2 <= b)) (PreH21 : (b <= 2000000000)) (PreH22 : (0 < r0)) (PreH23 : (r0 <= 2000000000)) (PreH24 : (0 <= r1)) (PreH25 : (r1 <= 2000000000)) (PreH26 : ((Zgcd (r0) (r1)) = 1)) (PreH27 : (0 <= x0)) (PreH28 : (x0 < b)) (PreH29 : (0 <= x1)) (PreH30 : (x1 < b)) (PreH31 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH32 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  ((( &( "term" ) )) # Int  |->_)
  **  ((( &( "next_r" ) )) # Int  |-> (r0 % ( r1 ) ))
  **  ((( &( "q" ) )) # Int  |-> (r0 ÷ r1 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "r0" ) )) # Int  |-> r0)
  **  ((( &( "r1" ) )) # Int  |-> r1)
  **  ((( &( "x0" ) )) # Int  |-> x0)
  **  ((( &( "x1" ) )) # Int  |-> x1)
|--
  “ (0 <= (r0 ÷ r1 )) ”
.

Definition modular_inverse_partial_solve_wit_1_aux :=
forall (a: Z) (b: Z) (r0: Z) (r1: Z) (x0: Z) (x1: Z)  (PreH1 : (r1 > 0)) (PreH2 : (2 <= a)) (PreH3 : (a <= 2000000000)) (PreH4 : (2 <= b)) (PreH5 : (b <= 2000000000)) (PreH6 : (0 < r0)) (PreH7 : (r0 <= 2000000000)) (PreH8 : (0 <= r1)) (PreH9 : (r1 <= 2000000000)) (PreH10 : ((Zgcd (r0) (r1)) = 1)) (PreH11 : (0 <= x0)) (PreH12 : (x0 < b)) (PreH13 : (0 <= x1)) (PreH14 : (x1 < b)) (PreH15 : (((a * x0 ) % ( b ) ) = (r0 % ( b ) ))) (PreH16 : (((a * x1 ) % ( b ) ) = (r1 % ( b ) ))),
  TT && emp 
|--
  “ (1 <= b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (0 <= x1) ”
  &&  “ (x1 < b) ”
  &&  “ (0 <= (r0 ÷ r1 )) ”
  &&  “ ((r0 ÷ r1 ) <= INT_MAX) ”
  &&  “ (r1 > 0) ”
  &&  “ (2 <= a) ”
  &&  “ (a <= 2000000000) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 2000000000) ”
  &&  “ (0 < r0) ”
  &&  “ (r0 <= 2000000000) ”
  &&  “ (0 <= r1) ”
  &&  “ (r1 <= 2000000000) ”
  &&  “ ((Zgcd (r0) (r1)) = 1) ”
  &&  “ (0 <= x0) ”
  &&  “ (x0 < b) ”
  &&  “ (0 <= x1) ”
  &&  “ (x1 < b) ”
  &&  “ (((a * x0 ) % ( b ) ) = (r0 % ( b ) )) ”
  &&  “ (((a * x1 ) % ( b ) ) = (r1 % ( b ) )) ”
  &&  emp
.

Definition modular_inverse_partial_solve_wit_1 := modular_inverse_partial_solve_wit_1_pure -> modular_inverse_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_modular_product_safety_wit_1 : modular_product_safety_wit_1.
Axiom proof_of_modular_product_safety_wit_2 : modular_product_safety_wit_2.
Axiom proof_of_modular_product_return_wit_1 : modular_product_return_wit_1.
Axiom proof_of_modular_inverse_safety_wit_1 : modular_inverse_safety_wit_1.
Axiom proof_of_modular_inverse_safety_wit_2 : modular_inverse_safety_wit_2.
Axiom proof_of_modular_inverse_safety_wit_3 : modular_inverse_safety_wit_3.
Axiom proof_of_modular_inverse_safety_wit_4 : modular_inverse_safety_wit_4.
Axiom proof_of_modular_inverse_safety_wit_5 : modular_inverse_safety_wit_5.
Axiom proof_of_modular_inverse_safety_wit_6 : modular_inverse_safety_wit_6.
Axiom proof_of_modular_inverse_safety_wit_7 : modular_inverse_safety_wit_7.
Axiom proof_of_modular_inverse_safety_wit_8 : modular_inverse_safety_wit_8.
Axiom proof_of_modular_inverse_entail_wit_1 : modular_inverse_entail_wit_1.
Axiom proof_of_modular_inverse_entail_wit_2 : modular_inverse_entail_wit_2.
Axiom proof_of_modular_inverse_return_wit_1 : modular_inverse_return_wit_1.
Axiom proof_of_modular_inverse_partial_solve_wit_1_pure : modular_inverse_partial_solve_wit_1_pure.
Axiom proof_of_modular_inverse_partial_solve_wit_1 : modular_inverse_partial_solve_wit_1.

End VC_Correct.
