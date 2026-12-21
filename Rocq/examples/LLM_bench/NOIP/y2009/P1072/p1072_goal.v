From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1072 Require Import p1072_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1072 Require Import p1072_c_program_spec.
Import p1072_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1072.p1072_lib.
Local Open Scope sac_scope.

(*----- Function positive_gcd -----*)

Definition positive_gcd_safety_wit_1 :=
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (1 <= left_2)) (PreH2 : (left_2 <= 2000000000)) (PreH3 : (0 <= right_2)) (PreH4 : (right_2 <= 2000000000)) (PreH5 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH6 : (1 <= left)) (PreH7 : (left <= 2000000000)) (PreH8 : (1 <= right)) (PreH9 : (right <= 2000000000)),
  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "right" ) )) # Int  |-> right_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition positive_gcd_safety_wit_2 :=
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 <> 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  ((( &( "remainder" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> left_2)
  **  ((( &( "right" ) )) # Int  |-> right_2)
|--
  “ ((left_2 <> (INT_MIN)) \/ (right_2 <> (-1))) ”
  &&  “ (right_2 <> 0) ”
.

Definition positive_gcd_entail_wit_1 :=
forall (left: Z) (right: Z)  (PreH1 : (1 <= left)) (PreH2 : (left <= 2000000000)) (PreH3 : (1 <= right)) (PreH4 : (right <= 2000000000)),
  TT && emp 
|--
  “ (1 <= left) ”
  &&  “ (left <= 2000000000) ”
  &&  “ (0 <= right) ”
  &&  “ (right <= 2000000000) ”
  &&  “ ((Z.gcd (left) (right)) = (Z.gcd (left) (right))) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= 2000000000) ”
  &&  “ (1 <= right) ”
  &&  “ (right <= 2000000000) ”
  &&  emp
.

Definition positive_gcd_entail_wit_2 :=
(
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 <> 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  TT && emp 
|--
  “ (1 <= right_2) ”
  &&  “ (right_2 <= 2000000000) ”
  &&  “ (0 <= (left_2 % ( right_2 ) )) ”
  &&  “ ((left_2 % ( right_2 ) ) <= 2000000000) ”
  &&  “ ((Z.gcd (right_2) ((left_2 % ( right_2 ) ))) = (Z.gcd (left) (right))) ”
  &&  “ (1 <= left) ”
  &&  “ (left <= 2000000000) ”
  &&  “ (1 <= right) ”
  &&  “ (right <= 2000000000) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 <> 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  TT && emp 
|--
  “ ((Z.gcd (right_2) ((left_2 % ( right_2 ) ))) = (Z.gcd (left) (right))) ”
  &&  “ ((left_2 % ( right_2 ) ) <= 2000000000) ”
  &&  “ (0 <= (left_2 % ( right_2 ) )) ”
  &&  emp
).

Definition positive_gcd_entail_wit_2_split_goal_1 :=
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 <> 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  ((Z.gcd (right_2) ((left_2 % ( right_2 ) ))) = (Z.gcd (left) (right)))
.

Definition positive_gcd_entail_wit_2_split_goal_2 :=
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 <> 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  ((left_2 % ( right_2 ) ) <= 2000000000)
.

Definition positive_gcd_entail_wit_2_split_goal_3 :=
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 <> 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  (0 <= (left_2 % ( right_2 ) ))
.

Definition positive_gcd_return_wit_1 :=
(
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 = 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  TT && emp 
|--
  “ (1 <= left_2) ”
  &&  “ (left_2 <= 2000000000) ”
  &&  “ (left_2 = (Z.gcd (left) (right))) ”
  &&  emp
) \/
(
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 = 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  TT && emp 
|--
  “ (left_2 = (Z.gcd (left) (right))) ”
  &&  emp
).

Definition positive_gcd_return_wit_1_split_goal_1 :=
forall (left: Z) (right: Z) (left_2: Z) (right_2: Z)  (PreH1 : (right_2 = 0)) (PreH2 : (1 <= left_2)) (PreH3 : (left_2 <= 2000000000)) (PreH4 : (0 <= right_2)) (PreH5 : (right_2 <= 2000000000)) (PreH6 : ((Z.gcd (left_2) (right_2)) = (Z.gcd (left) (right)))) (PreH7 : (1 <= left)) (PreH8 : (left <= 2000000000)) (PreH9 : (1 <= right)) (PreH10 : (right <= 2000000000)),
  (left_2 = (Z.gcd (left) (right)))
.

(*----- Function is_hankson_solution -----*)

Definition is_hankson_solution_safety_wit_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (retval <> a1)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 2000000000)) (PreH4 : (retval = (Z.gcd (candidate) (a0)))) (PreH5 : (p1072_pre a0 a1 b0 b1 )) (PreH6 : (1 <= candidate)) (PreH7 : (candidate <= b1)) (PreH8 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_hankson_solution_safety_wit_2 :=
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= 2000000000)) (PreH3 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH4 : (retval = a1)) (PreH5 : (1 <= retval)) (PreH6 : (retval <= 2000000000)) (PreH7 : (retval = (Z.gcd (candidate) (a0)))) (PreH8 : (p1072_pre a0 a1 b0 b1 )) (PreH9 : (1 <= candidate)) (PreH10 : (candidate <= b1)) (PreH11 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ ((b1 <> (INT_MIN)) \/ (b0 <> (-1))) ”
  &&  “ (b0 <> 0) ”
) \/
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= 2000000000)) (PreH3 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH4 : (retval = a1)) (PreH5 : (1 <= retval)) (PreH6 : (retval <= 2000000000)) (PreH7 : (retval = (Z.gcd (candidate) (a0)))) (PreH8 : (p1072_pre a0 a1 b0 b1 )) (PreH9 : (1 <= candidate)) (PreH10 : (candidate <= b1)) (PreH11 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ ((b1 <> (INT_MIN)) \/ (b0 <> (-1))) ”
  &&  “ (b0 <> 0) ”
).

Definition is_hankson_solution_safety_wit_2_split_goal_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= 2000000000)) (PreH3 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH4 : (retval = a1)) (PreH5 : (1 <= retval)) (PreH6 : (retval <= 2000000000)) (PreH7 : (retval = (Z.gcd (candidate) (a0)))) (PreH8 : (p1072_pre a0 a1 b0 b1 )) (PreH9 : (1 <= candidate)) (PreH10 : (candidate <= b1)) (PreH11 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ ((b1 <> (INT_MIN)) \/ (b0 <> (-1))) ”
.

Definition is_hankson_solution_safety_wit_2_split_goal_2 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= 2000000000)) (PreH3 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH4 : (retval = a1)) (PreH5 : (1 <= retval)) (PreH6 : (retval <= 2000000000)) (PreH7 : (retval = (Z.gcd (candidate) (a0)))) (PreH8 : (p1072_pre a0 a1 b0 b1 )) (PreH9 : (1 <= candidate)) (PreH10 : (candidate <= b1)) (PreH11 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (b0 <> 0) ”
.

Definition is_hankson_solution_safety_wit_3 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= 2000000000)) (PreH3 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH4 : (retval = a1)) (PreH5 : (1 <= retval)) (PreH6 : (retval <= 2000000000)) (PreH7 : (retval = (Z.gcd (candidate) (a0)))) (PreH8 : (p1072_pre a0 a1 b0 b1 )) (PreH9 : (1 <= candidate)) (PreH10 : (candidate <= b1)) (PreH11 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ ((candidate <> (INT_MIN)) \/ (retval_2 <> (-1))) ”
  &&  “ (retval_2 <> 0) ”
.

Definition is_hankson_solution_safety_wit_4 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) = (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_hankson_solution_safety_wit_5 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) <> (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |-> retval_2)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_hankson_solution_return_wit_1 :=
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) <> (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (0 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) <> (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (0 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  emp
).

Definition is_hankson_solution_return_wit_1_split_goal_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) <> (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  (0 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate)))
.

Definition is_hankson_solution_return_wit_2 :=
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) = (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (1 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) = (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (1 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  emp
).

Definition is_hankson_solution_return_wit_2_split_goal_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((candidate ÷ retval_2 ) = (b1 ÷ b0 ))) (PreH2 : (1 <= retval_2)) (PreH3 : (retval_2 <= 2000000000)) (PreH4 : (retval_2 = (Z.gcd (candidate) (b0)))) (PreH5 : (retval = a1)) (PreH6 : (1 <= retval)) (PreH7 : (retval <= 2000000000)) (PreH8 : (retval = (Z.gcd (candidate) (a0)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )) (PreH10 : (1 <= candidate)) (PreH11 : (candidate <= b1)) (PreH12 : ((b1 % ( candidate ) ) = 0)),
  (1 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate)))
.

Definition is_hankson_solution_return_wit_3 :=
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (retval <> a1)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 2000000000)) (PreH4 : (retval = (Z.gcd (candidate) (a0)))) (PreH5 : (p1072_pre a0 a1 b0 b1 )) (PreH6 : (1 <= candidate)) (PreH7 : (candidate <= b1)) (PreH8 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (0 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (retval <> a1)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 2000000000)) (PreH4 : (retval = (Z.gcd (candidate) (a0)))) (PreH5 : (p1072_pre a0 a1 b0 b1 )) (PreH6 : (1 <= candidate)) (PreH7 : (candidate <= b1)) (PreH8 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (0 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  emp
).

Definition is_hankson_solution_return_wit_3_split_goal_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (retval <> a1)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 2000000000)) (PreH4 : (retval = (Z.gcd (candidate) (a0)))) (PreH5 : (p1072_pre a0 a1 b0 b1 )) (PreH6 : (1 <= candidate)) (PreH7 : (candidate <= b1)) (PreH8 : ((b1 % ( candidate ) ) = 0)),
  (0 = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate)))
.

Definition is_hankson_solution_partial_solve_wit_1_pure :=
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )) (PreH2 : (1 <= candidate)) (PreH3 : (candidate <= b1)) (PreH4 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "first_gcd" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (a0 <= 2000000000) ”
  &&  “ (1 <= a0) ”
  &&  “ (candidate <= 2000000000) ”
) \/
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (b1 >= INT_MIN)) (PreH7 : (b0 >= INT_MIN)) (PreH8 : (a1 >= INT_MIN)) (PreH9 : (a0 >= INT_MIN)) (PreH10 : (candidate >= INT_MIN)) (PreH11 : (p1072_pre a0 a1 b0 b1 )) (PreH12 : (1 <= candidate)) (PreH13 : (candidate <= b1)) (PreH14 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "first_gcd" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (candidate <= 2000000000) ”
  &&  “ (1 <= a0) ”
  &&  “ (a0 <= 2000000000) ”
).

Definition is_hankson_solution_partial_solve_wit_1_pure_split_goal_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (b1 >= INT_MIN)) (PreH7 : (b0 >= INT_MIN)) (PreH8 : (a1 >= INT_MIN)) (PreH9 : (a0 >= INT_MIN)) (PreH10 : (candidate >= INT_MIN)) (PreH11 : (p1072_pre a0 a1 b0 b1 )) (PreH12 : (1 <= candidate)) (PreH13 : (candidate <= b1)) (PreH14 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "first_gcd" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (candidate <= 2000000000) ”
.

Definition is_hankson_solution_partial_solve_wit_1_pure_split_goal_2 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (b1 >= INT_MIN)) (PreH7 : (b0 >= INT_MIN)) (PreH8 : (a1 >= INT_MIN)) (PreH9 : (a0 >= INT_MIN)) (PreH10 : (candidate >= INT_MIN)) (PreH11 : (p1072_pre a0 a1 b0 b1 )) (PreH12 : (1 <= candidate)) (PreH13 : (candidate <= b1)) (PreH14 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "first_gcd" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (1 <= a0) ”
.

Definition is_hankson_solution_partial_solve_wit_1_pure_split_goal_3 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (b1 >= INT_MIN)) (PreH7 : (b0 >= INT_MIN)) (PreH8 : (a1 >= INT_MIN)) (PreH9 : (a0 >= INT_MIN)) (PreH10 : (candidate >= INT_MIN)) (PreH11 : (p1072_pre a0 a1 b0 b1 )) (PreH12 : (1 <= candidate)) (PreH13 : (candidate <= b1)) (PreH14 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "first_gcd" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (a0 <= 2000000000) ”
.

Definition is_hankson_solution_partial_solve_wit_1_aux :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )) (PreH2 : (1 <= candidate)) (PreH3 : (candidate <= b1)) (PreH4 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (1 <= candidate) ”
  &&  “ (candidate <= 2000000000) ”
  &&  “ (1 <= a0) ”
  &&  “ (a0 <= 2000000000) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= candidate) ”
  &&  “ (candidate <= b1) ”
  &&  “ ((b1 % ( candidate ) ) = 0) ”
  &&  emp
.

Definition is_hankson_solution_partial_solve_wit_1 := is_hankson_solution_partial_solve_wit_1_pure -> is_hankson_solution_partial_solve_wit_1_aux.

Definition is_hankson_solution_partial_solve_wit_2_pure :=
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (retval = a1)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 2000000000)) (PreH4 : (retval = (Z.gcd (candidate) (a0)))) (PreH5 : (p1072_pre a0 a1 b0 b1 )) (PreH6 : (1 <= candidate)) (PreH7 : (candidate <= b1)) (PreH8 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |->_)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (b0 <= 2000000000) ”
  &&  “ (1 <= b0) ”
  &&  “ (candidate <= 2000000000) ”
) \/
(
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (b1 >= INT_MIN)) (PreH8 : (b0 >= INT_MIN)) (PreH9 : (a1 >= INT_MIN)) (PreH10 : (a0 >= INT_MIN)) (PreH11 : (candidate >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval = a1)) (PreH14 : (1 <= retval)) (PreH15 : (retval <= 2000000000)) (PreH16 : (retval = (Z.gcd (candidate) (a0)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )) (PreH18 : (1 <= candidate)) (PreH19 : (candidate <= b1)) (PreH20 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |->_)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (candidate <= 2000000000) ”
  &&  “ (1 <= b0) ”
  &&  “ (b0 <= 2000000000) ”
).

Definition is_hankson_solution_partial_solve_wit_2_pure_split_goal_1 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (b1 >= INT_MIN)) (PreH8 : (b0 >= INT_MIN)) (PreH9 : (a1 >= INT_MIN)) (PreH10 : (a0 >= INT_MIN)) (PreH11 : (candidate >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval = a1)) (PreH14 : (1 <= retval)) (PreH15 : (retval <= 2000000000)) (PreH16 : (retval = (Z.gcd (candidate) (a0)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )) (PreH18 : (1 <= candidate)) (PreH19 : (candidate <= b1)) (PreH20 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |->_)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (candidate <= 2000000000) ”
.

Definition is_hankson_solution_partial_solve_wit_2_pure_split_goal_2 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (b1 >= INT_MIN)) (PreH8 : (b0 >= INT_MIN)) (PreH9 : (a1 >= INT_MIN)) (PreH10 : (a0 >= INT_MIN)) (PreH11 : (candidate >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval = a1)) (PreH14 : (1 <= retval)) (PreH15 : (retval <= 2000000000)) (PreH16 : (retval = (Z.gcd (candidate) (a0)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )) (PreH18 : (1 <= candidate)) (PreH19 : (candidate <= b1)) (PreH20 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |->_)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (1 <= b0) ”
.

Definition is_hankson_solution_partial_solve_wit_2_pure_split_goal_3 :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (b1 <= INT_MAX)) (PreH2 : (b0 <= INT_MAX)) (PreH3 : (a1 <= INT_MAX)) (PreH4 : (a0 <= INT_MAX)) (PreH5 : (candidate <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (b1 >= INT_MIN)) (PreH8 : (b0 >= INT_MIN)) (PreH9 : (a1 >= INT_MIN)) (PreH10 : (a0 >= INT_MIN)) (PreH11 : (candidate >= INT_MIN)) (PreH12 : (retval >= INT_MIN)) (PreH13 : (retval = a1)) (PreH14 : (1 <= retval)) (PreH15 : (retval <= 2000000000)) (PreH16 : (retval = (Z.gcd (candidate) (a0)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )) (PreH18 : (1 <= candidate)) (PreH19 : (candidate <= b1)) (PreH20 : ((b1 % ( candidate ) ) = 0)),
  ((( &( "second_gcd" ) )) # Int  |->_)
  **  ((( &( "first_gcd" ) )) # Int  |-> retval)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (b0 <= 2000000000) ”
.

Definition is_hankson_solution_partial_solve_wit_2_aux :=
forall (candidate: Z) (a0: Z) (a1: Z) (b0: Z) (b1: Z) (retval: Z)  (PreH1 : (retval = a1)) (PreH2 : (1 <= retval)) (PreH3 : (retval <= 2000000000)) (PreH4 : (retval = (Z.gcd (candidate) (a0)))) (PreH5 : (p1072_pre a0 a1 b0 b1 )) (PreH6 : (1 <= candidate)) (PreH7 : (candidate <= b1)) (PreH8 : ((b1 % ( candidate ) ) = 0)),
  TT && emp 
|--
  “ (1 <= candidate) ”
  &&  “ (candidate <= 2000000000) ”
  &&  “ (1 <= b0) ”
  &&  “ (b0 <= 2000000000) ”
  &&  “ (retval = a1) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 2000000000) ”
  &&  “ (retval = (Z.gcd (candidate) (a0))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= candidate) ”
  &&  “ (candidate <= b1) ”
  &&  “ ((b1 % ( candidate ) ) = 0) ”
  &&  emp
.

Definition is_hankson_solution_partial_solve_wit_2 := is_hankson_solution_partial_solve_wit_2_pure -> is_hankson_solution_partial_solve_wit_2_aux.

(*----- Function count_hankson_solutions -----*)

Definition count_hankson_solutions_safety_wit_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "divisor" ) )) # Int  |->_)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_hankson_solutions_safety_wit_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "divisor" ) )) # Int  |-> 1)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_hankson_solutions_safety_wit_3 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )) (PreH2 : (1 <= divisor)) (PreH3 : (divisor <= 44722)) (PreH4 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH5 : (0 <= answer)) (PreH6 : (answer <= (2 * (divisor - 1 ) ))) (PreH7 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH8 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((b1 <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition count_hankson_solutions_safety_wit_4 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (divisor <= (b1 ÷ divisor ))) (PreH2 : (p1072_pre a0 a1 b0 b1 )) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 44722)) (PreH5 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (2 * (divisor - 1 ) ))) (PreH8 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((b1 <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition count_hankson_solutions_safety_wit_5 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (divisor <= (b1 ÷ divisor ))) (PreH2 : (p1072_pre a0 a1 b0 b1 )) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 44722)) (PreH5 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (2 * (divisor - 1 ) ))) (PreH8 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_hankson_solutions_safety_wit_6 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) = 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "partner" ) )) # Int  |->_)
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((b1 <> (INT_MIN)) \/ (divisor <> (-1))) ”
  &&  “ (divisor <> 0) ”
.

Definition count_hankson_solutions_safety_wit_7 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((b1 % ( divisor ) ) = 0)) (PreH5 : (divisor <= (b1 ÷ divisor ))) (PreH6 : (p1072_pre a0 a1 b0 b1 )) (PreH7 : (1 <= divisor)) (PreH8 : (divisor <= 44722)) (PreH9 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= (2 * (divisor - 1 ) ))) (PreH12 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH13 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "lower_match" ) )) # Int  |-> retval)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((answer + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + retval )) ”
.

Definition count_hankson_solutions_safety_wit_8 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "upper_match" ) )) # Int  |-> retval_2)
  **  ((( &( "lower_match" ) )) # Int  |-> retval)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ (((answer + retval ) + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((answer + retval ) + retval_2 )) ”
.

Definition count_hankson_solutions_safety_wit_9 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + retval ) + retval_2 ))
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition count_hankson_solutions_safety_wit_10 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> ((answer + retval ) + retval_2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_hankson_solutions_safety_wit_11 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition count_hankson_solutions_safety_wit_12 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_hankson_solutions_safety_wit_13 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((divisor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (divisor + 1 )) ”
.

Definition count_hankson_solutions_safety_wit_14 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_hankson_solutions_entail_wit_1 :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 44722) ”
  &&  “ (((1 - 1 ) * (1 - 1 ) ) <= b1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * (1 - 1 ) )) ”
  &&  “ (0 = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (1))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (0 = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (1))) ”
  &&  “ (((1 - 1 ) * (1 - 1 ) ) <= b1) ”
  &&  emp
).

Definition count_hankson_solutions_entail_wit_1_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )),
  (0 = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (1)))
.

Definition count_hankson_solutions_entail_wit_1_split_goal_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z)  (PreH1 : (p1072_pre a0 a1 b0 b1 )),
  (((1 - 1 ) * (1 - 1 ) ) <= b1)
.

Definition count_hankson_solutions_entail_wit_2_1 :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 44722) ”
  &&  “ ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1) ”
  &&  “ (0 <= ((answer + retval ) + retval_2 )) ”
  &&  “ (((answer + retval ) + retval_2 ) <= (2 * ((divisor + 1 ) - 1 ) )) ”
  &&  “ (((answer + retval ) + retval_2 ) = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 )))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (((answer + retval ) + retval_2 ) = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 )))) ”
  &&  “ ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1) ”
  &&  “ ((divisor + 1 ) <= 44722) ”
  &&  emp
).

Definition count_hankson_solutions_entail_wit_2_1_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  (((answer + retval ) + retval_2 ) = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 ))))
.

Definition count_hankson_solutions_entail_wit_2_1_split_goal_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1)
.

Definition count_hankson_solutions_entail_wit_2_1_split_goal_3 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (hankson_solution_indicator (a0) (a1) (b0) (b1) ((b1 ÷ divisor ))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((b1 ÷ divisor ) <> divisor)) (PreH5 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((b1 % ( divisor ) ) = 0)) (PreH9 : (divisor <= (b1 ÷ divisor ))) (PreH10 : (p1072_pre a0 a1 b0 b1 )) (PreH11 : (1 <= divisor)) (PreH12 : (divisor <= 44722)) (PreH13 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= (2 * (divisor - 1 ) ))) (PreH16 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH17 : (p1072_pre a0 a1 b0 b1 )),
  ((divisor + 1 ) <= 44722)
.

Definition count_hankson_solutions_entail_wit_2_2 :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 44722) ”
  &&  “ ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1) ”
  &&  “ (0 <= (answer + retval )) ”
  &&  “ ((answer + retval ) <= (2 * ((divisor + 1 ) - 1 ) )) ”
  &&  “ ((answer + retval ) = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 )))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ ((answer + retval ) = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 )))) ”
  &&  “ ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1) ”
  &&  “ ((divisor + 1 ) <= 44722) ”
  &&  emp
).

Definition count_hankson_solutions_entail_wit_2_2_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  ((answer + retval ) = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 ))))
.

Definition count_hankson_solutions_entail_wit_2_2_split_goal_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1)
.

Definition count_hankson_solutions_entail_wit_2_2_split_goal_3 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) = divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  ((divisor + 1 ) <= 44722)
.

Definition count_hankson_solutions_entail_wit_2_3 :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= (divisor + 1 )) ”
  &&  “ ((divisor + 1 ) <= 44722) ”
  &&  “ ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (2 * ((divisor + 1 ) - 1 ) )) ”
  &&  “ (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 )))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 )))) ”
  &&  “ ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1) ”
  &&  “ ((divisor + 1 ) <= 44722) ”
  &&  emp
).

Definition count_hankson_solutions_entail_wit_2_3_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) ((divisor + 1 ))))
.

Definition count_hankson_solutions_entail_wit_2_3_split_goal_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  ((((divisor + 1 ) - 1 ) * ((divisor + 1 ) - 1 ) ) <= b1)
.

Definition count_hankson_solutions_entail_wit_2_3_split_goal_3 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) <> 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  ((divisor + 1 ) <= 44722)
.

Definition count_hankson_solutions_return_wit_1 :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (divisor > (b1 ÷ divisor ))) (PreH2 : (p1072_pre a0 a1 b0 b1 )) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 44722)) (PreH5 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (2 * (divisor - 1 ) ))) (PreH8 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_spec a0 a1 b0 b1 answer ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= b1) ”
  &&  emp
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (divisor > (b1 ÷ divisor ))) (PreH2 : (p1072_pre a0 a1 b0 b1 )) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 44722)) (PreH5 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (2 * (divisor - 1 ) ))) (PreH8 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (answer <= b1) ”
  &&  “ (p1072_spec a0 a1 b0 b1 answer ) ”
  &&  emp
).

Definition count_hankson_solutions_return_wit_1_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (divisor > (b1 ÷ divisor ))) (PreH2 : (p1072_pre a0 a1 b0 b1 )) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 44722)) (PreH5 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (2 * (divisor - 1 ) ))) (PreH8 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )),
  (answer <= b1)
.

Definition count_hankson_solutions_return_wit_1_split_goal_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (divisor > (b1 ÷ divisor ))) (PreH2 : (p1072_pre a0 a1 b0 b1 )) (PreH3 : (1 <= divisor)) (PreH4 : (divisor <= 44722)) (PreH5 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH6 : (0 <= answer)) (PreH7 : (answer <= (2 * (divisor - 1 ) ))) (PreH8 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH9 : (p1072_pre a0 a1 b0 b1 )),
  (p1072_spec a0 a1 b0 b1 answer )
.

Definition count_hankson_solutions_partial_solve_wit_1_pure :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) = 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "lower_match" ) )) # Int  |->_)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (divisor <= b1) ”
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (answer <= INT_MAX)) (PreH2 : (divisor <= INT_MAX)) (PreH3 : (b1 <= INT_MAX)) (PreH4 : (b0 <= INT_MAX)) (PreH5 : (a1 <= INT_MAX)) (PreH6 : (a0 <= INT_MAX)) (PreH7 : ((b1 ÷ divisor ) <= INT_MAX)) (PreH8 : (answer >= INT_MIN)) (PreH9 : (divisor >= INT_MIN)) (PreH10 : (b1 >= INT_MIN)) (PreH11 : (b0 >= INT_MIN)) (PreH12 : (a1 >= INT_MIN)) (PreH13 : (a0 >= INT_MIN)) (PreH14 : ((b1 ÷ divisor ) >= INT_MIN)) (PreH15 : ((b1 % ( divisor ) ) = 0)) (PreH16 : (divisor <= (b1 ÷ divisor ))) (PreH17 : (p1072_pre a0 a1 b0 b1 )) (PreH18 : (1 <= divisor)) (PreH19 : (divisor <= 44722)) (PreH20 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= (2 * (divisor - 1 ) ))) (PreH23 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH24 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "lower_match" ) )) # Int  |->_)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (divisor <= b1) ”
).

Definition count_hankson_solutions_partial_solve_wit_1_pure_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : (answer <= INT_MAX)) (PreH2 : (divisor <= INT_MAX)) (PreH3 : (b1 <= INT_MAX)) (PreH4 : (b0 <= INT_MAX)) (PreH5 : (a1 <= INT_MAX)) (PreH6 : (a0 <= INT_MAX)) (PreH7 : ((b1 ÷ divisor ) <= INT_MAX)) (PreH8 : (answer >= INT_MIN)) (PreH9 : (divisor >= INT_MIN)) (PreH10 : (b1 >= INT_MIN)) (PreH11 : (b0 >= INT_MIN)) (PreH12 : (a1 >= INT_MIN)) (PreH13 : (a0 >= INT_MIN)) (PreH14 : ((b1 ÷ divisor ) >= INT_MIN)) (PreH15 : ((b1 % ( divisor ) ) = 0)) (PreH16 : (divisor <= (b1 ÷ divisor ))) (PreH17 : (p1072_pre a0 a1 b0 b1 )) (PreH18 : (1 <= divisor)) (PreH19 : (divisor <= 44722)) (PreH20 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= (2 * (divisor - 1 ) ))) (PreH23 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH24 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "lower_match" ) )) # Int  |->_)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (divisor <= b1) ”
.

Definition count_hankson_solutions_partial_solve_wit_1_aux :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z)  (PreH1 : ((b1 % ( divisor ) ) = 0)) (PreH2 : (divisor <= (b1 ÷ divisor ))) (PreH3 : (p1072_pre a0 a1 b0 b1 )) (PreH4 : (1 <= divisor)) (PreH5 : (divisor <= 44722)) (PreH6 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= (2 * (divisor - 1 ) ))) (PreH9 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH10 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= b1) ”
  &&  “ ((b1 % ( divisor ) ) = 0) ”
  &&  “ ((b1 % ( divisor ) ) = 0) ”
  &&  “ (divisor <= (b1 ÷ divisor )) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 44722) ”
  &&  “ (((divisor - 1 ) * (divisor - 1 ) ) <= b1) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (2 * (divisor - 1 ) )) ”
  &&  “ (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp
.

Definition count_hankson_solutions_partial_solve_wit_1 := count_hankson_solutions_partial_solve_wit_1_pure -> count_hankson_solutions_partial_solve_wit_1_aux.

Definition count_hankson_solutions_partial_solve_wit_2_pure :=
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) <> divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "upper_match" ) )) # Int  |->_)
  **  ((( &( "lower_match" ) )) # Int  |-> retval)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ ((b1 % ( (b1 ÷ divisor ) ) ) = 0) ”
  &&  “ ((b1 ÷ divisor ) <= b1) ”
) \/
(
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((answer + retval ) <= INT_MAX)) (PreH2 : (divisor <= INT_MAX)) (PreH3 : (b1 <= INT_MAX)) (PreH4 : (b0 <= INT_MAX)) (PreH5 : (a1 <= INT_MAX)) (PreH6 : (a0 <= INT_MAX)) (PreH7 : ((b1 ÷ divisor ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : ((answer + retval ) >= INT_MIN)) (PreH10 : (divisor >= INT_MIN)) (PreH11 : (b1 >= INT_MIN)) (PreH12 : (b0 >= INT_MIN)) (PreH13 : (a1 >= INT_MIN)) (PreH14 : (a0 >= INT_MIN)) (PreH15 : ((b1 ÷ divisor ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : ((b1 ÷ divisor ) <> divisor)) (PreH18 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 1)) (PreH21 : ((b1 % ( divisor ) ) = 0)) (PreH22 : (divisor <= (b1 ÷ divisor ))) (PreH23 : (p1072_pre a0 a1 b0 b1 )) (PreH24 : (1 <= divisor)) (PreH25 : (divisor <= 44722)) (PreH26 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= (2 * (divisor - 1 ) ))) (PreH29 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH30 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "upper_match" ) )) # Int  |->_)
  **  ((( &( "lower_match" ) )) # Int  |-> retval)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ ((b1 ÷ divisor ) <= b1) ”
  &&  “ ((b1 % ( (b1 ÷ divisor ) ) ) = 0) ”
).

Definition count_hankson_solutions_partial_solve_wit_2_pure_split_goal_1 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((answer + retval ) <= INT_MAX)) (PreH2 : (divisor <= INT_MAX)) (PreH3 : (b1 <= INT_MAX)) (PreH4 : (b0 <= INT_MAX)) (PreH5 : (a1 <= INT_MAX)) (PreH6 : (a0 <= INT_MAX)) (PreH7 : ((b1 ÷ divisor ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : ((answer + retval ) >= INT_MIN)) (PreH10 : (divisor >= INT_MIN)) (PreH11 : (b1 >= INT_MIN)) (PreH12 : (b0 >= INT_MIN)) (PreH13 : (a1 >= INT_MIN)) (PreH14 : (a0 >= INT_MIN)) (PreH15 : ((b1 ÷ divisor ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : ((b1 ÷ divisor ) <> divisor)) (PreH18 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 1)) (PreH21 : ((b1 % ( divisor ) ) = 0)) (PreH22 : (divisor <= (b1 ÷ divisor ))) (PreH23 : (p1072_pre a0 a1 b0 b1 )) (PreH24 : (1 <= divisor)) (PreH25 : (divisor <= 44722)) (PreH26 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= (2 * (divisor - 1 ) ))) (PreH29 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH30 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "upper_match" ) )) # Int  |->_)
  **  ((( &( "lower_match" ) )) # Int  |-> retval)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ ((b1 ÷ divisor ) <= b1) ”
.

Definition count_hankson_solutions_partial_solve_wit_2_pure_split_goal_2 :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((answer + retval ) <= INT_MAX)) (PreH2 : (divisor <= INT_MAX)) (PreH3 : (b1 <= INT_MAX)) (PreH4 : (b0 <= INT_MAX)) (PreH5 : (a1 <= INT_MAX)) (PreH6 : (a0 <= INT_MAX)) (PreH7 : ((b1 ÷ divisor ) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : ((answer + retval ) >= INT_MIN)) (PreH10 : (divisor >= INT_MIN)) (PreH11 : (b1 >= INT_MIN)) (PreH12 : (b0 >= INT_MIN)) (PreH13 : (a1 >= INT_MIN)) (PreH14 : (a0 >= INT_MIN)) (PreH15 : ((b1 ÷ divisor ) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : ((b1 ÷ divisor ) <> divisor)) (PreH18 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH19 : (0 <= retval)) (PreH20 : (retval <= 1)) (PreH21 : ((b1 % ( divisor ) ) = 0)) (PreH22 : (divisor <= (b1 ÷ divisor ))) (PreH23 : (p1072_pre a0 a1 b0 b1 )) (PreH24 : (1 <= divisor)) (PreH25 : (divisor <= 44722)) (PreH26 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH27 : (0 <= answer)) (PreH28 : (answer <= (2 * (divisor - 1 ) ))) (PreH29 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH30 : (p1072_pre a0 a1 b0 b1 )),
  ((( &( "upper_match" ) )) # Int  |->_)
  **  ((( &( "lower_match" ) )) # Int  |-> retval)
  **  ((( &( "partner" ) )) # Int  |-> (b1 ÷ divisor ))
  **  ((( &( "a0" ) )) # Int  |-> a0)
  **  ((( &( "a1" ) )) # Int  |-> a1)
  **  ((( &( "b0" ) )) # Int  |-> b0)
  **  ((( &( "b1" ) )) # Int  |-> b1)
  **  ((( &( "divisor" ) )) # Int  |-> divisor)
  **  ((( &( "answer" ) )) # Int  |-> (answer + retval ))
|--
  “ ((b1 % ( (b1 ÷ divisor ) ) ) = 0) ”
.

Definition count_hankson_solutions_partial_solve_wit_2_aux :=
forall (a0: Z) (a1: Z) (b0: Z) (b1: Z) (divisor: Z) (answer: Z) (retval: Z)  (PreH1 : ((b1 ÷ divisor ) <> divisor)) (PreH2 : (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((b1 % ( divisor ) ) = 0)) (PreH6 : (divisor <= (b1 ÷ divisor ))) (PreH7 : (p1072_pre a0 a1 b0 b1 )) (PreH8 : (1 <= divisor)) (PreH9 : (divisor <= 44722)) (PreH10 : (((divisor - 1 ) * (divisor - 1 ) ) <= b1)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= (2 * (divisor - 1 ) ))) (PreH13 : (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor)))) (PreH14 : (p1072_pre a0 a1 b0 b1 )),
  TT && emp 
|--
  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= (b1 ÷ divisor )) ”
  &&  “ ((b1 ÷ divisor ) <= b1) ”
  &&  “ ((b1 % ( (b1 ÷ divisor ) ) ) = 0) ”
  &&  “ ((b1 ÷ divisor ) <> divisor) ”
  &&  “ (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (divisor))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((b1 % ( divisor ) ) = 0) ”
  &&  “ (divisor <= (b1 ÷ divisor )) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 44722) ”
  &&  “ (((divisor - 1 ) * (divisor - 1 ) ) <= b1) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (2 * (divisor - 1 ) )) ”
  &&  “ (answer = (count_processed_hankson_divisors (a0) (a1) (b0) (b1) (divisor))) ”
  &&  “ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp
.

Definition count_hankson_solutions_partial_solve_wit_2 := count_hankson_solutions_partial_solve_wit_2_pure -> count_hankson_solutions_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_positive_gcd_safety_wit_1 : positive_gcd_safety_wit_1.
Axiom proof_of_positive_gcd_safety_wit_2 : positive_gcd_safety_wit_2.
Axiom proof_of_positive_gcd_entail_wit_1 : positive_gcd_entail_wit_1.
Axiom proof_of_positive_gcd_entail_wit_2 : positive_gcd_entail_wit_2.
Axiom proof_of_positive_gcd_return_wit_1 : positive_gcd_return_wit_1.
Axiom proof_of_is_hankson_solution_safety_wit_1 : is_hankson_solution_safety_wit_1.
Axiom proof_of_is_hankson_solution_safety_wit_2 : is_hankson_solution_safety_wit_2.
Axiom proof_of_is_hankson_solution_safety_wit_3 : is_hankson_solution_safety_wit_3.
Axiom proof_of_is_hankson_solution_safety_wit_4 : is_hankson_solution_safety_wit_4.
Axiom proof_of_is_hankson_solution_safety_wit_5 : is_hankson_solution_safety_wit_5.
Axiom proof_of_is_hankson_solution_return_wit_1 : is_hankson_solution_return_wit_1.
Axiom proof_of_is_hankson_solution_return_wit_2 : is_hankson_solution_return_wit_2.
Axiom proof_of_is_hankson_solution_return_wit_3 : is_hankson_solution_return_wit_3.
Axiom proof_of_is_hankson_solution_partial_solve_wit_1_pure : is_hankson_solution_partial_solve_wit_1_pure.
Axiom proof_of_is_hankson_solution_partial_solve_wit_1 : is_hankson_solution_partial_solve_wit_1.
Axiom proof_of_is_hankson_solution_partial_solve_wit_2_pure : is_hankson_solution_partial_solve_wit_2_pure.
Axiom proof_of_is_hankson_solution_partial_solve_wit_2 : is_hankson_solution_partial_solve_wit_2.
Axiom proof_of_count_hankson_solutions_safety_wit_1 : count_hankson_solutions_safety_wit_1.
Axiom proof_of_count_hankson_solutions_safety_wit_2 : count_hankson_solutions_safety_wit_2.
Axiom proof_of_count_hankson_solutions_safety_wit_3 : count_hankson_solutions_safety_wit_3.
Axiom proof_of_count_hankson_solutions_safety_wit_4 : count_hankson_solutions_safety_wit_4.
Axiom proof_of_count_hankson_solutions_safety_wit_5 : count_hankson_solutions_safety_wit_5.
Axiom proof_of_count_hankson_solutions_safety_wit_6 : count_hankson_solutions_safety_wit_6.
Axiom proof_of_count_hankson_solutions_safety_wit_7 : count_hankson_solutions_safety_wit_7.
Axiom proof_of_count_hankson_solutions_safety_wit_8 : count_hankson_solutions_safety_wit_8.
Axiom proof_of_count_hankson_solutions_safety_wit_9 : count_hankson_solutions_safety_wit_9.
Axiom proof_of_count_hankson_solutions_safety_wit_10 : count_hankson_solutions_safety_wit_10.
Axiom proof_of_count_hankson_solutions_safety_wit_11 : count_hankson_solutions_safety_wit_11.
Axiom proof_of_count_hankson_solutions_safety_wit_12 : count_hankson_solutions_safety_wit_12.
Axiom proof_of_count_hankson_solutions_safety_wit_13 : count_hankson_solutions_safety_wit_13.
Axiom proof_of_count_hankson_solutions_safety_wit_14 : count_hankson_solutions_safety_wit_14.
Axiom proof_of_count_hankson_solutions_entail_wit_1 : count_hankson_solutions_entail_wit_1.
Axiom proof_of_count_hankson_solutions_entail_wit_2_1 : count_hankson_solutions_entail_wit_2_1.
Axiom proof_of_count_hankson_solutions_entail_wit_2_2 : count_hankson_solutions_entail_wit_2_2.
Axiom proof_of_count_hankson_solutions_entail_wit_2_3 : count_hankson_solutions_entail_wit_2_3.
Axiom proof_of_count_hankson_solutions_return_wit_1 : count_hankson_solutions_return_wit_1.
Axiom proof_of_count_hankson_solutions_partial_solve_wit_1_pure : count_hankson_solutions_partial_solve_wit_1_pure.
Axiom proof_of_count_hankson_solutions_partial_solve_wit_1 : count_hankson_solutions_partial_solve_wit_1.
Axiom proof_of_count_hankson_solutions_partial_solve_wit_2_pure : count_hankson_solutions_partial_solve_wit_2_pure.
Axiom proof_of_count_hankson_solutions_partial_solve_wit_2 : count_hankson_solutions_partial_solve_wit_2.

End VC_Correct.
