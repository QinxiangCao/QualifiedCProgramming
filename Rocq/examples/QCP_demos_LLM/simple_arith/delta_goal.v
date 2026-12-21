From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import delta_c_program.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import delta_c_program_spec.
Import delta_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

(*----- Function delta -----*)

Definition delta_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((y - x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y - x )) ”
.

Definition delta_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x - y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - y )) ”
.

Definition delta_return_wit_1 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((x - y ) = (Z.abs ((x - y )))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((x - y ) = (Z.abs ((x - y )))) ”
  &&  emp
).

Definition delta_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((x - y ) = (Z.abs ((x - y ))))
.

Definition delta_return_wit_2 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((y - x ) = (Z.abs ((x - y )))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((y - x ) = (Z.abs ((x - y )))) ”
  &&  emp
).

Definition delta_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((y - x ) = (Z.abs ((x - y ))))
.

Module Type VC_Correct.


Axiom proof_of_delta_safety_wit_1 : delta_safety_wit_1.
Axiom proof_of_delta_safety_wit_2 : delta_safety_wit_2.
Axiom proof_of_delta_return_wit_1 : delta_return_wit_1.
Axiom proof_of_delta_return_wit_2 : delta_return_wit_2.

End VC_Correct.
