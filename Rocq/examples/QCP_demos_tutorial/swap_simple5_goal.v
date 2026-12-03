From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.int_pair_additional_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple5_strategy_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple5_strategy_proof.

(*----- Function swap_int_pair -----*)

Definition swap_int_pair_entail_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
  **  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
.

Definition swap_int_pair_entail_wit_2 :=
forall (x: Z) (y: Z) (p: Z) ,
  ((( &( "temp" ) )) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> y)
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  (store_int_pair p y x )
  **  ((( &( "temp" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
.

Definition swap_int_pair_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p y x )
|--
  (store_int_pair p y x )
.

(*----- Function swap_int_pair2 -----*)

Definition swap_int_pair2_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p y x )
|--
  (store_int_pair p y x )
.

Definition swap_int_pair2_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  (store_int_pair_y_only p y )
.

Definition swap_int_pair2_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
  **  (store_int_pair_x_only p x )
.

Definition swap_int_pair2_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |->_)
  **  (store_int_pair_y_only p y )
.

Definition swap_int_pair2_partial_solve_wit_4 :=
forall (y: Z) (p: Z) ,
  (store_int_pair p y y )
|--
  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |->_)
  **  (store_int_pair_x_only p y )
.

Module Type VC_Correct.

Include swap_simple5_Strategy_Correct.

Axiom proof_of_swap_int_pair_entail_wit_1 : swap_int_pair_entail_wit_1.
Axiom proof_of_swap_int_pair_entail_wit_2 : swap_int_pair_entail_wit_2.
Axiom proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.
Axiom proof_of_swap_int_pair2_return_wit_1 : swap_int_pair2_return_wit_1.
Axiom proof_of_swap_int_pair2_partial_solve_wit_1 : swap_int_pair2_partial_solve_wit_1.
Axiom proof_of_swap_int_pair2_partial_solve_wit_2 : swap_int_pair2_partial_solve_wit_2.
Axiom proof_of_swap_int_pair2_partial_solve_wit_3 : swap_int_pair2_partial_solve_wit_3.
Axiom proof_of_swap_int_pair2_partial_solve_wit_4 : swap_int_pair2_partial_solve_wit_4.

End VC_Correct.
