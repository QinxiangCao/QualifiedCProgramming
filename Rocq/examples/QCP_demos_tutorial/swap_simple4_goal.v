From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple4_strategy_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple4_strategy_proof.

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

Module Type VC_Correct.

Include swap_simple4_Strategy_Correct.

Axiom proof_of_swap_int_pair_entail_wit_1 : swap_int_pair_entail_wit_1.
Axiom proof_of_swap_int_pair_entail_wit_2 : swap_int_pair_entail_wit_2.
Axiom proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.

End VC_Correct.
