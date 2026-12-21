From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple3_c_program.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple3_strategy_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple3_strategy_proof.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple3_c_program_spec.
Import swap_simple3_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib.
Local Open Scope sac_scope.

(*----- Function swap_int_pair -----*)

Definition swap_int_pair_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p y x )
|--
  (store_int_pair p y x )
.

Definition swap_int_pair_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> x)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> y)
.

Definition swap_int_pair_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> y)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> x)
.

Definition swap_int_pair_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |->_)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> y)
.

Definition swap_int_pair_partial_solve_wit_4 :=
forall (y: Z) (p: Z) ,
  (store_int_pair p y y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |->_)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> y)
.

Module Type VC_Correct.

Include swap_simple3_Strategy_Correct.

Axiom proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.
Axiom proof_of_swap_int_pair_partial_solve_wit_1 : swap_int_pair_partial_solve_wit_1.
Axiom proof_of_swap_int_pair_partial_solve_wit_2 : swap_int_pair_partial_solve_wit_2.
Axiom proof_of_swap_int_pair_partial_solve_wit_3 : swap_int_pair_partial_solve_wit_3.
Axiom proof_of_swap_int_pair_partial_solve_wit_4 : swap_int_pair_partial_solve_wit_4.

End VC_Correct.
