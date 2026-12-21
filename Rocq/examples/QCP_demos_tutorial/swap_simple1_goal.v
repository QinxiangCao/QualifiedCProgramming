From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple1_c_program.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple1_c_program_spec.
Import swap_simple1_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib.
Local Open Scope sac_scope.

(*----- Function swap_int_pair -----*)

Definition swap_int_pair_entail_wit_1 :=
(
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> x)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> y)
) \/
(
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> x)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> y)
).

Definition swap_int_pair_entail_wit_1_split_goal_spatial :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> x)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> y)
.

Definition swap_int_pair_return_wit_1 :=
(
forall (x: Z) (y: Z) (p: Z) ,
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> y)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> x)
|--
  (store_int_pair p y x )
) \/
(
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (y >= INT_MIN)),
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> y)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> x)
|--
  (store_int_pair p y x )
).

Definition swap_int_pair_return_wit_1_split_goal_spatial :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (y >= INT_MIN)),
  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "a")) # Int  |-> y)
  **  ((&(((RE_const (p) (FET_struct "int_pair"))) ->ₛ "b")) # Int  |-> x)
|--
  (store_int_pair p y x )
.

Module Type VC_Correct.


Axiom proof_of_swap_int_pair_entail_wit_1 : swap_int_pair_entail_wit_1.
Axiom proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.

End VC_Correct.
