From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple3_strategy_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple3_strategy_proof.

Module Specs.
Module swap_int_pair.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_int_pair p y x )))
  F.
End swap_int_pair.
End Specs.

Module FnPtrSpec.
Module swap_int_pair.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_int_pair" ) ) Specs.swap_int_pair.default.
End swap_int_pair.
End FnPtrSpec.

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
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
.

Definition swap_int_pair_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
  **  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
.

Definition swap_int_pair_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |->_)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
.

Definition swap_int_pair_partial_solve_wit_4 :=
forall (y: Z) (p: Z) ,
  (store_int_pair p y y )
|--
  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |->_)
  **  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> y)
.

Module Type VC_Correct.

Include swap_simple3_Strategy_Correct.

Axiom proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.
Axiom proof_of_swap_int_pair_partial_solve_wit_1 : swap_int_pair_partial_solve_wit_1.
Axiom proof_of_swap_int_pair_partial_solve_wit_2 : swap_int_pair_partial_solve_wit_2.
Axiom proof_of_swap_int_pair_partial_solve_wit_3 : swap_int_pair_partial_solve_wit_3.
Axiom proof_of_swap_int_pair_partial_solve_wit_4 : swap_int_pair_partial_solve_wit_4.

End VC_Correct.
