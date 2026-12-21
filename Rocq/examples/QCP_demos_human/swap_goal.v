From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import swap_c_program.
From SimpleC.EE.QCP_demos_human Require Import swap_c_program_spec.
Import swap_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

(*----- Function swap -----*)

Definition swap_return_wit_1_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((py) # Int  |-> x)
|--
  ((px) # Int  |-> x)
.

Definition swap_return_wit_2_neq :=
forall (x: Z) (y: Z) (px: Z) (py: Z) ,
  ((px) # Int  |-> y)
  **  ((py) # Int  |-> x)
|--
  ((px) # Int  |-> y)
  **  ((py) # Int  |-> x)
.

Definition swap_partial_solve_wit_1_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((px) # Int  |-> x)
|--
  “ (px = py) ”
  &&  ((py) # Int  |-> x)
.

Definition swap_partial_solve_wit_2_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((py) # Int  |-> x)
|--
  “ (px = py) ”
  &&  ((px) # Int  |->_)
.

Definition swap_partial_solve_wit_3_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((px) # Int  |-> x)
|--
  “ (px = py) ”
  &&  ((py) # Int  |->_)
.

(*----- Function swap_test1 -----*)

Definition swap_test1_return_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z) (y_v: Z)  (PreH1 : (x <> y)) (PreH2 : (x_v = 1)) (PreH3 : (y_v = 2)),
  ((x) # Int  |-> y_v)
  **  ((y) # Int  |-> x_v)
|--
  EX (y_v_2: Z)  (x_v_2: Z) ,
  “ (y_v_2 = 1) ”
  &&  “ (x_v_2 = 2) ”
  &&  ((y) # Int  |-> y_v_2)
  **  ((x) # Int  |-> x_v_2)
.

Definition swap_test1_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z) (y_v: Z)  (PreH1 : (x <> y)) (PreH2 : (x_v = 1)) (PreH3 : (y_v = 2)),
  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
|--
  “ (x <> y) ”
  &&  “ (x_v = 1) ”
  &&  “ (y_v = 2) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
.

(*----- Function swap_test2 -----*)

Definition swap_test2_return_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z)  (PreH1 : (x = y)) (PreH2 : (x_v = 1)),
  ((x) # Int  |-> x_v)
|--
  EX (y_v: Z) ,
  “ (y_v = 1) ”
  &&  ((y) # Int  |-> y_v)
.

Definition swap_test2_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z)  (PreH1 : (x = y)) (PreH2 : (x_v = 1)),
  ((x) # Int  |-> x_v)
|--
  “ (x = y) ”
  &&  “ (x = y) ”
  &&  “ (x_v = 1) ”
  &&  ((x) # Int  |-> x_v)
.

Module Type VC_Correct.


Axiom proof_of_swap_return_wit_1_eq : swap_return_wit_1_eq.
Axiom proof_of_swap_return_wit_2_neq : swap_return_wit_2_neq.
Axiom proof_of_swap_partial_solve_wit_1_eq : swap_partial_solve_wit_1_eq.
Axiom proof_of_swap_partial_solve_wit_2_eq : swap_partial_solve_wit_2_eq.
Axiom proof_of_swap_partial_solve_wit_3_eq : swap_partial_solve_wit_3_eq.
Axiom proof_of_swap_test1_return_wit_1 : swap_test1_return_wit_1.
Axiom proof_of_swap_test1_partial_solve_wit_1 : swap_test1_partial_solve_wit_1.
Axiom proof_of_swap_test2_return_wit_1 : swap_test2_return_wit_1.
Axiom proof_of_swap_test2_partial_solve_wit_1 : swap_test2_partial_solve_wit_1.

End VC_Correct.
