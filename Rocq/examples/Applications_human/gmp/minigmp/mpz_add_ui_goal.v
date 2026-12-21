From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_add_ui_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_add_ui_c_program_spec.
Import mpz_add_ui_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_add_ui -----*)

Definition mpz_add_ui_return_wit_1 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z a (za + b0 ) )
|--
  (store_Z a (za + b0 ) )
.

Definition mpz_add_ui_partial_solve_wit_1 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)) (PreH2 : (b = b0)) (PreH3 : (0 <= b0)),
  (store_Z a za )
|--
  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )
.

Definition mpz_add_ui_partial_solve_wit_2 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a za )
|--
  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a za )
.

Definition mpz_add_ui_partial_solve_wit_3 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z retval b0 )
  **  (store_Z a za )
|--
  “ (r = a) ”
  &&  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )
  **  (store_Z retval b0 )
.

Definition mpz_add_ui_partial_solve_wit_4 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z a (za + b0 ) )
  **  (store_Z retval b0 )
|--
  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z retval b0 )
  **  (store_Z a (za + b0 ) )
.

Definition mpz_add_ui_partial_solve_wit_5 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a (za + b0 ) )
|--
  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a (za + b0 ) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_add_ui_return_wit_1 : mpz_add_ui_return_wit_1.
Axiom proof_of_mpz_add_ui_partial_solve_wit_1 : mpz_add_ui_partial_solve_wit_1.
Axiom proof_of_mpz_add_ui_partial_solve_wit_2 : mpz_add_ui_partial_solve_wit_2.
Axiom proof_of_mpz_add_ui_partial_solve_wit_3 : mpz_add_ui_partial_solve_wit_3.
Axiom proof_of_mpz_add_ui_partial_solve_wit_4 : mpz_add_ui_partial_solve_wit_4.
Axiom proof_of_mpz_add_ui_partial_solve_wit_5 : mpz_add_ui_partial_solve_wit_5.

End VC_Correct.
