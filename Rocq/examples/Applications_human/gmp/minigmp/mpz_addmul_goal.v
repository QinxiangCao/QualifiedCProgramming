From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_addmul_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_addmul_c_program_spec.
Import mpz_addmul_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_addmul -----*)

Definition mpz_addmul_return_wit_1 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_1 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) ,
  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_2 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_3 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z retval 0 )
  **  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
  **  (store_Z rop old )
.

Definition mpz_addmul_partial_solve_wit_4 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z retval (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
  **  (store_Z rop old )
|--
  “ (rop = rop) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z rop old )
  **  (store_Z retval (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_5 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z retval (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  (store_Z retval (z1 * z2 ) )
  **  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_6 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_addmul_return_wit_1 : mpz_addmul_return_wit_1.
Axiom proof_of_mpz_addmul_partial_solve_wit_1 : mpz_addmul_partial_solve_wit_1.
Axiom proof_of_mpz_addmul_partial_solve_wit_2 : mpz_addmul_partial_solve_wit_2.
Axiom proof_of_mpz_addmul_partial_solve_wit_3 : mpz_addmul_partial_solve_wit_3.
Axiom proof_of_mpz_addmul_partial_solve_wit_4 : mpz_addmul_partial_solve_wit_4.
Axiom proof_of_mpz_addmul_partial_solve_wit_5 : mpz_addmul_partial_solve_wit_5.
Axiom proof_of_mpz_addmul_partial_solve_wit_6 : mpz_addmul_partial_solve_wit_6.

End VC_Correct.
