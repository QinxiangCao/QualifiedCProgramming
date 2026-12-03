From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

(*----- Function mpz_init_set -----*)

Definition mpz_init_set_return_wit_1 :=
forall (z: Z) (r: Z) (x: Z) ,
  (store_Z r z )
  **  (store_Z x z )
|--
  (store_Z r z )
  **  (store_Z x z )
.

Definition mpz_init_set_partial_solve_wit_1 :=
forall (z: Z) (r: Z) (x: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )
|--
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )
.

Definition mpz_init_set_partial_solve_wit_2 :=
forall (z: Z) (r: Z) (x: Z) ,
  (store_Z r 0 )
  **  (store_Z x z )
|--
  (store_Z r 0 )
  **  (store_Z x z )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_init_set_return_wit_1 : mpz_init_set_return_wit_1.
Axiom proof_of_mpz_init_set_partial_solve_wit_1 : mpz_init_set_partial_solve_wit_1.
Axiom proof_of_mpz_init_set_partial_solve_wit_2 : mpz_init_set_partial_solve_wit_2.

End VC_Correct.
