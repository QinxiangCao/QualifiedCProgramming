From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init_set_ui_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init_set_ui_c_program_spec.
Import mpz_init_set_ui_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_init_set_ui -----*)

Definition mpz_init_set_ui_return_wit_1 :=
forall (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  (store_Z r x0 )
|--
  (store_Z r x0 )
.

Definition mpz_init_set_ui_partial_solve_wit_1 :=
forall (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
.

Definition mpz_init_set_ui_partial_solve_wit_2 :=
forall (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  (store_Z r 0 )
|--
  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  (store_Z r 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_init_set_ui_return_wit_1 : mpz_init_set_ui_return_wit_1.
Axiom proof_of_mpz_init_set_ui_partial_solve_wit_1 : mpz_init_set_ui_partial_solve_wit_1.
Axiom proof_of_mpz_init_set_ui_partial_solve_wit_2 : mpz_init_set_ui_partial_solve_wit_2.

End VC_Correct.
