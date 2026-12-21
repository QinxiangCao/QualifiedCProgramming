From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_sub_ui_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_sub_ui_c_program_spec.
Import mpz_sub_ui_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_sub_ui -----*)

Definition mpz_sub_ui_return_wit_1 :=
(
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = r)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z r (-(b0 - za )) )
|--
  (store_Z a (za - b0 ) )
) \/
(
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)) (PreH2 : (b = b0)) (PreH3 : (0 <= b0)),
  (store_Z r (-(b0 - za )) )
|--
  (store_Z a (za - b0 ) )
).

Definition mpz_sub_ui_return_wit_1_split_goal_spatial :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)) (PreH2 : (b = b0)) (PreH3 : (0 <= b0)),
  (store_Z r (-(b0 - za )) )
|--
  (store_Z a (za - b0 ) )
.

Definition mpz_sub_ui_partial_solve_wit_1 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)) (PreH2 : (b = b0)) (PreH3 : (0 <= b0)),
  (store_Z a za )
|--
  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )
.

Definition mpz_sub_ui_partial_solve_wit_2 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)) (PreH2 : (b = b0)) (PreH3 : (0 <= b0)),
  (store_Z a (b0 - za ) )
|--
  “ (r = r) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z r (b0 - za ) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_sub_ui_return_wit_1 : mpz_sub_ui_return_wit_1.
Axiom proof_of_mpz_sub_ui_partial_solve_wit_1 : mpz_sub_ui_partial_solve_wit_1.
Axiom proof_of_mpz_sub_ui_partial_solve_wit_2 : mpz_sub_ui_partial_solve_wit_2.

End VC_Correct.
