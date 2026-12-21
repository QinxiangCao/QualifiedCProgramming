From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_ui_sub_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_ui_sub_c_program_spec.
Import mpz_ui_sub_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_ui_sub -----*)

Definition mpz_ui_sub_return_wit_1 :=
(
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z r ((-zb) + a0 ) )
|--
  (store_Z b (a0 - zb ) )
) \/
(
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z r ((-zb) + a0 ) )
|--
  (store_Z b (a0 - zb ) )
).

Definition mpz_ui_sub_return_wit_1_split_goal_spatial :=
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z r ((-zb) + a0 ) )
|--
  (store_Z b (a0 - zb ) )
.

Definition mpz_ui_sub_partial_solve_wit_1 :=
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (a = a0)) (PreH3 : (0 <= a0)),
  (store_Z b zb )
|--
  “ (r = b) ”
  &&  “ (r = b) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  (store_Z b zb )
.

Definition mpz_ui_sub_partial_solve_wit_2 :=
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z b (-zb) )
|--
  “ (r = r) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  “ (r = b) ”
  &&  “ (r = b) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  (store_Z r (-zb) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_ui_sub_return_wit_1 : mpz_ui_sub_return_wit_1.
Axiom proof_of_mpz_ui_sub_partial_solve_wit_1 : mpz_ui_sub_partial_solve_wit_1.
Axiom proof_of_mpz_ui_sub_partial_solve_wit_2 : mpz_ui_sub_partial_solve_wit_2.

End VC_Correct.
