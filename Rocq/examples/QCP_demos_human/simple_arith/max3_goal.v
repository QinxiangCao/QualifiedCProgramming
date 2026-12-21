From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import max3_c_program.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import max3_c_program_spec.
Import max3_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

(*----- Function max3 -----*)

Definition max3_return_wit_1 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (x >= z)) (PreH2 : (x >= y)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (INT_MIN <= y)) (PreH6 : (y <= INT_MAX)) (PreH7 : (INT_MIN <= z)) (PreH8 : (z <= INT_MAX)),
  TT && emp 
|--
  “ (x >= x) ”
  &&  “ (x >= y) ”
  &&  “ (x >= z) ”
  &&  emp
.

Definition max3_return_wit_2 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (x < z)) (PreH2 : (x >= y)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (INT_MIN <= y)) (PreH6 : (y <= INT_MAX)) (PreH7 : (INT_MIN <= z)) (PreH8 : (z <= INT_MAX)),
  TT && emp 
|--
  “ (z >= x) ”
  &&  “ (z >= y) ”
  &&  “ (z >= z) ”
  &&  emp
.

Definition max3_return_wit_3 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (y >= z)) (PreH2 : (x < y)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (INT_MIN <= y)) (PreH6 : (y <= INT_MAX)) (PreH7 : (INT_MIN <= z)) (PreH8 : (z <= INT_MAX)),
  TT && emp 
|--
  “ (y >= x) ”
  &&  “ (y >= y) ”
  &&  “ (y >= z) ”
  &&  emp
.

Definition max3_return_wit_4 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (y < z)) (PreH2 : (x < y)) (PreH3 : (INT_MIN <= x)) (PreH4 : (x <= INT_MAX)) (PreH5 : (INT_MIN <= y)) (PreH6 : (y <= INT_MAX)) (PreH7 : (INT_MIN <= z)) (PreH8 : (z <= INT_MAX)),
  TT && emp 
|--
  “ (z >= x) ”
  &&  “ (z >= y) ”
  &&  “ (z >= z) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_max3_return_wit_1 : max3_return_wit_1.
Axiom proof_of_max3_return_wit_2 : max3_return_wit_2.
Axiom proof_of_max3_return_wit_3 : max3_return_wit_3.
Axiom proof_of_max3_return_wit_4 : max3_return_wit_4.

End VC_Correct.
