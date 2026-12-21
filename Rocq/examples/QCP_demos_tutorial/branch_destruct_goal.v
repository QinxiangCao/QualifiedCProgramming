From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import branch_destruct_c_program.
From SimpleC.EE.QCP_demos_tutorial Require Import branch_destruct_c_program_spec.
Import branch_destruct_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

(*----- Function example -----*)

Definition example_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (((False \/ (True /\ (x < y))) \/ (True /\ (x = y))) \/ (True /\ (x > y))) ”
.

Definition example_safety_wit_2_Less :=
forall (x: Z) (y: Z)  (PreH1 : (x < 50)) (PreH2 : (x < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((False \/ (True /\ (x < 25))) \/ (True /\ (x < 50))) ”
.

Definition example_safety_wit_3_Less25 :=
forall (x: Z) (y: Z)  (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 25)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition example_safety_wit_4_Less50 :=
forall (x: Z) (y: Z)  (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition example_safety_wit_5_Eq :=
forall (x: Z) (y: Z)  (PreH1 : (x <> y)) (PreH2 : (x < 50)) (PreH3 : (x = y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition example_safety_wit_6_Greater :=
forall (x: Z) (y: Z)  (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x > y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition example_return_wit_1_Less25 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 25)),
  TT && emp 
|--
  “ (x <> y) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition example_return_wit_2_Less50 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> y)) (PreH2 : (x < 50)) (PreH3 : (x < y)) (PreH4 : (x < 50)),
  TT && emp 
|--
  “ (x <> y) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Definition example_return_wit_3_Eq :=
forall (x: Z) (y: Z)  (PreH1 : (x = y)) (PreH2 : (x < 50)) (PreH3 : (x = y)),
  TT && emp 
|--
  “ (x = y) ”
  &&  “ (1 = 1) ”
  &&  emp
.

Definition example_return_wit_4_Greater :=
forall (x: Z) (y: Z)  (PreH1 : (x <> y)) (PreH2 : (x < 50)) (PreH3 : (x > y)),
  TT && emp 
|--
  “ (x <> y) ”
  &&  “ (0 = 0) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_example_safety_wit_1 : example_safety_wit_1.
Axiom proof_of_example_safety_wit_2_Less : example_safety_wit_2_Less.
Axiom proof_of_example_safety_wit_3_Less25 : example_safety_wit_3_Less25.
Axiom proof_of_example_safety_wit_4_Less50 : example_safety_wit_4_Less50.
Axiom proof_of_example_safety_wit_5_Eq : example_safety_wit_5_Eq.
Axiom proof_of_example_safety_wit_6_Greater : example_safety_wit_6_Greater.
Axiom proof_of_example_return_wit_1_Less25 : example_return_wit_1_Less25.
Axiom proof_of_example_return_wit_2_Less50 : example_return_wit_2_Less50.
Axiom proof_of_example_return_wit_3_Eq : example_return_wit_3_Eq.
Axiom proof_of_example_return_wit_4_Greater : example_return_wit_4_Greater.

End VC_Correct.
