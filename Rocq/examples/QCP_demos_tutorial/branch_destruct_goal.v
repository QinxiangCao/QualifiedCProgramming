From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module example.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (x < 50) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (x = y) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (x <> y) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End example.
End Specs.

Module FnPtrSpec.
Module example.
Definition default : Assertion :=
  func_ptr_spec ( &( "example" ) ) Specs.example.default.
End example.
End FnPtrSpec.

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
