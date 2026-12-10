From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module unmatched.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
(orp
  (“ (x = 0) ”
  &&  emp)
  (“ (x = 1) ”
  &&  emp)))
  (fun x retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (x = 0) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ (x = 1) ”
  &&  emp)))
  F.
End unmatched.
Module example.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (x < 50) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End example.
End Specs.

Module FnPtrSpec.
Module unmatched.
Definition default : Assertion :=
  func_ptr_spec ( &( "unmatched" ) ) Specs.unmatched.default.
End unmatched.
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
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition example_safety_wit_2_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 <= 50)) (PreH2 : (y = 50)) (PreH3 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition example_safety_wit_3_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= 100)) (PreH2 : (x_2 <= 50)) (PreH3 : (y = 50)) (PreH4 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition example_safety_wit_4_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= INT_MIN)) (PreH2 : (y <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (x_2 < 100)) (PreH5 : (x_2 <= 50)) (PreH6 : (y = 50)) (PreH7 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition example_safety_wit_5_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 < 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_2 + 1 )) ”
.

Definition example_safety_wit_6_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 < 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition example_safety_wit_7_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_2 + 1 )) ”
.

Definition example_safety_wit_8_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition example_safety_wit_9_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> (x_2 + 1 ))
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((y + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition example_safety_wit_10_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> (x_2 + 1 ))
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition example_safety_wit_11_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> (x_3 + 1 ))
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ ((y_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y_2 + 1 )) ”
.

Definition example_safety_wit_12_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> (x_3 + 1 ))
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition example_safety_wit_13_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ ((x_3 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_3 + 1 )) ”
.

Definition example_safety_wit_14_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition example_safety_wit_15_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 > 50)) (PreH2 : (x_3 = y_2)) (PreH3 : (x_2 >= 50)) (PreH4 : (x_2 >= INT_MIN)) (PreH5 : (y <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x_2 < 100)) (PreH8 : (x_2 <= 50)) (PreH9 : (y = 50)) (PreH10 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition example_safety_wit_16_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 < 100)) (PreH2 : (x_3 > 50)) (PreH3 : (x_3 = y_2)) (PreH4 : (x_2 >= 50)) (PreH5 : (x_2 >= INT_MIN)) (PreH6 : (y <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x_2 < 100)) (PreH9 : (x_2 <= 50)) (PreH10 : (y = 50)) (PreH11 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition example_safety_wit_17_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 < 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ False ”
.

Definition example_safety_wit_18_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 <> y_2)) (PreH2 : (x_3 >= 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ False ”
.

Definition example_entail_wit_1_neq :=
forall (x: Z)  (PreH1 : (x < 50)),
  TT && emp 
|--
  “ (x <= 50) ”
  &&  “ (50 = 50) ”
  &&  “ (x < 50) ”
  &&  emp
.

Definition example_entail_wit_2_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 < 100)) (PreH2 : (x_2 <= 50)) (PreH3 : (y = 50)) (PreH4 : (x < 50)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (x_2 >= INT_MIN) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (x_2 < 100) ”
  &&  “ (x_2 <= 50) ”
  &&  “ (y = 50) ”
  &&  “ (x < 50) ”
  &&  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
.

Definition example_entail_wit_3_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 >= 50)) (PreH2 : (x_3 < 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  TT && emp 
|--
  “ ((x_3 + 1 ) > 50) ”
  &&  “ ((x_3 + 1 ) = (y_2 + 1 )) ”
  &&  “ (x_2 >= 50) ”
  &&  “ (x_2 >= INT_MIN) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (x_2 < 100) ”
  &&  “ (x_2 <= 50) ”
  &&  “ (y = 50) ”
  &&  “ (x < 50) ”
  &&  emp
.

Definition example_entail_wit_4_neq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 < 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  TT && emp 
|--
  “ ((x_2 + 1 ) <= 50) ”
  &&  “ (y = 50) ”
  &&  “ (x < 50) ”
  &&  emp
.

Definition example_entail_wit_5_eq :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x_2 >= 50)) (PreH2 : (x_2 >= INT_MIN)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (x_2 < 100)) (PreH6 : (x_2 <= 50)) (PreH7 : (y = 50)) (PreH8 : (x < 50)),
  TT && emp 
|--
  “ ((x_2 + 1 ) > 50) ”
  &&  “ ((x_2 + 1 ) = (y + 1 )) ”
  &&  “ (x_2 >= 50) ”
  &&  “ (x_2 >= INT_MIN) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (x_2 < 100) ”
  &&  “ (x_2 <= 50) ”
  &&  “ (y = 50) ”
  &&  “ (x < 50) ”
  &&  emp
.

Definition example_return_wit_1_eq :=
forall (x: Z) (x_2: Z) (y: Z) (x_3: Z) (y_2: Z)  (PreH1 : (x_3 = y_2)) (PreH2 : (x_3 >= 100)) (PreH3 : (x_3 > 50)) (PreH4 : (x_3 = y_2)) (PreH5 : (x_2 >= 50)) (PreH6 : (x_2 >= INT_MIN)) (PreH7 : (y <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x_2 < 100)) (PreH10 : (x_2 <= 50)) (PreH11 : (y = 50)) (PreH12 : (x < 50)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp
.

(*----- Function unmatched -----*)

Definition unmatched_safety_wit_1_skip :=
forall (x: Z)  (PreH1 : (x = 1)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition unmatched_safety_wit_2_skip :=
forall (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x = 1)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ False ”
.

Definition unmatched_safety_wit_3_enter :=
forall (x: Z) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : (x = 0)),
  ((( &( "x" ) )) # Int  |-> x_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition unmatched_safety_wit_4_enter :=
forall (x: Z) (x_2: Z)  (PreH1 : (x_2 <> 0)) (PreH2 : (x_2 = 0)) (PreH3 : (x = 0)),
  ((( &( "x" ) )) # Int  |-> x_2)
|--
  “ False ”
.

Definition unmatched_safety_wit_5_enter :=
forall (x: Z) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : (x_2 = 0)) (PreH3 : (x = 0)),
  ((( &( "x" ) )) # Int  |-> x_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition unmatched_safety_wit_6_skip :=
forall (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (x = 1)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition unmatched_entail_wit_1_enter :=
forall (x: Z)  (PreH1 : (x = 0)),
  TT && emp 
|--
  “ (x = 0) ”
  &&  “ (x = 0) ”
  &&  emp
.

Definition unmatched_return_wit_1_skip :=
forall (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (x = 1)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ (x = 1) ”
  &&  emp
.

Definition unmatched_return_wit_2_enter :=
forall (x: Z) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : (x_2 = 0)) (PreH3 : (x = 0)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (x = 0) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_example_safety_wit_1 : example_safety_wit_1.
Axiom proof_of_example_safety_wit_2_neq : example_safety_wit_2_neq.
Axiom proof_of_example_safety_wit_3_neq : example_safety_wit_3_neq.
Axiom proof_of_example_safety_wit_4_neq : example_safety_wit_4_neq.
Axiom proof_of_example_safety_wit_5_neq : example_safety_wit_5_neq.
Axiom proof_of_example_safety_wit_6_neq : example_safety_wit_6_neq.
Axiom proof_of_example_safety_wit_7_neq : example_safety_wit_7_neq.
Axiom proof_of_example_safety_wit_8_neq : example_safety_wit_8_neq.
Axiom proof_of_example_safety_wit_9_neq : example_safety_wit_9_neq.
Axiom proof_of_example_safety_wit_10_neq : example_safety_wit_10_neq.
Axiom proof_of_example_safety_wit_11_eq : example_safety_wit_11_eq.
Axiom proof_of_example_safety_wit_12_eq : example_safety_wit_12_eq.
Axiom proof_of_example_safety_wit_13_eq : example_safety_wit_13_eq.
Axiom proof_of_example_safety_wit_14_eq : example_safety_wit_14_eq.
Axiom proof_of_example_safety_wit_15_eq : example_safety_wit_15_eq.
Axiom proof_of_example_safety_wit_16_eq : example_safety_wit_16_eq.
Axiom proof_of_example_safety_wit_17_eq : example_safety_wit_17_eq.
Axiom proof_of_example_safety_wit_18_eq : example_safety_wit_18_eq.
Axiom proof_of_example_entail_wit_1_neq : example_entail_wit_1_neq.
Axiom proof_of_example_entail_wit_2_neq : example_entail_wit_2_neq.
Axiom proof_of_example_entail_wit_3_eq : example_entail_wit_3_eq.
Axiom proof_of_example_entail_wit_4_neq : example_entail_wit_4_neq.
Axiom proof_of_example_entail_wit_5_eq : example_entail_wit_5_eq.
Axiom proof_of_example_return_wit_1_eq : example_return_wit_1_eq.
Axiom proof_of_unmatched_safety_wit_1_skip : unmatched_safety_wit_1_skip.
Axiom proof_of_unmatched_safety_wit_2_skip : unmatched_safety_wit_2_skip.
Axiom proof_of_unmatched_safety_wit_3_enter : unmatched_safety_wit_3_enter.
Axiom proof_of_unmatched_safety_wit_4_enter : unmatched_safety_wit_4_enter.
Axiom proof_of_unmatched_safety_wit_5_enter : unmatched_safety_wit_5_enter.
Axiom proof_of_unmatched_safety_wit_6_skip : unmatched_safety_wit_6_skip.
Axiom proof_of_unmatched_entail_wit_1_enter : unmatched_entail_wit_1_enter.
Axiom proof_of_unmatched_return_wit_1_skip : unmatched_return_wit_1_skip.
Axiom proof_of_unmatched_return_wit_2_enter : unmatched_return_wit_2_enter.

End VC_Correct.
