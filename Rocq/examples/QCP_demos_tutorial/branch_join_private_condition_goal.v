From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_lib.
Local Open Scope sac.

Module Specs.
Module f.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (x > 0) ”
  &&  “ (x <= 715827882) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 0) ”
  &&  emp))
  F.
End f.
End Specs.

Module FnPtrSpec.
Module f.
Definition default : Assertion :=
  func_ptr_spec ( &( "f" ) ) Specs.f.default.
End f.
End FnPtrSpec.

(*----- Function f -----*)

Definition f_safety_wit_1 :=
forall (x: Z)  (PreH1 : (x > 0)) (PreH2 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((x <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition f_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x > 0)) (PreH2 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition f_safety_wit_3 :=
forall (x: Z)  (PreH1 : (x > 0)) (PreH2 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition f_safety_wit_4 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) = 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((x <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition f_safety_wit_5 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) = 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition f_safety_wit_6 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (((3 * x ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((3 * x ) + 1 )) ”
.

Definition f_safety_wit_7 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((3 * x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * x )) ”
.

Definition f_safety_wit_8 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition f_safety_wit_9 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition f_safety_wit_10 :=
forall (x: Z)  (PreH1 : ((step (x)) = (step (x)))) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> (step (x)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition f_entail_wit_1_1 :=
(
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) = 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> (x ÷ 2 ))
|--
  “ ((step (x)) = (step (x))) ”
  &&  “ (x > 0) ”
  &&  “ (x <= 715827882) ”
  &&  ((( &( "x" ) )) # Int  |-> (step (x)))
) \/
(
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) = 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  TT && emp 
|--
  “ ((x ÷ 2 ) = (step (x))) ”
  &&  emp
).

Definition f_entail_wit_1_1_split_goal_1 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) = 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((x ÷ 2 ) = (step (x)))
.

Definition f_entail_wit_1_2 :=
(
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  ((( &( "x" ) )) # Int  |-> ((3 * x ) + 1 ))
|--
  “ ((step (x)) = (step (x))) ”
  &&  “ (x > 0) ”
  &&  “ (x <= 715827882) ”
  &&  ((( &( "x" ) )) # Int  |-> (step (x)))
) \/
(
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  TT && emp 
|--
  “ (((3 * x ) + 1 ) = (step (x))) ”
  &&  emp
).

Definition f_entail_wit_1_2_split_goal_1 :=
forall (x: Z)  (PreH1 : ((x % ( 2 ) ) <> 0)) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  (((3 * x ) + 1 ) = (step (x)))
.

Definition f_return_wit_1 :=
forall (x: Z)  (PreH1 : ((step (x)) = (step (x)))) (PreH2 : (x > 0)) (PreH3 : (x <= 715827882)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_f_safety_wit_1 : f_safety_wit_1.
Axiom proof_of_f_safety_wit_2 : f_safety_wit_2.
Axiom proof_of_f_safety_wit_3 : f_safety_wit_3.
Axiom proof_of_f_safety_wit_4 : f_safety_wit_4.
Axiom proof_of_f_safety_wit_5 : f_safety_wit_5.
Axiom proof_of_f_safety_wit_6 : f_safety_wit_6.
Axiom proof_of_f_safety_wit_7 : f_safety_wit_7.
Axiom proof_of_f_safety_wit_8 : f_safety_wit_8.
Axiom proof_of_f_safety_wit_9 : f_safety_wit_9.
Axiom proof_of_f_safety_wit_10 : f_safety_wit_10.
Axiom proof_of_f_entail_wit_1_1 : f_entail_wit_1_1.
Axiom proof_of_f_entail_wit_1_2 : f_entail_wit_1_2.
Axiom proof_of_f_return_wit_1 : f_return_wit_1.

End VC_Correct.
