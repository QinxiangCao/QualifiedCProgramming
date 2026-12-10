From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module abs.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End abs.
End Specs.

Module FnPtrSpec.
Module abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "abs" ) ) Specs.abs.default.
End abs.
End FnPtrSpec.

(*----- Function abs -----*)

Definition abs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition abs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  (x = (Zabs (x)))
.

Definition abs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((-x) = (Zabs (x)))
.

Module Type VC_Correct.


Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.

End VC_Correct.
