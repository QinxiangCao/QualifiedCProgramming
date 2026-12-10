From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module max3.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (INT_MIN <= y) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (INT_MIN <= z) ”
  &&  “ (z <= INT_MAX) ”
  &&  emp))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (“ (retval >= x) ”
  &&  “ (retval >= y) ”
  &&  “ (retval >= z) ”
  &&  emp))
  F.
End max3.
End Specs.

Module FnPtrSpec.
Module max3.
Definition default : Assertion :=
  func_ptr_spec ( &( "max3" ) ) Specs.max3.default.
End max3.
End FnPtrSpec.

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
