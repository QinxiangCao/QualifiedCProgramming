From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module delta.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (Z.abs ((x - y )))) ”
  &&  emp))
  F.
End delta.
End Specs.

Module FnPtrSpec.
Module delta.
Definition default : Assertion :=
  func_ptr_spec ( &( "delta" ) ) Specs.delta.default.
End delta.
End FnPtrSpec.

(*----- Function delta -----*)

Definition delta_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((y - x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y - x )) ”
.

Definition delta_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x - y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - y )) ”
.

Definition delta_return_wit_1 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((x - y ) = (Z.abs ((x - y )))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((x - y ) = (Z.abs ((x - y )))) ”
  &&  emp
).

Definition delta_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x >= y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((x - y ) = (Z.abs ((x - y ))))
.

Definition delta_return_wit_2 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((y - x ) = (Z.abs ((x - y )))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  TT && emp 
|--
  “ ((y - x ) = (Z.abs ((x - y )))) ”
  &&  emp
).

Definition delta_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)) (PreH2 : (0 <= x)) (PreH3 : (x <= 100)) (PreH4 : (0 <= y)) (PreH5 : (y <= 100)),
  ((y - x ) = (Z.abs ((x - y ))))
.

Module Type VC_Correct.


Axiom proof_of_delta_safety_wit_1 : delta_safety_wit_1.
Axiom proof_of_delta_safety_wit_2 : delta_safety_wit_2.
Axiom proof_of_delta_return_wit_1 : delta_return_wit_1.
Axiom proof_of_delta_return_wit_2 : delta_return_wit_2.

End VC_Correct.
