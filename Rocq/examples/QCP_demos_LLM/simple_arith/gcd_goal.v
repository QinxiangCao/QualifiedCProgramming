From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module gcd.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (Zgcd (x) (y))) ”
  &&  emp))
  F.
End gcd.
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
Module gcd.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcd" ) ) Specs.gcd.default.
End gcd.
Module abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "abs" ) ) Specs.abs.default.
End abs.
End FnPtrSpec.

(*----- Function gcd -----*)

Definition gcd_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (y >= INT_MIN)) (PreH4 : (INT_MIN < x)) (PreH5 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gcd_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x <> (INT_MIN)) \/ (y <> (-1))) ”
  &&  “ (y <> 0) ”
.

Definition gcd_entail_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (x <= INT_MAX) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
.

Definition gcd_return_wit_1 :=
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
).

Definition gcd_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zgcd (y) ((x % ( y ) ))))) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  (retval = (Zgcd (x) (y)))
.

Definition gcd_return_wit_2 :=
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (y))) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  TT && emp 
|--
  “ (retval = (Zgcd (x) (0))) ”
  &&  emp
).

Definition gcd_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (x)))) (PreH2 : (y = 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  (retval = (Zgcd (x) (0)))
.

Definition gcd_partial_solve_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  TT && emp 
|--
  “ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y = 0) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  emp
.

Definition gcd_partial_solve_wit_2_pure :=
(
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (INT_MIN < (x % ( y ) )) ”
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x >= INT_MIN)) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (INT_MIN < (x % ( y ) )) ”
).

Definition gcd_partial_solve_wit_2_pure_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x >= INT_MIN)) (PreH2 : (y <> 0)) (PreH3 : (x <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (y >= INT_MIN)) (PreH6 : (INT_MIN < x)) (PreH7 : (INT_MIN < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (INT_MIN < (x % ( y ) )) ”
.

Definition gcd_partial_solve_wit_2_aux :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x <= INT_MAX)) (PreH3 : (y <= INT_MAX)) (PreH4 : (y >= INT_MIN)) (PreH5 : (INT_MIN < x)) (PreH6 : (INT_MIN < y)),
  TT && emp 
|--
  “ (INT_MIN < y) ”
  &&  “ (INT_MIN < (x % ( y ) )) ”
  &&  “ (y <> 0) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (y >= INT_MIN) ”
  &&  “ (INT_MIN < x) ”
  &&  “ (INT_MIN < y) ”
  &&  emp
.

Definition gcd_partial_solve_wit_2 := gcd_partial_solve_wit_2_pure -> gcd_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_gcd_safety_wit_1 : gcd_safety_wit_1.
Axiom proof_of_gcd_safety_wit_2 : gcd_safety_wit_2.
Axiom proof_of_gcd_entail_wit_1 : gcd_entail_wit_1.
Axiom proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Axiom proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Axiom proof_of_gcd_partial_solve_wit_1 : gcd_partial_solve_wit_1.
Axiom proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure.
Axiom proof_of_gcd_partial_solve_wit_2 : gcd_partial_solve_wit_2.

End VC_Correct.
