From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_inverse.modular_inverse_lib.
Local Open Scope sac.

Module Specs.
Module modular_inverse.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as modulus)) =>
  (“ (1 < modulus) ”
  &&  “ (0 < a) ”
  &&  “ (a < modulus) ”
  &&  “ ((Zgcd (a) (modulus)) = 1) ”
  &&  emp))
  (fun '((_ as a), (_ as modulus)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (ModularInverse a modulus retval ) ”
  &&  emp))
  F.
End modular_inverse.
Module exgcd.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.
End exgcd.
End Specs.

Module FnPtrSpec.
Module modular_inverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_inverse" ) ) Specs.modular_inverse.default.
End modular_inverse.
Module exgcd.
Definition default : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.default.
End exgcd.
End FnPtrSpec.

(*----- Function modular_inverse -----*)

Definition modular_inverse_safety_wit_1 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (a) (modulus)))) (PreH2 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH3 : (1 < modulus)) (PreH4 : (0 < a)) (PreH5 : (a < modulus)) (PreH6 : ((Zgcd (a) (modulus)) = 1)),
  ((( &( "inverse" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_v)
  **  ((( &( "y" ) )) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ ((x_v <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_inverse_safety_wit_2 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (a) (modulus)))) (PreH2 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH3 : (1 < modulus)) (PreH4 : (0 < a)) (PreH5 : (a < modulus)) (PreH6 : ((Zgcd (a) (modulus)) = 1)),
  ((( &( "inverse" ) )) # Int  |-> (x_v % ( modulus ) ))
  **  ((( &( "x" ) )) # Int  |-> x_v)
  **  ((( &( "y" ) )) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_inverse_safety_wit_3 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) < 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  ((( &( "inverse" ) )) # Int  |-> (x_v % ( modulus ) ))
  **  ((( &( "x" ) )) # Int  |-> x_v)
  **  ((( &( "y" ) )) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (((x_v % ( modulus ) ) + modulus ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((x_v % ( modulus ) ) + modulus )) ”
.

Definition modular_inverse_return_wit_1 :=
(
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) < 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  TT && emp 
|--
  “ (0 <= ((x_v % ( modulus ) ) + modulus )) ”
  &&  “ (((x_v % ( modulus ) ) + modulus ) < modulus) ”
  &&  “ (ModularInverse a modulus ((x_v % ( modulus ) ) + modulus ) ) ”
  &&  emp
) \/
(
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) < 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  TT && emp 
|--
  “ (ModularInverse a modulus ((x_v % ( modulus ) ) + modulus ) ) ”
  &&  “ (0 <= ((x_v % ( modulus ) ) + modulus )) ”
  &&  emp
).

Definition modular_inverse_return_wit_1_split_goal_1 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) < 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  (ModularInverse a modulus ((x_v % ( modulus ) ) + modulus ) )
.

Definition modular_inverse_return_wit_1_split_goal_2 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) < 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  (0 <= ((x_v % ( modulus ) ) + modulus ))
.

Definition modular_inverse_return_wit_2 :=
(
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) >= 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  TT && emp 
|--
  “ (0 <= (x_v % ( modulus ) )) ”
  &&  “ ((x_v % ( modulus ) ) < modulus) ”
  &&  “ (ModularInverse a modulus (x_v % ( modulus ) ) ) ”
  &&  emp
) \/
(
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) >= 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  TT && emp 
|--
  “ (ModularInverse a modulus (x_v % ( modulus ) ) ) ”
  &&  “ ((x_v % ( modulus ) ) < modulus) ”
  &&  emp
).

Definition modular_inverse_return_wit_2_split_goal_1 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) >= 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  (ModularInverse a modulus (x_v % ( modulus ) ) )
.

Definition modular_inverse_return_wit_2_split_goal_2 :=
forall (a: Z) (modulus: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : ((x_v % ( modulus ) ) >= 0)) (PreH2 : (retval = (Zgcd (a) (modulus)))) (PreH3 : (((a * x_v ) + (modulus * y_v ) ) = (Zgcd (a) (modulus)))) (PreH4 : (1 < modulus)) (PreH5 : (0 < a)) (PreH6 : (a < modulus)) (PreH7 : ((Zgcd (a) (modulus)) = 1)),
  ((x_v % ( modulus ) ) < modulus)
.

Definition modular_inverse_partial_solve_wit_1_pure :=
forall (a: Z) (modulus: Z)  (PreH1 : (1 < modulus)) (PreH2 : (0 < a)) (PreH3 : (a < modulus)) (PreH4 : ((Zgcd (a) (modulus)) = 1)),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (modulus <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
.

Definition modular_inverse_partial_solve_wit_1_aux :=
forall (a: Z) (modulus: Z)  (PreH1 : (1 < modulus)) (PreH2 : (0 < a)) (PreH3 : (a < modulus)) (PreH4 : ((Zgcd (a) (modulus)) = 1)),
  TT && emp 
|--
  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < modulus) ”
  &&  “ (modulus <= INT_MAX) ”
  &&  “ (1 < modulus) ”
  &&  “ (0 < a) ”
  &&  “ (a < modulus) ”
  &&  “ ((Zgcd (a) (modulus)) = 1) ”
  &&  emp
.

Definition modular_inverse_partial_solve_wit_1 := modular_inverse_partial_solve_wit_1_pure -> modular_inverse_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_modular_inverse_safety_wit_1 : modular_inverse_safety_wit_1.
Axiom proof_of_modular_inverse_safety_wit_2 : modular_inverse_safety_wit_2.
Axiom proof_of_modular_inverse_safety_wit_3 : modular_inverse_safety_wit_3.
Axiom proof_of_modular_inverse_return_wit_1 : modular_inverse_return_wit_1.
Axiom proof_of_modular_inverse_return_wit_2 : modular_inverse_return_wit_2.
Axiom proof_of_modular_inverse_partial_solve_wit_1_pure : modular_inverse_partial_solve_wit_1_pure.
Axiom proof_of_modular_inverse_partial_solve_wit_1 : modular_inverse_partial_solve_wit_1.

End VC_Correct.
