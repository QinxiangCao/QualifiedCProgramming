From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.PDiv_lib.
Local Open Scope sac.

Module Specs.
Module div_test.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i64)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
  (“ (retval = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp))
  F.
End div_test.
End Specs.

Module FnPtrSpec.
Module div_test.
Definition default : Assertion :=
  func_ptr_spec ( &( "div_test" ) ) Specs.div_test.default.
End div_test.
End FnPtrSpec.

(*----- Function div_test -----*)

Definition div_test_safety_wit_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (INT_MIN < c)) (PreH6 : (c <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition div_test_safety_wit_2 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition div_test_safety_wit_3 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (((a * b ) <> (INT64_MIN)) \/ (c <> (-1))) ”
  &&  “ (c <> 0) ”
.

Definition div_test_safety_wit_4 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((a * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a * b )) ”
.

Definition div_test_safety_wit_5 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int64  |-> ((a * b ) ÷ c ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition div_test_safety_wit_6 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) < 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int64  |-> ((a * b ) ÷ c ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition div_test_return_wit_1 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) >= 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (((a * b ) ÷ c ) = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) >= 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (((a * b ) ÷ c ) = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp
).

Definition div_test_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) >= 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  (((a * b ) ÷ c ) = (Pos_Div ((a * b )) (c) (0)))
.

Definition div_test_return_wit_2 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) < 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) < 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp
).

Definition div_test_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((a * b ) ÷ c ) < 0)) (PreH2 : (c <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  (0 = (Pos_Div ((a * b )) (c) (0)))
.

Definition div_test_return_wit_3 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Pos_Div ((a * b )) (0) (0))) ”
  &&  emp
).

Definition div_test_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (c = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  (0 = (Pos_Div ((a * b )) (0) (0)))
.

Module Type VC_Correct.


Axiom proof_of_div_test_safety_wit_1 : div_test_safety_wit_1.
Axiom proof_of_div_test_safety_wit_2 : div_test_safety_wit_2.
Axiom proof_of_div_test_safety_wit_3 : div_test_safety_wit_3.
Axiom proof_of_div_test_safety_wit_4 : div_test_safety_wit_4.
Axiom proof_of_div_test_safety_wit_5 : div_test_safety_wit_5.
Axiom proof_of_div_test_safety_wit_6 : div_test_safety_wit_6.
Axiom proof_of_div_test_return_wit_1 : div_test_return_wit_1.
Axiom proof_of_div_test_return_wit_2 : div_test_return_wit_2.
Axiom proof_of_div_test_return_wit_3 : div_test_return_wit_3.

End VC_Correct.
