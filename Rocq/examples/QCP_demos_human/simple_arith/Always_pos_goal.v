From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.Apos_lib.
Local Open Scope sac.

Module Specs.
Module Always_positive.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
  (“ (retval = (Always_pos (a) (b) (c))) ”
  &&  emp))
  F.
End Always_positive.
Module Always_positive_simple.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
  (“ (retval = (Always_pos (a) (b) (c))) ”
  &&  emp))
  F.
End Always_positive_simple.
End Specs.

Module FnPtrSpec.
Module Always_positive.
Definition default : Assertion :=
  func_ptr_spec ( &( "Always_positive" ) ) Specs.Always_positive.default.
End Always_positive.
Module Always_positive_simple.
Definition default : Assertion :=
  func_ptr_spec ( &( "Always_positive_simple" ) ) Specs.Always_positive_simple.default.
End Always_positive_simple.
End FnPtrSpec.

(*----- Function Always_positive_simple -----*)

Definition Always_positive_simple_safety_wit_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (INT_MIN < c)) (PreH6 : (c <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_simple_safety_wit_2 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_simple_safety_wit_3 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |->_)
  **  ((( &( "delta1" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (((b * b ) <> (INT64_MIN)) \/ (4 <> (-1))) ”
  &&  “ (4 <> 0) ”
.

Definition Always_positive_simple_safety_wit_4 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |->_)
  **  ((( &( "delta1" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((b * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (b * b )) ”
.

Definition Always_positive_simple_safety_wit_5 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |->_)
  **  ((( &( "delta1" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition Always_positive_simple_safety_wit_6 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |->_)
  **  ((( &( "delta1" ) )) # Int64  |-> ((b * b ) ÷ 4 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((a * c ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a * c )) ”
.

Definition Always_positive_simple_safety_wit_7 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((b * b ) ÷ 4 ) >= (a * c ))) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> ((b * b ) ÷ 4 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_simple_safety_wit_8 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> ((b * b ) ÷ 4 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_simple_safety_wit_9 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a > 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> ((b * b ) ÷ 4 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Always_positive_simple_safety_wit_10 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <= 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> ((b * b ) ÷ 4 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_simple_return_wit_1 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <= 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <= 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_simple_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <= 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  (0 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_simple_return_wit_2 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a > 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a > 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_simple_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a > 0)) (PreH2 : (((b * b ) ÷ 4 ) < (a * c ))) (PreH3 : (a <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)),
  (1 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_simple_return_wit_3 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((b * b ) ÷ 4 ) >= (a * c ))) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((b * b ) ÷ 4 ) >= (a * c ))) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_simple_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (((b * b ) ÷ 4 ) >= (a * c ))) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  (0 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_simple_return_wit_4 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (0) (b) (c))) ”
  &&  emp
).

Definition Always_positive_simple_return_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  (0 = (Always_pos (0) (b) (c)))
.

(*----- Function Always_positive -----*)

Definition Always_positive_safety_wit_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (INT_MIN < c)) (PreH6 : (c <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_2 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_3 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "delta2" ) )) # Int64  |->_)
  **  ((( &( "delta1" ) )) # Int64  |->_)
  **  ((( &( "delta0" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((b * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (b * b )) ”
.

Definition Always_positive_safety_wit_4 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "delta2" ) )) # Int64  |->_)
  **  ((( &( "delta1" ) )) # Int64  |-> (b * b ))
  **  ((( &( "delta0" ) )) # Int64  |-> (b * b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((a * c ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a * c )) ”
.

Definition Always_positive_safety_wit_5 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> (b * b ))
  **  ((( &( "delta0" ) )) # Int64  |-> (b * b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_6 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) <= 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> (b * b ))
  **  ((( &( "delta0" ) )) # Int64  |-> (b * b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_7 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) > 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> (b * b ))
  **  ((( &( "delta0" ) )) # Int64  |-> (b * b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition Always_positive_safety_wit_8 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (delta2 <= delta1)) (PreH2 : (0 < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b ))) (PreH5 : (delta2 = (a * c ))) (PreH6 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH7 : ((a * c ) > 0)) (PreH8 : (a <> 0)) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> delta1)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((delta1 - delta2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (delta1 - delta2 )) ”
.

Definition Always_positive_safety_wit_9 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (delta2 <= delta1)) (PreH2 : (0 < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b ))) (PreH5 : (delta2 = (a * c ))) (PreH6 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH7 : ((a * c ) > 0)) (PreH8 : (a <> 0)) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ ((d - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d - 1 )) ”
.

Definition Always_positive_safety_wit_10 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (delta2 <= delta1)) (PreH2 : (0 < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b ))) (PreH5 : (delta2 = (a * c ))) (PreH6 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH7 : ((a * c ) > 0)) (PreH8 : (a <> 0)) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Always_positive_safety_wit_11 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (delta2 <= delta1)) (PreH2 : (0 < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b ))) (PreH5 : (delta2 = (a * c ))) (PreH6 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH7 : ((a * c ) > 0)) (PreH8 : (a <> 0)) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> (d - 1 ))
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_12 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((d - 1 ) = 0)) (PreH2 : (delta2 <= delta1)) (PreH3 : (0 < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b ))) (PreH6 : (delta2 = (a * c ))) (PreH7 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH8 : ((a * c ) > 0)) (PreH9 : (a <> 0)) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> (d - 1 ))
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_13 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) < 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> (d - 1 ))
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ False ”
.

Definition Always_positive_safety_wit_14 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) >= 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> (d - 1 ))
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_15 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) <= 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> (b * b ))
  **  ((( &( "delta0" ) )) # Int64  |-> (b * b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_16 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (delta2 > delta1)) (PreH2 : (0 < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b ))) (PreH5 : (delta2 = (a * c ))) (PreH6 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH7 : ((a * c ) > 0)) (PreH8 : (a <> 0)) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> delta1)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_17 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) >= 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_18 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (d = 0)) (PreH2 : (delta2 > delta1)) (PreH3 : (0 < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b ))) (PreH6 : (delta2 = (a * c ))) (PreH7 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH8 : ((a * c ) > 0)) (PreH9 : (a <> 0)) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> delta1)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ False ”
.

Definition Always_positive_safety_wit_19 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) <= 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "delta2" ) )) # Int64  |-> (a * c ))
  **  ((( &( "delta1" ) )) # Int64  |-> (b * b ))
  **  ((( &( "delta0" ) )) # Int64  |-> (b * b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_20 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) >= 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> (delta1 - delta2 ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_21 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (d <> 0)) (PreH2 : (delta2 > delta1)) (PreH3 : (0 < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b ))) (PreH6 : (delta2 = (a * c ))) (PreH7 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH8 : ((a * c ) > 0)) (PreH9 : (a <> 0)) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> delta1)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_safety_wit_22 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a > 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> delta1)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition Always_positive_safety_wit_23 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a <= 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "delta0" ) )) # Int64  |-> delta0)
  **  ((( &( "delta2" ) )) # Int64  |-> delta2)
  **  ((( &( "delta1" ) )) # Int64  |-> delta1)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition Always_positive_entail_wit_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) > 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 < 4) ”
  &&  “ (4 <= 4) ”
  &&  “ ((b * b ) = (b * b )) ”
  &&  “ ((a * c ) = (a * c )) ”
  &&  “ ((b * b ) = ((b * b ) + ((4 - 4 ) * (a * c ) ) )) ”
  &&  “ ((a * c ) > 0) ”
  &&  “ (a <> 0) ”
  &&  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp
.

Definition Always_positive_entail_wit_2 :=
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((d - 1 ) <> 0)) (PreH2 : (delta2 <= delta1)) (PreH3 : (0 < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b ))) (PreH6 : (delta2 = (a * c ))) (PreH7 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH8 : ((a * c ) > 0)) (PreH9 : (a <> 0)) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 < (d - 1 )) ”
  &&  “ ((d - 1 ) <= 4) ”
  &&  “ (delta0 = (b * b )) ”
  &&  “ (delta2 = (a * c )) ”
  &&  “ (delta0 = ((delta1 - delta2 ) + ((4 - (d - 1 ) ) * delta2 ) )) ”
  &&  “ ((a * c ) > 0) ”
  &&  “ (a <> 0) ”
  &&  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((d - 1 ) <> 0)) (PreH2 : (delta2 <= delta1)) (PreH3 : (0 < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b ))) (PreH6 : (delta2 = (a * c ))) (PreH7 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH8 : ((a * c ) > 0)) (PreH9 : (a <> 0)) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)),
  TT && emp 
|--
  “ ((b * b ) = ((delta1 - (a * c ) ) + ((4 - (d - 1 ) ) * (a * c ) ) )) ”
  &&  emp
).

Definition Always_positive_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((d - 1 ) <> 0)) (PreH2 : (delta2 <= delta1)) (PreH3 : (0 < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b ))) (PreH6 : (delta2 = (a * c ))) (PreH7 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH8 : ((a * c ) > 0)) (PreH9 : (a <> 0)) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)),
  ((b * b ) = ((delta1 - (a * c ) ) + ((4 - (d - 1 ) ) * (a * c ) ) ))
.

Definition Always_positive_return_wit_1 :=
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a <= 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a <= 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a <= 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  (0 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_return_wit_2 :=
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a > 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a > 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : (a > 0)) (PreH2 : (d <> 0)) (PreH3 : (delta2 > delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  (1 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_return_wit_3 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) <= 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) <= 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : ((a * c ) <= 0)) (PreH2 : (a <> 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)),
  (0 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_return_wit_4 :=
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) >= 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) >= 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
).

Definition Always_positive_return_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z) (d: Z) (delta0: Z) (delta2: Z) (delta1: Z)  (PreH1 : ((delta1 - delta2 ) >= 0)) (PreH2 : ((d - 1 ) = 0)) (PreH3 : (delta2 <= delta1)) (PreH4 : (0 < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b ))) (PreH7 : (delta2 = (a * c ))) (PreH8 : (delta0 = (delta1 + ((4 - d ) * delta2 ) ))) (PreH9 : ((a * c ) > 0)) (PreH10 : (a <> 0)) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)),
  (0 = (Always_pos (a) (b) (c)))
.

Definition Always_positive_return_wit_5 :=
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (a) (b) (c))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  TT && emp 
|--
  “ (0 = (Always_pos (0) (b) (c))) ”
  &&  emp
).

Definition Always_positive_return_wit_5_split_goal_1 :=
forall (a: Z) (b: Z) (c: Z)  (PreH1 : (a = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)),
  (0 = (Always_pos (0) (b) (c)))
.

Module Type VC_Correct.


Axiom proof_of_Always_positive_simple_safety_wit_1 : Always_positive_simple_safety_wit_1.
Axiom proof_of_Always_positive_simple_safety_wit_2 : Always_positive_simple_safety_wit_2.
Axiom proof_of_Always_positive_simple_safety_wit_3 : Always_positive_simple_safety_wit_3.
Axiom proof_of_Always_positive_simple_safety_wit_4 : Always_positive_simple_safety_wit_4.
Axiom proof_of_Always_positive_simple_safety_wit_5 : Always_positive_simple_safety_wit_5.
Axiom proof_of_Always_positive_simple_safety_wit_6 : Always_positive_simple_safety_wit_6.
Axiom proof_of_Always_positive_simple_safety_wit_7 : Always_positive_simple_safety_wit_7.
Axiom proof_of_Always_positive_simple_safety_wit_8 : Always_positive_simple_safety_wit_8.
Axiom proof_of_Always_positive_simple_safety_wit_9 : Always_positive_simple_safety_wit_9.
Axiom proof_of_Always_positive_simple_safety_wit_10 : Always_positive_simple_safety_wit_10.
Axiom proof_of_Always_positive_simple_return_wit_1 : Always_positive_simple_return_wit_1.
Axiom proof_of_Always_positive_simple_return_wit_2 : Always_positive_simple_return_wit_2.
Axiom proof_of_Always_positive_simple_return_wit_3 : Always_positive_simple_return_wit_3.
Axiom proof_of_Always_positive_simple_return_wit_4 : Always_positive_simple_return_wit_4.
Axiom proof_of_Always_positive_safety_wit_1 : Always_positive_safety_wit_1.
Axiom proof_of_Always_positive_safety_wit_2 : Always_positive_safety_wit_2.
Axiom proof_of_Always_positive_safety_wit_3 : Always_positive_safety_wit_3.
Axiom proof_of_Always_positive_safety_wit_4 : Always_positive_safety_wit_4.
Axiom proof_of_Always_positive_safety_wit_5 : Always_positive_safety_wit_5.
Axiom proof_of_Always_positive_safety_wit_6 : Always_positive_safety_wit_6.
Axiom proof_of_Always_positive_safety_wit_7 : Always_positive_safety_wit_7.
Axiom proof_of_Always_positive_safety_wit_8 : Always_positive_safety_wit_8.
Axiom proof_of_Always_positive_safety_wit_9 : Always_positive_safety_wit_9.
Axiom proof_of_Always_positive_safety_wit_10 : Always_positive_safety_wit_10.
Axiom proof_of_Always_positive_safety_wit_11 : Always_positive_safety_wit_11.
Axiom proof_of_Always_positive_safety_wit_12 : Always_positive_safety_wit_12.
Axiom proof_of_Always_positive_safety_wit_13 : Always_positive_safety_wit_13.
Axiom proof_of_Always_positive_safety_wit_14 : Always_positive_safety_wit_14.
Axiom proof_of_Always_positive_safety_wit_15 : Always_positive_safety_wit_15.
Axiom proof_of_Always_positive_safety_wit_16 : Always_positive_safety_wit_16.
Axiom proof_of_Always_positive_safety_wit_17 : Always_positive_safety_wit_17.
Axiom proof_of_Always_positive_safety_wit_18 : Always_positive_safety_wit_18.
Axiom proof_of_Always_positive_safety_wit_19 : Always_positive_safety_wit_19.
Axiom proof_of_Always_positive_safety_wit_20 : Always_positive_safety_wit_20.
Axiom proof_of_Always_positive_safety_wit_21 : Always_positive_safety_wit_21.
Axiom proof_of_Always_positive_safety_wit_22 : Always_positive_safety_wit_22.
Axiom proof_of_Always_positive_safety_wit_23 : Always_positive_safety_wit_23.
Axiom proof_of_Always_positive_entail_wit_1 : Always_positive_entail_wit_1.
Axiom proof_of_Always_positive_entail_wit_2 : Always_positive_entail_wit_2.
Axiom proof_of_Always_positive_return_wit_1 : Always_positive_return_wit_1.
Axiom proof_of_Always_positive_return_wit_2 : Always_positive_return_wit_2.
Axiom proof_of_Always_positive_return_wit_3 : Always_positive_return_wit_3.
Axiom proof_of_Always_positive_return_wit_4 : Always_positive_return_wit_4.
Axiom proof_of_Always_positive_return_wit_5 : Always_positive_return_wit_5.

End VC_Correct.
