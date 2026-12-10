From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32; i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (x_digits: (@list Z)),
ALL (y_digits: (@list Z)),
HoareFun ([i32; i32;  * i32; i32;  * i32; i32], i32)%ctype
  (fun '((_ as bx), ((_ as basey), ((_ as x), ((_ as n), ((_ as y), (_ as m)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10) ”
  &&  “ (2 <= bx) ”
  &&  “ (bx <= 40) ”
  &&  “ (2 <= basey) ”
  &&  “ (basey <= 40) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey))) ”
  &&  “ (Pre bx basey x_digits y_digits ) ”
  &&  “ (n = ((@Zlength Z) (x_digits))) ”
  &&  “ (m = ((@Zlength Z) (y_digits))) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )))
  (fun '((_ as bx), ((_ as basey), ((_ as x), ((_ as n), ((_ as y), (_ as m)))))) retval =>
  (“ (Spec bx basey x_digits y_digits retval ) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )))
  F.
End solver.
Module numeral_value.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (digits: (@list Z)),
HoareFun ([ * i32; i32; i32], i64)%ctype
  (fun '((_ as d), ((_ as n), (_ as b))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b))) ”
  &&  (IntArray.full d n digits )))
  (fun '((_ as d), ((_ as n), (_ as b))) retval =>
  (“ (retval = (numeral (b) (digits))) ”
  &&  (IntArray.full d n digits )))
  F.
End numeral_value.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module numeral_value.
Definition default : Assertion :=
  func_ptr_spec ( &( "numeral_value" ) ) Specs.numeral_value.default.
End numeral_value.
End FnPtrSpec.

(*----- Function numeral_value -----*)

Definition numeral_value_safety_wit_1 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))),
  ((( &( "v" ) )) # Int64  |->_)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full d n digits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition numeral_value_safety_wit_2 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Int64  |-> 0)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full d n digits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition numeral_value_safety_wit_3 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> ((v * b ) + (Znth i digits 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition numeral_value_safety_wit_4 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> ((v * b ) + (Znth i digits 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition numeral_value_safety_wit_5 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
|--
  “ (((v * b ) + (Znth i digits 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((v * b ) + (Znth i digits 0) )) ”
) \/
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
|--
  “ (((v * b ) + (Znth i digits 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((v * b ) + (Znth i digits 0) )) ”
).

Definition numeral_value_safety_wit_5_split_goal_1 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
|--
  “ (((v * b ) + (Znth i digits 0) ) <= INT64_MAX) ”
.

Definition numeral_value_safety_wit_5_split_goal_2 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
|--
  “ ((INT64_MIN) <= ((v * b ) + (Znth i digits 0) )) ”
.

Definition numeral_value_safety_wit_6 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  (IntArray.full d n digits )
|--
  “ ((v * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (v * b )) ”
) \/
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  (IntArray.full d n digits )
|--
  “ ((v * b ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (v * b )) ”
).

Definition numeral_value_safety_wit_6_split_goal_1 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  (IntArray.full d n digits )
|--
  “ ((v * b ) <= INT64_MAX) ”
.

Definition numeral_value_safety_wit_6_split_goal_2 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "v" ) )) # Int64  |-> v)
  **  (IntArray.full d n digits )
|--
  “ ((INT64_MIN) <= (v * b )) ”
.

Definition numeral_value_entail_wit_1 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))),
  (IntArray.full d n digits )
|--
  “ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (numeral (b) (((@sublist Z) (0) (0) (digits))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((Z.pow (40) (0)) - 1 )) ”
  &&  (IntArray.full d n digits )
) \/
(
forall (digits: (@list Z)) (n: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))),
  TT && emp 
|--
  “ (0 <= ((Z.pow (40) (0)) - 1 )) ”
  &&  “ (0 = (numeral (b) (((@sublist Z) (0) (0) (digits))))) ”
  &&  emp
).

Definition numeral_value_entail_wit_1_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))),
  (0 <= ((Z.pow (40) (0)) - 1 ))
.

Definition numeral_value_entail_wit_1_split_goal_2 :=
forall (digits: (@list Z)) (n: Z) (b: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (2 <= b)) (PreH4 : (b <= 40)) (PreH5 : (n = ((@Zlength Z) (digits)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))),
  (0 = (numeral (b) (((@sublist Z) (0) (0) (digits)))))
.

Definition numeral_value_entail_wit_2 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
|--
  “ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((v * b ) + (Znth i digits 0) ) = (numeral (b) (((@sublist Z) (0) ((i + 1 )) (digits))))) ”
  &&  “ (0 <= ((v * b ) + (Znth i digits 0) )) ”
  &&  “ (((v * b ) + (Znth i digits 0) ) <= ((Z.pow (40) ((i + 1 ))) - 1 )) ”
  &&  (IntArray.full d n digits )
) \/
(
forall (digits: (@list Z)) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  TT && emp 
|--
  “ (((v * b ) + (Znth i digits 0) ) <= ((Z.pow (40) ((i + 1 ))) - 1 )) ”
  &&  “ (((v * b ) + (Znth i digits 0) ) = (numeral (b) (((@sublist Z) (0) ((i + 1 )) (digits))))) ”
  &&  emp
).

Definition numeral_value_entail_wit_2_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (((v * b ) + (Znth i digits 0) ) <= ((Z.pow (40) ((i + 1 ))) - 1 ))
.

Definition numeral_value_entail_wit_2_split_goal_2 :=
forall (digits: (@list Z)) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (((v * b ) + (Znth i digits 0) ) = (numeral (b) (((@sublist Z) (0) ((i + 1 )) (digits)))))
.

Definition numeral_value_return_wit_1 :=
(
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
|--
  “ (v = (numeral (b) (digits))) ”
  &&  (IntArray.full d n digits )
) \/
(
forall (digits: (@list Z)) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  TT && emp 
|--
  “ (v = (numeral (b) (digits))) ”
  &&  emp
).

Definition numeral_value_return_wit_1_split_goal_1 :=
forall (digits: (@list Z)) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (v = (numeral (b) (digits)))
.

Definition numeral_value_partial_solve_wit_1 :=
forall (digits: (@list Z)) (d: Z) (n: Z) (b: Z) (i: Z) (v: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (2 <= b)) (PreH5 : (b <= 40)) (PreH6 : (n = ((@Zlength Z) (digits)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (v = (numeral (b) (((@sublist Z) (0) (i) (digits)))))) (PreH11 : (0 <= v)) (PreH12 : (v <= ((Z.pow (40) (i)) - 1 ))),
  (IntArray.full d n digits )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (2 <= b) ”
  &&  “ (b <= 40) ”
  &&  “ (n = ((@Zlength Z) (digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k digits 0)) /\ ((Znth k digits 0) < b))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (v = (numeral (b) (((@sublist Z) (0) (i) (digits))))) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= ((Z.pow (40) (i)) - 1 )) ”
  &&  (((d + (i * sizeof(INT)))) # Int  |-> (Znth i digits 0))
  **  (IntArray.missing_i d i 0 n digits )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits )) (PreH15 : (n = ((@Zlength Z) (x_digits)))) (PreH16 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full y m y_digits )
  **  ((( &( "vy" ) )) # Int64  |-> retval_2)
  **  (IntArray.full x n x_digits )
  **  ((( &( "vx" ) )) # Int64  |-> retval)
  **  ((( &( "bx" ) )) # Int  |-> bx)
  **  ((( &( "basey" ) )) # Int  |-> basey)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (60 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 60) ”
.

Definition solver_safety_wit_2 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full y m y_digits )
  **  ((( &( "vy" ) )) # Int64  |-> retval_2)
  **  (IntArray.full x n x_digits )
  **  ((( &( "vx" ) )) # Int64  |-> retval)
  **  ((( &( "bx" ) )) # Int  |-> bx)
  **  ((( &( "basey" ) )) # Int  |-> basey)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition solver_safety_wit_3 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full y m y_digits )
  **  ((( &( "vy" ) )) # Int64  |-> retval_2)
  **  (IntArray.full x n x_digits )
  **  ((( &( "vx" ) )) # Int64  |-> retval)
  **  ((( &( "bx" ) )) # Int  |-> bx)
  **  ((( &( "basey" ) )) # Int  |-> basey)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (61 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 61) ”
.

Definition solver_return_wit_1 :=
(
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits )) (PreH15 : (n = ((@Zlength Z) (x_digits)))) (PreH16 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full y m y_digits )
  **  (IntArray.full x n x_digits )
|--
  “ (Spec bx basey x_digits y_digits 60 ) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )
) \/
(
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits )) (PreH15 : (n = ((@Zlength Z) (x_digits)))) (PreH16 : (m = ((@Zlength Z) (y_digits)))),
  TT && emp 
|--
  “ (Spec bx basey x_digits y_digits 60 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (numeral (basey) (y_digits)))) (PreH3 : (retval = (numeral (bx) (x_digits)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 10)) (PreH6 : (1 <= m)) (PreH7 : (m <= 10)) (PreH8 : (2 <= bx)) (PreH9 : (bx <= 40)) (PreH10 : (2 <= basey)) (PreH11 : (basey <= 40)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH14 : (Pre bx basey x_digits y_digits )) (PreH15 : (n = ((@Zlength Z) (x_digits)))) (PreH16 : (m = ((@Zlength Z) (y_digits)))),
  (Spec bx basey x_digits y_digits 60 )
.

Definition solver_return_wit_2 :=
(
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full y m y_digits )
  **  (IntArray.full x n x_digits )
|--
  “ (Spec bx basey x_digits y_digits 62 ) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )
) \/
(
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  TT && emp 
|--
  “ (Spec bx basey x_digits y_digits 62 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval > retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  (Spec bx basey x_digits y_digits 62 )
.

Definition solver_return_wit_3 :=
(
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full y m y_digits )
  **  (IntArray.full x n x_digits )
|--
  “ (Spec bx basey x_digits y_digits 61 ) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )
) \/
(
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  TT && emp 
|--
  “ (Spec bx basey x_digits y_digits 61 ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= retval_2)) (PreH2 : (retval >= retval_2)) (PreH3 : (retval_2 = (numeral (basey) (y_digits)))) (PreH4 : (retval = (numeral (bx) (x_digits)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 10)) (PreH7 : (1 <= m)) (PreH8 : (m <= 10)) (PreH9 : (2 <= bx)) (PreH10 : (bx <= 40)) (PreH11 : (2 <= basey)) (PreH12 : (basey <= 40)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH15 : (Pre bx basey x_digits y_digits )) (PreH16 : (n = ((@Zlength Z) (x_digits)))) (PreH17 : (m = ((@Zlength Z) (y_digits)))),
  (Spec bx basey x_digits y_digits 61 )
.

Definition solver_partial_solve_wit_1 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 10)) (PreH3 : (1 <= m)) (PreH4 : (m <= 10)) (PreH5 : (2 <= bx)) (PreH6 : (bx <= 40)) (PreH7 : (2 <= basey)) (PreH8 : (basey <= 40)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH11 : (Pre bx basey x_digits y_digits )) (PreH12 : (n = ((@Zlength Z) (x_digits)))) (PreH13 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )
|--
  “ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (2 <= bx) ”
  &&  “ (bx <= 40) ”
  &&  “ (n = ((@Zlength Z) (x_digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k x_digits 0)) /\ ((Znth k x_digits 0) < bx))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10) ”
  &&  “ (2 <= bx) ”
  &&  “ (bx <= 40) ”
  &&  “ (2 <= basey) ”
  &&  “ (basey <= 40) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey))) ”
  &&  “ (Pre bx basey x_digits y_digits ) ”
  &&  “ (n = ((@Zlength Z) (x_digits))) ”
  &&  “ (m = ((@Zlength Z) (y_digits))) ”
  &&  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )
.

Definition solver_partial_solve_wit_2 :=
forall (x_digits: (@list Z)) (y_digits: (@list Z)) (bx: Z) (basey: Z) (x: Z) (n: Z) (y: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (numeral (bx) (x_digits)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 10)) (PreH4 : (1 <= m)) (PreH5 : (m <= 10)) (PreH6 : (2 <= bx)) (PreH7 : (bx <= 40)) (PreH8 : (2 <= basey)) (PreH9 : (basey <= 40)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey)))) (PreH12 : (Pre bx basey x_digits y_digits )) (PreH13 : (n = ((@Zlength Z) (x_digits)))) (PreH14 : (m = ((@Zlength Z) (y_digits)))),
  (IntArray.full x n x_digits )
  **  (IntArray.full y m y_digits )
|--
  “ (1 <= m) ”
  &&  “ (m <= 10) ”
  &&  “ (2 <= basey) ”
  &&  “ (basey <= 40) ”
  &&  “ (m = ((@Zlength Z) (y_digits))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= (Znth k y_digits 0)) /\ ((Znth k y_digits 0) < basey))) ”
  &&  “ (retval = (numeral (bx) (x_digits))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 10) ”
  &&  “ (2 <= bx) ”
  &&  “ (bx <= 40) ”
  &&  “ (2 <= basey) ”
  &&  “ (basey <= 40) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_digits 0)) /\ ((Znth i x_digits 0) < bx))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_digits 0)) /\ ((Znth i y_digits 0) < basey))) ”
  &&  “ (Pre bx basey x_digits y_digits ) ”
  &&  “ (n = ((@Zlength Z) (x_digits))) ”
  &&  “ (m = ((@Zlength Z) (y_digits))) ”
  &&  (IntArray.full y m y_digits )
  **  (IntArray.full x n x_digits )
.

Module Type VC_Correct.


Axiom proof_of_numeral_value_safety_wit_1 : numeral_value_safety_wit_1.
Axiom proof_of_numeral_value_safety_wit_2 : numeral_value_safety_wit_2.
Axiom proof_of_numeral_value_safety_wit_3 : numeral_value_safety_wit_3.
Axiom proof_of_numeral_value_safety_wit_4 : numeral_value_safety_wit_4.
Axiom proof_of_numeral_value_safety_wit_5 : numeral_value_safety_wit_5.
Axiom proof_of_numeral_value_safety_wit_6 : numeral_value_safety_wit_6.
Axiom proof_of_numeral_value_entail_wit_1 : numeral_value_entail_wit_1.
Axiom proof_of_numeral_value_entail_wit_2 : numeral_value_entail_wit_2.
Axiom proof_of_numeral_value_return_wit_1 : numeral_value_return_wit_1.
Axiom proof_of_numeral_value_partial_solve_wit_1 : numeral_value_partial_solve_wit_1.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
