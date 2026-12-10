From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module arr_sum_pointer.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End arr_sum_pointer.
Module arr_sum_update.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n (zeros (n)) )))
  F.
End arr_sum_update.
Module arr_sum_which_implies.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End arr_sum_which_implies.
Module arr_sum_for.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End arr_sum_for.
Module arr_sum_do_while.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End arr_sum_do_while.
Module arr_sum.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as n), (_ as a)) =>
  (“ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )))
  (fun '((_ as n), (_ as a)) retval =>
  (“ (retval = (sum (l))) ”
  &&  (IntArray.full a n l )))
  F.
End arr_sum.
End Specs.

Module FnPtrSpec.
Module arr_sum_pointer.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_pointer" ) ) Specs.arr_sum_pointer.default.
End arr_sum_pointer.
Module arr_sum_update.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_update" ) ) Specs.arr_sum_update.default.
End arr_sum_update.
Module arr_sum_which_implies.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_which_implies" ) ) Specs.arr_sum_which_implies.default.
End arr_sum_which_implies.
Module arr_sum_for.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_for" ) ) Specs.arr_sum_for.default.
End arr_sum_for.
Module arr_sum_do_while.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum_do_while" ) ) Specs.arr_sum_do_while.default.
End arr_sum_do_while.
Module arr_sum.
Definition default : Assertion :=
  func_ptr_spec ( &( "arr_sum" ) ) Specs.arr_sum.default.
End arr_sum.
End FnPtrSpec.

(*----- Function arr_sum -----*)

Definition arr_sum_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_safety_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  emp
).

Definition arr_sum_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (ret = (sum (l)))
.

Definition arr_sum_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

(*----- Function arr_sum_do_while -----*)

Definition arr_sum_do_while_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_do_while_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_do_while_safety_wit_3 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((0 + (Znth 0 l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + (Znth 0 l 0) )) ”
.

Definition arr_sum_do_while_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "ret" ) )) # Int  |-> (0 + (Znth 0 l 0) ))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition arr_sum_do_while_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "ret" ) )) # Int  |-> (0 + (Znth 0 l 0) ))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_do_while_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_do_while_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_do_while_safety_wit_8 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_do_while_safety_wit_8_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_do_while_safety_wit_8_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_do_while_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_do_while_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_do_while_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ ((0 + (Znth 0 l 0) ) = (sum (((@sublist Z) (0) ((0 + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ ((0 + (Znth 0 l 0) ) = (sum (((@sublist Z) (0) ((0 + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_do_while_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((0 + (Znth 0 l 0) ) = (sum (((@sublist Z) (0) ((0 + 1 )) (l)))))
.

Definition arr_sum_do_while_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i = n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i = n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_do_while_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i = n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (ret = (sum (l)))
.

Definition arr_sum_do_while_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (((a + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i a 0 0 n l )
.

Definition arr_sum_do_while_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (i <> n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

(*----- Function arr_sum_for -----*)

Definition arr_sum_for_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_for_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_for_safety_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_for_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_for_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_for_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_for_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_for_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  emp
).

Definition arr_sum_for_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_for_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_for_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_for_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_for_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (ret = (sum (l)))
.

Definition arr_sum_for_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

(*----- Function arr_sum_which_implies -----*)

Definition arr_sum_which_implies_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_which_implies_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_which_implies_safety_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_which_implies_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_which_implies_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_which_implies_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH7 : (0 < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_which_implies_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH7 : (0 < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_which_implies_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  emp
).

Definition arr_sum_which_implies_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_which_implies_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH7 : (0 < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH7 : (0 < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_which_implies_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (i < n)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH7 : (0 < n)) (PreH8 : (n < 100)) (PreH9 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_which_implies_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_which_implies_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (ret = (sum (l)))
.

Definition arr_sum_which_implies_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
.

Definition arr_sum_which_implies_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

Definition arr_sum_which_implies_partial_solve_wit_3 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

Definition arr_sum_which_implies_which_implies_wit_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (a: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)),
  (IntArray.full a n l )
|--
  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

Definition arr_sum_which_implies_which_implies_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (i: Z) (a: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)),
  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (a: Z)  (PreH1 : ((Znth i l 0) <= INT_MAX)) (PreH2 : ((Znth i l 0) >= INT_MIN)) (PreH3 : (0 <= i)) (PreH4 : (i < n)),
  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
|--
  (IntArray.full a n l )
).

Definition arr_sum_which_implies_which_implies_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (n: Z) (i: Z) (a: Z)  (PreH1 : ((Znth i l 0) <= INT_MAX)) (PreH2 : ((Znth i l 0) >= INT_MIN)) (PreH3 : (0 <= i)) (PreH4 : (i < n)),
  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
|--
  (IntArray.full a n l )
.

(*----- Function arr_sum_update -----*)

Definition arr_sum_update_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_update_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_update_safety_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) )) ”
).

Definition arr_sum_update_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ) <= INT_MAX) ”
.

Definition arr_sum_update_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((INT_MIN) <= (ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) )) ”
.

Definition arr_sum_update_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_update_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_update_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_update_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n ((@app Z) ((zeros (0))) (((@sublist Z) (0) (n) (l)))) )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (l = ((@app Z) ((zeros (0))) (((@sublist Z) (0) (n) (l))))) ”
  &&  emp
).

Definition arr_sum_update_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_update_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (n = ((@Zlength Z) (l)))
.

Definition arr_sum_update_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (l = ((@app Z) ((zeros (0))) (((@sublist Z) (0) (n) (l)))))
.

Definition arr_sum_update_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))))) )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ ((ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n ((@app Z) ((zeros ((i + 1 )))) (((@sublist Z) ((i + 1 )) (n) (l)))) )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ ((ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))))) = ((@app Z) ((zeros ((i + 1 )))) (((@sublist Z) ((i + 1 )) (n) (l))))) ”
  &&  emp
).

Definition arr_sum_update_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((ret + (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_update_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (((@replace_Znth Z) (i) (0) (((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))))) = ((@app Z) ((zeros ((i + 1 )))) (((@sublist Z) ((i + 1 )) (n) (l)))))
.

Definition arr_sum_update_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n (zeros (n)) )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  “ (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) = (zeros (n))) ”
  &&  emp
).

Definition arr_sum_update_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (ret = (sum (l)))
.

Definition arr_sum_update_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) = (zeros (n)))
.

Definition arr_sum_update_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) )
.

Definition arr_sum_update_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) 0))
  **  (IntArray.missing_i a i 0 n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
.

Definition arr_sum_update_partial_solve_wit_3 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (n = ((@Zlength Z) (l)))) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
|--
  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a i 0 n ((@replace_Znth Z) (i) ((Znth i l 0)) (((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))))) )
.

Definition arr_sum_update_which_implies_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (l)))),
  (IntArray.full a n ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) )
|--
  (IntArray.missing_i a i 0 n ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) )
  **  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (l)))),
  TT && emp 
|--
  “ ((Znth i l 0) = (Znth i ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) 0)) ”
  &&  emp
).

Definition arr_sum_update_which_implies_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (l)))),
  ((Znth i l 0) = (Znth i ((@app Z) ((zeros (i))) (((@sublist Z) (i) (n) (l)))) 0))
.

(*----- Function arr_sum_pointer -----*)

Definition arr_sum_pointer_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_pointer_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_pointer_safety_wit_3 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= n)) (PreH3 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH4 : (0 < n)) (PreH5 : (n < 100)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_pointer_safety_wit_4 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_pointer_safety_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_pointer_safety_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_pointer_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_pointer_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
  **  ((( &( "endp" ) )) # Ptr  |-> (a + (n * sizeof(INT))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_pointer_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  emp
).

Definition arr_sum_pointer_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_pointer_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (i <> n) ”
  &&  “ ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (i <> n) ”
  &&  emp
).

Definition arr_sum_pointer_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (i <> n)
.

Definition arr_sum_pointer_entail_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_pointer_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_pointer_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_pointer_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= n)) (PreH4 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH5 : (0 < n)) (PreH6 : (n < 100)) (PreH7 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (ret = (sum (l)))
.

Definition arr_sum_pointer_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (ret = (sum (((@sublist Z) (0) (i) (l)))))) (PreH6 : (0 < n)) (PreH7 : (n < 100)) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (i <> n) ”
  &&  “ ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
.

Module Type VC_Correct.


Axiom proof_of_arr_sum_safety_wit_1 : arr_sum_safety_wit_1.
Axiom proof_of_arr_sum_safety_wit_2 : arr_sum_safety_wit_2.
Axiom proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3.
Axiom proof_of_arr_sum_safety_wit_4 : arr_sum_safety_wit_4.
Axiom proof_of_arr_sum_safety_wit_5 : arr_sum_safety_wit_5.
Axiom proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1.
Axiom proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2.
Axiom proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1.
Axiom proof_of_arr_sum_partial_solve_wit_1 : arr_sum_partial_solve_wit_1.
Axiom proof_of_arr_sum_do_while_safety_wit_1 : arr_sum_do_while_safety_wit_1.
Axiom proof_of_arr_sum_do_while_safety_wit_2 : arr_sum_do_while_safety_wit_2.
Axiom proof_of_arr_sum_do_while_safety_wit_3 : arr_sum_do_while_safety_wit_3.
Axiom proof_of_arr_sum_do_while_safety_wit_4 : arr_sum_do_while_safety_wit_4.
Axiom proof_of_arr_sum_do_while_safety_wit_5 : arr_sum_do_while_safety_wit_5.
Axiom proof_of_arr_sum_do_while_safety_wit_6 : arr_sum_do_while_safety_wit_6.
Axiom proof_of_arr_sum_do_while_safety_wit_7 : arr_sum_do_while_safety_wit_7.
Axiom proof_of_arr_sum_do_while_safety_wit_8 : arr_sum_do_while_safety_wit_8.
Axiom proof_of_arr_sum_do_while_entail_wit_1 : arr_sum_do_while_entail_wit_1.
Axiom proof_of_arr_sum_do_while_entail_wit_2 : arr_sum_do_while_entail_wit_2.
Axiom proof_of_arr_sum_do_while_return_wit_1 : arr_sum_do_while_return_wit_1.
Axiom proof_of_arr_sum_do_while_partial_solve_wit_1 : arr_sum_do_while_partial_solve_wit_1.
Axiom proof_of_arr_sum_do_while_partial_solve_wit_2 : arr_sum_do_while_partial_solve_wit_2.
Axiom proof_of_arr_sum_for_safety_wit_1 : arr_sum_for_safety_wit_1.
Axiom proof_of_arr_sum_for_safety_wit_2 : arr_sum_for_safety_wit_2.
Axiom proof_of_arr_sum_for_safety_wit_3 : arr_sum_for_safety_wit_3.
Axiom proof_of_arr_sum_for_safety_wit_4 : arr_sum_for_safety_wit_4.
Axiom proof_of_arr_sum_for_safety_wit_5 : arr_sum_for_safety_wit_5.
Axiom proof_of_arr_sum_for_entail_wit_1 : arr_sum_for_entail_wit_1.
Axiom proof_of_arr_sum_for_entail_wit_2 : arr_sum_for_entail_wit_2.
Axiom proof_of_arr_sum_for_return_wit_1 : arr_sum_for_return_wit_1.
Axiom proof_of_arr_sum_for_partial_solve_wit_1 : arr_sum_for_partial_solve_wit_1.
Axiom proof_of_arr_sum_which_implies_safety_wit_1 : arr_sum_which_implies_safety_wit_1.
Axiom proof_of_arr_sum_which_implies_safety_wit_2 : arr_sum_which_implies_safety_wit_2.
Axiom proof_of_arr_sum_which_implies_safety_wit_3 : arr_sum_which_implies_safety_wit_3.
Axiom proof_of_arr_sum_which_implies_safety_wit_4 : arr_sum_which_implies_safety_wit_4.
Axiom proof_of_arr_sum_which_implies_safety_wit_5 : arr_sum_which_implies_safety_wit_5.
Axiom proof_of_arr_sum_which_implies_entail_wit_1 : arr_sum_which_implies_entail_wit_1.
Axiom proof_of_arr_sum_which_implies_entail_wit_2 : arr_sum_which_implies_entail_wit_2.
Axiom proof_of_arr_sum_which_implies_return_wit_1 : arr_sum_which_implies_return_wit_1.
Axiom proof_of_arr_sum_which_implies_partial_solve_wit_1 : arr_sum_which_implies_partial_solve_wit_1.
Axiom proof_of_arr_sum_which_implies_partial_solve_wit_2 : arr_sum_which_implies_partial_solve_wit_2.
Axiom proof_of_arr_sum_which_implies_partial_solve_wit_3 : arr_sum_which_implies_partial_solve_wit_3.
Axiom proof_of_arr_sum_which_implies_which_implies_wit_1 : arr_sum_which_implies_which_implies_wit_1.
Axiom proof_of_arr_sum_which_implies_which_implies_wit_2 : arr_sum_which_implies_which_implies_wit_2.
Axiom proof_of_arr_sum_update_safety_wit_1 : arr_sum_update_safety_wit_1.
Axiom proof_of_arr_sum_update_safety_wit_2 : arr_sum_update_safety_wit_2.
Axiom proof_of_arr_sum_update_safety_wit_3 : arr_sum_update_safety_wit_3.
Axiom proof_of_arr_sum_update_safety_wit_4 : arr_sum_update_safety_wit_4.
Axiom proof_of_arr_sum_update_safety_wit_5 : arr_sum_update_safety_wit_5.
Axiom proof_of_arr_sum_update_safety_wit_6 : arr_sum_update_safety_wit_6.
Axiom proof_of_arr_sum_update_entail_wit_1 : arr_sum_update_entail_wit_1.
Axiom proof_of_arr_sum_update_entail_wit_2 : arr_sum_update_entail_wit_2.
Axiom proof_of_arr_sum_update_return_wit_1 : arr_sum_update_return_wit_1.
Axiom proof_of_arr_sum_update_partial_solve_wit_1 : arr_sum_update_partial_solve_wit_1.
Axiom proof_of_arr_sum_update_partial_solve_wit_2 : arr_sum_update_partial_solve_wit_2.
Axiom proof_of_arr_sum_update_partial_solve_wit_3 : arr_sum_update_partial_solve_wit_3.
Axiom proof_of_arr_sum_update_which_implies_wit_1 : arr_sum_update_which_implies_wit_1.
Axiom proof_of_arr_sum_pointer_safety_wit_1 : arr_sum_pointer_safety_wit_1.
Axiom proof_of_arr_sum_pointer_safety_wit_2 : arr_sum_pointer_safety_wit_2.
Axiom proof_of_arr_sum_pointer_safety_wit_3 : arr_sum_pointer_safety_wit_3.
Axiom proof_of_arr_sum_pointer_safety_wit_4 : arr_sum_pointer_safety_wit_4.
Axiom proof_of_arr_sum_pointer_safety_wit_5 : arr_sum_pointer_safety_wit_5.
Axiom proof_of_arr_sum_pointer_safety_wit_6 : arr_sum_pointer_safety_wit_6.
Axiom proof_of_arr_sum_pointer_entail_wit_1 : arr_sum_pointer_entail_wit_1.
Axiom proof_of_arr_sum_pointer_entail_wit_2 : arr_sum_pointer_entail_wit_2.
Axiom proof_of_arr_sum_pointer_entail_wit_3 : arr_sum_pointer_entail_wit_3.
Axiom proof_of_arr_sum_pointer_return_wit_1 : arr_sum_pointer_return_wit_1.
Axiom proof_of_arr_sum_pointer_partial_solve_wit_1 : arr_sum_pointer_partial_solve_wit_1.

End VC_Correct.
