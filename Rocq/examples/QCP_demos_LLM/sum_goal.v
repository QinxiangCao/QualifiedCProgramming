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
  (EX (l1: (@list Z)) ,
  “ (retval = (sum (l))) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i l1 0) = 0)) ”
  &&  (IntArray.full a n l1 )))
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (ret = (sum (l)))
.

Definition arr_sum_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_do_while_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_do_while_safety_wit_8 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_do_while_safety_wit_8_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_do_while_safety_wit_8_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_do_while_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_do_while_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_do_while_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ ((0 + (Znth 0 l 0) ) = (sum (((@sublist Z) (0) ((0 + 1 )) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i = n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i = n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_do_while_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i = n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i <> n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (i <> n) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_for_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_for_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_for_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_for_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_for_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_for_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_for_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_for_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (ret = (sum (l)))
.

Definition arr_sum_for_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_which_implies_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_which_implies_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_which_implies_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_which_implies_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_which_implies_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_which_implies_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_which_implies_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_which_implies_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (ret = (sum (l)))
.

Definition arr_sum_which_implies_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a i 0 n l )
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
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l1 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l1 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l1 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l1 0) )) ”
).

Definition arr_sum_update_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l1 0) ) <= INT_MAX) ”
.

Definition arr_sum_update_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((INT_MIN) <= (ret + (Znth i l1 0) )) ”
.

Definition arr_sum_update_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l1 0) ))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_update_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n ((@replace_Znth Z) (i) (0) (l1)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l1 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_update_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n ((@replace_Znth Z) (i) (0) (l1)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l1 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_update_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  EX (l1: (@list Z)) ,
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l1 0) = 0)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  (IntArray.full a n l1 )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k l 0) = (Znth k l 0))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) = 0)) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  emp
).

Definition arr_sum_update_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_update_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k l 0) = (Znth k l 0)))
.

Definition arr_sum_update_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) = 0))
.

Definition arr_sum_update_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (n = ((@Zlength Z) (l)))
.

Definition arr_sum_update_entail_wit_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (n = ((@Zlength Z) (l)))
.

Definition arr_sum_update_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n ((@replace_Znth Z) (i) (0) (l1)) )
|--
  EX (l1_2: (@list Z)) ,
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (n = ((@Zlength Z) (l1_2))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l1_2 0) = 0)) ”
  &&  “ forall (k : Z), ((((i + 1 ) <= k) /\ (k < n)) -> ((Znth k l1_2 0) = (Znth k l 0))) ”
  &&  “ ((ret + (Znth i l1 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full a n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((ret + (Znth i l1 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  “ forall (k : Z), ((((i + 1 ) <= k) /\ (k < n)) -> ((Znth k ((@replace_Znth Z) (i) (0) (l1)) 0) = (Znth k l 0))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@replace_Znth Z) (i) (0) (l1)) 0) = 0)) ”
  &&  “ (n = ((@Zlength Z) (((@replace_Znth Z) (i) (0) (l1))))) ”
  &&  emp
).

Definition arr_sum_update_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((ret + (Znth i l1 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_update_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  forall (k : Z), ((((i + 1 ) <= k) /\ (k < n)) -> ((Znth k ((@replace_Znth Z) (i) (0) (l1)) 0) = (Znth k l 0)))
.

Definition arr_sum_update_entail_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k ((@replace_Znth Z) (i) (0) (l1)) 0) = 0))
.

Definition arr_sum_update_entail_wit_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (n = ((@Zlength Z) (((@replace_Znth Z) (i) (0) (l1)))))
.

Definition arr_sum_update_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (ret = (sum (l))) ”
  &&  “ (n = ((@Zlength Z) (l1_2))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l1_2 0) = 0)) ”
  &&  (IntArray.full a n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l1 0) = 0)) ”
  &&  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_update_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((Znth i_2 l1 0) = 0))
.

Definition arr_sum_update_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (ret = (sum (l)))
.

Definition arr_sum_update_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0)) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i a i 0 n l1 )
.

Definition arr_sum_update_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (l1: (@list Z)) (i: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0))) (PreH10 : forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0)))) (PreH11 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l1 )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k l1 0) = 0)) ”
  &&  “ forall (k : Z), (((i <= k) /\ (k < n)) -> ((Znth k l1 0) = (Znth k l 0))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a i 0 n l1 )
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
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH6 : (n = ((@Zlength Z) (l)))) (PreH7 : (endp = (a + (n * sizeof(INT))))) (PreH8 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (IntArray.full a n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition arr_sum_pointer_safety_wit_4 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
).

Definition arr_sum_pointer_safety_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i l 0) ) <= INT_MAX) ”
.

Definition arr_sum_pointer_safety_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((INT_MIN) <= (ret + (Znth i l 0) )) ”
.

Definition arr_sum_pointer_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition arr_sum_pointer_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "endp" ) )) # Ptr  |-> endp)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i l 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition arr_sum_pointer_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ ((a + (n * sizeof(INT))) = (a + (n * sizeof(INT)))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  TT && emp 
|--
  “ (0 = (sum (((@sublist Z) (0) (0) (l))))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  emp
).

Definition arr_sum_pointer_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (0 = (sum (((@sublist Z) (0) (0) (l)))))
.

Definition arr_sum_pointer_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i l 0)) /\ ((Znth i l 0) < 100)))),
  (n = ((@Zlength Z) (l)))
.

Definition arr_sum_pointer_entail_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (endp <> (a + (i * sizeof(INT)))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (endp = (a + (n * sizeof(INT)))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (endp <> (a + (i * sizeof(INT)))) ”
  &&  “ (i < n) ”
  &&  emp
).

Definition arr_sum_pointer_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (endp <> (a + (i * sizeof(INT))))
.

Definition arr_sum_pointer_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) <> 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (i < n)
.

Definition arr_sum_pointer_entail_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (endp = (a + (n * sizeof(INT)))) ”
  &&  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition arr_sum_pointer_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  ((ret + (Znth i l 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (l)))))
.

Definition arr_sum_pointer_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) = 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (ret = (sum (l))) ”
  &&  (IntArray.full a n l )
) \/
(
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) = 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  TT && emp 
|--
  “ (ret = (sum (l))) ”
  &&  emp
).

Definition arr_sum_pointer_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (((endp - (a + (i * sizeof(INT))) ) ÷ sizeof(INT) ) = 0)) (PreH2 : (0 < n)) (PreH3 : (n < 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (ret = (sum (l)))
.

Definition arr_sum_pointer_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (a: Z) (i: Z) (endp: Z) (ret: Z)  (PreH1 : (0 < n)) (PreH2 : (n < 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (endp <> (a + (i * sizeof(INT))))) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100)))) (PreH7 : (n = ((@Zlength Z) (l)))) (PreH8 : (endp = (a + (n * sizeof(INT))))) (PreH9 : (ret = (sum (((@sublist Z) (0) (i) (l)))))),
  (IntArray.full a n l )
|--
  “ (0 < n) ”
  &&  “ (n < 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (endp <> (a + (i * sizeof(INT)))) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 l 0)) /\ ((Znth i_2 l 0) < 100))) ”
  &&  “ (n = ((@Zlength Z) (l))) ”
  &&  “ (endp = (a + (n * sizeof(INT)))) ”
  &&  “ (ret = (sum (((@sublist Z) (0) (i) (l))))) ”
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
