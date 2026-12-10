From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_lib.
Local Open Scope sac.

Module Specs.
Module max_sub_array.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) retval =>
  (“ (MaxSubarraySumPrefix l n retval ) ”
  &&  (IntArray.full arr n l )))
  F.
End max_sub_array.
Module max.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (max_Z (a) (b))) ”
  &&  emp))
  F.
End max.
End Specs.

Module FnPtrSpec.
Module max_sub_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_sub_array" ) ) Specs.max_sub_array.default.
End max_sub_array.
Module max.
Definition default : Assertion :=
  func_ptr_spec ( &( "max" ) ) Specs.max.default.
End max.
End FnPtrSpec.

(*----- Function max -----*)

Definition max_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  TT && emp 
|--
  “ (a = (max_Z (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  TT && emp 
|--
  “ (a = (max_Z (a) (b))) ”
  &&  emp
).

Definition max_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  (a = (max_Z (a) (b)))
.

Definition max_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  TT && emp 
|--
  “ (b = (max_Z (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  TT && emp 
|--
  “ (b = (max_Z (a) (b))) ”
  &&  emp
).

Definition max_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  (b = (max_Z (a) (b)))
.

(*----- Function max_sub_array -----*)

Definition max_sub_array_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_sub_array_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ False ”
.

Definition max_sub_array_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "cur" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_sub_array_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "res" ) )) # Int  |->_)
  **  (IntArray.full arr n l )
  **  ((( &( "cur" ) )) # Int  |-> (Znth 0 l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_sub_array_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full arr n l )
  **  ((( &( "res" ) )) # Int  |-> (Znth 0 l 0))
  **  ((( &( "cur" ) )) # Int  |-> (Znth 0 l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_sub_array_safety_wit_6 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((cur + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((cur + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur + (Znth i l 0) )) ”
).

Definition max_sub_array_safety_wit_6_split_goal_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((cur + (Znth i l 0) ) <= INT_MAX) ”
.

Definition max_sub_array_safety_wit_6_split_goal_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> cur)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((INT_MIN) <= (cur + (Znth i l 0) )) ”
.

Definition max_sub_array_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> retval)
  **  ((( &( "res" ) )) # Int  |-> retval_2)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition max_sub_array_safety_wit_8 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Int  |-> retval)
  **  ((( &( "res" ) )) # Int  |-> retval_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_sub_array_entail_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ ((-10000) <= (Znth 0 l 0)) ”
  &&  “ ((Znth 0 l 0) <= 1000000000) ”
  &&  “ ((-10000) <= (Znth 0 l 0)) ”
  &&  “ ((Znth 0 l 0) <= 1000000000) ”
  &&  “ (MaxSuffixSumPrefix l 1 (Znth 0 l 0) ) ”
  &&  “ (MaxSubarraySumPrefix l 1 (Znth 0 l 0) ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MaxSubarraySumPrefix l 1 (Znth 0 l 0) ) ”
  &&  “ (MaxSuffixSumPrefix l 1 (Znth 0 l 0) ) ”
  &&  “ ((Znth 0 l 0) <= 1000000000) ”
  &&  “ ((-10000) <= (Znth 0 l 0)) ”
  &&  “ ((Znth 0 l 0) <= 1000000000) ”
  &&  “ ((-10000) <= (Znth 0 l 0)) ”
  &&  emp
).

Definition max_sub_array_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (MaxSubarraySumPrefix l 1 (Znth 0 l 0) )
.

Definition max_sub_array_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (MaxSuffixSumPrefix l 1 (Znth 0 l 0) )
.

Definition max_sub_array_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth 0 l 0) <= 1000000000)
.

Definition max_sub_array_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((-10000) <= (Znth 0 l 0))
.

Definition max_sub_array_entail_wit_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((Znth 0 l 0) <= 1000000000)
.

Definition max_sub_array_entail_wit_1_split_goal_6 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  ((-10000) <= (Znth 0 l 0))
.

Definition max_sub_array_entail_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((-10000) <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  “ ((-10000) <= retval_2) ”
  &&  “ (retval_2 <= 1000000000) ”
  &&  “ (MaxSuffixSumPrefix l (i + 1 ) retval ) ”
  &&  “ (MaxSubarraySumPrefix l (i + 1 ) retval_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MaxSubarraySumPrefix l (i + 1 ) retval_2 ) ”
  &&  “ (MaxSuffixSumPrefix l (i + 1 ) retval ) ”
  &&  “ (retval_2 <= 1000000000) ”
  &&  “ ((-10000) <= retval_2) ”
  &&  “ (retval <= 1000000000) ”
  &&  “ ((-10000) <= retval) ”
  &&  emp
).

Definition max_sub_array_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (MaxSubarraySumPrefix l (i + 1 ) retval_2 )
.

Definition max_sub_array_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (MaxSuffixSumPrefix l (i + 1 ) retval )
.

Definition max_sub_array_entail_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (retval_2 <= 1000000000)
.

Definition max_sub_array_entail_wit_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((-10000) <= retval_2)
.

Definition max_sub_array_entail_wit_2_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (retval <= 1000000000)
.

Definition max_sub_array_entail_wit_2_split_goal_6 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Z) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur )) (PreH14 : (MaxSubarraySumPrefix l i res )) (PreH15 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  ((-10000) <= retval)
.

Definition max_sub_array_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (MaxSubarraySumPrefix l n res ) ”
  &&  (IntArray.full arr n l )
) \/
(
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MaxSubarraySumPrefix l n res ) ”
  &&  emp
).

Definition max_sub_array_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (MaxSubarraySumPrefix l n res )
.

Definition max_sub_array_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((arr + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i arr 0 0 n l )
.

Definition max_sub_array_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (n <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((arr + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i arr 0 0 n l )
.

Definition max_sub_array_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((-10000) <= cur) ”
  &&  “ (cur <= 1000000000) ”
  &&  “ ((-10000) <= res) ”
  &&  “ (res <= 1000000000) ”
  &&  “ (MaxSuffixSumPrefix l i cur ) ”
  &&  “ (MaxSubarraySumPrefix l i res ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i arr i 0 n l )
.

Definition max_sub_array_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((-10000) <= cur) ”
  &&  “ (cur <= 1000000000) ”
  &&  “ ((-10000) <= res) ”
  &&  “ (res <= 1000000000) ”
  &&  “ (MaxSuffixSumPrefix l i cur ) ”
  &&  “ (MaxSubarraySumPrefix l i res ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i arr i 0 n l )
.

Definition max_sub_array_partial_solve_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Z) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur )) (PreH12 : (MaxSubarraySumPrefix l i res )) (PreH13 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((-10000) <= cur) ”
  &&  “ (cur <= 1000000000) ”
  &&  “ ((-10000) <= res) ”
  &&  “ (res <= 1000000000) ”
  &&  “ (MaxSuffixSumPrefix l i cur ) ”
  &&  “ (MaxSubarraySumPrefix l i res ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full arr n l )
.

Definition max_sub_array_partial_solve_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (i: Z) (cur: Z) (res: Z) (retval: Z)  (PreH1 : (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) ))))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((-10000) <= cur)) (PreH9 : (cur <= 1000000000)) (PreH10 : ((-10000) <= res)) (PreH11 : (res <= 1000000000)) (PreH12 : (MaxSuffixSumPrefix l i cur )) (PreH13 : (MaxSubarraySumPrefix l i res )) (PreH14 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH15 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full arr n l )
|--
  “ (retval = (max_Z ((Znth i l 0)) ((cur + (Znth i l 0) )))) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((-10000) <= cur) ”
  &&  “ (cur <= 1000000000) ”
  &&  “ ((-10000) <= res) ”
  &&  “ (res <= 1000000000) ”
  &&  “ (MaxSuffixSumPrefix l i cur ) ”
  &&  “ (MaxSubarraySumPrefix l i res ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full arr n l )
.

Module Type VC_Correct.


Axiom proof_of_max_return_wit_1 : max_return_wit_1.
Axiom proof_of_max_return_wit_2 : max_return_wit_2.
Axiom proof_of_max_sub_array_safety_wit_1 : max_sub_array_safety_wit_1.
Axiom proof_of_max_sub_array_safety_wit_2 : max_sub_array_safety_wit_2.
Axiom proof_of_max_sub_array_safety_wit_3 : max_sub_array_safety_wit_3.
Axiom proof_of_max_sub_array_safety_wit_4 : max_sub_array_safety_wit_4.
Axiom proof_of_max_sub_array_safety_wit_5 : max_sub_array_safety_wit_5.
Axiom proof_of_max_sub_array_safety_wit_6 : max_sub_array_safety_wit_6.
Axiom proof_of_max_sub_array_safety_wit_7 : max_sub_array_safety_wit_7.
Axiom proof_of_max_sub_array_safety_wit_8 : max_sub_array_safety_wit_8.
Axiom proof_of_max_sub_array_entail_wit_1 : max_sub_array_entail_wit_1.
Axiom proof_of_max_sub_array_entail_wit_2 : max_sub_array_entail_wit_2.
Axiom proof_of_max_sub_array_return_wit_1 : max_sub_array_return_wit_1.
Axiom proof_of_max_sub_array_partial_solve_wit_1 : max_sub_array_partial_solve_wit_1.
Axiom proof_of_max_sub_array_partial_solve_wit_2 : max_sub_array_partial_solve_wit_2.
Axiom proof_of_max_sub_array_partial_solve_wit_3 : max_sub_array_partial_solve_wit_3.
Axiom proof_of_max_sub_array_partial_solve_wit_4 : max_sub_array_partial_solve_wit_4.
Axiom proof_of_max_sub_array_partial_solve_wit_5 : max_sub_array_partial_solve_wit_5.
Axiom proof_of_max_sub_array_partial_solve_wit_6 : max_sub_array_partial_solve_wit_6.

End VC_Correct.
