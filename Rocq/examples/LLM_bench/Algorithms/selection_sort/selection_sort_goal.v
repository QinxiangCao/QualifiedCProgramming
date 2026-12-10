From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort.optimized_selection_sort_lib.
Local Open Scope sac.

Module Specs.
Module sortArray.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full nums numsSize l1 )))
  F.
End sortArray.
End Specs.

Module FnPtrSpec.
Module sortArray.
Definition default : Assertion :=
  func_ptr_spec ( &( "sortArray" ) ) Specs.sortArray.default.
End sortArray.
End FnPtrSpec.

(*----- Function sortArray -----*)

Definition sortArray_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sortArray_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize a )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sortArray_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) >= (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) >= (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH11 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize a )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sortArray_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH11 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  EX (a: (@list Z))  (i: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize a )
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < 0)) /\ (0 <= q)) /\ (q < numsSize)) -> ((Znth p l 0) <= (Znth q l 0))) ”
  &&  “ (increasing ((@sublist Z) (0) (0) (l)) ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition sortArray_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < 0)) /\ (0 <= q)) /\ (q < numsSize)) -> ((Znth p l 0) <= (Znth q l 0)))
.

Definition sortArray_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  (increasing ((@sublist Z) (0) (0) (l)) )
.

Definition sortArray_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  (Permutation l l )
.

Definition sortArray_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  ((( &( "j" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full nums numsSize a )
|--
  EX (a_2: (@list Z))  (i_2: Z)  (j: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < numsSize) ”
  &&  “ ((i_2 + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < numsSize)) -> ((Znth p a_2 0) <= (Znth q a_2 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i_2) (j) (a_2)) (Znth i_2 a_2 0) ) ”
  &&  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full nums numsSize a_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (i < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  TT && emp 
|--
  “ (selection_minimum ((@sublist Z) (i) ((i + 1 )) (a)) (Znth i a 0) ) ”
  &&  emp
).

Definition sortArray_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (i < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  (selection_minimum ((@sublist Z) (i) ((i + 1 )) (a)) (Znth i a 0) )
.

Definition sortArray_entail_wit_3_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (a_2: (@list Z))  (i_2: Z)  (j_2: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < numsSize) ”
  &&  “ ((i_2 + 1 ) <= j_2) ”
  &&  “ (j_2 <= numsSize) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < numsSize)) -> ((Znth p a_2 0) <= (Znth q a_2 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i_2) (j_2) (a_2)) (Znth i_2 a_2 0) ) ”
  &&  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full nums numsSize a_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) = numsSize)) (PreH2 : ((Znth j a 0) < (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  TT && emp 
|--
  “ (selection_minimum ((@sublist Z) (i) ((j + 1 )) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) (Znth i ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) 0) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) 0) <= (Znth q ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) 0))) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) ) ”
  &&  emp
).

Definition sortArray_entail_wit_3_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) = numsSize)) (PreH2 : ((Znth j a 0) < (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (selection_minimum ((@sublist Z) (i) ((j + 1 )) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) (Znth i ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) 0) )
.

Definition sortArray_entail_wit_3_1_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) = numsSize)) (PreH2 : ((Znth j a 0) < (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) 0) <= (Znth q ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) 0)))
.

Definition sortArray_entail_wit_3_1_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) = numsSize)) (PreH2 : ((Znth j a 0) < (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (increasing ((@sublist Z) (0) (i) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) )
.

Definition sortArray_entail_wit_3_1_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))))) = numsSize)) (PreH2 : ((Znth j a 0) < (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (Permutation l ((@replace_Znth Z) (j) ((Znth i a 0)) (((@replace_Znth Z) (i) ((Znth j a 0)) (a)))) )
.

Definition sortArray_entail_wit_3_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) >= (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (a_2: (@list Z))  (i_2: Z)  (j_2: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < numsSize) ”
  &&  “ ((i_2 + 1 ) <= j_2) ”
  &&  “ (j_2 <= numsSize) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < numsSize)) -> ((Znth p a_2 0) <= (Znth q a_2 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i_2) (j_2) (a_2)) (Znth i_2 a_2 0) ) ”
  &&  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full nums numsSize a_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : ((Znth j a 0) >= (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  TT && emp 
|--
  “ (selection_minimum ((@sublist Z) (i) ((j + 1 )) (a)) (Znth i a 0) ) ”
  &&  emp
).

Definition sortArray_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : ((Znth j a 0) >= (Znth i a 0))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1 ) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a )) (PreH11 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH13 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (selection_minimum ((@sublist Z) (i) ((j + 1 )) (a)) (Znth i a 0) )
.

Definition sortArray_entail_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH11 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.full nums numsSize a )
|--
  EX (a_2: (@list Z))  (i_2: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= numsSize) ”
  &&  “ (Permutation l a_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (a_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < numsSize)) -> ((Znth p a_2 0) <= (Znth q a_2 0))) ”
  &&  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full nums numsSize a_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (j >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (i + 1 ))) /\ ((i + 1 ) <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (a)) ) ”
  &&  emp
).

Definition sortArray_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (j >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (i + 1 ))) /\ ((i + 1 ) <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))
.

Definition sortArray_entail_wit_4_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (j >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (increasing ((@sublist Z) (0) ((i + 1 )) (a)) )
.

Definition sortArray_return_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a )) (PreH7 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH8 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  (IntArray.full nums numsSize a )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full nums numsSize l1 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (i >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  TT && emp 
|--
  “ (increasing a ) ”
  &&  emp
).

Definition sortArray_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (a)) = numsSize)) (PreH2 : (i >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a )) (PreH8 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))),
  (increasing a )
.

Definition sortArray_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH11 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
|--
  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j a 0))
  **  (IntArray.missing_i nums j 0 numsSize a )
.

Definition sortArray_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a )) (PreH9 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH11 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
|--
  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i a 0))
  **  (IntArray.missing_i nums i 0 numsSize a )
.

Definition sortArray_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
|--
  “ ((Znth j a 0) < (Znth i a 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i a 0))
  **  (IntArray.missing_i nums i 0 numsSize a )
.

Definition sortArray_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
|--
  “ ((Znth j a 0) < (Znth i a 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j a 0))
  **  (IntArray.missing_i nums j 0 numsSize a )
.

Definition sortArray_partial_solve_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize a )
|--
  “ ((Znth j a 0) < (Znth i a 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums i 0 numsSize a )
.

Definition sortArray_partial_solve_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (a: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j a 0) < (Znth i a 0))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1 ) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a )) (PreH10 : (increasing ((@sublist Z) (0) (i) (a)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0)))) (PreH12 : (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (i) ((Znth j a 0)) (a)) )
|--
  “ ((Znth j a 0) < (Znth i a 0)) ”
  &&  “ (j < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= numsSize) ”
  &&  “ (Permutation l a ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (a)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < numsSize)) -> ((Znth p a 0) <= (Znth q a 0))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (a)) (Znth i a 0) ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums j 0 numsSize ((@replace_Znth Z) (i) ((Znth j a 0)) (a)) )
.

Module Type VC_Correct.


Axiom proof_of_sortArray_safety_wit_1 : sortArray_safety_wit_1.
Axiom proof_of_sortArray_safety_wit_2 : sortArray_safety_wit_2.
Axiom proof_of_sortArray_safety_wit_3 : sortArray_safety_wit_3.
Axiom proof_of_sortArray_safety_wit_4 : sortArray_safety_wit_4.
Axiom proof_of_sortArray_safety_wit_5 : sortArray_safety_wit_5.
Axiom proof_of_sortArray_safety_wit_6 : sortArray_safety_wit_6.
Axiom proof_of_sortArray_safety_wit_7 : sortArray_safety_wit_7.
Axiom proof_of_sortArray_safety_wit_8 : sortArray_safety_wit_8.
Axiom proof_of_sortArray_safety_wit_9 : sortArray_safety_wit_9.
Axiom proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1.
Axiom proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2.
Axiom proof_of_sortArray_entail_wit_3_1 : sortArray_entail_wit_3_1.
Axiom proof_of_sortArray_entail_wit_3_2 : sortArray_entail_wit_3_2.
Axiom proof_of_sortArray_entail_wit_4 : sortArray_entail_wit_4.
Axiom proof_of_sortArray_return_wit_1 : sortArray_return_wit_1.
Axiom proof_of_sortArray_partial_solve_wit_1 : sortArray_partial_solve_wit_1.
Axiom proof_of_sortArray_partial_solve_wit_2 : sortArray_partial_solve_wit_2.
Axiom proof_of_sortArray_partial_solve_wit_3 : sortArray_partial_solve_wit_3.
Axiom proof_of_sortArray_partial_solve_wit_4 : sortArray_partial_solve_wit_4.
Axiom proof_of_sortArray_partial_solve_wit_5 : sortArray_partial_solve_wit_5.
Axiom proof_of_sortArray_partial_solve_wit_6 : sortArray_partial_solve_wit_6.

End VC_Correct.
