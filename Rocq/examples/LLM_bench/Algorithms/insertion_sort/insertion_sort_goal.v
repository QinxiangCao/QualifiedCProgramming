From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_lib.
Local Open Scope sac.

Module Specs.
Module sortArray.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as nums), ((_ as numsSize), (_ as returnSize))) =>
  (“ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |->_)))
  (fun '((_ as nums), ((_ as numsSize), (_ as returnSize))) retval =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full retval numsSize l1 )
  **  ((returnSize) # Int  |-> numsSize)))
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
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full nums numsSize l3 )
  **  ((( &( "key" ) )) # Int  |-> (Znth i l3 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition sortArray_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full nums numsSize l3 )
  **  ((( &( "key" ) )) # Int  |-> (Znth i l3 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH4 : (numsSize = ((@Zlength Z) (l)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (Permutation l1 l0 )) (PreH9 : (increasing l0 )) (PreH10 : (l0 = ((@app Z) (l2) (l3)))) (PreH11 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH12 : (0 <= (j + 1 ))) (PreH13 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH14 : ((j + 1 ) <= i)) (PreH15 : ((j + 1 ) < numsSize)) (PreH16 : (strict_lowerbound key l3 )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sortArray_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) ((Znth j l5 0)) (l5)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sortArray_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) ((Znth j l5 0)) (l5)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) (key) (l5)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sortArray_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) (key) (l5)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) (key) (l5)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sortArray_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) (key) (l5)) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (l0: (@list Z))  (l3: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (l3 = ((@app Z) (l0) (l2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (1 = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (((@Zlength Z) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)),
  TT && emp 
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (l0: (@list Z)) ,
  “ (l = ((@app Z) (l0) (l2))) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (((@Zlength Z) (l)) = ((@Zlength Z) (l))) ”
  &&  “ (1 = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= 1) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  emp
).

Definition sortArray_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  (IntArray.full nums numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l0_2: (@list Z))  (l3_2: (@list Z))  (l4: (@list Z))  (l5: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1_2) (((@cons Z) ((Znth i l3 0)) (l4))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1_2))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1_2 l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  “ (l0_2 = ((@app Z) (l2_2) (l3_2))) ”
  &&  “ (l5 = ((@app Z) (((@app Z) (l2_2) (((@cons Z) (((@Znth Z) (((i - 1 ) + 1 )) (l0_2) ((Znth i l3 0)))) (l3_2))))) (l4))) ”
  &&  “ (0 <= ((i - 1 ) + 1 )) ”
  &&  “ (((i - 1 ) + 1 ) = ((@Zlength Z) (l2_2))) ”
  &&  “ (((i - 1 ) + 1 ) <= i) ”
  &&  “ (((i - 1 ) + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound (Znth i l3 0) l3_2 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  TT && emp 
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z))  (l4: (@list Z)) ,
  “ (((@app Z) (l0) (l2)) = ((@app Z) (((@app Z) (l2_2) (((@cons Z) (((@Znth Z) (((((@Zlength Z) (l1)) - 1 ) + 1 )) (((@app Z) (l2_2) (l3_2))) ((Znth ((@Zlength Z) (l1)) ((@app Z) (l0) (l2)) 0)))) (l3_2))))) (l4))) ”
  &&  “ (((@app Z) (l1) (l2)) = ((@app Z) (l1) (((@cons Z) ((Znth ((@Zlength Z) (l1)) ((@app Z) (l0) (l2)) 0)) (l4))))) ”
  &&  “ (Permutation l1 ((@app Z) (l2_2) (l3_2)) ) ”
  &&  “ (increasing ((@app Z) (l2_2) (l3_2)) ) ”
  &&  “ (0 <= ((((@Zlength Z) (l1)) - 1 ) + 1 )) ”
  &&  “ (((((@Zlength Z) (l1)) - 1 ) + 1 ) = ((@Zlength Z) (l2_2))) ”
  &&  “ (((((@Zlength Z) (l1)) - 1 ) + 1 ) <= ((@Zlength Z) (l1))) ”
  &&  “ (((((@Zlength Z) (l1)) - 1 ) + 1 ) < ((@Zlength Z) (l))) ”
  &&  “ (strict_lowerbound (Znth ((@Zlength Z) (l1)) ((@app Z) (l0) (l2)) 0) l3_2 ) ”
  &&  emp
).

Definition sortArray_entail_wit_3 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) ((Znth j l5 0)) (l5)) )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l0_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (l5_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1_2) (((@cons Z) (key) (l4_2))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1_2))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1_2 l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  “ (l0_2 = ((@app Z) (l2_2) (l3_2))) ”
  &&  “ (l5_2 = ((@app Z) (((@app Z) (l2_2) (((@cons Z) (((@Znth Z) (((j - 1 ) + 1 )) (l0_2) (key))) (l3_2))))) (l4_2))) ”
  &&  “ (0 <= ((j - 1 ) + 1 )) ”
  &&  “ (((j - 1 ) + 1 ) = ((@Zlength Z) (l2_2))) ”
  &&  “ (((j - 1 ) + 1 ) <= i) ”
  &&  “ (((j - 1 ) + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound key l3_2 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  TT && emp 
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ (((@replace_Znth Z) ((j + 1 )) ((Znth j ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)) 0)) (((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) = ((@app Z) (((@app Z) (l2_2) (((@cons Z) (((@Znth Z) (((j - 1 ) + 1 )) (((@app Z) (l2_2) (l3_2))) (key))) (l3_2))))) (l4))) ”
  &&  “ (((@Zlength Z) (l1)) = ((@Zlength Z) (l1))) ”
  &&  “ (Permutation l1 ((@app Z) (l2_2) (l3_2)) ) ”
  &&  “ (increasing ((@app Z) (l2_2) (l3_2)) ) ”
  &&  “ (0 <= ((j - 1 ) + 1 )) ”
  &&  “ (((j - 1 ) + 1 ) = ((@Zlength Z) (l2_2))) ”
  &&  “ (((j - 1 ) + 1 ) <= ((@Zlength Z) (l1))) ”
  &&  “ (((j - 1 ) + 1 ) < ((@Zlength Z) (l))) ”
  &&  “ (strict_lowerbound key l3_2 ) ”
  &&  emp
).

Definition sortArray_entail_wit_4_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) (key) (l5)) )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l0_2: (@list Z))  (l3_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (l3_2 = ((@app Z) (l0_2) (l2_2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (Permutation l1_2 l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  TT && emp 
|--
  EX (l0_2: (@list Z)) ,
  “ (((@replace_Znth Z) ((j + 1 )) (key) (((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) = ((@app Z) (l0_2) (((@cons Z) (key) (l4))))) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) <= ((@Zlength Z) (l))) ”
  &&  “ (Permutation l1 l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  emp
).

Definition sortArray_entail_wit_4_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) (key) (l5)) )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l0_2: (@list Z))  (l3_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (l3_2 = ((@app Z) (l0_2) (l2_2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (Permutation l1_2 l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  TT && emp 
|--
  EX (l0_2: (@list Z)) ,
  “ (((@replace_Znth Z) ((j + 1 )) (key) (((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) = ((@app Z) (l0_2) (((@cons Z) (key) (l4))))) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) <= ((@Zlength Z) (l))) ”
  &&  “ (Permutation l1 l0_2 ) ”
  &&  “ (increasing l0_2 ) ”
  &&  emp
).

Definition sortArray_return_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  EX (l1_2: (@list Z)) ,
  “ (Permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full nums numsSize l1_2 )
  **  ((returnSize) # Int  |-> numsSize)
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  TT && emp 
|--
  “ (increasing l3 ) ”
  &&  “ (Permutation l l3 ) ”
  &&  emp
).

Definition sortArray_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  (increasing l3 )
.

Definition sortArray_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  (Permutation l l3 )
.

Definition sortArray_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (l3 = ((@app Z) (l0) (l2)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ (i < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (l3 = ((@app Z) (l0) (l2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l3 0))
  **  (IntArray.missing_i nums i 0 numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5 )
|--
  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (((@cons Z) (key) (l4))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  “ (l0 = ((@app Z) (l2) (l3))) ”
  &&  “ (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l2))) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ ((j + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound key l3 ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j l5 0))
  **  (IntArray.missing_i nums j 0 numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l5 0) > key) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (((@cons Z) (key) (l4))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  “ (l0 = ((@app Z) (l2) (l3))) ”
  &&  “ (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l2))) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ ((j + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound key l3 ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j l5 0))
  **  (IntArray.missing_i nums j 0 numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) > key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l5 0) > key) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (((@cons Z) (key) (l4))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  “ (l0 = ((@app Z) (l2) (l3))) ”
  &&  “ (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l2))) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ ((j + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound key l3 ) ”
  &&  (((nums + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums (j + 1 ) 0 numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0 )) (PreH10 : (increasing l0 )) (PreH11 : (l0 = ((@app Z) (l2) (l3)))) (PreH12 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH13 : (0 <= (j + 1 ))) (PreH14 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH15 : ((j + 1 ) <= i)) (PreH16 : ((j + 1 ) < numsSize)) (PreH17 : (strict_lowerbound key l3 )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l5 )
|--
  “ (j < 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (((@cons Z) (key) (l4))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  “ (l0 = ((@app Z) (l2) (l3))) ”
  &&  “ (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l2))) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ ((j + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound key l3 ) ”
  &&  (((nums + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums (j + 1 ) 0 numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l0: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (l5: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l5 0) <= key)) (PreH2 : (j >= 0)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = ((@app Z) (l1) (((@cons Z) (key) (l4)))))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0 )) (PreH11 : (increasing l0 )) (PreH12 : (l0 = ((@app Z) (l2) (l3)))) (PreH13 : (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4)))) (PreH14 : (0 <= (j + 1 ))) (PreH15 : ((j + 1 ) = ((@Zlength Z) (l2)))) (PreH16 : ((j + 1 ) <= i)) (PreH17 : ((j + 1 ) < numsSize)) (PreH18 : (strict_lowerbound key l3 )),
  (IntArray.full nums numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l5 0) <= key) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l = ((@app Z) (l1) (((@cons Z) (key) (l4))))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (Permutation l1 l0 ) ”
  &&  “ (increasing l0 ) ”
  &&  “ (l0 = ((@app Z) (l2) (l3))) ”
  &&  “ (l5 = ((@app Z) (((@app Z) (l2) (((@cons Z) (((@Znth Z) ((j + 1 )) (l0) (key))) (l3))))) (l4))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l2))) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ ((j + 1 ) < numsSize) ”
  &&  “ (strict_lowerbound key l3 ) ”
  &&  (((nums + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums (j + 1 ) 0 numsSize l5 )
  **  ((returnSize) # Int  |-> numsSize)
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
Axiom proof_of_sortArray_safety_wit_10 : sortArray_safety_wit_10.
Axiom proof_of_sortArray_safety_wit_11 : sortArray_safety_wit_11.
Axiom proof_of_sortArray_safety_wit_12 : sortArray_safety_wit_12.
Axiom proof_of_sortArray_safety_wit_13 : sortArray_safety_wit_13.
Axiom proof_of_sortArray_safety_wit_14 : sortArray_safety_wit_14.
Axiom proof_of_sortArray_safety_wit_15 : sortArray_safety_wit_15.
Axiom proof_of_sortArray_safety_wit_16 : sortArray_safety_wit_16.
Axiom proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1.
Axiom proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2.
Axiom proof_of_sortArray_entail_wit_3 : sortArray_entail_wit_3.
Axiom proof_of_sortArray_entail_wit_4_1 : sortArray_entail_wit_4_1.
Axiom proof_of_sortArray_entail_wit_4_2 : sortArray_entail_wit_4_2.
Axiom proof_of_sortArray_return_wit_1 : sortArray_return_wit_1.
Axiom proof_of_sortArray_partial_solve_wit_1 : sortArray_partial_solve_wit_1.
Axiom proof_of_sortArray_partial_solve_wit_2 : sortArray_partial_solve_wit_2.
Axiom proof_of_sortArray_partial_solve_wit_3 : sortArray_partial_solve_wit_3.
Axiom proof_of_sortArray_partial_solve_wit_4 : sortArray_partial_solve_wit_4.
Axiom proof_of_sortArray_partial_solve_wit_5 : sortArray_partial_solve_wit_5.
Axiom proof_of_sortArray_partial_solve_wit_6 : sortArray_partial_solve_wit_6.

End VC_Correct.
