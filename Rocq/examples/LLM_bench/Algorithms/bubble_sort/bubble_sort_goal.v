From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_lib.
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
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z)  (PreH1 : (numsSize > 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sortArray_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((@app Z) (l1) (l2)))) (PreH4 : (numsSize = ((@Zlength Z) (l)))) (PreH5 : (i = ((@Zlength Z) (l2)))) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (1 <= ((@Zlength Z) (l1)))) (PreH9 : (Permutation l l3 )) (PreH10 : (increasing l2 )) (PreH11 : (prefix_suffix_sorted l1 l2 )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ ((numsSize - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (numsSize - 1 )) ”
.

Definition sortArray_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((@app Z) (l1) (l2)))) (PreH4 : (numsSize = ((@Zlength Z) (l)))) (PreH5 : (i = ((@Zlength Z) (l2)))) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (1 <= ((@Zlength Z) (l1)))) (PreH9 : (Permutation l l3 )) (PreH10 : (increasing l2 )) (PreH11 : (prefix_suffix_sorted l1 l2 )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < (numsSize - 1 ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (l1) (l2)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l2)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Z) (l1)))) (PreH10 : (Permutation l l3 )) (PreH11 : (increasing l2 )) (PreH12 : (prefix_suffix_sorted l1 l2 )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sortArray_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH4 : (numsSize = ((@Zlength Z) (l)))) (PreH5 : (i = ((@Zlength Z) (l4)))) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (i < (numsSize - 1 ))) (PreH9 : (j = ((@Zlength Z) (l1)))) (PreH10 : (0 <= j)) (PreH11 : ((j + 1 ) <= (numsSize - i ))) (PreH12 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH13 : (Permutation l l3 )) (PreH14 : (increasing l4 )) (PreH15 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH16 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ ((numsSize - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (numsSize - i )) ”
.

Definition sortArray_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH4 : (numsSize = ((@Zlength Z) (l)))) (PreH5 : (i = ((@Zlength Z) (l4)))) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (i < (numsSize - 1 ))) (PreH9 : (j = ((@Zlength Z) (l1)))) (PreH10 : (0 <= j)) (PreH11 : ((j + 1 ) <= (numsSize - i ))) (PreH12 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH13 : (Permutation l l3 )) (PreH14 : (increasing l4 )) (PreH15 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH16 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH4 : (numsSize = ((@Zlength Z) (l)))) (PreH5 : (i = ((@Zlength Z) (l4)))) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (i < (numsSize - 1 ))) (PreH9 : (j = ((@Zlength Z) (l1)))) (PreH10 : (0 <= j)) (PreH11 : ((j + 1 ) <= (numsSize - i ))) (PreH12 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH13 : (Permutation l l3 )) (PreH14 : (increasing l4 )) (PreH15 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH16 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) < (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) < (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j l3 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j l3 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j l3 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)) )
  **  ((( &( "tmp" ) )) # Int  |-> (Znth j l3 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) ((Znth j l3 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)))) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) ((Znth j l3 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)))) )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_17 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sortArray_safety_wit_18 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_safety_wit_19 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sortArray_safety_wit_20 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "returnSize" ) )) # Ptr  |-> returnSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sortArray_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z)  (PreH1 : (numsSize > 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1: (@list Z))  (l2: (@list Z))  (l3: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (l1) (l2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (0 = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < numsSize) ”
  &&  “ (1 <= ((@Zlength Z) (l1))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l2 ) ”
  &&  “ (prefix_suffix_sorted l1 l2 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (numsSize > 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  TT && emp 
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (((@Zlength Z) (l)) = ((@Zlength Z) (l))) ”
  &&  “ (0 = ((@Zlength Z) (l2))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < ((@Zlength Z) (l))) ”
  &&  “ (1 <= ((@Zlength Z) (l1))) ”
  &&  “ (Permutation l ((@app Z) (l1) (l2)) ) ”
  &&  “ (increasing l2 ) ”
  &&  “ (prefix_suffix_sorted l1 l2 ) ”
  &&  emp
).

Definition sortArray_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < (numsSize - 1 ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (l1) (l2)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l2)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Z) (l1)))) (PreH10 : (Permutation l l3 )) (PreH11 : (increasing l2 )) (PreH12 : (prefix_suffix_sorted l1 l2 )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4: (@list Z))  (key: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3_2 = ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key) (l2_2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (0 = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1_2) (((@cons Z) (key) (l2_2))))))) ”
  &&  “ (Permutation l l3_2 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1_2) (((@cons Z) (key) (l2_2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1_2 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i < (numsSize - 1 ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (l1) (l2)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l2)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Z) (l1)))) (PreH10 : (Permutation l l3 )) (PreH11 : (increasing l2 )) (PreH12 : (prefix_suffix_sorted l1 l2 )),
  TT && emp 
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (key: Z) ,
  “ (((@app Z) (l1) (l2)) = ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key) (l2_2))))) (l2))) ”
  &&  “ (0 = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 1 ) <= (((@Zlength Z) (l)) - ((@Zlength Z) (l2)) )) ”
  &&  “ ((((@Zlength Z) (l)) - ((@Zlength Z) (l2)) ) = ((@Zlength Z) (((@app Z) (l1_2) (((@cons Z) (key) (l2_2))))))) ”
  &&  “ (Permutation l ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key) (l2_2))))) (l2)) ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1_2) (((@cons Z) (key) (l2_2)))) l2 ) ”
  &&  “ (prefix_suffix_sorted l1_2 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  emp
).

Definition sortArray_entail_wit_3_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) ((j + 1 )) ((Znth j l3 0)) (((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)))) )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (key_2: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3_2 = ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))) (l4_2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4_2))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ (((j + 1 ) + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))))) ”
  &&  “ (Permutation l l3_2 ) ”
  &&  “ (increasing l4_2 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2)))) l4_2 ) ”
  &&  “ (prefix_suffix_sorted l1_2 ((@cons Z) (key_2) ((@nil Z))) ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  TT && emp 
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (key_2: Z) ,
  “ (((@replace_Znth Z) ((((@Zlength Z) (l1)) + 1 )) ((Znth ((@Zlength Z) (l1)) ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)) 0)) (((@replace_Znth Z) (((@Zlength Z) (l1))) ((Znth (((@Zlength Z) (l1)) + 1 ) ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)) 0)) (((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))))) = ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))) (l4))) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ (((((@Zlength Z) (l1)) + 1 ) + 1 ) <= (((@Zlength Z) (l)) - ((@Zlength Z) (l4)) )) ”
  &&  “ ((((@Zlength Z) (l)) - ((@Zlength Z) (l4)) ) = ((@Zlength Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))))) ”
  &&  “ (Permutation l ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))) (l4)) ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1_2 ((@cons Z) (key_2) ((@nil Z))) ) ”
  &&  emp
).

Definition sortArray_entail_wit_3_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z))  (key_2: Z) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3_2 = ((@app Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))) (l4_2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4_2))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ (((j + 1 ) + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2))))))) ”
  &&  “ (Permutation l l3_2 ) ”
  &&  “ (increasing l4_2 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1_2) (((@cons Z) (key_2) (l2_2)))) l4_2 ) ”
  &&  “ (prefix_suffix_sorted l1_2 ((@cons Z) (key_2) ((@nil Z))) ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  TT && emp 
|--
  “ (((@Zlength Z) (l4)) = ((@Zlength Z) (l4))) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ (((((@Zlength Z) (l1)) + 1 ) + 1 ) <= (((@Zlength Z) (l)) - ((@Zlength Z) (l4)) )) ”
  &&  “ ((((@Zlength Z) (l)) - ((@Zlength Z) (l4)) ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)) ) ”
  &&  emp
).

Definition sortArray_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (((@Zlength Z) (l4)) = ((@Zlength Z) (l4)))
.

Definition sortArray_entail_wit_3_2_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1)))
.

Definition sortArray_entail_wit_3_2_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (0 <= (((@Zlength Z) (l1)) + 1 ))
.

Definition sortArray_entail_wit_3_2_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (((((@Zlength Z) (l1)) + 1 ) + 1 ) <= (((@Zlength Z) (l)) - ((@Zlength Z) (l4)) ))
.

Definition sortArray_entail_wit_3_2_split_goal_5 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((((@Zlength Z) (l)) - ((@Zlength Z) (l4)) ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))
.

Definition sortArray_entail_wit_3_2_split_goal_6 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) <= (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (Permutation l ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)) )
.

Definition sortArray_entail_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3_2 = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l2_2))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < numsSize) ”
  &&  “ (1 <= ((@Zlength Z) (l1_2))) ”
  &&  “ (Permutation l l3_2 ) ”
  &&  “ (increasing l2_2 ) ”
  &&  “ (prefix_suffix_sorted l1_2 l2_2 ) ”
  &&  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3_2 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  TT && emp 
|--
  “ ((((@Zlength Z) (l4)) + 1 ) = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= (((@Zlength Z) (l4)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l4)) + 1 ) < ((@Zlength Z) (l))) ”
  &&  “ (1 <= ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)) ) ”
  &&  emp
).

Definition sortArray_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((((@Zlength Z) (l4)) + 1 ) = ((@Zlength Z) (l4)))
.

Definition sortArray_entail_wit_4_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (0 <= (((@Zlength Z) (l4)) + 1 ))
.

Definition sortArray_entail_wit_4_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((((@Zlength Z) (l4)) + 1 ) < ((@Zlength Z) (l)))
.

Definition sortArray_entail_wit_4_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (1 <= ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))
.

Definition sortArray_entail_wit_4_split_goal_5 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) >= (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (Permutation l ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)) )
.

Definition sortArray_return_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= (numsSize - 1 ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (l1) (l2)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l2)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Z) (l1)))) (PreH10 : (Permutation l l3 )) (PreH11 : (increasing l2 )) (PreH12 : (prefix_suffix_sorted l1 l2 )),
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
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= (numsSize - 1 ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (l1) (l2)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l2)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Z) (l1)))) (PreH10 : (Permutation l l3 )) (PreH11 : (increasing l2 )) (PreH12 : (prefix_suffix_sorted l1 l2 )),
  TT && emp 
|--
  “ (increasing l3 ) ”
  &&  emp
).

Definition sortArray_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (i: Z)  (PreH1 : (i >= (numsSize - 1 ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (l1) (l2)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l2)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Z) (l1)))) (PreH10 : (Permutation l l3 )) (PreH11 : (increasing l2 )) (PreH12 : (prefix_suffix_sorted l1 l2 )),
  (increasing l3 )
.

Definition sortArray_return_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z)  (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |-> numsSize)
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full nums numsSize l1 )
  **  ((returnSize) # Int  |-> numsSize)
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  TT && emp 
|--
  “ (increasing l ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition sortArray_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  (increasing l )
.

Definition sortArray_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Z) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)),
  (Permutation l l )
.

Definition sortArray_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) < (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  ((returnSize) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l3 )
|--
  “ ((j + 1 ) < (numsSize - i )) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (j = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= j) ”
  &&  “ ((j + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j l3 0))
  **  (IntArray.missing_i nums j 0 numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((j + 1 ) < (numsSize - i ))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH5 : (numsSize = ((@Zlength Z) (l)))) (PreH6 : (i = ((@Zlength Z) (l4)))) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1 ))) (PreH10 : (j = ((@Zlength Z) (l1)))) (PreH11 : (0 <= j)) (PreH12 : ((j + 1 ) <= (numsSize - i ))) (PreH13 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH14 : (Permutation l l3 )) (PreH15 : (increasing l4 )) (PreH16 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH17 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((j + 1 ) < (numsSize - i )) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (j = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= j) ”
  &&  “ ((j + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  (((nums + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) l3 0))
  **  (IntArray.missing_i nums (j + 1 ) 0 numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l3 0) > (Znth (j + 1 ) l3 0)) ”
  &&  “ ((j + 1 ) < (numsSize - i )) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (j = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= j) ”
  &&  “ ((j + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j l3 0))
  **  (IntArray.missing_i nums j 0 numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l3 0) > (Znth (j + 1 ) l3 0)) ”
  &&  “ ((j + 1 ) < (numsSize - i )) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (j = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= j) ”
  &&  “ ((j + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  (((nums + ((j + 1 ) * sizeof(INT)))) # Int  |-> (Znth (j + 1 ) l3 0))
  **  (IntArray.missing_i nums (j + 1 ) 0 numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l3 0) > (Znth (j + 1 ) l3 0)) ”
  &&  “ ((j + 1 ) < (numsSize - i )) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (j = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= j) ”
  &&  “ ((j + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums j 0 numsSize l3 )
  **  ((returnSize) # Int  |-> numsSize)
.

Definition sortArray_partial_solve_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (returnSize: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (key: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l3 0) > (Znth (j + 1 ) l3 0))) (PreH2 : ((j + 1 ) < (numsSize - i ))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4)))) (PreH6 : (numsSize = ((@Zlength Z) (l)))) (PreH7 : (i = ((@Zlength Z) (l4)))) (PreH8 : (0 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1 ))) (PreH11 : (j = ((@Zlength Z) (l1)))) (PreH12 : (0 <= j)) (PreH13 : ((j + 1 ) <= (numsSize - i ))) (PreH14 : ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2)))))))) (PreH15 : (Permutation l l3 )) (PreH16 : (increasing l4 )) (PreH17 : (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 )) (PreH18 : (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) )),
  (IntArray.full nums numsSize ((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)) )
  **  ((returnSize) # Int  |-> numsSize)
|--
  “ ((Znth j l3 0) > (Znth (j + 1 ) l3 0)) ”
  &&  “ ((j + 1 ) < (numsSize - i )) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (l3 = ((@app Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))) (l4))) ”
  &&  “ (numsSize = ((@Zlength Z) (l))) ”
  &&  “ (i = ((@Zlength Z) (l4))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (i < (numsSize - 1 )) ”
  &&  “ (j = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= j) ”
  &&  “ ((j + 1 ) <= (numsSize - i )) ”
  &&  “ ((numsSize - i ) = ((@Zlength Z) (((@app Z) (l1) (((@cons Z) (key) (l2))))))) ”
  &&  “ (Permutation l l3 ) ”
  &&  “ (increasing l4 ) ”
  &&  “ (prefix_suffix_sorted ((@app Z) (l1) (((@cons Z) (key) (l2)))) l4 ) ”
  &&  “ (prefix_suffix_sorted l1 ((@cons Z) (key) ((@nil Z))) ) ”
  &&  (((nums + ((j + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i nums (j + 1 ) 0 numsSize ((@replace_Znth Z) (j) ((Znth (j + 1 ) l3 0)) (l3)) )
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
Axiom proof_of_sortArray_safety_wit_17 : sortArray_safety_wit_17.
Axiom proof_of_sortArray_safety_wit_18 : sortArray_safety_wit_18.
Axiom proof_of_sortArray_safety_wit_19 : sortArray_safety_wit_19.
Axiom proof_of_sortArray_safety_wit_20 : sortArray_safety_wit_20.
Axiom proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1.
Axiom proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2.
Axiom proof_of_sortArray_entail_wit_3_1 : sortArray_entail_wit_3_1.
Axiom proof_of_sortArray_entail_wit_3_2 : sortArray_entail_wit_3_2.
Axiom proof_of_sortArray_entail_wit_4 : sortArray_entail_wit_4.
Axiom proof_of_sortArray_return_wit_1 : sortArray_return_wit_1.
Axiom proof_of_sortArray_return_wit_2 : sortArray_return_wit_2.
Axiom proof_of_sortArray_partial_solve_wit_1 : sortArray_partial_solve_wit_1.
Axiom proof_of_sortArray_partial_solve_wit_2 : sortArray_partial_solve_wit_2.
Axiom proof_of_sortArray_partial_solve_wit_3 : sortArray_partial_solve_wit_3.
Axiom proof_of_sortArray_partial_solve_wit_4 : sortArray_partial_solve_wit_4.
Axiom proof_of_sortArray_partial_solve_wit_5 : sortArray_partial_solve_wit_5.
Axiom proof_of_sortArray_partial_solve_wit_6 : sortArray_partial_solve_wit_6.

End VC_Correct.
