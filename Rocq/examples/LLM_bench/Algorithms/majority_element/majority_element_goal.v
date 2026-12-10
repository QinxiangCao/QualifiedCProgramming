From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_lib.
Local Open Scope sac.

Module Specs.
Module majorityElement.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (EX (x: Z) ,
  “ (IsMajorityElement x l ) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (IsMajorityElement retval l ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End majorityElement.
End Specs.

Module FnPtrSpec.
Module majorityElement.
Definition default : Assertion :=
  func_ptr_spec ( &( "majorityElement" ) ) Specs.majorityElement.default.
End majorityElement.
End FnPtrSpec.

(*----- Function majorityElement -----*)

Definition majorityElement_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z)  (PreH1 : (IsMajorityElement x l )) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)),
  ((( &( "vote" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition majorityElement_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z)  (PreH1 : (IsMajorityElement x l )) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "vote" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition majorityElement_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z)  (PreH1 : (IsMajorityElement x l )) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "candidate" ) )) # Int  |-> 0)
  **  ((( &( "vote" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition majorityElement_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (i < numsSize)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (i = ((@Zlength Z) (l1)))) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : (0 <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l )) (PreH11 : (MajorityOnReduced x candidate vote l2 )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition majorityElement_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> (Znth i l 0))
|--
  “ ((vote + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vote + 1 )) ”
.

Definition majorityElement_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> (Znth i l 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition majorityElement_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ ((vote + (-1) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vote + (-1) )) ”
.

Definition majorityElement_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) = candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ ((vote + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vote + 1 )) ”
.

Definition majorityElement_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) = candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition majorityElement_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition majorityElement_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> vote)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition majorityElement_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> (vote + 1 ))
  **  ((( &( "candidate" ) )) # Int  |-> (Znth i l 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition majorityElement_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> (vote + 1 ))
  **  ((( &( "candidate" ) )) # Int  |-> (Znth i l 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition majorityElement_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) = candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> (vote + 1 ))
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition majorityElement_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) = candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> (vote + 1 ))
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition majorityElement_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> (vote + (-1) ))
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition majorityElement_safety_wit_17 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vote" ) )) # Int  |-> (vote + (-1) ))
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition majorityElement_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z)  (PreH1 : (IsMajorityElement x l )) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)),
  (IntArray.full nums numsSize l )
|--
  EX (x_2: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (0 = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (IsMajorityElement x_2 l ) ”
  &&  “ (MajorityOnReduced x_2 0 0 l2 ) ”
  &&  (IntArray.full nums numsSize l )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (x: Z)  (PreH1 : (IsMajorityElement x l )) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)),
  TT && emp 
|--
  EX (x_2: Z)  (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (0 = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (IsMajorityElement x_2 l ) ”
  &&  “ (MajorityOnReduced x_2 0 0 l2 ) ”
  &&  emp
).

Definition majorityElement_entail_wit_2_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  EX (x_2: Z)  (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= (vote + 1 )) ”
  &&  “ ((vote + 1 ) <= (i + 1 )) ”
  &&  “ (IsMajorityElement x_2 l ) ”
  &&  “ (MajorityOnReduced x_2 (Znth i l 0) (vote + 1 ) l2_2 ) ”
  &&  (IntArray.full nums numsSize l )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  TT && emp 
|--
  EX (x_2: Z) ,
  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) <= numsSize) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ (IsMajorityElement x_2 ((@app Z) (l1) (l2)) ) ”
  &&  “ (MajorityOnReduced x_2 (Znth ((@Zlength Z) (l1)) ((@app Z) (l1) (l2)) 0) (0 + 1 ) l2 ) ”
  &&  emp
).

Definition majorityElement_entail_wit_2_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) = candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  EX (x_2: Z)  (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= (vote + 1 )) ”
  &&  “ ((vote + 1 ) <= (i + 1 )) ”
  &&  “ (IsMajorityElement x_2 l ) ”
  &&  “ (MajorityOnReduced x_2 candidate (vote + 1 ) l2_2 ) ”
  &&  (IntArray.full nums numsSize l )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) = candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  TT && emp 
|--
  EX (x_2: Z) ,
  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) <= numsSize) ”
  &&  “ (0 <= (vote + 1 )) ”
  &&  “ ((vote + 1 ) <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ (IsMajorityElement x_2 ((@app Z) (l1) (l2)) ) ”
  &&  “ (MajorityOnReduced x_2 (Znth ((@Zlength Z) (l1)) ((@app Z) (l1) (l2)) 0) (vote + 1 ) l2 ) ”
  &&  emp
).

Definition majorityElement_entail_wit_2_3 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  EX (x_2: Z)  (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ (l = ((@app Z) (l1_2) (l2_2))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (l1_2))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= (vote + (-1) )) ”
  &&  “ ((vote + (-1) ) <= (i + 1 )) ”
  &&  “ (IsMajorityElement x_2 l ) ”
  &&  “ (MajorityOnReduced x_2 candidate (vote + (-1) ) l2_2 ) ”
  &&  (IntArray.full nums numsSize l )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : ((Znth i l 0) <> candidate)) (PreH2 : (vote <> 0)) (PreH3 : (i < numsSize)) (PreH4 : (l = ((@app Z) (l1) (l2)))) (PreH5 : (i = ((@Zlength Z) (l1)))) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : (0 <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l )) (PreH13 : (MajorityOnReduced x candidate vote l2 )),
  TT && emp 
|--
  EX (x_2: Z) ,
  “ ((((@Zlength Z) (l1)) + 1 ) = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ ((((@Zlength Z) (l1)) + 1 ) <= numsSize) ”
  &&  “ (0 <= (vote + (-1) )) ”
  &&  “ ((vote + (-1) ) <= (((@Zlength Z) (l1)) + 1 )) ”
  &&  “ (IsMajorityElement x_2 ((@app Z) (l1) (l2)) ) ”
  &&  “ (MajorityOnReduced x_2 candidate (vote + (-1) ) l2 ) ”
  &&  emp
).

Definition majorityElement_return_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (i = ((@Zlength Z) (l1)))) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : (0 <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l )) (PreH11 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  “ (IsMajorityElement candidate l ) ”
  &&  (IntArray.full nums numsSize l )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (i = ((@Zlength Z) (l1)))) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : (0 <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l )) (PreH11 : (MajorityOnReduced x candidate vote l2 )),
  TT && emp 
|--
  “ (IsMajorityElement candidate l ) ”
  &&  emp
).

Definition majorityElement_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (l = ((@app Z) (l1) (l2)))) (PreH3 : (i = ((@Zlength Z) (l1)))) (PreH4 : (0 <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : (0 <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l )) (PreH11 : (MajorityOnReduced x candidate vote l2 )),
  (IsMajorityElement candidate l )
.

Definition majorityElement_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  “ (vote = 0) ”
  &&  “ (i < numsSize) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= vote) ”
  &&  “ (vote <= i) ”
  &&  “ (IsMajorityElement x l ) ”
  &&  “ (MajorityOnReduced x candidate vote l2 ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
.

Definition majorityElement_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote = 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  “ (vote = 0) ”
  &&  “ (i < numsSize) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= vote) ”
  &&  “ (vote <= i) ”
  &&  “ (IsMajorityElement x l ) ”
  &&  “ (MajorityOnReduced x candidate vote l2 ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
.

Definition majorityElement_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (i: Z) (vote: Z) (candidate: Z)  (PreH1 : (vote <> 0)) (PreH2 : (i < numsSize)) (PreH3 : (l = ((@app Z) (l1) (l2)))) (PreH4 : (i = ((@Zlength Z) (l1)))) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : (0 <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l )) (PreH12 : (MajorityOnReduced x candidate vote l2 )),
  (IntArray.full nums numsSize l )
|--
  “ (vote <> 0) ”
  &&  “ (i < numsSize) ”
  &&  “ (l = ((@app Z) (l1) (l2))) ”
  &&  “ (i = ((@Zlength Z) (l1))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (0 <= vote) ”
  &&  “ (vote <= i) ”
  &&  “ (IsMajorityElement x l ) ”
  &&  “ (MajorityOnReduced x candidate vote l2 ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
.

Module Type VC_Correct.


Axiom proof_of_majorityElement_safety_wit_1 : majorityElement_safety_wit_1.
Axiom proof_of_majorityElement_safety_wit_2 : majorityElement_safety_wit_2.
Axiom proof_of_majorityElement_safety_wit_3 : majorityElement_safety_wit_3.
Axiom proof_of_majorityElement_safety_wit_4 : majorityElement_safety_wit_4.
Axiom proof_of_majorityElement_safety_wit_5 : majorityElement_safety_wit_5.
Axiom proof_of_majorityElement_safety_wit_6 : majorityElement_safety_wit_6.
Axiom proof_of_majorityElement_safety_wit_7 : majorityElement_safety_wit_7.
Axiom proof_of_majorityElement_safety_wit_8 : majorityElement_safety_wit_8.
Axiom proof_of_majorityElement_safety_wit_9 : majorityElement_safety_wit_9.
Axiom proof_of_majorityElement_safety_wit_10 : majorityElement_safety_wit_10.
Axiom proof_of_majorityElement_safety_wit_11 : majorityElement_safety_wit_11.
Axiom proof_of_majorityElement_safety_wit_12 : majorityElement_safety_wit_12.
Axiom proof_of_majorityElement_safety_wit_13 : majorityElement_safety_wit_13.
Axiom proof_of_majorityElement_safety_wit_14 : majorityElement_safety_wit_14.
Axiom proof_of_majorityElement_safety_wit_15 : majorityElement_safety_wit_15.
Axiom proof_of_majorityElement_safety_wit_16 : majorityElement_safety_wit_16.
Axiom proof_of_majorityElement_safety_wit_17 : majorityElement_safety_wit_17.
Axiom proof_of_majorityElement_entail_wit_1 : majorityElement_entail_wit_1.
Axiom proof_of_majorityElement_entail_wit_2_1 : majorityElement_entail_wit_2_1.
Axiom proof_of_majorityElement_entail_wit_2_2 : majorityElement_entail_wit_2_2.
Axiom proof_of_majorityElement_entail_wit_2_3 : majorityElement_entail_wit_2_3.
Axiom proof_of_majorityElement_return_wit_1 : majorityElement_return_wit_1.
Axiom proof_of_majorityElement_partial_solve_wit_1 : majorityElement_partial_solve_wit_1.
Axiom proof_of_majorityElement_partial_solve_wit_2 : majorityElement_partial_solve_wit_2.
Axiom proof_of_majorityElement_partial_solve_wit_3 : majorityElement_partial_solve_wit_3.

End VC_Correct.
