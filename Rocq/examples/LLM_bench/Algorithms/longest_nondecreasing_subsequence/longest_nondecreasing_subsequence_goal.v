From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib.
Local Open Scope sac.

Module Specs.
Module lengthOfLNDS.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (LNDSLength l retval ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End lengthOfLNDS.
End Specs.

Module FnPtrSpec.
Module lengthOfLNDS.
Definition default : Assertion :=
  func_ptr_spec ( &( "lengthOfLNDS" ) ) Specs.lengthOfLNDS.default.
End lengthOfLNDS.
End FnPtrSpec.

(*----- Function lengthOfLNDS -----*)

Definition lengthOfLNDS_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)),
  ((( &( "fill" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "tails" ) ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLNDS_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 fill initialized )
  **  (IntArray.undef_seg ( &( "tails" ) ) fill 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLNDS_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (IntArray.seg ( &( "tails" ) ) 0 (fill + 1 ) ((@app Z) (initialized) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) (fill + 1 ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (IntArray.full nums numsSize l )
|--
  “ ((fill + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (fill + 1 )) ”
.

Definition lengthOfLNDS_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (IntArray.seg ( &( "tails" ) ) 0 (fill + 1 ) ((@app Z) (initialized) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) (fill + 1 ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "fill" ) )) # Int  |-> fill)
  **  (IntArray.full nums numsSize l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lengthOfLNDS_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 fill initialized )
  **  (IntArray.undef_seg ( &( "tails" ) ) fill 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLNDS_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 fill initialized )
  **  (IntArray.undef_seg ( &( "tails" ) ) fill 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLNDS_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.full nums numsSize l )
  **  ((( &( "x" ) )) # Int  |-> (Znth i l 0))
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLNDS_safety_wit_8 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
) \/
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
).

Definition lengthOfLNDS_safety_wit_8_split_goal_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((left + ((right - left ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition lengthOfLNDS_safety_wit_8_split_goal_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((INT_MIN) <= (left + ((right - left ) ÷ 2 ) )) ”
.

Definition lengthOfLNDS_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (((right - left ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition lengthOfLNDS_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((right - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - left )) ”
.

Definition lengthOfLNDS_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition lengthOfLNDS_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) <= x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((mid + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mid + 1 )) ”
.

Definition lengthOfLNDS_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) <= x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lengthOfLNDS_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize ((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition lengthOfLNDS_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize ((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lengthOfLNDS_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= len)) (PreH8 : (len <= (i + 1 ))) (PreH9 : (x = (Znth i l 0))) (PreH10 : (0 <= left)) (PreH11 : (left <= len)) (PreH12 : (right = left)) (PreH13 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH14 : (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDSOptimalLength l (i + 1 ) len )) (PreH16 : (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lengthOfLNDS_safety_wit_17 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= len)) (PreH8 : (len <= (i + 1 ))) (PreH9 : (x = (Znth i l 0))) (PreH10 : (0 <= left)) (PreH11 : (left <= len)) (PreH12 : (right = left)) (PreH13 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH14 : (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDSOptimalLength l (i + 1 ) len )) (PreH16 : (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lengthOfLNDS_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)),
  (IntArray.undef_full ( &( "tails" ) ) 100000 )
  **  (IntArray.full nums numsSize l )
|--
  EX (initialized: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (((@Zlength Z) (initialized)) = 0) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 0 initialized )
  **  (IntArray.undef_seg ( &( "tails" ) ) 0 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)),
  TT && emp 
|--
  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition lengthOfLNDS_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (IntArray.seg ( &( "tails" ) ) 0 (fill + 1 ) ((@app Z) (initialized) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) (fill + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
|--
  EX (initialized_2: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= (fill + 1 )) ”
  &&  “ ((fill + 1 ) <= numsSize) ”
  &&  “ (((@Zlength Z) (initialized_2)) = (fill + 1 )) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 (fill + 1 ) initialized_2 )
  **  (IntArray.undef_seg ( &( "tails" ) ) (fill + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  TT && emp 
|--
  “ (((@Zlength Z) (((@app Z) (initialized) (((@cons Z) (0) ((@nil Z))))))) = (fill + 1 )) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (((@Zlength Z) (((@app Z) (initialized) (((@cons Z) (0) ((@nil Z))))))) = (fill + 1 ))
.

Definition lengthOfLNDS_entail_wit_3 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 fill initialized )
  **  (IntArray.undef_seg ( &( "tails" ) ) fill 100000 )
|--
  EX (tails_cur: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur)) = numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (0) (tails_cur)) 0 ) ”
  &&  “ (LNDTailsRealizability l 0 ((@sublist Z) (0) (0) (tails_cur)) 0 ) ”
  &&  “ (LNDSOptimalLength l 0 0 ) ”
  &&  “ (LNDTailsMinimality l 0 ((@sublist Z) (0) (0) (tails_cur)) 0 ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  TT && emp 
|--
  “ (LNDTailsMinimality l 0 ((@sublist Z) (0) (0) (initialized)) 0 ) ”
  &&  “ (LNDSOptimalLength l 0 0 ) ”
  &&  “ (LNDTailsRealizability l 0 ((@sublist Z) (0) (0) (initialized)) 0 ) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (0) (initialized)) 0 ) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (LNDTailsMinimality l 0 ((@sublist Z) (0) (0) (initialized)) 0 )
.

Definition lengthOfLNDS_entail_wit_3_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (LNDSOptimalLength l 0 0 )
.

Definition lengthOfLNDS_entail_wit_3_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (LNDTailsRealizability l 0 ((@sublist Z) (0) (0) (initialized)) 0 )
.

Definition lengthOfLNDS_entail_wit_3_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (LNDTailsRepresentation ((@sublist Z) (0) (0) (initialized)) 0 )
.

Definition lengthOfLNDS_entail_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur_2: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur_2)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ ((Znth i l 0) = (Znth i l 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= len) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur_2)) len (Znth i l 0) 0 len ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur_2 )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len (Znth i l 0) 0 len ) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len (Znth i l 0) 0 len )
.

Definition lengthOfLNDS_entail_wit_5 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur_2: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur_2)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= len) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  “ ((left + ((right - left ) ÷ 2 ) ) < right) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur_2)) len x left right ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur_2 )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  TT && emp 
|--
  “ ((left + ((right - left ) ÷ 2 ) ) < right) ”
  &&  “ (left <= (left + ((right - left ) ÷ 2 ) )) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_5_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  ((left + ((right - left ) ÷ 2 ) ) < right)
.

Definition lengthOfLNDS_entail_wit_5_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (left <= (left + ((right - left ) ÷ 2 ) ))
.

Definition lengthOfLNDS_entail_wit_6_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) <= x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur_2: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur_2)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= (mid + 1 )) ”
  &&  “ ((mid + 1 ) <= right) ”
  &&  “ (right <= len) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur_2)) len x (mid + 1 ) right ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur_2 )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) <= x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x (mid + 1 ) right ) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_6_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) <= x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x (mid + 1 ) right )
.

Definition lengthOfLNDS_entail_wit_6_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) > x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur_2: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur_2)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= mid) ”
  &&  “ (mid <= len) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur_2)) len x left mid ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur_2 )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) > x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left mid ) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_6_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : ((Znth mid tails_cur 0) > x)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (LNDSOptimalLength l i len )) (PreH19 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH20 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left mid )
.

Definition lengthOfLNDS_entail_wit_7 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full ( &( "tails" ) ) numsSize ((@replace_Znth Z) (left) (x) (tails_cur)) )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_old: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_old)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= len) ”
  &&  “ (right = left) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize ((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Z) (0) (len) (l)) len x left left ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (l)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (l)) len ) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (l)) len ) ”
  &&  “ (((@replace_Znth Z) (left) (x) (tails_cur)) = ((@app Z) (((@sublist Z) (0) (left) (l))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (l))))))) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_7_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (UpperBoundPartition ((@sublist Z) (0) (len) (l)) len x left left )
.

Definition lengthOfLNDS_entail_wit_7_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (LNDTailsMinimality l i ((@sublist Z) (0) (len) (l)) len )
.

Definition lengthOfLNDS_entail_wit_7_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (LNDTailsRealizability l i ((@sublist Z) (0) (len) (l)) len )
.

Definition lengthOfLNDS_entail_wit_7_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (LNDTailsRepresentation ((@sublist Z) (0) (len) (l)) len )
.

Definition lengthOfLNDS_entail_wit_7_split_goal_5 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (((@replace_Znth Z) (left) (x) (tails_cur)) = ((@app Z) (((@sublist Z) (0) (left) (l))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (l)))))))
.

Definition lengthOfLNDS_entail_wit_8_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize ((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (len + 1 )) ”
  &&  “ ((len + 1 ) <= (i + 1 )) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (len + 1 )) ”
  &&  “ (right = left) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) ((len + 1 )) (tails_cur)) (len + 1 ) ) ”
  &&  “ (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) ((len + 1 )) (tails_cur)) (len + 1 ) ) ”
  &&  “ (LNDSOptimalLength l (i + 1 ) (len + 1 ) ) ”
  &&  “ (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) ((len + 1 )) (tails_cur)) (len + 1 ) ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  TT && emp 
|--
  “ (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) ((len + 1 )) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) (len + 1 ) ) ”
  &&  “ (LNDSOptimalLength l (i + 1 ) (len + 1 ) ) ”
  &&  “ (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) ((len + 1 )) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) (len + 1 ) ) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) ((len + 1 )) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) (len + 1 ) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) = numsSize) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_8_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) ((len + 1 )) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) (len + 1 ) )
.

Definition lengthOfLNDS_entail_wit_8_1_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDSOptimalLength l (i + 1 ) (len + 1 ) )
.

Definition lengthOfLNDS_entail_wit_8_1_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) ((len + 1 )) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) (len + 1 ) )
.

Definition lengthOfLNDS_entail_wit_8_1_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDTailsRepresentation ((@sublist Z) (0) ((len + 1 )) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) (len + 1 ) )
.

Definition lengthOfLNDS_entail_wit_8_1_split_goal_5 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left = len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (((@Zlength Z) (((@app Z) (((@sublist Z) (0) (len) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((len + 1 )) (numsSize) (tails_old)))))))) = numsSize)
.

Definition lengthOfLNDS_entail_wit_8_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize ((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))) )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= (i + 1 )) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= len) ”
  &&  “ (right = left) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDSOptimalLength l (i + 1 ) len ) ”
  &&  “ (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  TT && emp 
|--
  “ (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) len ) ”
  &&  “ (LNDSOptimalLength l (i + 1 ) len ) ”
  &&  “ (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) len ) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) len ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) = numsSize) ”
  &&  emp
).

Definition lengthOfLNDS_entail_wit_8_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) len )
.

Definition lengthOfLNDS_entail_wit_8_2_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDSOptimalLength l (i + 1 ) len )
.

Definition lengthOfLNDS_entail_wit_8_2_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) len )
.

Definition lengthOfLNDS_entail_wit_8_2_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (LNDTailsRepresentation ((@sublist Z) (0) (len) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) len )
.

Definition lengthOfLNDS_entail_wit_8_2_split_goal_5 :=
forall (l: (@list Z)) (numsSize: Z) (tails_old: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left <> len)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_old)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_old)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_old)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_old)) len x left left )),
  (((@Zlength Z) (((@app Z) (((@sublist Z) (0) (left) (tails_old))) (((@cons Z) (x) (((@sublist Z) ((left + 1 )) (numsSize) (tails_old)))))))) = numsSize)
.

Definition lengthOfLNDS_entail_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= len)) (PreH8 : (len <= (i + 1 ))) (PreH9 : (x = (Znth i l 0))) (PreH10 : (0 <= left)) (PreH11 : (left <= len)) (PreH12 : (right = left)) (PreH13 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH14 : (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDSOptimalLength l (i + 1 ) len )) (PreH16 : (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  EX (tails_cur_2: (@list Z)) ,
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur_2)) = numsSize) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= (i + 1 )) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDTailsRealizability l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  “ (LNDSOptimalLength l (i + 1 ) len ) ”
  &&  “ (LNDTailsMinimality l (i + 1 ) ((@sublist Z) (0) (len) (tails_cur_2)) len ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur_2 )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
.

Definition lengthOfLNDS_entail_wit_10 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (LNDSLength l len ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.undef_full ( &( "tails" ) ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (LNDSLength l len ) ”
  &&  (IntArray.undef_full ( &( "tails" ) ) 100000 )
).

Definition lengthOfLNDS_entail_wit_10_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (LNDSLength l len ) ”
.

Definition lengthOfLNDS_entail_wit_10_split_goal_spatial :=
forall (l: (@list Z)) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  (IntArray.undef_full ( &( "tails" ) ) 100000 )
.

Definition lengthOfLNDS_return_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (len: Z)  (PreH1 : (LNDSLength l len )),
  (IntArray.full nums numsSize l )
|--
  “ (LNDSLength l len ) ”
  &&  (IntArray.full nums numsSize l )
.

Definition lengthOfLNDS_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (initialized: (@list Z)) (fill: Z)  (PreH1 : (fill < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Z) (initialized)) = fill)),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 fill initialized )
  **  (IntArray.undef_seg ( &( "tails" ) ) fill 100000 )
|--
  “ (fill < numsSize) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= fill) ”
  &&  “ (fill <= numsSize) ”
  &&  “ (((@Zlength Z) (initialized)) = fill) ”
  &&  (((( &( "tails" ) ) + (fill * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "tails" ) ) (fill + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "tails" ) ) 0 fill initialized )
.

Definition lengthOfLNDS_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z)  (PreH1 : (i < numsSize)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH11 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH12 : (LNDSOptimalLength l i len )) (PreH13 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (i < numsSize) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
.

Definition lengthOfLNDS_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z) (mid: Z)  (PreH1 : (0 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= len)) (PreH8 : (len <= i)) (PreH9 : (x = (Znth i l 0))) (PreH10 : (0 <= left)) (PreH11 : (left < right)) (PreH12 : (right <= len)) (PreH13 : (left <= mid)) (PreH14 : (mid < right)) (PreH15 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH17 : (LNDSOptimalLength l i len )) (PreH18 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH19 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right <= len) ”
  &&  “ (left <= mid) ”
  &&  “ (mid < right) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right ) ”
  &&  (((( &( "tails" ) ) + (mid * sizeof(INT)))) # Int  |-> (Znth mid tails_cur 0))
  **  (IntArray.missing_i ( &( "tails" ) ) mid 0 numsSize tails_cur )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
.

Definition lengthOfLNDS_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (tails_cur: (@list Z)) (i: Z) (len: Z) (x: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (((@Zlength Z) (tails_cur)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l 0))) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH15 : (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH16 : (LNDSOptimalLength l i len )) (PreH17 : (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len )) (PreH18 : (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right )),
  (IntArray.full nums numsSize l )
  **  (IntArray.full ( &( "tails" ) ) numsSize tails_cur )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
|--
  “ (left >= right) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (((@Zlength Z) (tails_cur)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= i) ”
  &&  “ (x = (Znth i l 0)) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= len) ”
  &&  “ (LNDTailsRepresentation ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDTailsRealizability l i ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (LNDSOptimalLength l i len ) ”
  &&  “ (LNDTailsMinimality l i ((@sublist Z) (0) (len) (tails_cur)) len ) ”
  &&  “ (UpperBoundPartition ((@sublist Z) (0) (len) (tails_cur)) len x left right ) ”
  &&  (((( &( "tails" ) ) + (left * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "tails" ) ) left 0 numsSize tails_cur )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "tails" ) ) numsSize 100000 )
.

Module Type VC_Correct.


Axiom proof_of_lengthOfLNDS_safety_wit_1 : lengthOfLNDS_safety_wit_1.
Axiom proof_of_lengthOfLNDS_safety_wit_2 : lengthOfLNDS_safety_wit_2.
Axiom proof_of_lengthOfLNDS_safety_wit_3 : lengthOfLNDS_safety_wit_3.
Axiom proof_of_lengthOfLNDS_safety_wit_4 : lengthOfLNDS_safety_wit_4.
Axiom proof_of_lengthOfLNDS_safety_wit_5 : lengthOfLNDS_safety_wit_5.
Axiom proof_of_lengthOfLNDS_safety_wit_6 : lengthOfLNDS_safety_wit_6.
Axiom proof_of_lengthOfLNDS_safety_wit_7 : lengthOfLNDS_safety_wit_7.
Axiom proof_of_lengthOfLNDS_safety_wit_8 : lengthOfLNDS_safety_wit_8.
Axiom proof_of_lengthOfLNDS_safety_wit_9 : lengthOfLNDS_safety_wit_9.
Axiom proof_of_lengthOfLNDS_safety_wit_10 : lengthOfLNDS_safety_wit_10.
Axiom proof_of_lengthOfLNDS_safety_wit_11 : lengthOfLNDS_safety_wit_11.
Axiom proof_of_lengthOfLNDS_safety_wit_12 : lengthOfLNDS_safety_wit_12.
Axiom proof_of_lengthOfLNDS_safety_wit_13 : lengthOfLNDS_safety_wit_13.
Axiom proof_of_lengthOfLNDS_safety_wit_14 : lengthOfLNDS_safety_wit_14.
Axiom proof_of_lengthOfLNDS_safety_wit_15 : lengthOfLNDS_safety_wit_15.
Axiom proof_of_lengthOfLNDS_safety_wit_16 : lengthOfLNDS_safety_wit_16.
Axiom proof_of_lengthOfLNDS_safety_wit_17 : lengthOfLNDS_safety_wit_17.
Axiom proof_of_lengthOfLNDS_entail_wit_1 : lengthOfLNDS_entail_wit_1.
Axiom proof_of_lengthOfLNDS_entail_wit_2 : lengthOfLNDS_entail_wit_2.
Axiom proof_of_lengthOfLNDS_entail_wit_3 : lengthOfLNDS_entail_wit_3.
Axiom proof_of_lengthOfLNDS_entail_wit_4 : lengthOfLNDS_entail_wit_4.
Axiom proof_of_lengthOfLNDS_entail_wit_5 : lengthOfLNDS_entail_wit_5.
Axiom proof_of_lengthOfLNDS_entail_wit_6_1 : lengthOfLNDS_entail_wit_6_1.
Axiom proof_of_lengthOfLNDS_entail_wit_6_2 : lengthOfLNDS_entail_wit_6_2.
Axiom proof_of_lengthOfLNDS_entail_wit_7 : lengthOfLNDS_entail_wit_7.
Axiom proof_of_lengthOfLNDS_entail_wit_8_1 : lengthOfLNDS_entail_wit_8_1.
Axiom proof_of_lengthOfLNDS_entail_wit_8_2 : lengthOfLNDS_entail_wit_8_2.
Axiom proof_of_lengthOfLNDS_entail_wit_9 : lengthOfLNDS_entail_wit_9.
Axiom proof_of_lengthOfLNDS_entail_wit_10 : lengthOfLNDS_entail_wit_10.
Axiom proof_of_lengthOfLNDS_return_wit_1 : lengthOfLNDS_return_wit_1.
Axiom proof_of_lengthOfLNDS_partial_solve_wit_1 : lengthOfLNDS_partial_solve_wit_1.
Axiom proof_of_lengthOfLNDS_partial_solve_wit_2 : lengthOfLNDS_partial_solve_wit_2.
Axiom proof_of_lengthOfLNDS_partial_solve_wit_3 : lengthOfLNDS_partial_solve_wit_3.
Axiom proof_of_lengthOfLNDS_partial_solve_wit_4 : lengthOfLNDS_partial_solve_wit_4.

End VC_Correct.
