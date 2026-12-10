From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib.
Local Open Scope sac.

Module Specs.
Module maxSumIncreasingSequence.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (MSISMaximum l retval ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End maxSumIncreasingSequence.
End Specs.

Module FnPtrSpec.
Module maxSumIncreasingSequence.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxSumIncreasingSequence" ) ) Specs.maxSumIncreasingSequence.default.
End maxSumIncreasingSequence.
End FnPtrSpec.

(*----- Function maxSumIncreasingSequence -----*)

Definition maxSumIncreasingSequence_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "dp" ) ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSumIncreasingSequence_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "dp" ) ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSumIncreasingSequence_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "ans" ) )) # Int  |->_)
  **  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSumIncreasingSequence_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full nums numsSize l )
  **  ((( &( "ans" ) )) # Int  |-> (Znth 0 l 0))
  **  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSumIncreasingSequence_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maxSumIncreasingSequence_safety_wit_6 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) d 0) + (Znth i l 0) )) ”
) \/
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) d 0) + (Znth i l 0) )) ”
).

Definition maxSumIncreasingSequence_safety_wit_6_split_goal_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= INT_MAX) ”
.

Definition maxSumIncreasingSequence_safety_wit_6_split_goal_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((INT_MIN) <= ((Znth (j - 0 ) d 0) + (Znth i l 0) )) ”
.

Definition maxSumIncreasingSequence_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + (Znth i l 0) )) (d)) )
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition maxSumIncreasingSequence_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + (Znth i l 0) )) (d)) )
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSumIncreasingSequence_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition maxSumIncreasingSequence_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSumIncreasingSequence_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition maxSumIncreasingSequence_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSumIncreasingSequence_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maxSumIncreasingSequence_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSumIncreasingSequence_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition maxSumIncreasingSequence_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maxSumIncreasingSequence_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
|--
  EX (d: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (1 <= (Znth 0 l 0)) ”
  &&  “ ((Znth 0 l 0) <= (1 * 10000 )) ”
  &&  “ (((@Zlength Z) (d)) = 1) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d 1 ) ”
  &&  “ (MSISBestSoFar l 1 (Znth 0 l 0) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 1 d )
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : ((Znth 0 l 0) <= INT_MAX)) (PreH2 : ((Znth 0 l 0) >= INT_MIN)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : ((@Forall Z) (Z.le (1)) l )) (PreH7 : ((@Forall Z) (Z.ge (10000)) l )),
  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
|--
  EX (d: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (1 <= (Znth 0 l 0)) ”
  &&  “ ((Znth 0 l 0) <= (1 * 10000 )) ”
  &&  “ (((@Zlength Z) (d)) = 1) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 1)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d 1 ) ”
  &&  “ (MSISBestSoFar l 1 (Znth 0 l 0) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 1 d )
).

Definition maxSumIncreasingSequence_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d_2 i 0 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MSISInnerProgress l ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) i 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (((@Zlength Z) (((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition maxSumIncreasingSequence_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (MSISInnerProgress l ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) i 0 )
.

Definition maxSumIncreasingSequence_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))) 0) <= ((k + 1 ) * 10000 ))))
.

Definition maxSumIncreasingSequence_entail_wit_2_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (((@Zlength Z) (((@app Z) (d) (((@cons Z) ((Znth i l 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition maxSumIncreasingSequence_entail_wit_3_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + (Znth i l 0) )) (d)) )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + (Znth i l 0) )) (d)) )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
).

Definition maxSumIncreasingSequence_entail_wit_3_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MSISInnerProgress l d i (j + 1 ) ) ”
  &&  emp
).

Definition maxSumIncreasingSequence_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (MSISInnerProgress l d i (j + 1 ) )
.

Definition maxSumIncreasingSequence_entail_wit_3_3 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MSISInnerProgress l d i (j + 1 ) ) ”
  &&  emp
).

Definition maxSumIncreasingSequence_entail_wit_3_3_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (MSISInnerProgress l d i (j + 1 ) )
.

Definition maxSumIncreasingSequence_entail_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000 ))) (PreH11 : (MSISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH14 : (MSISInnerProgress l d i j )) (PreH15 : ((@Forall Z) (Z.le (1)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d_2 (i + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000 ))) (PreH11 : (MSISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH14 : (MSISInnerProgress l d i j )) (PreH15 : ((@Forall Z) (Z.le (1)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MSISDPTablePrefix l d (i + 1 ) ) ”
  &&  emp
).

Definition maxSumIncreasingSequence_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000 ))) (PreH11 : (MSISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH14 : (MSISInnerProgress l d i j )) (PreH15 : ((@Forall Z) (Z.le (1)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (MSISDPTablePrefix l d (i + 1 ) )
.

Definition maxSumIncreasingSequence_entail_wit_5_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= (Znth (i - 0 ) d 0)) ”
  &&  “ ((Znth (i - 0 ) d 0) <= ((i + 1 ) * 10000 )) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d_2 (i + 1 ) ) ”
  &&  “ (MSISBestSoFar l (i + 1 ) (Znth (i - 0 ) d 0) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MSISBestSoFar l (i + 1 ) (Znth (i - 0 ) d 0) ) ”
  &&  emp
).

Definition maxSumIncreasingSequence_entail_wit_5_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (MSISBestSoFar l (i + 1 ) (Znth (i - 0 ) d 0) )
.

Definition maxSumIncreasingSequence_entail_wit_5_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= ((i + 1 ) * 10000 )) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d_2 (i + 1 ) ) ”
  &&  “ (MSISBestSoFar l (i + 1 ) ans ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (MSISBestSoFar l (i + 1 ) ans ) ”
  &&  emp
).

Definition maxSumIncreasingSequence_entail_wit_5_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (MSISBestSoFar l (i + 1 ) ans )
.

Definition maxSumIncreasingSequence_entail_wit_6 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (MSISMaximum l ans ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.undef_full ( &( "dp" ) ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (MSISMaximum l ans ) ”
  &&  (IntArray.undef_full ( &( "dp" ) ) 100000 )
).

Definition maxSumIncreasingSequence_entail_wit_6_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (MSISMaximum l ans ) ”
.

Definition maxSumIncreasingSequence_entail_wit_6_split_goal_spatial :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 100000 )
.

Definition maxSumIncreasingSequence_return_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (ans: Z)  (PreH1 : (MSISMaximum l ans )),
  (IntArray.full nums numsSize l )
|--
  “ (MSISMaximum l ans ) ”
  &&  (IntArray.full nums numsSize l )
.

Definition maxSumIncreasingSequence_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "dp" ) ) 100000 )
  **  (IntArray.full nums numsSize l )
|--
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((nums + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i nums 0 0 numsSize l )
  **  (IntArray.undef_full ( &( "dp" ) ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.undef_full ( &( "dp" ) ) 100000 )
|--
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
  **  (IntArray.full nums numsSize l )
.

Definition maxSumIncreasingSequence_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le (1)) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
  **  (IntArray.full nums numsSize l )
|--
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((nums + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.missing_i nums 0 0 numsSize l )
  **  (((( &( "dp" ) ) + (0 * sizeof(INT)))) # Int  |-> (Znth 0 l 0))
  **  (IntArray.undef_seg ( &( "dp" ) ) 1 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (i < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (((@Zlength Z) (d)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d i ) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d i )) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (i < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (((@Zlength Z) (d)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d i ) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
.

Definition maxSumIncreasingSequence_partial_solve_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000 ))) (PreH11 : (MSISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH14 : (MSISInnerProgress l d i j )) (PreH15 : ((@Forall Z) (Z.le (1)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d i j ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j l 0))
  **  (IntArray.missing_i nums j 0 numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= (i * 10000 ))) (PreH11 : (MSISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH14 : (MSISInnerProgress l d i j )) (PreH15 : ((@Forall Z) (Z.le (1)) l )) (PreH16 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d i j ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d i j ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d i j ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= (i * 10000 ))) (PreH12 : (MSISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH15 : (MSISInnerProgress l d i j )) (PreH16 : ((@Forall Z) (Z.le (1)) l )) (PreH17 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d i j ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + (Znth i l 0) ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= (i * 10000 ))) (PreH13 : (MSISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH16 : (MSISInnerProgress l d i j )) (PreH17 : ((@Forall Z) (Z.le (1)) l )) (PreH18 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (((Znth (j - 0 ) d 0) + (Znth i l 0) ) > (Znth (i - 0 ) d 0)) ”
  &&  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISInnerProgress l d i j ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : (1 <= i)) (PreH5 : (i < numsSize)) (PreH6 : (1 <= ans)) (PreH7 : (ans <= (i * 10000 ))) (PreH8 : (MSISBestSoFar l i ans )) (PreH9 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH11 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH12 : ((@Forall Z) (Z.le (1)) l )) (PreH13 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d (i + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition maxSumIncreasingSequence_partial_solve_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (1 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= (i * 10000 ))) (PreH9 : (MSISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 ))))) (PreH12 : (MSISDPTablePrefix l d (i + 1 ) )) (PreH13 : ((@Forall Z) (Z.le (1)) l )) (PreH14 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth (i - 0 ) d 0) > ans) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= (i * 10000 )) ”
  &&  “ (MSISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= ((k + 1 ) * 10000 )))) ”
  &&  “ (MSISDPTablePrefix l d (i + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Module Type VC_Correct.


Axiom proof_of_maxSumIncreasingSequence_safety_wit_1 : maxSumIncreasingSequence_safety_wit_1.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_2 : maxSumIncreasingSequence_safety_wit_2.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_3 : maxSumIncreasingSequence_safety_wit_3.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_4 : maxSumIncreasingSequence_safety_wit_4.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_5 : maxSumIncreasingSequence_safety_wit_5.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_6 : maxSumIncreasingSequence_safety_wit_6.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_7 : maxSumIncreasingSequence_safety_wit_7.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_8 : maxSumIncreasingSequence_safety_wit_8.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_9 : maxSumIncreasingSequence_safety_wit_9.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_10 : maxSumIncreasingSequence_safety_wit_10.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_11 : maxSumIncreasingSequence_safety_wit_11.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_12 : maxSumIncreasingSequence_safety_wit_12.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_13 : maxSumIncreasingSequence_safety_wit_13.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_14 : maxSumIncreasingSequence_safety_wit_14.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_15 : maxSumIncreasingSequence_safety_wit_15.
Axiom proof_of_maxSumIncreasingSequence_safety_wit_16 : maxSumIncreasingSequence_safety_wit_16.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_1 : maxSumIncreasingSequence_entail_wit_1.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_2 : maxSumIncreasingSequence_entail_wit_2.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_3_1 : maxSumIncreasingSequence_entail_wit_3_1.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_3_2 : maxSumIncreasingSequence_entail_wit_3_2.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_3_3 : maxSumIncreasingSequence_entail_wit_3_3.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_4 : maxSumIncreasingSequence_entail_wit_4.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_5_1 : maxSumIncreasingSequence_entail_wit_5_1.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_5_2 : maxSumIncreasingSequence_entail_wit_5_2.
Axiom proof_of_maxSumIncreasingSequence_entail_wit_6 : maxSumIncreasingSequence_entail_wit_6.
Axiom proof_of_maxSumIncreasingSequence_return_wit_1 : maxSumIncreasingSequence_return_wit_1.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_1 : maxSumIncreasingSequence_partial_solve_wit_1.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_2 : maxSumIncreasingSequence_partial_solve_wit_2.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_3 : maxSumIncreasingSequence_partial_solve_wit_3.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_4 : maxSumIncreasingSequence_partial_solve_wit_4.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_5 : maxSumIncreasingSequence_partial_solve_wit_5.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_6 : maxSumIncreasingSequence_partial_solve_wit_6.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_7 : maxSumIncreasingSequence_partial_solve_wit_7.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_8 : maxSumIncreasingSequence_partial_solve_wit_8.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_9 : maxSumIncreasingSequence_partial_solve_wit_9.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_10 : maxSumIncreasingSequence_partial_solve_wit_10.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_11 : maxSumIncreasingSequence_partial_solve_wit_11.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_12 : maxSumIncreasingSequence_partial_solve_wit_12.
Axiom proof_of_maxSumIncreasingSequence_partial_solve_wit_13 : maxSumIncreasingSequence_partial_solve_wit_13.

End VC_Correct.
