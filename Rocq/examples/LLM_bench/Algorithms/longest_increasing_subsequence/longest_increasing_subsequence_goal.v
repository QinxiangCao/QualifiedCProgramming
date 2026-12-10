From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib.
Local Open Scope sac.

Module Specs.
Module lengthOfLIS.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (LISLength l retval ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End lengthOfLIS.
End Specs.

Module FnPtrSpec.
Module lengthOfLIS.
Definition default : Assertion :=
  func_ptr_spec ( &( "lengthOfLIS" ) ) Specs.lengthOfLIS.default.
End lengthOfLIS.
End FnPtrSpec.

(*----- Function lengthOfLIS -----*)

Definition lengthOfLIS_safety_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "ans" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "dp" ) ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lengthOfLIS_safety_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 1)
  **  (IntArray.undef_full ( &( "dp" ) ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLIS_safety_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lengthOfLIS_safety_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.full nums numsSize l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lengthOfLIS_safety_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  (IntArray.full nums numsSize l )
  **  ((( &( "nums" ) )) # Ptr  |-> nums)
  **  ((( &( "numsSize" ) )) # Int  |-> numsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (((Znth (j - 0 ) d 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) d 0) + 1 )) ”
.

Definition lengthOfLIS_safety_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  ((( &( "candidate" ) )) # Int  |->_)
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

Definition lengthOfLIS_safety_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + 1 )) (d)) )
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

Definition lengthOfLIS_safety_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + 1 )) (d)) )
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

Definition lengthOfLIS_safety_wit_9 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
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

Definition lengthOfLIS_safety_wit_10 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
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

Definition lengthOfLIS_safety_wit_11 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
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

Definition lengthOfLIS_safety_wit_12 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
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

Definition lengthOfLIS_safety_wit_13 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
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

Definition lengthOfLIS_safety_wit_14 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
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

Definition lengthOfLIS_safety_wit_15 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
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

Definition lengthOfLIS_safety_wit_16 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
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

Definition lengthOfLIS_entail_wit_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (IntArray.undef_full ( &( "dp" ) ) 100000 )
  **  (IntArray.full nums numsSize l )
|--
  EX (d: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= numsSize) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (((@Zlength Z) (d)) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d 0 ) ”
  &&  “ (LISBestSoFar l 0 1 ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 0 d )
  **  (IntArray.undef_seg ( &( "dp" ) ) 0 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  TT && emp 
|--
  “ (LISBestSoFar l 0 1 ) ”
  &&  “ (LISDPTablePrefix l (@nil Z) 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((1 <= (Znth k (@nil Z) 0)) /\ ((Znth k (@nil Z) 0) <= (k + 1 )))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (LISBestSoFar l 0 1 )
.

Definition lengthOfLIS_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (LISDPTablePrefix l (@nil Z) 0 )
.

Definition lengthOfLIS_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((1 <= (Znth k (@nil Z) 0)) /\ ((Znth k (@nil Z) 0) <= (k + 1 ))))
.

Definition lengthOfLIS_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (numsSize: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : ((@Forall Z) (Z.le ((-10000))) l )) (PreH5 : ((@Forall Z) (Z.ge (10000)) l )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition lengthOfLIS_entail_wit_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d_2 i 0 ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  TT && emp 
|--
  “ (LISInnerProgress l ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) i 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) 0) <= (k + 1 )))) ”
  &&  “ (((@Zlength Z) (((@app Z) (d) (((@cons Z) (1) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (LISInnerProgress l ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) i 0 )
.

Definition lengthOfLIS_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) 0)) /\ ((Znth k ((@app Z) (d) (((@cons Z) (1) ((@nil Z))))) 0) <= (k + 1 ))))
.

Definition lengthOfLIS_entail_wit_2_split_goal_3 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (((@Zlength Z) (((@app Z) (d) (((@cons Z) (1) ((@nil Z))))))) = (i + 1 ))
.

Definition lengthOfLIS_entail_wit_3_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + 1 )) (d)) )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (IntArray.full ( &( "dp" ) ) (i + 1 ) ((@replace_Znth Z) (i) (((Znth (j - 0 ) d 0) + 1 )) (d)) )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
).

Definition lengthOfLIS_entail_wit_3_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  TT && emp 
|--
  “ (LISInnerProgress l d i (j + 1 ) ) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_3_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) <= (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (LISInnerProgress l d i (j + 1 ) )
.

Definition lengthOfLIS_entail_wit_3_3 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d_2 i (j + 1 ) ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  TT && emp 
|--
  “ (LISInnerProgress l d i (j + 1 ) ) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_3_3_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) >= (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  (LISInnerProgress l d i (j + 1 ) )
.

Definition lengthOfLIS_entail_wit_4 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH14 : (LISInnerProgress l d i j )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d_2 (i + 1 ) ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH14 : (LISInnerProgress l d i j )),
  TT && emp 
|--
  “ (LISDPTablePrefix l d (i + 1 ) ) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH14 : (LISInnerProgress l d i j )),
  (LISDPTablePrefix l d (i + 1 ) )
.

Definition lengthOfLIS_entail_wit_5_1 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= (Znth (i - 0 ) d 0)) ”
  &&  “ ((Znth (i - 0 ) d 0) <= numsSize) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d_2 (i + 1 ) ) ”
  &&  “ (LISBestSoFar l (i + 1 ) (Znth (i - 0 ) d 0) ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  TT && emp 
|--
  “ (LISBestSoFar l (i + 1 ) (Znth (i - 0 ) d 0) ) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_5_1_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  (LISBestSoFar l (i + 1 ) (Znth (i - 0 ) d 0) )
.

Definition lengthOfLIS_entail_wit_5_2 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  EX (d_2: (@list Z)) ,
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (((@Zlength Z) (d_2)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d_2 0)) /\ ((Znth k d_2 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d_2 (i + 1 ) ) ”
  &&  “ (LISBestSoFar l (i + 1 ) ans ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d_2 )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  TT && emp 
|--
  “ (LISBestSoFar l (i + 1 ) ans ) ”
  &&  emp
).

Definition lengthOfLIS_entail_wit_5_2_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  (LISBestSoFar l (i + 1 ) ans )
.

Definition lengthOfLIS_entail_wit_6 :=
(
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (LISLength l ans ) ”
  &&  (IntArray.full nums numsSize l )
  **  (IntArray.undef_full ( &( "dp" ) ) 100000 )
) \/
(
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (LISLength l ans ) ”
  &&  (IntArray.undef_full ( &( "dp" ) ) 100000 )
).

Definition lengthOfLIS_entail_wit_6_split_goal_1 :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (LISLength l ans ) ”
.

Definition lengthOfLIS_entail_wit_6_split_goal_spatial :=
forall (l: (@list Z)) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  (IntArray.undef_full ( &( "dp" ) ) 100000 )
.

Definition lengthOfLIS_return_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (ans: Z)  (PreH1 : (LISLength l ans )),
  (IntArray.full nums numsSize l )
|--
  “ (LISLength l ans ) ”
  &&  (IntArray.full nums numsSize l )
.

Definition lengthOfLIS_partial_solve_wit_1 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Z) (d)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d i )) (PreH12 : (LISBestSoFar l i ans )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
  **  (IntArray.undef_seg ( &( "dp" ) ) i 100000 )
|--
  “ (i < numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (((@Zlength Z) (d)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d i ) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 i d )
.

Definition lengthOfLIS_partial_solve_wit_2 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH14 : (LISInnerProgress l d i j )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d i j ) ”
  &&  (((nums + (j * sizeof(INT)))) # Int  |-> (Znth j l 0))
  **  (IntArray.missing_i nums j 0 numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition lengthOfLIS_partial_solve_wit_3 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans )) (PreH12 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH14 : (LISInnerProgress l d i j )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d i j ) ”
  &&  (((nums + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i nums i 0 numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition lengthOfLIS_partial_solve_wit_4 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d i j ) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) j 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition lengthOfLIS_partial_solve_wit_5 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : ((Znth j l 0) < (Znth i l 0))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Z) (l)) = numsSize)) (PreH6 : (0 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans )) (PreH13 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH15 : (LISInnerProgress l d i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d i j ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition lengthOfLIS_partial_solve_wit_6 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (j: Z) (ans: Z)  (PreH1 : (((Znth (j - 0 ) d 0) + 1 ) > (Znth (i - 0 ) d 0))) (PreH2 : ((Znth j l 0) < (Znth i l 0))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Z) (l)) = numsSize)) (PreH7 : (0 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans )) (PreH14 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH16 : (LISInnerProgress l d i j )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (((Znth (j - 0 ) d 0) + 1 ) > (Znth (i - 0 ) d 0)) ”
  &&  “ ((Znth j l 0) < (Znth i l 0)) ”
  &&  “ (j < i) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISInnerProgress l d i j ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition lengthOfLIS_partial_solve_wit_7 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Z) (l)) = numsSize)) (PreH4 : (0 <= i)) (PreH5 : (i < numsSize)) (PreH6 : (1 <= ans)) (PreH7 : (ans <= numsSize)) (PreH8 : (LISBestSoFar l i ans )) (PreH9 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH11 : (LISDPTablePrefix l d (i + 1 ) )),
  (IntArray.full nums numsSize l )
  **  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d (i + 1 ) ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Definition lengthOfLIS_partial_solve_wit_8 :=
forall (l: (@list Z)) (nums: Z) (numsSize: Z) (d: (@list Z)) (i: Z) (ans: Z)  (PreH1 : ((Znth (i - 0 ) d 0) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Z) (l)) = numsSize)) (PreH5 : (0 <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans )) (PreH10 : (((@Zlength Z) (d)) = (i + 1 ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 ))))) (PreH12 : (LISDPTablePrefix l d (i + 1 ) )),
  (IntArray.seg ( &( "dp" ) ) 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
|--
  “ ((Znth (i - 0 ) d 0) > ans) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (0 <= i) ”
  &&  “ (i < numsSize) ”
  &&  “ (1 <= ans) ”
  &&  “ (ans <= numsSize) ”
  &&  “ (LISBestSoFar l i ans ) ”
  &&  “ (((@Zlength Z) (d)) = (i + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((1 <= (Znth k d 0)) /\ ((Znth k d 0) <= (k + 1 )))) ”
  &&  “ (LISDPTablePrefix l d (i + 1 ) ) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth (i - 0 ) d 0))
  **  (IntArray.missing_i ( &( "dp" ) ) i 0 (i + 1 ) d )
  **  (IntArray.full nums numsSize l )
  **  (IntArray.undef_seg ( &( "dp" ) ) (i + 1 ) 100000 )
.

Module Type VC_Correct.


Axiom proof_of_lengthOfLIS_safety_wit_1 : lengthOfLIS_safety_wit_1.
Axiom proof_of_lengthOfLIS_safety_wit_2 : lengthOfLIS_safety_wit_2.
Axiom proof_of_lengthOfLIS_safety_wit_3 : lengthOfLIS_safety_wit_3.
Axiom proof_of_lengthOfLIS_safety_wit_4 : lengthOfLIS_safety_wit_4.
Axiom proof_of_lengthOfLIS_safety_wit_5 : lengthOfLIS_safety_wit_5.
Axiom proof_of_lengthOfLIS_safety_wit_6 : lengthOfLIS_safety_wit_6.
Axiom proof_of_lengthOfLIS_safety_wit_7 : lengthOfLIS_safety_wit_7.
Axiom proof_of_lengthOfLIS_safety_wit_8 : lengthOfLIS_safety_wit_8.
Axiom proof_of_lengthOfLIS_safety_wit_9 : lengthOfLIS_safety_wit_9.
Axiom proof_of_lengthOfLIS_safety_wit_10 : lengthOfLIS_safety_wit_10.
Axiom proof_of_lengthOfLIS_safety_wit_11 : lengthOfLIS_safety_wit_11.
Axiom proof_of_lengthOfLIS_safety_wit_12 : lengthOfLIS_safety_wit_12.
Axiom proof_of_lengthOfLIS_safety_wit_13 : lengthOfLIS_safety_wit_13.
Axiom proof_of_lengthOfLIS_safety_wit_14 : lengthOfLIS_safety_wit_14.
Axiom proof_of_lengthOfLIS_safety_wit_15 : lengthOfLIS_safety_wit_15.
Axiom proof_of_lengthOfLIS_safety_wit_16 : lengthOfLIS_safety_wit_16.
Axiom proof_of_lengthOfLIS_entail_wit_1 : lengthOfLIS_entail_wit_1.
Axiom proof_of_lengthOfLIS_entail_wit_2 : lengthOfLIS_entail_wit_2.
Axiom proof_of_lengthOfLIS_entail_wit_3_1 : lengthOfLIS_entail_wit_3_1.
Axiom proof_of_lengthOfLIS_entail_wit_3_2 : lengthOfLIS_entail_wit_3_2.
Axiom proof_of_lengthOfLIS_entail_wit_3_3 : lengthOfLIS_entail_wit_3_3.
Axiom proof_of_lengthOfLIS_entail_wit_4 : lengthOfLIS_entail_wit_4.
Axiom proof_of_lengthOfLIS_entail_wit_5_1 : lengthOfLIS_entail_wit_5_1.
Axiom proof_of_lengthOfLIS_entail_wit_5_2 : lengthOfLIS_entail_wit_5_2.
Axiom proof_of_lengthOfLIS_entail_wit_6 : lengthOfLIS_entail_wit_6.
Axiom proof_of_lengthOfLIS_return_wit_1 : lengthOfLIS_return_wit_1.
Axiom proof_of_lengthOfLIS_partial_solve_wit_1 : lengthOfLIS_partial_solve_wit_1.
Axiom proof_of_lengthOfLIS_partial_solve_wit_2 : lengthOfLIS_partial_solve_wit_2.
Axiom proof_of_lengthOfLIS_partial_solve_wit_3 : lengthOfLIS_partial_solve_wit_3.
Axiom proof_of_lengthOfLIS_partial_solve_wit_4 : lengthOfLIS_partial_solve_wit_4.
Axiom proof_of_lengthOfLIS_partial_solve_wit_5 : lengthOfLIS_partial_solve_wit_5.
Axiom proof_of_lengthOfLIS_partial_solve_wit_6 : lengthOfLIS_partial_solve_wit_6.
Axiom proof_of_lengthOfLIS_partial_solve_wit_7 : lengthOfLIS_partial_solve_wit_7.
Axiom proof_of_lengthOfLIS_partial_solve_wit_8 : lengthOfLIS_partial_solve_wit_8.

End VC_Correct.
