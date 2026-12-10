From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.

Module Specs.
Module concatenating_numbers.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32;  * i32],  * i32)%ctype
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (flat = ((@concat Z) (rows))) ”
  &&  “ ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) ) ”
  &&  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )))
  (fun '((_ as numbers), ((_ as count), ((_ as number_width), ((_ as lengths), (_ as result))))) retval =>
  (EX (lens1: (@list Z))  (rows1: (@list (@list Z)))  (output: (@list Z)) ,
  “ (retval = result) ”
  &&  “ (LargestConcatenation rows lens output ) ”
  &&  (IntArray2.full numbers count number_width rows1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.full result (sum (lens)) output )))
  F.
End concatenating_numbers.
Module quicksort_numbers.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
ALL (lens: (@list Z)),
ALL (flat: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as numbers), ((_ as lengths), ((_ as count), ((_ as number_width), ((_ as low), (_ as high)))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= count) ”
  &&  “ ((-1) <= high) ”
  &&  “ (high < count) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )))
  (fun '((_ as numbers), ((_ as lengths), ((_ as count), ((_ as number_width), ((_ as low), (_ as high)))))) (_ : unit) =>
  (EX (rows1: (@list (@list Z)))  (lens1: (@list Z))  (flat1: (@list Z)) ,
  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1 low high ) ”
  &&  “ (GreedySortedRange rows1 lens1 low high ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )))
  F.
End quicksort_numbers.
End Specs.

Module FnPtrSpec.
Module concatenating_numbers.
Definition default : Assertion :=
  func_ptr_spec ( &( "concatenating_numbers" ) ) Specs.concatenating_numbers.default.
End concatenating_numbers.
Module quicksort_numbers.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_numbers" ) ) Specs.quicksort_numbers.default.
End quicksort_numbers.
End FnPtrSpec.

(*----- Function quicksort_numbers -----*)

Definition quicksort_numbers_safety_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (0 <= low)) (PreH6 : (low <= count)) (PreH7 : ((-1) <= high)) (PreH8 : (high < count)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (((@Zlength (@list Z)) (rows)) = count)) (PreH12 : (((@Zlength Z) (lens)) = count)) (PreH13 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (1)) lens )) (PreH15 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH16 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH17 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH19 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH20 : (FlatRows flat rows count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_numbers_safety_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (0 > low)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (0 <= low)) (PreH7 : (low <= count)) (PreH8 : ((-1) <= high)) (PreH9 : (high < count)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ False ”
.

Definition quicksort_numbers_safety_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high >= count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ False ”
.

Definition quicksort_numbers_safety_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  ((( &( "boundary" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens )
  **  ((( &( "pivot_length" ) )) # Int  |-> (Znth high lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition quicksort_numbers_safety_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  ((( &( "boundary" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens )
  **  ((( &( "pivot_length" ) )) # Int  |-> (Znth high lens 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_6 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |-> (Znth scan lens1 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((Znth scan lens1 0) + pivot_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth scan lens1 0) + pivot_length )) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |-> (Znth scan lens1 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((Znth scan lens1 0) + pivot_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth scan lens1 0) + pivot_length )) ”
).

Definition quicksort_numbers_safety_wit_6_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |-> (Znth scan lens1 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((Znth scan lens1 0) + pivot_length ) <= INT_MAX) ”
.

Definition quicksort_numbers_safety_wit_6_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "total_length" ) )) # Int  |->_)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |-> (Znth scan lens1 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= ((Znth scan lens1 0) + pivot_length )) ”
.

Definition quicksort_numbers_safety_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "comparison" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |-> ((Znth scan lens1 0) + pivot_length ))
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |-> (Znth scan lens1 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_numbers_safety_wit_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "comparison" ) )) # Int  |-> 0)
  **  ((( &( "total_length" ) )) # Int  |-> ((Znth scan lens1 0) + pivot_length ))
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |-> (Znth scan lens1 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_numbers_safety_wit_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "left_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((scan * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((scan * number_width ) + position )) ”
.

Definition quicksort_numbers_safety_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "left_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((scan * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan * number_width )) ”
.

Definition quicksort_numbers_safety_wit_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "left_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((high * number_width ) + (position - current_length ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((high * number_width ) + (position - current_length ) )) ”
.

Definition quicksort_numbers_safety_wit_12 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "left_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((position - current_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position - current_length )) ”
.

Definition quicksort_numbers_safety_wit_13 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "left_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((high * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high * number_width )) ”
.

Definition quicksort_numbers_safety_wit_14 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position < pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((high * number_width ) + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((high * number_width ) + position )) ”
.

Definition quicksort_numbers_safety_wit_15 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position < pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((high * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high * number_width )) ”
.

Definition quicksort_numbers_safety_wit_16 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((scan * number_width ) + (position - pivot_length ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((scan * number_width ) + (position - pivot_length ) )) ”
.

Definition quicksort_numbers_safety_wit_17 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((position - pivot_length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position - pivot_length )) ”
.

Definition quicksort_numbers_safety_wit_18 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "right_digit" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((scan * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan * number_width )) ”
.

Definition quicksort_numbers_safety_wit_19 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  ((( &( "right_digit" ) )) # Int  |-> right_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((left_digit - right_digit ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left_digit - right_digit )) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  ((( &( "right_digit" ) )) # Int  |-> right_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((left_digit - right_digit ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left_digit - right_digit )) ”
).

Definition quicksort_numbers_safety_wit_19_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  ((( &( "right_digit" ) )) # Int  |-> right_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((left_digit - right_digit ) <= INT_MAX) ”
.

Definition quicksort_numbers_safety_wit_19_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "left_digit" ) )) # Int  |-> left_digit)
  **  ((( &( "right_digit" ) )) # Int  |-> right_digit)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= (left_digit - right_digit )) ”
.

Definition quicksort_numbers_safety_wit_20 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit = right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition quicksort_numbers_safety_wit_21 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit = right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_22 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (0 <= (scan * number_width ))) (PreH2 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH3 : (0 <= (high * number_width ))) (PreH4 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (0 <= low)) (PreH10 : (low < high)) (PreH11 : (high < count)) (PreH12 : ((low - 1 ) <= boundary)) (PreH13 : (boundary < scan)) (PreH14 : (low <= scan)) (PreH15 : (scan < high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH19 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH20 : (1 <= current_length)) (PreH21 : (current_length <= number_width)) (PreH22 : (1 <= pivot_length)) (PreH23 : (pivot_length <= number_width)) (PreH24 : (total_length = (current_length + pivot_length ))) (PreH25 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH35 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH36 : ((sum (lens1)) = (sum (lens)))) (PreH37 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_numbers_safety_wit_23 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison > 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((boundary + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boundary + 1 )) ”
.

Definition quicksort_numbers_safety_wit_24 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison > 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_25 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison > 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "boundary" ) )) # Int  |-> (boundary + 1 ))
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_numbers_safety_wit_26 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((( &( "temporary_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((boundary * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((boundary * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_27 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((( &( "temporary_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((boundary * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boundary * number_width )) ”
.

Definition quicksort_numbers_safety_wit_28 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((boundary * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((boundary * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_29 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((boundary * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boundary * number_width )) ”
.

Definition quicksort_numbers_safety_wit_30 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((scan * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((scan * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_31 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((scan * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan * number_width )) ”
.

Definition quicksort_numbers_safety_wit_32 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (((scan * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((scan * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_33 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((scan * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan * number_width )) ”
.

Definition quicksort_numbers_safety_wit_34 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((scan * number_width ) + column )) ((Znth ((boundary * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)))) )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition quicksort_numbers_safety_wit_35 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((scan * number_width ) + column )) ((Znth ((boundary * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)))) )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "temporary_length" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_36 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (0 <= (high * number_width ))) (PreH2 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= low)) (PreH8 : (low < high)) (PreH9 : (high < count)) (PreH10 : ((low - 1 ) <= boundary)) (PreH11 : (boundary <= scan)) (PreH12 : (scan < high)) (PreH13 : (1 <= (sum (lens)))) (PreH14 : ((sum (lens)) <= 200)) (PreH15 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH16 : (1 <= pivot_length)) (PreH17 : (pivot_length <= number_width)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1 ) )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((scan + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scan + 1 )) ”
.

Definition quicksort_numbers_safety_wit_37 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (0 <= (high * number_width ))) (PreH2 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= low)) (PreH8 : (low < high)) (PreH9 : (high < count)) (PreH10 : ((low - 1 ) <= boundary)) (PreH11 : (boundary <= scan)) (PreH12 : (scan < high)) (PreH13 : (1 <= (sum (lens)))) (PreH14 : ((sum (lens)) <= 200)) (PreH15 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH16 : (1 <= pivot_length)) (PreH17 : (pivot_length <= number_width)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1 ) )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_38 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan >= high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ ((boundary + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (boundary + 1 )) ”
.

Definition quicksort_numbers_safety_wit_39 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan >= high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_40 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan >= high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "pivot" ) )) # Int  |-> (boundary + 1 ))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_numbers_safety_wit_41 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((( &( "temporary_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ (((pivot * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pivot * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_42 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((( &( "temporary_digit" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ ((pivot * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot * number_width )) ”
.

Definition quicksort_numbers_safety_wit_43 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ (((pivot * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pivot * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_44 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ ((pivot * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot * number_width )) ”
.

Definition quicksort_numbers_safety_wit_45 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ (((high * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((high * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_46 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ ((high * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high * number_width )) ”
.

Definition quicksort_numbers_safety_wit_47 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ (((high * number_width ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((high * number_width ) + column )) ”
.

Definition quicksort_numbers_safety_wit_48 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  ((( &( "temporary_digit" ) )) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ ((high * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high * number_width )) ”
.

Definition quicksort_numbers_safety_wit_49 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((high * number_width ) + column )) ((Znth ((pivot * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)))) )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition quicksort_numbers_safety_wit_50 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((high * number_width ) + column )) ((Znth ((pivot * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)))) )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_51 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot > low)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH28 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH29 : ((sum (lens1)) = (sum (lens)))) (PreH30 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((pivot - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot - 1 )) ”
.

Definition quicksort_numbers_safety_wit_52 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot > low)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH28 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH29 : ((sum (lens1)) = (sum (lens)))) (PreH30 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_53 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width )) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH6 : (pivot > low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition quicksort_numbers_safety_wit_54 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width )) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH6 : (pivot > low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_safety_wit_55 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot >= high)) (PreH2 : (pivot <= low)) (PreH3 : (0 <= (pivot * number_width ))) (PreH4 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PairedPermutation rows rows1 lens lens1 )) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ False ”
.

Definition quicksort_numbers_safety_wit_56 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (pivot <= low)) (PreH3 : (0 <= (pivot * number_width ))) (PreH4 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PairedPermutation rows rows1 lens lens1 )) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition quicksort_numbers_safety_wit_57 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (pivot <= low)) (PreH3 : (0 <= (pivot * number_width ))) (PreH4 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PairedPermutation rows rows1 lens lens1 )) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_numbers_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  (IntArray.full lengths count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
|--
  EX (rows1: (@list (@list Z)))  (lens1: (@list Z))  (flat1: (@list Z)) ,
  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= low) ”
  &&  “ (low <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ ((Znth high lens 0) = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= (Znth high lens 0)) ”
  &&  “ ((Znth high lens 0) <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high (low - 1 ) low ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  TT && emp 
|--
  “ (PartitionScanState rows rows lens lens low high (low - 1 ) low ) ”
  &&  “ ((Znth high lens 0) <= number_width) ”
  &&  “ (1 <= (Znth high lens 0)) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  (PartitionScanState rows rows lens lens low high (low - 1 ) low )
.

Definition quicksort_numbers_entail_wit_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  ((Znth high lens 0) <= number_width)
.

Definition quicksort_numbers_entail_wit_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  (1 <= (Znth high lens 0))
.

Definition quicksort_numbers_entail_wit_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  (((high * number_width ) + number_width ) <= (count * number_width ))
.

Definition quicksort_numbers_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ ((Znth scan lens1 0) = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= (Znth scan lens1 0)) ”
  &&  “ ((Znth scan lens1 0) <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((Znth scan lens1 0) + pivot_length ) = ((Znth scan lens1 0) + pivot_length )) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((Znth scan lens1 0) + pivot_length )) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1_2 lens1_2 scan high 0 ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (ConcatComparePrefix rows1 lens1 scan high 0 ) ”
  &&  “ (0 <= ((Znth scan lens1 0) + pivot_length )) ”
  &&  “ ((Znth scan lens1 0) <= number_width) ”
  &&  “ (1 <= (Znth scan lens1 0)) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (ConcatComparePrefix rows1 lens1 scan high 0 )
.

Definition quicksort_numbers_entail_wit_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (0 <= ((Znth scan lens1 0) + pivot_length ))
.

Definition quicksort_numbers_entail_wit_2_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((Znth scan lens1 0) <= number_width)
.

Definition quicksort_numbers_entail_wit_2_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (1 <= (Znth scan lens1 0))
.

Definition quicksort_numbers_entail_wit_2_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (((scan * number_width ) + number_width ) <= (count * number_width ))
.

Definition quicksort_numbers_entail_wit_3_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ ((Znth ((scan * number_width ) + position ) flat1 0) = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ ((Znth ((scan * number_width ) + position ) flat1 0) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_3_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((Znth ((scan * number_width ) + position ) flat1 0) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))
.

Definition quicksort_numbers_entail_wit_3_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ ((Znth ((high * number_width ) + (position - current_length ) ) flat1 0) = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ ((Znth ((high * number_width ) + (position - current_length ) ) flat1 0) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_3_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((Znth ((high * number_width ) + (position - current_length ) ) flat1 0) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))
.

Definition quicksort_numbers_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position < pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_digit = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ”
  &&  “ ((Znth ((high * number_width ) + position ) flat1 0) = (ConcatRightDigit (rows1_2) (lens1_2) (scan) (high) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position < pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ ((Znth ((high * number_width ) + position ) flat1 0) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_4_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position < pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((Znth ((high * number_width ) + position ) flat1 0) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))
.

Definition quicksort_numbers_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_digit = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ”
  &&  “ ((Znth ((scan * number_width ) + (position - pivot_length ) ) flat1 0) = (ConcatRightDigit (rows1_2) (lens1_2) (scan) (high) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ ((Znth ((scan * number_width ) + (position - pivot_length ) ) flat1 0) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_4_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  ((Znth ((scan * number_width ) + (position - pivot_length ) ) flat1 0) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))
.

Definition quicksort_numbers_entail_wit_5 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit = right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1_2 lens1_2 scan high (position + 1 ) ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit = right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (ConcatComparePrefix rows1 lens1 scan high (position + 1 ) ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_5_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit = right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  (ConcatComparePrefix rows1 lens1 scan high (position + 1 ) )
.

Definition quicksort_numbers_entail_wit_6_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position <= total_length)) (PreH29 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH30 : (((@Zlength Z) (lens1)) = count)) (PreH31 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH32 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH33 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH34 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH35 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH39 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH40 : ((sum (lens1)) = (sum (lens)))) (PreH41 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatCompareOutcome rows1_2 lens1_2 scan high comparison ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "position" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position <= total_length)) (PreH29 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH30 : (((@Zlength Z) (lens1)) = count)) (PreH31 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH32 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH33 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH34 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH35 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH39 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH40 : ((sum (lens1)) = (sum (lens)))) (PreH41 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (ConcatCompareOutcome rows1 lens1 scan high 0 ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_6_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= total_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position <= total_length)) (PreH29 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH30 : (((@Zlength Z) (lens1)) = count)) (PreH31 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH32 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH33 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH34 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH35 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH39 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH40 : ((sum (lens1)) = (sum (lens)))) (PreH41 : (FlatRows flat1 rows1 count number_width )),
  (ConcatCompareOutcome rows1 lens1 scan high 0 )
.

Definition quicksort_numbers_entail_wit_6_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1_2) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan ) ”
  &&  “ (ConcatCompareOutcome rows1_2 lens1_2 scan high (left_digit - right_digit ) ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "position" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (ConcatCompareOutcome rows1 lens1 scan high (left_digit - right_digit ) ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_6_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z) (right_digit: Z)  (PreH1 : (left_digit <> right_digit)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH32 : (((@Zlength Z) (lens1)) = count)) (PreH33 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH34 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH35 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH36 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width )),
  (ConcatCompareOutcome rows1 lens1 scan high (left_digit - right_digit ) )
.

Definition quicksort_numbers_entail_wit_7 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison > 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows_before: (@list (@list Z)))  (rows_now: (@list (@list Z)))  (lens1_2: (@list Z))  (flat_now: (@list Z)) ,
  “ (0 <= ((boundary + 1 ) * number_width )) ”
  &&  “ ((((boundary + 1 ) * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= (boundary + 1 )) ”
  &&  “ ((boundary + 1 ) <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1_2 low high ((boundary + 1 ) - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1_2 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now (boundary + 1 ) scan 0 number_width ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison > 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  EX (rows_now: (@list (@list Z))) ,
  “ (0 <= ((boundary + 1 ) * number_width )) ”
  &&  “ ((((boundary + 1 ) * number_width ) + number_width ) <= (((@Zlength (@list Z)) (rows1)) * number_width )) ”
  &&  “ (low <= (boundary + 1 )) ”
  &&  “ ((boundary + 1 ) <= scan) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= number_width) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high ((boundary + 1 ) - 1 ) scan ) ”
  &&  “ (SwapRowsPrefix rows1 rows_now (boundary + 1 ) scan 0 number_width ) ”
  &&  “ (FlatRows flat1 rows_now ((@Zlength (@list Z)) (rows1)) number_width ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_8 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((scan * number_width ) + column )) ((Znth ((boundary * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)))) )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows_before_2: (@list (@list Z)))  (rows_now_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat_now_2: (@list Z)) ,
  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows_before_2 lens lens1_2 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before_2 lens1_2 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before_2 rows_now_2 boundary scan (column + 1 ) number_width ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now_2 rows_now_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat_now_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  TT && emp 
|--
  EX (rows_now_2: (@list (@list Z))) ,
  “ (0 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= number_width) ”
  &&  “ (SwapRowsPrefix rows_before rows_now_2 boundary scan (column + 1 ) number_width ) ”
  &&  “ (FlatRows ((@replace_Znth Z) (((scan * number_width ) + column )) ((Znth ((boundary * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)))) rows_now_2 ((@Zlength (@list Z)) (rows_before)) number_width ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_9_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) )
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  EX (rows1: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1: (@list Z)) ,
  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1_2 low high boundary (scan + 1 ) ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "comparison" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  TT && emp 
|--
  “ (FlatRows flat_now rows_before count number_width ) ”
  &&  “ ((sum (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) = (sum (lens))) ”
  &&  “ (PartitionScanState rows rows_before lens ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) low high boundary (scan + 1 ) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) = count) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1))))) (0))) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_9_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (FlatRows flat_now rows_before count number_width )
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((sum (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) = (sum (lens)))
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (PartitionScanState rows rows_before lens ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) low high boundary (scan + 1 ) )
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) )
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) )
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.ge (number_width)) ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) )
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))) )
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (((@Zlength Z) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)))))) = count)
.

Definition quicksort_numbers_entail_wit_9_1_split_goal_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (pivot_length = ((@Znth Z) (high) (((@replace_Znth Z) (scan) ((Znth boundary lens1 0)) (((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1))))) (0)))
.

Definition quicksort_numbers_entail_wit_9_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison <= 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "current_length" ) )) # Int  |-> current_length)
  **  ((( &( "total_length" ) )) # Int  |-> total_length)
  **  ((( &( "comparison" ) )) # Int  |-> comparison)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary (scan + 1 ) ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "current_length" ) )) # Int  |->_)
  **  ((( &( "total_length" ) )) # Int  |->_)
  **  ((( &( "comparison" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison <= 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1 ) ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_9_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z)  (PreH1 : (comparison <= 0)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison )) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width )),
  (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1 ) )
.

Definition quicksort_numbers_entail_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (0 <= (high * number_width ))) (PreH2 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= low)) (PreH8 : (low < high)) (PreH9 : (high < count)) (PreH10 : ((low - 1 ) <= boundary)) (PreH11 : (boundary <= scan)) (PreH12 : (scan < high)) (PreH13 : (1 <= (sum (lens)))) (PreH14 : ((sum (lens)) <= 200)) (PreH15 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH16 : (1 <= pivot_length)) (PreH17 : (pivot_length <= number_width)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1 ) )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < (scan + 1 )) ”
  &&  “ (low <= (scan + 1 )) ”
  &&  “ ((scan + 1 ) <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary (scan + 1 ) ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
.

Definition quicksort_numbers_entail_wit_11 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan >= high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "boundary" ) )) # Int  |-> boundary)
  **  ((( &( "scan" ) )) # Int  |-> scan)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows_before: (@list (@list Z)))  (rows_now: (@list (@list Z)))  (lens1_2: (@list Z))  (flat_now: (@list Z)) ,
  “ (0 <= ((boundary + 1 ) * number_width )) ”
  &&  “ ((((boundary + 1 ) * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= (boundary + 1 )) ”
  &&  “ ((boundary + 1 ) <= high) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1_2 low high ((boundary + 1 ) - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now (boundary + 1 ) high 0 number_width ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan >= high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  EX (rows_now: (@list (@list Z))) ,
  “ (0 <= ((boundary + 1 ) * number_width )) ”
  &&  “ ((((boundary + 1 ) * number_width ) + number_width ) <= (((@Zlength (@list Z)) (rows1)) * number_width )) ”
  &&  “ (low <= (boundary + 1 )) ”
  &&  “ ((boundary + 1 ) <= high) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= number_width) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high ((boundary + 1 ) - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows1 rows_now (boundary + 1 ) high 0 number_width ) ”
  &&  “ (FlatRows flat1 rows_now ((@Zlength (@list Z)) (rows1)) number_width ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_12 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((high * number_width ) + column )) ((Znth ((pivot * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)))) )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows_before_2: (@list (@list Z)))  (rows_now_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat_now_2: (@list Z)) ,
  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1_2) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before_2) (lens1_2)) ) ”
  &&  “ (PartitionScanState rows rows_before_2 lens lens1_2 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before_2 rows_now_2 pivot high (column + 1 ) number_width ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now_2 rows_now_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat_now_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  TT && emp 
|--
  EX (rows_now_2: (@list (@list Z))) ,
  “ (0 <= (column + 1 )) ”
  &&  “ ((column + 1 ) <= number_width) ”
  &&  “ (SwapRowsPrefix rows_before rows_now_2 pivot high (column + 1 ) number_width ) ”
  &&  “ (FlatRows ((@replace_Znth Z) (((high * number_width ) + column )) ((Znth ((pivot * number_width ) + column ) flat_now 0)) (((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)))) rows_now_2 ((@Zlength (@list Z)) (rows_before)) number_width ) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_13 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) )
  **  ((( &( "pivot_length" ) )) # Int  |-> pivot_length)
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  EX (rows1: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1: (@list Z)) ,
  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1_2)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1_2 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1_2 low high ) ”
  &&  “ (GreedyPartitionedAt rows1 lens1_2 low high pivot ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1_2 )
  **  ((( &( "pivot_length" ) )) # Int  |->_)
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  TT && emp 
|--
  “ (FlatRows flat_now rows_before count number_width ) ”
  &&  “ ((sum (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) = (sum (lens))) ”
  &&  “ (GreedyPartitionedAt rows_before ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) low high pivot ) ”
  &&  “ (SameOutsidePairedRange rows rows_before lens ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) low high ) ”
  &&  “ (PairedPermutation rows rows_before lens ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) = count) ”
  &&  emp
).

Definition quicksort_numbers_entail_wit_13_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (FlatRows flat_now rows_before count number_width )
.

Definition quicksort_numbers_entail_wit_13_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((sum (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) = (sum (lens)))
.

Definition quicksort_numbers_entail_wit_13_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (GreedyPartitionedAt rows_before ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) low high pivot )
.

Definition quicksort_numbers_entail_wit_13_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (SameOutsidePairedRange rows rows_before lens ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) low high )
.

Definition quicksort_numbers_entail_wit_13_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (PairedPermutation rows rows_before lens ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) )
.

Definition quicksort_numbers_entail_wit_13_split_goal_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) )
.

Definition quicksort_numbers_entail_wit_13_split_goal_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) )
.

Definition quicksort_numbers_entail_wit_13_split_goal_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.ge (number_width)) ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) )
.

Definition quicksort_numbers_entail_wit_13_split_goal_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))) )
.

Definition quicksort_numbers_entail_wit_13_split_goal_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (((@Zlength Z) (((@replace_Znth Z) (pivot) (pivot_length) (((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)))))) = count)
.

Definition quicksort_numbers_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z) (rows1_2: (@list (@list Z))) (lens1_2: (@list Z)) (flat1_2: (@list Z))  (PreH1 : (FlatRows flat1_2 rows1_2 count number_width )) (PreH2 : (PairedPermutation rows2 rows1_2 lens2 lens1_2 )) (PreH3 : (SameOutsidePairedRange rows2 rows1_2 lens2 lens1_2 (pivot + 1 ) high )) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1 ) high )) (PreH5 : (pivot < high)) (PreH6 : (FlatRows flat2 rows2 count number_width )) (PreH7 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH8 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH9 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH10 : (pivot > low)) (PreH11 : (0 <= (pivot * number_width ))) (PreH12 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH13 : (0 <= (high * number_width ))) (PreH14 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= low)) (PreH20 : (low < high)) (PreH21 : (high < count)) (PreH22 : (low <= pivot)) (PreH23 : (pivot <= high)) (PreH24 : (1 <= (sum (lens)))) (PreH25 : ((sum (lens)) <= 200)) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PairedPermutation rows rows1 lens lens1 )) (PreH36 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH37 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
|--
  EX (rows1_3: (@list (@list Z)))  (lens1_3: (@list Z))  (flat1_3: (@list Z)) ,
  “ (FlatRows flat1_3 rows1_3 count number_width ) ”
  &&  “ (PairedPermutation rows rows1_3 lens lens1_3 ) ”
  &&  “ (SameOutsidePairedRange rows rows1_3 lens lens1_3 low high ) ”
  &&  “ (GreedySortedRange rows1_3 lens1_3 low high ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_3 )
  **  (IntArray.full lengths count lens1_3 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z) (rows1_2: (@list (@list Z))) (lens1_2: (@list Z)) (flat1_2: (@list Z))  (PreH1 : (FlatRows flat1_2 rows1_2 count number_width )) (PreH2 : (PairedPermutation rows2 rows1_2 lens2 lens1_2 )) (PreH3 : (SameOutsidePairedRange rows2 rows1_2 lens2 lens1_2 (pivot + 1 ) high )) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1 ) high )) (PreH5 : (pivot < high)) (PreH6 : (FlatRows flat2 rows2 count number_width )) (PreH7 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH8 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH9 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH10 : (pivot > low)) (PreH11 : (0 <= (pivot * number_width ))) (PreH12 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH13 : (0 <= (high * number_width ))) (PreH14 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : (0 <= low)) (PreH20 : (low < high)) (PreH21 : (high < count)) (PreH22 : (low <= pivot)) (PreH23 : (pivot <= high)) (PreH24 : (1 <= (sum (lens)))) (PreH25 : ((sum (lens)) <= 200)) (PreH26 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH27 : (((@Zlength Z) (lens1)) = count)) (PreH28 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH30 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH31 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH32 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH34 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH35 : (PairedPermutation rows rows1 lens lens1 )) (PreH36 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH37 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  EX (rows1_3: (@list (@list Z))) ,
  “ (FlatRows flat1_2 rows1_3 ((@Zlength (@list Z)) (rows1)) number_width ) ”
  &&  “ (PairedPermutation rows rows1_3 lens lens1_2 ) ”
  &&  “ (SameOutsidePairedRange rows rows1_3 lens lens1_2 low high ) ”
  &&  “ (GreedySortedRange rows1_3 lens1_2 low high ) ”
  &&  emp
).

Definition quicksort_numbers_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot >= high)) (PreH2 : (FlatRows flat2 rows2 count number_width )) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH6 : (pivot > low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z)) ,
  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  “ (PairedPermutation rows rows1_2 lens lens1_2 ) ”
  &&  “ (SameOutsidePairedRange rows rows1_2 lens lens1_2 low high ) ”
  &&  “ (GreedySortedRange rows1_2 lens1_2 low high ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot >= high)) (PreH2 : (FlatRows flat2 rows2 count number_width )) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH6 : (pivot > low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  EX (rows1_2: (@list (@list Z))) ,
  “ (FlatRows flat2 rows1_2 ((@Zlength (@list Z)) (rows1)) number_width ) ”
  &&  “ (PairedPermutation rows rows1_2 lens lens2 ) ”
  &&  “ (SameOutsidePairedRange rows rows1_2 lens lens2 low high ) ”
  &&  “ (GreedySortedRange rows1_2 lens2 low high ) ”
  &&  emp
).

Definition quicksort_numbers_return_wit_3 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z) (rows1_2: (@list (@list Z))) (lens1_2: (@list Z)) (flat1_2: (@list Z))  (PreH1 : (FlatRows flat1_2 rows1_2 count number_width )) (PreH2 : (PairedPermutation rows1 rows1_2 lens1 lens1_2 )) (PreH3 : (SameOutsidePairedRange rows1 rows1_2 lens1 lens1_2 (pivot + 1 ) high )) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1 ) high )) (PreH5 : (pivot < high)) (PreH6 : (pivot <= low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
|--
  EX (rows1_3: (@list (@list Z)))  (lens1_3: (@list Z))  (flat1_3: (@list Z)) ,
  “ (FlatRows flat1_3 rows1_3 count number_width ) ”
  &&  “ (PairedPermutation rows rows1_3 lens lens1_3 ) ”
  &&  “ (SameOutsidePairedRange rows rows1_3 lens lens1_3 low high ) ”
  &&  “ (GreedySortedRange rows1_3 lens1_3 low high ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_3 )
  **  (IntArray.full lengths count lens1_3 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z) (rows1_2: (@list (@list Z))) (lens1_2: (@list Z)) (flat1_2: (@list Z))  (PreH1 : (FlatRows flat1_2 rows1_2 count number_width )) (PreH2 : (PairedPermutation rows1 rows1_2 lens1 lens1_2 )) (PreH3 : (SameOutsidePairedRange rows1 rows1_2 lens1 lens1_2 (pivot + 1 ) high )) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1 ) high )) (PreH5 : (pivot < high)) (PreH6 : (pivot <= low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  EX (rows1_3: (@list (@list Z))) ,
  “ (FlatRows flat1_2 rows1_3 ((@Zlength (@list Z)) (rows1)) number_width ) ”
  &&  “ (PairedPermutation rows rows1_3 lens lens1_2 ) ”
  &&  “ (SameOutsidePairedRange rows rows1_3 lens lens1_2 low high ) ”
  &&  “ (GreedySortedRange rows1_3 lens1_2 low high ) ”
  &&  emp
).

Definition quicksort_numbers_return_wit_4 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (low >= high)) (PreH2 : (0 <= low)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= low)) (PreH8 : (low <= count)) (PreH9 : ((-1) <= high)) (PreH10 : (high < count)) (PreH11 : (1 <= (sum (lens)))) (PreH12 : ((sum (lens)) <= 200)) (PreH13 : (((@Zlength (@list Z)) (rows)) = count)) (PreH14 : (((@Zlength Z) (lens)) = count)) (PreH15 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (1)) lens )) (PreH17 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH22 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  EX (rows1: (@list (@list Z)))  (lens1: (@list Z))  (flat1: (@list Z)) ,
  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1 low high ) ”
  &&  “ (GreedySortedRange rows1 lens1 low high ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (low >= high)) (PreH2 : (0 <= low)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (0 <= low)) (PreH8 : (low <= count)) (PreH9 : ((-1) <= high)) (PreH10 : (high < count)) (PreH11 : (1 <= (sum (lens)))) (PreH12 : ((sum (lens)) <= 200)) (PreH13 : (((@Zlength (@list Z)) (rows)) = count)) (PreH14 : (((@Zlength Z) (lens)) = count)) (PreH15 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH16 : ((@Forall Z) (Z.le (1)) lens )) (PreH17 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH21 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH22 : (FlatRows flat rows count number_width )),
  TT && emp 
|--
  EX (rows1: (@list (@list Z))) ,
  “ (FlatRows flat rows1 ((@Zlength (@list Z)) (rows)) number_width ) ”
  &&  “ (PairedPermutation rows rows1 lens lens ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens low high ) ”
  &&  “ (GreedySortedRange rows1 lens low high ) ”
  &&  emp
).

Definition quicksort_numbers_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z)  (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : (0 <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (@list Z)) (rows)) = count)) (PreH15 : (((@Zlength Z) (lens)) = count)) (PreH16 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH17 : ((@Forall Z) (Z.le (1)) lens )) (PreH18 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH21 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH23 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
|--
  “ (high < count) ”
  &&  “ (low < high) ”
  &&  “ (0 <= low) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= count) ”
  &&  “ ((-1) <= high) ”
  &&  “ (high < count) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (((lengths + (high * sizeof(INT)))) # Int  |-> (Znth high lens 0))
  **  (IntArray.missing_i lengths high 0 count lens )
  **  (IntArray.full numbers (count * number_width ) flat )
.

Definition quicksort_numbers_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (boundary: Z) (scan: Z) (pivot_length: Z)  (PreH1 : (scan < high)) (PreH2 : (0 <= (high * number_width ))) (PreH3 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (0 <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1 ) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH21 : (((@Zlength Z) (lens1)) = count)) (PreH22 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH24 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH27 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (scan < high) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((lengths + (scan * sizeof(INT)))) # Int  |-> (Znth scan lens1 0))
  **  (IntArray.missing_i lengths scan 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat1 )
.

Definition quicksort_numbers_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (position < current_length) ”
  &&  “ (position < total_length) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1 lens1 scan high position ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((numbers + (((scan * number_width ) + position ) * sizeof(INT)))) # Int  |-> (Znth ((scan * number_width ) + position ) flat1 0))
  **  (IntArray.missing_i numbers ((scan * number_width ) + position ) 0 (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z)  (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : (0 <= (scan * number_width ))) (PreH4 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1 ) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH21 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length ))) (PreH27 : (comparison = 0)) (PreH28 : (0 <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (position >= current_length) ”
  &&  “ (position < total_length) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= total_length) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1 lens1 scan high position ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((numbers + (((high * number_width ) + (position - current_length ) ) * sizeof(INT)))) # Int  |-> (Znth ((high * number_width ) + (position - current_length ) ) flat1 0))
  **  (IntArray.missing_i numbers ((high * number_width ) + (position - current_length ) ) 0 (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position < pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (position < pivot_length) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1 lens1 scan high position ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((numbers + (((high * number_width ) + position ) * sizeof(INT)))) # Int  |-> (Znth ((high * number_width ) + position ) flat1 0))
  **  (IntArray.missing_i numbers ((high * number_width ) + position ) 0 (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (scan: Z) (boundary: Z) (pivot_length: Z) (current_length: Z) (total_length: Z) (comparison: Z) (position: Z) (left_digit: Z)  (PreH1 : (position >= pivot_length)) (PreH2 : (0 <= (scan * number_width ))) (PreH3 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1 ) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (current_length = ((@Znth Z) (scan) (lens1) (0)))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length ))) (PreH26 : (comparison = 0)) (PreH27 : (0 <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH31 : (((@Zlength Z) (lens1)) = count)) (PreH32 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH33 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH34 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH35 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH36 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH37 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan )) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position )) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (position >= pivot_length) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ ((low - 1 ) <= boundary) ”
  &&  “ (boundary < scan) ”
  &&  “ (low <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (current_length = ((@Znth Z) (scan) (lens1) (0))) ”
  &&  “ (1 <= current_length) ”
  &&  “ (current_length <= number_width) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (total_length = (current_length + pivot_length )) ”
  &&  “ (comparison = 0) ”
  &&  “ (0 <= position) ”
  &&  “ (position < total_length) ”
  &&  “ (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan ) ”
  &&  “ (ConcatComparePrefix rows1 lens1 scan high position ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((numbers + (((scan * number_width ) + (position - pivot_length ) ) * sizeof(INT)))) # Int  |-> (Znth ((scan * number_width ) + (position - pivot_length ) ) flat1 0))
  **  (IntArray.missing_i numbers ((scan * number_width ) + (position - pivot_length ) ) 0 (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((boundary * number_width ) + column ) * sizeof(INT)))) # Int  |-> (Znth ((boundary * number_width ) + column ) flat_now 0))
  **  (IntArray.missing_i numbers ((boundary * number_width ) + column ) 0 (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((scan * number_width ) + column ) * sizeof(INT)))) # Int  |-> (Znth ((scan * number_width ) + column ) flat_now 0))
  **  (IntArray.missing_i numbers ((scan * number_width ) + column ) 0 (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((boundary * number_width ) + column ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i numbers ((boundary * number_width ) + column ) 0 (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((scan * number_width ) + column ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i numbers ((scan * number_width ) + column ) 0 (count * number_width ) ((@replace_Znth Z) (((boundary * number_width ) + column )) ((Znth ((scan * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (boundary * sizeof(INT)))) # Int  |-> (Znth boundary lens1 0))
  **  (IntArray.missing_i lengths boundary 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_12 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (scan * sizeof(INT)))) # Int  |-> (Znth scan lens1 0))
  **  (IntArray.missing_i lengths scan 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_13 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (boundary * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lengths boundary 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_14 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (boundary: Z) (scan: Z) (column: Z) (pivot_length: Z) (comparison: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (boundary * number_width ))) (PreH3 : (((boundary * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (scan * number_width ))) (PreH5 : (((scan * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (0 <= (high * number_width ))) (PreH7 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : (0 <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : (0 <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH26 : (((@Zlength Z) (lens1)) = count)) (PreH27 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH29 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH30 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH31 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH32 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH33 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan )) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison )) (PreH36 : (comparison > 0)) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width )) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count ((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)) )
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (boundary * number_width )) ”
  &&  “ (((boundary * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (scan * number_width )) ”
  &&  “ (((scan * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= boundary) ”
  &&  “ (boundary <= scan) ”
  &&  “ (scan < high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1 ) scan ) ”
  &&  “ (ConcatCompareOutcome rows_before lens1 scan high comparison ) ”
  &&  “ (comparison > 0) ”
  &&  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (scan * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lengths scan 0 count ((@replace_Znth Z) (boundary) ((Znth scan lens1 0)) (lens1)) )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_15 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((pivot * number_width ) + column ) * sizeof(INT)))) # Int  |-> (Znth ((pivot * number_width ) + column ) flat_now 0))
  **  (IntArray.missing_i numbers ((pivot * number_width ) + column ) 0 (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_16 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((high * number_width ) + column ) * sizeof(INT)))) # Int  |-> (Znth ((high * number_width ) + column ) flat_now 0))
  **  (IntArray.missing_i numbers ((high * number_width ) + column ) 0 (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_17 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((pivot * number_width ) + column ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i numbers ((pivot * number_width ) + column ) 0 (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_18 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column < number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) ((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column < number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((numbers + (((high * number_width ) + column ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i numbers ((high * number_width ) + column ) 0 (count * number_width ) ((@replace_Znth Z) (((pivot * number_width ) + column )) ((Znth ((high * number_width ) + column ) flat_now 0)) (flat_now)) )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_19 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full numbers (count * number_width ) flat_now )
  **  (IntArray.full lengths count lens1 )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot lens1 0))
  **  (IntArray.missing_i lengths pivot 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_20 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (high * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lengths high 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_21 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows_before: (@list (@list Z))) (rows_now: (@list (@list Z))) (lens1: (@list Z)) (flat_now: (@list Z)) (pivot: Z) (column: Z) (pivot_length: Z)  (PreH1 : (column >= number_width)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (0 <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Z) (high) (lens1) (0)))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (@list Z)) (rows_before)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) )) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high )) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width )) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width )),
  (IntArray.full lengths count ((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)) )
  **  (IntArray.full numbers (count * number_width ) flat_now )
|--
  “ (column >= number_width) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= number_width) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (pivot_length = ((@Znth Z) (high) (lens1) (0))) ”
  &&  “ (1 <= pivot_length) ”
  &&  “ (pivot_length <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows_before)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows_before)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows_before) (lens1)) ) ”
  &&  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1 ) high ) ”
  &&  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat_now rows_now count number_width ) ”
  &&  (((lengths + (pivot * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lengths pivot 0 count ((@replace_Znth Z) (high) ((Znth pivot lens1 0)) (lens1)) )
  **  (IntArray.full numbers (count * number_width ) flat_now )
.

Definition quicksort_numbers_partial_solve_wit_22 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot > low)) (PreH2 : (0 <= (pivot * number_width ))) (PreH3 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : (0 <= (high * number_width ))) (PreH5 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (0 <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH28 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH29 : ((sum (lens1)) = (sum (lens)))) (PreH30 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= count) ”
  &&  “ ((-1) <= (pivot - 1 )) ”
  &&  “ ((pivot - 1 ) < count) ”
  &&  “ (1 <= (sum (lens1))) ”
  &&  “ ((sum (lens1)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  “ (pivot > low) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1 low high ) ”
  &&  “ (GreedyPartitionedAt rows1 lens1 low high pivot ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
.

Definition quicksort_numbers_partial_solve_wit_23_pure :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width )) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH6 : (pivot > low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows2) (lens2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows2) (lens2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens2 ) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows2)) ) ”
  &&  “ (((@Zlength Z) (lens2)) = count) ”
  &&  “ (((@Zlength (@list Z)) (rows2)) = count) ”
  &&  “ ((sum (lens2)) <= 200) ”
  &&  “ (1 <= (sum (lens2))) ”
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (1 <= (sum (lens2))) ”
  &&  “ ((sum (lens2)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows2)) = count) ”
  &&  “ (((@Zlength Z) (lens2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows2) (lens2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows2) (lens2)) ) ”
).

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (1 <= (sum (lens2))) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((sum (lens2)) <= 200) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (((@Zlength (@list Z)) (rows2)) = count) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ (((@Zlength Z) (lens2)) = count) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows2)) ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.le (1)) lens2 ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.ge (number_width)) lens2 ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows2) (lens2)) ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_pure_split_goal_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width )) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH16 : (pivot > low)) (PreH17 : (0 <= (pivot * number_width ))) (PreH18 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH19 : (0 <= (high * number_width ))) (PreH20 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : (0 <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH33 : (((@Zlength Z) (lens1)) = count)) (PreH34 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH35 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH36 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH37 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH38 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH39 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH40 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH41 : (PairedPermutation rows rows1 lens lens1 )) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "scan" ) )) # Int  |->_)
  **  ((( &( "boundary" ) )) # Int  |->_)
  **  ((( &( "pivot_length" ) )) # Int  |->_)
|--
  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows2) (lens2)) ) ”
.

Definition quicksort_numbers_partial_solve_wit_23_aux :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (rows2: (@list (@list Z))) (lens2: (@list Z)) (flat2: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width )) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2 )) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) )) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1 ) )) (PreH6 : (pivot > low)) (PreH7 : (0 <= (pivot * number_width ))) (PreH8 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH9 : (0 <= (high * number_width ))) (PreH10 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (0 <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH23 : (((@Zlength Z) (lens1)) = count)) (PreH24 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH26 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH27 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH28 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH29 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH30 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH31 : (PairedPermutation rows rows1 lens lens1 )) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= count) ”
  &&  “ ((-1) <= high) ”
  &&  “ (high < count) ”
  &&  “ (1 <= (sum (lens2))) ”
  &&  “ ((sum (lens2)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows2)) = count) ”
  &&  “ (((@Zlength Z) (lens2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows2) (lens2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows2) (lens2)) ) ”
  &&  “ (FlatRows flat2 rows2 count number_width ) ”
  &&  “ (pivot < high) ”
  &&  “ (FlatRows flat2 rows2 count number_width ) ”
  &&  “ (PairedPermutation rows1 rows2 lens1 lens2 ) ”
  &&  “ (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1 ) ) ”
  &&  “ (GreedySortedRange rows2 lens2 low (pivot - 1 ) ) ”
  &&  “ (pivot > low) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1 low high ) ”
  &&  “ (GreedyPartitionedAt rows1 lens1 low high pivot ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat2 )
  **  (IntArray.full lengths count lens2 )
.

Definition quicksort_numbers_partial_solve_wit_23 := quicksort_numbers_partial_solve_wit_23_pure -> quicksort_numbers_partial_solve_wit_23_aux.

Definition quicksort_numbers_partial_solve_wit_24 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (lengths: Z) (count: Z) (number_width: Z) (low: Z) (high: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (pivot: Z)  (PreH1 : (pivot < high)) (PreH2 : (pivot <= low)) (PreH3 : (0 <= (pivot * number_width ))) (PreH4 : (((pivot * number_width ) + number_width ) <= (count * number_width ))) (PreH5 : (0 <= (high * number_width ))) (PreH6 : (((high * number_width ) + number_width ) <= (count * number_width ))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : (0 <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH19 : (((@Zlength Z) (lens1)) = count)) (PreH20 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH21 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH22 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH25 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH27 : (PairedPermutation rows rows1 lens lens1 )) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high )) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot )) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= count) ”
  &&  “ ((-1) <= high) ”
  &&  “ (high < count) ”
  &&  “ (1 <= (sum (lens1))) ”
  &&  “ ((sum (lens1)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  “ (pivot < high) ”
  &&  “ (pivot <= low) ”
  &&  “ (0 <= (pivot * number_width )) ”
  &&  “ (((pivot * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (0 <= (high * number_width )) ”
  &&  “ (((high * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= low) ”
  &&  “ (low < high) ”
  &&  “ (high < count) ”
  &&  “ (low <= pivot) ”
  &&  “ (pivot <= high) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (SameOutsidePairedRange rows rows1 lens lens1 low high ) ”
  &&  “ (GreedyPartitionedAt rows1 lens1 low high pivot ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
.

(*----- Function concatenating_numbers -----*)

Definition concatenating_numbers_safety_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (@list Z)) (rows)) = count)) (PreH8 : (((@Zlength Z) (lens)) = count)) (PreH9 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH10 : ((@Forall Z) (Z.le (1)) lens )) (PreH11 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH13 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH16 : (FlatRows flat rows count number_width )),
  ((( &( "result_length" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_safety_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (@list Z)) (rows)) = count)) (PreH8 : (((@Zlength Z) (lens)) = count)) (PreH9 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH10 : ((@Forall Z) (Z.le (1)) lens )) (PreH11 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH13 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH16 : (FlatRows flat rows count number_width )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_safety_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ ((count - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count - 1 )) ”
.

Definition concatenating_numbers_safety_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_safety_wit_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_safety_wit_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_safety_wit_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result_length" ) )) # Int  |-> 0)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_safety_wit_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenating_numbers_safety_wit_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (((i * number_width ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * number_width ) + j )) ”
.

Definition concatenating_numbers_safety_wit_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((i * number_width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * number_width )) ”
.

Definition concatenating_numbers_safety_wit_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
|--
  “ ((result_length + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (result_length + 1 )) ”
.

Definition concatenating_numbers_safety_wit_12 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_safety_wit_13 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result_length" ) )) # Int  |-> (result_length + 1 ))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition concatenating_numbers_safety_wit_14 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result_length" ) )) # Int  |-> (result_length + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_safety_wit_15 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j >= (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenating_numbers_safety_wit_16 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j >= (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers)
  **  ((( &( "lengths" ) )) # Ptr  |-> lengths)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "number_width" ) )) # Int  |-> number_width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result_length" ) )) # Int  |-> result_length)
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenating_numbers_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (@list Z)) (rows)) = count)) (PreH8 : (((@Zlength Z) (lens)) = count)) (PreH9 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH10 : ((@Forall Z) (Z.le (1)) lens )) (PreH11 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH13 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH16 : (flat = ((@concat Z) (rows)))) (PreH17 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (IntArray2.full numbers count number_width rows )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (@list Z)) (rows)) = count)) (PreH8 : (((@Zlength Z) (lens)) = count)) (PreH9 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH10 : ((@Forall Z) (Z.le (1)) lens )) (PreH11 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH13 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH16 : (flat = ((@concat Z) (rows)))) (PreH17 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (IntArray2.full numbers count number_width rows )
|--
  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
).

Definition concatenating_numbers_entail_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (@list Z)) (rows)) = count)) (PreH8 : (((@Zlength Z) (lens)) = count)) (PreH9 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH10 : ((@Forall Z) (Z.le (1)) lens )) (PreH11 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH13 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH16 : (flat = ((@concat Z) (rows)))) (PreH17 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (IntArray2.full numbers count number_width rows )
|--
  “ (FlatRows flat rows count number_width ) ”
.

Definition concatenating_numbers_entail_wit_1_split_goal_spatial :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (@list Z)) (rows)) = count)) (PreH8 : (((@Zlength Z) (lens)) = count)) (PreH9 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH10 : ((@Forall Z) (Z.le (1)) lens )) (PreH11 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH13 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH15 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH16 : (flat = ((@concat Z) (rows)))) (PreH17 : ((@Forall Z) (Z.ge (1000000000)) (DecimalRowValues (rows) (lens)) )),
  (IntArray2.full numbers count number_width rows )
|--
  (IntArray.full numbers (count * number_width ) flat )
.

Definition concatenating_numbers_entail_wit_2_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z))  (output: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PairedPermutation rows rows1_2 lens lens1_2 ) ”
  &&  “ (GreedySorted rows1_2 lens1_2 ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (output = (ConcatenatedPrefix (rows1_2) (lens1_2) (0))) ”
  &&  “ (0 = ((@Zlength Z) (output))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  (IntArray.seg result 0 0 output )
  **  (IntArray.undef_seg result 0 (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  TT && emp 
|--
  “ (FlatRows flat1 rows count number_width ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  “ ((@nil Z) = (ConcatenatedPrefix (rows) (lens1) (0))) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (GreedySorted rows lens1 ) ”
  &&  “ (PairedPermutation rows rows lens lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  emp
).

Definition concatenating_numbers_entail_wit_2_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (FlatRows flat1 rows count number_width )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((@nil Z) = (ConcatenatedPrefix (rows) (lens1) (0)))
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((sum (lens1)) = (sum (lens)))
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (GreedySorted rows lens1 )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (PairedPermutation rows rows lens lens1 )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens1)) )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_8 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens1)) )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_9 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((@Forall Z) (Z.ge (number_width)) lens1 )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_10 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  ((@Forall Z) (Z.le (1)) lens1 )
.

Definition concatenating_numbers_entail_wit_2_1_split_goal_11 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z))  (PreH1 : (FlatRows flat1 rows1 count number_width )) (PreH2 : (PairedPermutation rows rows1 lens lens1 )) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 0 (count - 1 ) )) (PreH4 : (GreedySortedRange rows1 lens1 0 (count - 1 ) )) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (@list Z)) (rows)) = count)) (PreH13 : (((@Zlength Z) (lens)) = count)) (PreH14 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (1)) lens )) (PreH16 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH19 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH20 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH21 : (FlatRows flat rows count number_width )),
  (((@Zlength Z) (lens1)) = count)
.

Definition concatenating_numbers_entail_wit_2_2 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  EX (rows1: (@list (@list Z)))  (lens1: (@list Z))  (flat1: (@list Z))  (output: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (GreedySorted rows1 lens1 ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (output = (ConcatenatedPrefix (rows1) (lens1) (0))) ”
  &&  “ (0 = ((@Zlength Z) (output))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 0 output )
  **  (IntArray.undef_seg result 0 (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  TT && emp 
|--
  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  “ ((@nil Z) = (ConcatenatedPrefix (rows) (lens) (0))) ”
  &&  “ (GreedySorted rows lens ) ”
  &&  “ (PairedPermutation rows rows lens lens ) ”
  &&  emp
).

Definition concatenating_numbers_entail_wit_2_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition concatenating_numbers_entail_wit_2_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  ((@nil Z) = (ConcatenatedPrefix (rows) (lens) (0)))
.

Definition concatenating_numbers_entail_wit_2_2_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  (GreedySorted rows lens )
.

Definition concatenating_numbers_entail_wit_2_2_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (count: Z) (number_width: Z)  (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  (PairedPermutation rows rows lens lens )
.

Definition concatenating_numbers_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z))  (output_2: (@list Z)) ,
  “ (0 <= (i * number_width )) ”
  &&  “ (((i * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ ((0 < ((@Znth Z) (i) (lens1_2) (0))) -> (result_length < (sum (lens)))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Znth Z) (i) (lens1_2) (0))) ”
  &&  “ (1 <= ((@Znth Z) (i) (lens1_2) (0))) ”
  &&  “ (((@Znth Z) (i) (lens1_2) (0)) <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PairedPermutation rows rows1_2 lens lens1_2 ) ”
  &&  “ (GreedySorted rows1_2 lens1_2 ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (output_2 = (ConcatenatedOutputPrefix (rows1_2) (lens1_2) (i) (0))) ”
  &&  “ (result_length = ((@Zlength Z) (output_2))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  (IntArray.seg result 0 result_length output_2 )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (result_length = ((@Zlength Z) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) (0))))) ”
  &&  “ (((@Znth Z) (i) (lens1) (0)) <= number_width) ”
  &&  “ (1 <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (0 <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ ((0 < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens)))) ”
  &&  “ (((i * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (0))) ”
  &&  emp
).

Definition concatenating_numbers_entail_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (result_length = ((@Zlength Z) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) (0)))))
.

Definition concatenating_numbers_entail_wit_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (((@Znth Z) (i) (lens1) (0)) <= number_width)
.

Definition concatenating_numbers_entail_wit_3_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (1 <= ((@Znth Z) (i) (lens1) (0)))
.

Definition concatenating_numbers_entail_wit_3_split_goal_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (0 <= ((@Znth Z) (i) (lens1) (0)))
.

Definition concatenating_numbers_entail_wit_3_split_goal_5 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  ((0 < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))
.

Definition concatenating_numbers_entail_wit_3_split_goal_6 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (((i * number_width ) + number_width ) <= (count * number_width ))
.

Definition concatenating_numbers_entail_wit_3_split_goal_7 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (0)))
.

Definition concatenating_numbers_entail_wit_4 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.seg result 0 (result_length + 1 ) ((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z))  (output_2: (@list Z)) ,
  “ (0 <= (i * number_width )) ”
  &&  “ (((i * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ (((j + 1 ) < ((@Znth Z) (i) (lens1_2) (0))) -> ((result_length + 1 ) < (sum (lens)))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Znth Z) (i) (lens1_2) (0))) ”
  &&  “ (1 <= ((@Znth Z) (i) (lens1_2) (0))) ”
  &&  “ (((@Znth Z) (i) (lens1_2) (0)) <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PairedPermutation rows rows1_2 lens lens1_2 ) ”
  &&  “ (GreedySorted rows1_2 lens1_2 ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (output_2 = (ConcatenatedOutputPrefix (rows1_2) (lens1_2) (i) ((j + 1 )))) ”
  &&  “ ((result_length + 1 ) = ((@Zlength Z) (output_2))) ”
  &&  “ (0 <= (result_length + 1 )) ”
  &&  “ ((result_length + 1 ) <= (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  (IntArray.seg result 0 (result_length + 1 ) output_2 )
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ ((result_length + 1 ) = ((@Zlength Z) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1 )))))) ”
  &&  “ (((j + 1 ) < ((@Znth Z) (i) (lens1) (0))) -> ((result_length + 1 ) < (sum (lens)))) ”
  &&  “ (((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) = (ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1 )))) ”
  &&  emp
).

Definition concatenating_numbers_entail_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  ((result_length + 1 ) = ((@Zlength Z) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1 ))))))
.

Definition concatenating_numbers_entail_wit_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (((j + 1 ) < ((@Znth Z) (i) (lens1) (0))) -> ((result_length + 1 ) < (sum (lens))))
.

Definition concatenating_numbers_entail_wit_4_split_goal_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (((@app Z) (output) (((@cons Z) ((Znth ((i * number_width ) + j ) flat1 0)) ((@nil Z))))) = (ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1 ))))
.

Definition concatenating_numbers_entail_wit_5 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j >= (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (rows1_2: (@list (@list Z)))  (lens1_2: (@list Z))  (flat1_2: (@list Z))  (output_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (((@Zlength (@list Z)) (rows1_2)) = count) ”
  &&  “ (((@Zlength Z) (lens1_2)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1_2) (lens1_2)) ) ”
  &&  “ (PairedPermutation rows rows1_2 lens lens1_2 ) ”
  &&  “ (GreedySorted rows1_2 lens1_2 ) ”
  &&  “ ((sum (lens1_2)) = (sum (lens))) ”
  &&  “ (output_2 = (ConcatenatedPrefix (rows1_2) (lens1_2) ((i + 1 )))) ”
  &&  “ (result_length = ((@Zlength Z) (output_2))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (FlatRows flat1_2 rows1_2 count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  (IntArray.seg result 0 result_length output_2 )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j >= (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  TT && emp 
|--
  “ (result_length = ((@Zlength Z) ((ConcatenatedPrefix (rows1) (lens1) ((i + 1 )))))) ”
  &&  “ (output = (ConcatenatedPrefix (rows1) (lens1) ((i + 1 )))) ”
  &&  emp
).

Definition concatenating_numbers_entail_wit_5_split_goal_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j >= (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (result_length = ((@Zlength Z) ((ConcatenatedPrefix (rows1) (lens1) ((i + 1 ))))))
.

Definition concatenating_numbers_entail_wit_5_split_goal_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (count: Z) (number_width: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j >= (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (output = (ConcatenatedPrefix (rows1) (lens1) ((i + 1 ))))
.

Definition concatenating_numbers_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (lens1_2: (@list Z))  (rows1_2: (@list (@list Z)))  (output_2: (@list Z)) ,
  “ (result = result) ”
  &&  “ (LargestConcatenation rows lens output_2 ) ”
  &&  (IntArray2.full numbers count number_width rows1_2 )
  **  (IntArray.full lengths count lens1_2 )
  **  (IntArray.full result (sum (lens)) output_2 )
) \/
(
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (result_length: Z)  (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (0 <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH11 : (((@Zlength Z) (lens1)) = count)) (PreH12 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH13 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH14 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH17 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH18 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH19 : (PairedPermutation rows rows1 lens lens1 )) (PreH20 : (GreedySorted rows1 lens1 )) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Z) (output)))) (PreH24 : (0 <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  EX (rows1_2: (@list (@list Z)))  (output_2: (@list Z)) ,
  “ (LargestConcatenation rows lens output_2 ) ”
  &&  (IntArray2.full numbers count number_width rows1_2 )
  **  (IntArray.full result (sum (lens)) output_2 )
).

Definition concatenating_numbers_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (flat: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z)  (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (@list Z)) (rows)) = count)) (PreH9 : (((@Zlength Z) (lens)) = count)) (PreH10 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) )) (PreH11 : ((@Forall Z) (Z.le (1)) lens )) (PreH12 : ((@Forall Z) (Z.ge (number_width)) lens )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH14 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) )) (PreH15 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) )) (PreH16 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) )) (PreH17 : (FlatRows flat rows count number_width )),
  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
|--
  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ ((-1) <= (count - 1 )) ”
  &&  “ ((count - 1 ) < count) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  “ (count > 1) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = count) ”
  &&  “ (((@Zlength Z) (lens)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows) (lens)) ) ”
  &&  “ (FlatRows flat rows count number_width ) ”
  &&  (IntArray.full numbers (count * number_width ) flat )
  **  (IntArray.full lengths count lens )
  **  (IntArray.undef_full result (sum (lens)) )
.

Definition concatenating_numbers_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (0 <= (i * number_width ))) (PreH2 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH3 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (1 <= (sum (lens)))) (PreH9 : ((sum (lens)) <= 200)) (PreH10 : (0 <= i)) (PreH11 : (i < count)) (PreH12 : (0 <= j)) (PreH13 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH14 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH16 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH17 : (((@Zlength Z) (lens1)) = count)) (PreH18 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH19 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH20 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH22 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH24 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : (PairedPermutation rows rows1 lens lens1 )) (PreH26 : (GreedySorted rows1 lens1 )) (PreH27 : ((sum (lens1)) = (sum (lens)))) (PreH28 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH29 : (result_length = ((@Zlength Z) (output)))) (PreH30 : (0 <= result_length)) (PreH31 : (result_length <= (sum (lens)))) (PreH32 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (0 <= (i * number_width )) ”
  &&  “ (((i * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens)))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (1 <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (((@Znth Z) (i) (lens1) (0)) <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (GreedySorted rows1 lens1 ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j))) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((lengths + (i * sizeof(INT)))) # Int  |-> (Znth i lens1 0))
  **  (IntArray.missing_i lengths i 0 count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
.

Definition concatenating_numbers_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full lengths count lens1 )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (j < (Znth i lens1 0)) ”
  &&  “ (0 <= (i * number_width )) ”
  &&  “ (((i * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens)))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (1 <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (((@Znth Z) (i) (lens1) (0)) <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (GreedySorted rows1 lens1 ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j))) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((numbers + (((i * number_width ) + j ) * sizeof(INT)))) # Int  |-> (Znth ((i * number_width ) + j ) flat1 0))
  **  (IntArray.missing_i numbers ((i * number_width ) + j ) 0 (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
.

Definition concatenating_numbers_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (lens: (@list Z)) (numbers: Z) (count: Z) (number_width: Z) (lengths: Z) (result: Z) (rows1: (@list (@list Z))) (lens1: (@list Z)) (flat1: (@list Z)) (output: (@list Z)) (i: Z) (j: Z) (result_length: Z)  (PreH1 : (j < (Znth i lens1 0))) (PreH2 : (0 <= (i * number_width ))) (PreH3 : (((i * number_width ) + number_width ) <= (count * number_width ))) (PreH4 : ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (0 <= i)) (PreH12 : (i < count)) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Znth Z) (i) (lens1) (0)))) (PreH15 : (1 <= ((@Znth Z) (i) (lens1) (0)))) (PreH16 : (((@Znth Z) (i) (lens1) (0)) <= number_width)) (PreH17 : (((@Zlength (@list Z)) (rows1)) = count)) (PreH18 : (((@Zlength Z) (lens1)) = count)) (PreH19 : ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) )) (PreH20 : ((@Forall Z) (Z.le (1)) lens1 )) (PreH21 : ((@Forall Z) (Z.ge (number_width)) lens1 )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH23 : ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) )) (PreH24 : ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) )) (PreH25 : ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) )) (PreH26 : (PairedPermutation rows rows1 lens lens1 )) (PreH27 : (GreedySorted rows1 lens1 )) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Z) (output)))) (PreH31 : (0 <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width )),
  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
  **  (IntArray.undef_seg result result_length (sum (lens)) )
|--
  “ (j < (Znth i lens1 0)) ”
  &&  “ (0 <= (i * number_width )) ”
  &&  “ (((i * number_width ) + number_width ) <= (count * number_width )) ”
  &&  “ ((j < ((@Znth Z) (i) (lens1) (0))) -> (result_length < (sum (lens)))) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 20) ”
  &&  “ (1 <= number_width) ”
  &&  “ (number_width <= 10) ”
  &&  “ (1 <= (sum (lens))) ”
  &&  “ ((sum (lens)) <= 200) ”
  &&  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (1 <= ((@Znth Z) (i) (lens1) (0))) ”
  &&  “ (((@Znth Z) (i) (lens1) (0)) <= number_width) ”
  &&  “ (((@Zlength (@list Z)) (rows1)) = count) ”
  &&  “ (((@Zlength Z) (lens1)) = count) ”
  &&  “ ((@Forall Z) ((@eq Z) (number_width)) ((@map (@list Z) Z) ((@Zlength Z)) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.ge (number_width)) lens1 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) ((@map (@list Z) Z) (((@hd Z) (0))) (rows1)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) (concatenate_rows (rows1) (lens1)) ) ”
  &&  “ (PairedPermutation rows rows1 lens lens1 ) ”
  &&  “ (GreedySorted rows1 lens1 ) ”
  &&  “ ((sum (lens1)) = (sum (lens))) ”
  &&  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j))) ”
  &&  “ (result_length = ((@Zlength Z) (output))) ”
  &&  “ (0 <= result_length) ”
  &&  “ (result_length <= (sum (lens))) ”
  &&  “ (FlatRows flat1 rows1 count number_width ) ”
  &&  (((result + (result_length * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg result (result_length + 1 ) (sum (lens)) )
  **  (IntArray.full numbers (count * number_width ) flat1 )
  **  (IntArray.full lengths count lens1 )
  **  (IntArray.seg result 0 result_length output )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_quicksort_numbers_safety_wit_1 : quicksort_numbers_safety_wit_1.
Axiom proof_of_quicksort_numbers_safety_wit_2 : quicksort_numbers_safety_wit_2.
Axiom proof_of_quicksort_numbers_safety_wit_3 : quicksort_numbers_safety_wit_3.
Axiom proof_of_quicksort_numbers_safety_wit_4 : quicksort_numbers_safety_wit_4.
Axiom proof_of_quicksort_numbers_safety_wit_5 : quicksort_numbers_safety_wit_5.
Axiom proof_of_quicksort_numbers_safety_wit_6 : quicksort_numbers_safety_wit_6.
Axiom proof_of_quicksort_numbers_safety_wit_7 : quicksort_numbers_safety_wit_7.
Axiom proof_of_quicksort_numbers_safety_wit_8 : quicksort_numbers_safety_wit_8.
Axiom proof_of_quicksort_numbers_safety_wit_9 : quicksort_numbers_safety_wit_9.
Axiom proof_of_quicksort_numbers_safety_wit_10 : quicksort_numbers_safety_wit_10.
Axiom proof_of_quicksort_numbers_safety_wit_11 : quicksort_numbers_safety_wit_11.
Axiom proof_of_quicksort_numbers_safety_wit_12 : quicksort_numbers_safety_wit_12.
Axiom proof_of_quicksort_numbers_safety_wit_13 : quicksort_numbers_safety_wit_13.
Axiom proof_of_quicksort_numbers_safety_wit_14 : quicksort_numbers_safety_wit_14.
Axiom proof_of_quicksort_numbers_safety_wit_15 : quicksort_numbers_safety_wit_15.
Axiom proof_of_quicksort_numbers_safety_wit_16 : quicksort_numbers_safety_wit_16.
Axiom proof_of_quicksort_numbers_safety_wit_17 : quicksort_numbers_safety_wit_17.
Axiom proof_of_quicksort_numbers_safety_wit_18 : quicksort_numbers_safety_wit_18.
Axiom proof_of_quicksort_numbers_safety_wit_19 : quicksort_numbers_safety_wit_19.
Axiom proof_of_quicksort_numbers_safety_wit_20 : quicksort_numbers_safety_wit_20.
Axiom proof_of_quicksort_numbers_safety_wit_21 : quicksort_numbers_safety_wit_21.
Axiom proof_of_quicksort_numbers_safety_wit_22 : quicksort_numbers_safety_wit_22.
Axiom proof_of_quicksort_numbers_safety_wit_23 : quicksort_numbers_safety_wit_23.
Axiom proof_of_quicksort_numbers_safety_wit_24 : quicksort_numbers_safety_wit_24.
Axiom proof_of_quicksort_numbers_safety_wit_25 : quicksort_numbers_safety_wit_25.
Axiom proof_of_quicksort_numbers_safety_wit_26 : quicksort_numbers_safety_wit_26.
Axiom proof_of_quicksort_numbers_safety_wit_27 : quicksort_numbers_safety_wit_27.
Axiom proof_of_quicksort_numbers_safety_wit_28 : quicksort_numbers_safety_wit_28.
Axiom proof_of_quicksort_numbers_safety_wit_29 : quicksort_numbers_safety_wit_29.
Axiom proof_of_quicksort_numbers_safety_wit_30 : quicksort_numbers_safety_wit_30.
Axiom proof_of_quicksort_numbers_safety_wit_31 : quicksort_numbers_safety_wit_31.
Axiom proof_of_quicksort_numbers_safety_wit_32 : quicksort_numbers_safety_wit_32.
Axiom proof_of_quicksort_numbers_safety_wit_33 : quicksort_numbers_safety_wit_33.
Axiom proof_of_quicksort_numbers_safety_wit_34 : quicksort_numbers_safety_wit_34.
Axiom proof_of_quicksort_numbers_safety_wit_35 : quicksort_numbers_safety_wit_35.
Axiom proof_of_quicksort_numbers_safety_wit_36 : quicksort_numbers_safety_wit_36.
Axiom proof_of_quicksort_numbers_safety_wit_37 : quicksort_numbers_safety_wit_37.
Axiom proof_of_quicksort_numbers_safety_wit_38 : quicksort_numbers_safety_wit_38.
Axiom proof_of_quicksort_numbers_safety_wit_39 : quicksort_numbers_safety_wit_39.
Axiom proof_of_quicksort_numbers_safety_wit_40 : quicksort_numbers_safety_wit_40.
Axiom proof_of_quicksort_numbers_safety_wit_41 : quicksort_numbers_safety_wit_41.
Axiom proof_of_quicksort_numbers_safety_wit_42 : quicksort_numbers_safety_wit_42.
Axiom proof_of_quicksort_numbers_safety_wit_43 : quicksort_numbers_safety_wit_43.
Axiom proof_of_quicksort_numbers_safety_wit_44 : quicksort_numbers_safety_wit_44.
Axiom proof_of_quicksort_numbers_safety_wit_45 : quicksort_numbers_safety_wit_45.
Axiom proof_of_quicksort_numbers_safety_wit_46 : quicksort_numbers_safety_wit_46.
Axiom proof_of_quicksort_numbers_safety_wit_47 : quicksort_numbers_safety_wit_47.
Axiom proof_of_quicksort_numbers_safety_wit_48 : quicksort_numbers_safety_wit_48.
Axiom proof_of_quicksort_numbers_safety_wit_49 : quicksort_numbers_safety_wit_49.
Axiom proof_of_quicksort_numbers_safety_wit_50 : quicksort_numbers_safety_wit_50.
Axiom proof_of_quicksort_numbers_safety_wit_51 : quicksort_numbers_safety_wit_51.
Axiom proof_of_quicksort_numbers_safety_wit_52 : quicksort_numbers_safety_wit_52.
Axiom proof_of_quicksort_numbers_safety_wit_53 : quicksort_numbers_safety_wit_53.
Axiom proof_of_quicksort_numbers_safety_wit_54 : quicksort_numbers_safety_wit_54.
Axiom proof_of_quicksort_numbers_safety_wit_55 : quicksort_numbers_safety_wit_55.
Axiom proof_of_quicksort_numbers_safety_wit_56 : quicksort_numbers_safety_wit_56.
Axiom proof_of_quicksort_numbers_safety_wit_57 : quicksort_numbers_safety_wit_57.
Axiom proof_of_quicksort_numbers_entail_wit_1 : quicksort_numbers_entail_wit_1.
Axiom proof_of_quicksort_numbers_entail_wit_2 : quicksort_numbers_entail_wit_2.
Axiom proof_of_quicksort_numbers_entail_wit_3_1 : quicksort_numbers_entail_wit_3_1.
Axiom proof_of_quicksort_numbers_entail_wit_3_2 : quicksort_numbers_entail_wit_3_2.
Axiom proof_of_quicksort_numbers_entail_wit_4_1 : quicksort_numbers_entail_wit_4_1.
Axiom proof_of_quicksort_numbers_entail_wit_4_2 : quicksort_numbers_entail_wit_4_2.
Axiom proof_of_quicksort_numbers_entail_wit_5 : quicksort_numbers_entail_wit_5.
Axiom proof_of_quicksort_numbers_entail_wit_6_1 : quicksort_numbers_entail_wit_6_1.
Axiom proof_of_quicksort_numbers_entail_wit_6_2 : quicksort_numbers_entail_wit_6_2.
Axiom proof_of_quicksort_numbers_entail_wit_7 : quicksort_numbers_entail_wit_7.
Axiom proof_of_quicksort_numbers_entail_wit_8 : quicksort_numbers_entail_wit_8.
Axiom proof_of_quicksort_numbers_entail_wit_9_1 : quicksort_numbers_entail_wit_9_1.
Axiom proof_of_quicksort_numbers_entail_wit_9_2 : quicksort_numbers_entail_wit_9_2.
Axiom proof_of_quicksort_numbers_entail_wit_10 : quicksort_numbers_entail_wit_10.
Axiom proof_of_quicksort_numbers_entail_wit_11 : quicksort_numbers_entail_wit_11.
Axiom proof_of_quicksort_numbers_entail_wit_12 : quicksort_numbers_entail_wit_12.
Axiom proof_of_quicksort_numbers_entail_wit_13 : quicksort_numbers_entail_wit_13.
Axiom proof_of_quicksort_numbers_return_wit_1 : quicksort_numbers_return_wit_1.
Axiom proof_of_quicksort_numbers_return_wit_2 : quicksort_numbers_return_wit_2.
Axiom proof_of_quicksort_numbers_return_wit_3 : quicksort_numbers_return_wit_3.
Axiom proof_of_quicksort_numbers_return_wit_4 : quicksort_numbers_return_wit_4.
Axiom proof_of_quicksort_numbers_partial_solve_wit_1 : quicksort_numbers_partial_solve_wit_1.
Axiom proof_of_quicksort_numbers_partial_solve_wit_2 : quicksort_numbers_partial_solve_wit_2.
Axiom proof_of_quicksort_numbers_partial_solve_wit_3 : quicksort_numbers_partial_solve_wit_3.
Axiom proof_of_quicksort_numbers_partial_solve_wit_4 : quicksort_numbers_partial_solve_wit_4.
Axiom proof_of_quicksort_numbers_partial_solve_wit_5 : quicksort_numbers_partial_solve_wit_5.
Axiom proof_of_quicksort_numbers_partial_solve_wit_6 : quicksort_numbers_partial_solve_wit_6.
Axiom proof_of_quicksort_numbers_partial_solve_wit_7 : quicksort_numbers_partial_solve_wit_7.
Axiom proof_of_quicksort_numbers_partial_solve_wit_8 : quicksort_numbers_partial_solve_wit_8.
Axiom proof_of_quicksort_numbers_partial_solve_wit_9 : quicksort_numbers_partial_solve_wit_9.
Axiom proof_of_quicksort_numbers_partial_solve_wit_10 : quicksort_numbers_partial_solve_wit_10.
Axiom proof_of_quicksort_numbers_partial_solve_wit_11 : quicksort_numbers_partial_solve_wit_11.
Axiom proof_of_quicksort_numbers_partial_solve_wit_12 : quicksort_numbers_partial_solve_wit_12.
Axiom proof_of_quicksort_numbers_partial_solve_wit_13 : quicksort_numbers_partial_solve_wit_13.
Axiom proof_of_quicksort_numbers_partial_solve_wit_14 : quicksort_numbers_partial_solve_wit_14.
Axiom proof_of_quicksort_numbers_partial_solve_wit_15 : quicksort_numbers_partial_solve_wit_15.
Axiom proof_of_quicksort_numbers_partial_solve_wit_16 : quicksort_numbers_partial_solve_wit_16.
Axiom proof_of_quicksort_numbers_partial_solve_wit_17 : quicksort_numbers_partial_solve_wit_17.
Axiom proof_of_quicksort_numbers_partial_solve_wit_18 : quicksort_numbers_partial_solve_wit_18.
Axiom proof_of_quicksort_numbers_partial_solve_wit_19 : quicksort_numbers_partial_solve_wit_19.
Axiom proof_of_quicksort_numbers_partial_solve_wit_20 : quicksort_numbers_partial_solve_wit_20.
Axiom proof_of_quicksort_numbers_partial_solve_wit_21 : quicksort_numbers_partial_solve_wit_21.
Axiom proof_of_quicksort_numbers_partial_solve_wit_22 : quicksort_numbers_partial_solve_wit_22.
Axiom proof_of_quicksort_numbers_partial_solve_wit_23_pure : quicksort_numbers_partial_solve_wit_23_pure.
Axiom proof_of_quicksort_numbers_partial_solve_wit_23 : quicksort_numbers_partial_solve_wit_23.
Axiom proof_of_quicksort_numbers_partial_solve_wit_24 : quicksort_numbers_partial_solve_wit_24.
Axiom proof_of_concatenating_numbers_safety_wit_1 : concatenating_numbers_safety_wit_1.
Axiom proof_of_concatenating_numbers_safety_wit_2 : concatenating_numbers_safety_wit_2.
Axiom proof_of_concatenating_numbers_safety_wit_3 : concatenating_numbers_safety_wit_3.
Axiom proof_of_concatenating_numbers_safety_wit_4 : concatenating_numbers_safety_wit_4.
Axiom proof_of_concatenating_numbers_safety_wit_5 : concatenating_numbers_safety_wit_5.
Axiom proof_of_concatenating_numbers_safety_wit_6 : concatenating_numbers_safety_wit_6.
Axiom proof_of_concatenating_numbers_safety_wit_7 : concatenating_numbers_safety_wit_7.
Axiom proof_of_concatenating_numbers_safety_wit_8 : concatenating_numbers_safety_wit_8.
Axiom proof_of_concatenating_numbers_safety_wit_9 : concatenating_numbers_safety_wit_9.
Axiom proof_of_concatenating_numbers_safety_wit_10 : concatenating_numbers_safety_wit_10.
Axiom proof_of_concatenating_numbers_safety_wit_11 : concatenating_numbers_safety_wit_11.
Axiom proof_of_concatenating_numbers_safety_wit_12 : concatenating_numbers_safety_wit_12.
Axiom proof_of_concatenating_numbers_safety_wit_13 : concatenating_numbers_safety_wit_13.
Axiom proof_of_concatenating_numbers_safety_wit_14 : concatenating_numbers_safety_wit_14.
Axiom proof_of_concatenating_numbers_safety_wit_15 : concatenating_numbers_safety_wit_15.
Axiom proof_of_concatenating_numbers_safety_wit_16 : concatenating_numbers_safety_wit_16.
Axiom proof_of_concatenating_numbers_entail_wit_1 : concatenating_numbers_entail_wit_1.
Axiom proof_of_concatenating_numbers_entail_wit_2_1 : concatenating_numbers_entail_wit_2_1.
Axiom proof_of_concatenating_numbers_entail_wit_2_2 : concatenating_numbers_entail_wit_2_2.
Axiom proof_of_concatenating_numbers_entail_wit_3 : concatenating_numbers_entail_wit_3.
Axiom proof_of_concatenating_numbers_entail_wit_4 : concatenating_numbers_entail_wit_4.
Axiom proof_of_concatenating_numbers_entail_wit_5 : concatenating_numbers_entail_wit_5.
Axiom proof_of_concatenating_numbers_return_wit_1 : concatenating_numbers_return_wit_1.
Axiom proof_of_concatenating_numbers_partial_solve_wit_1 : concatenating_numbers_partial_solve_wit_1.
Axiom proof_of_concatenating_numbers_partial_solve_wit_2 : concatenating_numbers_partial_solve_wit_2.
Axiom proof_of_concatenating_numbers_partial_solve_wit_3 : concatenating_numbers_partial_solve_wit_3.
Axiom proof_of_concatenating_numbers_partial_solve_wit_4 : concatenating_numbers_partial_solve_wit_4.

End VC_Correct.
