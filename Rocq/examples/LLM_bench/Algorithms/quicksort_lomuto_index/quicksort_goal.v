From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.
Local Open Scope sac.

Module Specs.
Module quicksort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort.
Module quicksort_range.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) =>
  (“ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as left), (_ as right)))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort_range.
Module partition.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as low), (_ as high)))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as low), (_ as high)))) retval =>
  (EX (l1: (@list Z)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ (partitioned_at l1 low high retval ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End partition.
Module swap.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as arr), ((_ as i), (_ as j))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as i), (_ as j))) (_ : unit) =>
  ((IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))) )))
  F.
End swap.
End Specs.

Module FnPtrSpec.
Module quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End quicksort.
Module quicksort_range.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_range" ) ) Specs.quicksort_range.default.
End quicksort_range.
Module partition.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition" ) ) Specs.partition.default.
End partition.
Module swap.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.default.
End swap.
End FnPtrSpec.

(*----- Function swap -----*)

Definition swap_return_wit_1 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth j l 0)) (l)))) )
|--
  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))) )
.

Definition swap_partial_solve_wit_1 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)),
  (IntArray.full arr n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i arr i 0 n l )
.

Definition swap_partial_solve_wit_2 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)),
  (IntArray.full arr n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l 0))
  **  (IntArray.missing_i arr j 0 n l )
.

Definition swap_partial_solve_wit_3 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)),
  (IntArray.full arr n l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr i 0 n l )
.

Definition swap_partial_solve_wit_4 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)),
  (IntArray.full arr n ((@replace_Znth Z) (i) ((Znth j l 0)) (l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr j 0 n ((@replace_Znth Z) (i) ((Znth j l 0)) (l)) )
.

(*----- Function partition -----*)

Definition partition_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full arr n l )
  **  ((( &( "pivot" ) )) # Int  |-> (Znth high l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full arr n l )
  **  ((( &( "pivot" ) )) # Int  |-> (Znth high l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_safety_wit_8 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_9 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_10 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_11 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_12 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_entail_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)),
  ((( &( "j" ) )) # Int  |-> low)
  **  ((( &( "i" ) )) # Int  |-> (low - 1 ))
  **  (IntArray.full arr n l )
  **  ((( &( "pivot" ) )) # Int  |-> (Znth high l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  EX (l1: (@list Z))  (pivot: Z)  (i: Z)  (j: Z) ,
  “ (pivot = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((Znth high l1 0) = pivot) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  TT && emp 
|--
  “ ((@Forall Z) (Z.lt ((Znth high l 0))) ((@sublist Z) (((low - 1 ) + 1 )) (low) (l)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((Znth high l 0))) ((@sublist Z) (low) (((low - 1 ) + 1 )) (l)) ) ”
  &&  “ (same_outside_range l l low high ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition partition_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  ((@Forall Z) (Z.lt ((Znth high l 0))) ((@sublist Z) (((low - 1 ) + 1 )) (low) (l)) )
.

Definition partition_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  ((@Forall Z) (Z.ge ((Znth high l 0))) ((@sublist Z) (low) (((low - 1 ) + 1 )) (l)) )
.

Definition partition_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  (same_outside_range l l low high )
.

Definition partition_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  (Permutation l l )
.

Definition partition_entail_wit_2_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i_2) ”
  &&  “ (i_2 < j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((Znth high l1_2 0) = pivot_2) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) ((i_2 + 1 )) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot_2)) ((@sublist Z) ((i_2 + 1 )) (j_2) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = n)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) (((i + 1 ) + 1 )) ((j + 1 )) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (((i + 1 ) + 1 )) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) ) ”
  &&  “ ((Znth high ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) 0) = pivot) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) ) ”
  &&  emp
).

Definition partition_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = n)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) (((i + 1 ) + 1 )) ((j + 1 )) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) )
.

Definition partition_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = n)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (((i + 1 ) + 1 )) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) )
.

Definition partition_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = n)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((Znth high ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) 0) = pivot)
.

Definition partition_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = n)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) low high )
.

Definition partition_entail_wit_2_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = n)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (Permutation l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
.

Definition partition_entail_wit_2_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i_2) ”
  &&  “ (i_2 < j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((Znth high l1_2 0) = pivot_2) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) ((i_2 + 1 )) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot_2)) ((@sublist Z) ((i_2 + 1 )) (j_2) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : ((Znth j l1 0) > pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) ((j + 1 )) (l1)) ) ”
  &&  emp
).

Definition partition_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : ((Znth j l1 0) > pivot)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) ((j + 1 )) (l1)) )
.

Definition partition_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
|--
  EX (l1_2: (@list Z)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ (partitioned_at l1_2 low high (i + 1 ) ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = n)) (PreH2 : (j >= high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high (i + 1 ) ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) ) ”
  &&  emp
).

Definition partition_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = n)) (PreH2 : (j >= high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (partitioned_at ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high (i + 1 ) )
.

Definition partition_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = n)) (PreH2 : (j >= high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high )
.

Definition partition_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = n)) (PreH2 : (j >= high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (Permutation l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) )
.

Definition partition_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)),
  (IntArray.full arr n l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (((arr + (high * sizeof(INT)))) # Int  |-> (Znth high l 0))
  **  (IntArray.missing_i arr high 0 n l )
.

Definition partition_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (j < high) ”
  &&  “ (pivot = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((Znth high l1 0) = pivot) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) ) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l1 0))
  **  (IntArray.missing_i arr j 0 n l1 )
.

Definition partition_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ ((Znth j l1 0) <= pivot) ”
  &&  “ (j < high) ”
  &&  “ (pivot = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((Znth high l1 0) = pivot) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) ) ”
  &&  (IntArray.full arr n l1 )
.

Definition partition_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= high) ”
  &&  “ (high < n) ”
  &&  “ (j >= high) ”
  &&  “ (pivot = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((Znth high l1 0) = pivot) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) ) ”
  &&  (IntArray.full arr n l1 )
.

(*----- Function quicksort_range -----*)

Definition quicksort_range_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_range_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ False ”
.

Definition quicksort_range_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_range_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_range_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (IntArray.full arr n l1_3 )
|--
  EX (l1_4: (@list Z)) ,
  “ (Permutation l l1_4 ) ”
  &&  “ (same_outside_range l l1_4 left right ) ”
  &&  “ (range_nondecreasing l1_4 left right ) ”
  &&  (IntArray.full arr n l1_4 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_3 left right ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (Permutation l l1_3 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)),
  (range_nondecreasing l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)),
  (same_outside_range l l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > left)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (0 <= n)) (PreH17 : (0 <= left)) (PreH18 : ((-1) <= right)) (PreH19 : (right < n)),
  (Permutation l l1_3 )
.

Definition quicksort_range_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (retval <= left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (retval <= left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (retval <= left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < right)) (PreH6 : (retval <= left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= right)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= right)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= right)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= right)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > left)) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (left < right)) (PreH13 : (0 <= n)) (PreH14 : (0 <= left)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_4 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (left >= right)) (PreH3 : (0 <= n)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l left right ) ”
  &&  “ (same_outside_range l l left right ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition quicksort_range_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (left >= right)) (PreH3 : (0 <= n)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)),
  (range_nondecreasing l left right )
.

Definition quicksort_range_return_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (left >= right)) (PreH3 : (0 <= n)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)),
  (same_outside_range l l left right )
.

Definition quicksort_range_return_wit_4_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (left >= right)) (PreH3 : (0 <= n)) (PreH4 : (0 <= left)) (PreH5 : ((-1) <= right)) (PreH6 : (right < n)),
  (Permutation l l )
.

Definition quicksort_range_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (IntArray.full arr n l )
|--
  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )
.

Definition quicksort_range_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
|--
  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1 )
.

Definition quicksort_range_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  “ (0 <= n) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (retval < right) ”
  &&  “ (Permutation l1 l1_2 ) ”
  &&  “ (same_outside_range l1 l1_2 left (retval - 1 ) ) ”
  &&  “ (range_nondecreasing l1_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1_2 )
.

Definition quicksort_range_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
|--
  “ (0 <= n) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1 )
.

(*----- Function quicksort -----*)

Definition quicksort_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition quicksort_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (l1: (@list Z))  (PreH1 : (Permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (Permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (Permutation l l1 )) (PreH3 : (same_outside_range l l1 0 (n - 1 ) )) (PreH4 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)),
  TT && emp 
|--
  “ (increasing l1 ) ”
  &&  emp
).

Definition quicksort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (Permutation l l1 )) (PreH3 : (same_outside_range l l1 0 (n - 1 ) )) (PreH4 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)),
  (increasing l1 )
.

Definition quicksort_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  (IntArray.full arr n l )
|--
  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
.

Module Type VC_Correct.


Axiom proof_of_swap_return_wit_1 : swap_return_wit_1.
Axiom proof_of_swap_partial_solve_wit_1 : swap_partial_solve_wit_1.
Axiom proof_of_swap_partial_solve_wit_2 : swap_partial_solve_wit_2.
Axiom proof_of_swap_partial_solve_wit_3 : swap_partial_solve_wit_3.
Axiom proof_of_swap_partial_solve_wit_4 : swap_partial_solve_wit_4.
Axiom proof_of_partition_safety_wit_1 : partition_safety_wit_1.
Axiom proof_of_partition_safety_wit_2 : partition_safety_wit_2.
Axiom proof_of_partition_safety_wit_3 : partition_safety_wit_3.
Axiom proof_of_partition_safety_wit_4 : partition_safety_wit_4.
Axiom proof_of_partition_safety_wit_5 : partition_safety_wit_5.
Axiom proof_of_partition_safety_wit_6 : partition_safety_wit_6.
Axiom proof_of_partition_safety_wit_7 : partition_safety_wit_7.
Axiom proof_of_partition_safety_wit_8 : partition_safety_wit_8.
Axiom proof_of_partition_safety_wit_9 : partition_safety_wit_9.
Axiom proof_of_partition_safety_wit_10 : partition_safety_wit_10.
Axiom proof_of_partition_safety_wit_11 : partition_safety_wit_11.
Axiom proof_of_partition_safety_wit_12 : partition_safety_wit_12.
Axiom proof_of_partition_entail_wit_1 : partition_entail_wit_1.
Axiom proof_of_partition_entail_wit_2_1 : partition_entail_wit_2_1.
Axiom proof_of_partition_entail_wit_2_2 : partition_entail_wit_2_2.
Axiom proof_of_partition_return_wit_1 : partition_return_wit_1.
Axiom proof_of_partition_partial_solve_wit_1 : partition_partial_solve_wit_1.
Axiom proof_of_partition_partial_solve_wit_2 : partition_partial_solve_wit_2.
Axiom proof_of_partition_partial_solve_wit_3 : partition_partial_solve_wit_3.
Axiom proof_of_partition_partial_solve_wit_4 : partition_partial_solve_wit_4.
Axiom proof_of_quicksort_range_safety_wit_1 : quicksort_range_safety_wit_1.
Axiom proof_of_quicksort_range_safety_wit_2 : quicksort_range_safety_wit_2.
Axiom proof_of_quicksort_range_safety_wit_3 : quicksort_range_safety_wit_3.
Axiom proof_of_quicksort_range_safety_wit_4 : quicksort_range_safety_wit_4.
Axiom proof_of_quicksort_range_safety_wit_5 : quicksort_range_safety_wit_5.
Axiom proof_of_quicksort_range_safety_wit_6 : quicksort_range_safety_wit_6.
Axiom proof_of_quicksort_range_safety_wit_7 : quicksort_range_safety_wit_7.
Axiom proof_of_quicksort_range_return_wit_1 : quicksort_range_return_wit_1.
Axiom proof_of_quicksort_range_return_wit_2 : quicksort_range_return_wit_2.
Axiom proof_of_quicksort_range_return_wit_3 : quicksort_range_return_wit_3.
Axiom proof_of_quicksort_range_return_wit_4 : quicksort_range_return_wit_4.
Axiom proof_of_quicksort_range_partial_solve_wit_1 : quicksort_range_partial_solve_wit_1.
Axiom proof_of_quicksort_range_partial_solve_wit_2 : quicksort_range_partial_solve_wit_2.
Axiom proof_of_quicksort_range_partial_solve_wit_3 : quicksort_range_partial_solve_wit_3.
Axiom proof_of_quicksort_range_partial_solve_wit_4 : quicksort_range_partial_solve_wit_4.
Axiom proof_of_quicksort_safety_wit_1 : quicksort_safety_wit_1.
Axiom proof_of_quicksort_safety_wit_2 : quicksort_safety_wit_2.
Axiom proof_of_quicksort_safety_wit_3 : quicksort_safety_wit_3.
Axiom proof_of_quicksort_return_wit_1 : quicksort_return_wit_1.
Axiom proof_of_quicksort_partial_solve_wit_1 : quicksort_partial_solve_wit_1.

End VC_Correct.
