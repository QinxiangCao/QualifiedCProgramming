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
  (“ (0 <= n) ”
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
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as arr), ((_ as left), (_ as right))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as left), (_ as right))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort_range.
Module partition.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as low), (_ as high))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as low), (_ as high))) retval =>
  (EX (l1: (@list Z)) ,
  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ (partitioned_at l1 low high retval ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End partition.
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
End FnPtrSpec.

(*----- Function partition -----*)

Definition partition_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (pivot = (Znth low l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (low <= i)) (PreH8 : (i <= j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH13 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n l1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition partition_safety_wit_3 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n l1 )
|--
  “ False ”
.

Definition partition_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition partition_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_8 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth i l1 0) <= pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_9 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth i l1 0) <= pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_10 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n l1 )
|--
  “ False ”
.

Definition partition_safety_wit_11 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : ((Znth i l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition partition_safety_wit_12 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth i l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition partition_safety_wit_13 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth i l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_entail_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)),
  ((( &( "j" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> low)
  **  (IntArray.full arr n l )
  **  ((( &( "pivot" ) )) # Int  |-> (Znth low l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  EX (l1: (@list Z))  (pivot: Z)  (i: Z)  (j: Z) ,
  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)),
  TT && emp 
|--
  “ ((@Forall Z) (Z.le ((Znth low l 0))) ((@sublist Z) ((high + 1 )) ((high + 1 )) (l)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((Znth low l 0))) ((@sublist Z) (low) (low) (l)) ) ”
  &&  “ (same_outside_range l l low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (low) ((Znth low l 0)) (l)) ) ”
  &&  emp
).

Definition partition_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)),
  ((@Forall Z) (Z.le ((Znth low l 0))) ((@sublist Z) ((high + 1 )) ((high + 1 )) (l)) )
.

Definition partition_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)),
  ((@Forall Z) (Z.ge ((Znth low l 0))) ((@sublist Z) (low) (low) (l)) )
.

Definition partition_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)),
  (same_outside_range l l low high )
.

Definition partition_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)),
  (Permutation l ((@replace_Znth Z) (low) ((Znth low l 0)) (l)) )
.

Definition partition_entail_wit_2 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (pivot = (Znth low l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (low <= i)) (PreH8 : (i <= j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH13 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i_2) (pivot_2) (l1_2)) ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) (i_2) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot_2)) ((@sublist Z) ((j_2 + 1 )) ((high + 1 )) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
.

Definition partition_entail_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j - 1 ))
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i_2) (pivot_2) (l1_2)) ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) (i_2) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot_2)) ((@sublist Z) ((j_2 + 1 )) ((high + 1 )) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : ((Znth j l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) (((j - 1 ) + 1 )) ((high + 1 )) (l1)) ) ”
  &&  emp
).

Definition partition_entail_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : ((Znth j l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((@Forall Z) (Z.le (pivot)) ((@sublist Z) (((j - 1 ) + 1 )) ((high + 1 )) (l1)) )
.

Definition partition_entail_wit_4 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j_2) (pivot_2) (l1_2)) ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) (i_2) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot_2)) ((@sublist Z) ((j_2 + 1 )) ((high + 1 )) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (pivot) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) ) ”
  &&  emp
).

Definition partition_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) )
.

Definition partition_entail_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) )
.

Definition partition_entail_wit_4_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)) low high )
.

Definition partition_entail_wit_4_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (Permutation l ((@replace_Znth Z) (j) (pivot) (((@replace_Znth Z) (i) ((Znth j l1 0)) (l1)))) )
.

Definition partition_entail_wit_5 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth i l1 0) <= pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j_2) (pivot_2) (l1_2)) ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) (i_2) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot_2)) ((@sublist Z) ((j_2 + 1 )) ((high + 1 )) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : ((Znth i l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) ) ”
  &&  emp
).

Definition partition_entail_wit_5_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : ((Znth i l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )
.

Definition partition_entail_wit_6 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth i l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)) )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j - 1 ))
|--
  EX (l1_2: (@list Z))  (pivot_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (pivot_2 = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i_2) ”
  &&  “ (i_2 <= j_2) ”
  &&  “ (j_2 <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i_2) (pivot_2) (l1_2)) ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot_2)) ((@sublist Z) (low) (i_2) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot_2)) ((@sublist Z) ((j_2 + 1 )) ((high + 1 )) (l1_2)) ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 0) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) (((j - 1 ) + 1 )) ((high + 1 )) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) ) ”
  &&  emp
).

Definition partition_entail_wit_6_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 0) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((@Forall Z) (Z.le (pivot)) ((@sublist Z) (((j - 1 ) + 1 )) ((high + 1 )) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) )
.

Definition partition_entail_wit_6_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 0) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) )
.

Definition partition_entail_wit_6_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 0) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)) low high )
.

Definition partition_entail_wit_6_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 0) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH15 : (same_outside_range l l1 low high )) (PreH16 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH17 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (Permutation l ((@replace_Znth Z) (i) (pivot) (((@replace_Znth Z) (j) ((Znth i l1 0)) (l1)))) )
.

Definition partition_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (i) (pivot) (l1)) )
|--
  EX (l1_2: (@list Z)) ,
  “ (low <= i) ”
  &&  “ (i <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ (partitioned_at l1_2 low high i ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Z) (i) (pivot) (l1)) low high i ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (i) (pivot) (l1)) low high ) ”
  &&  emp
).

Definition partition_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (partitioned_at ((@replace_Znth Z) (i) (pivot) (l1)) low high i )
.

Definition partition_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (i) (pivot) (l1)) low high )
.

Definition partition_return_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n ((@replace_Znth Z) (i) (pivot) (l1)) )
|--
  EX (l1_2: (@list Z)) ,
  “ (low <= i) ”
  &&  “ (i <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ (partitioned_at l1_2 low high i ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Z) (i) (pivot) (l1)) low high i ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (i) (pivot) (l1)) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) ) ”
  &&  emp
).

Definition partition_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (partitioned_at ((@replace_Znth Z) (i) (pivot) (l1)) low high i )
.

Definition partition_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (i) (pivot) (l1)) low high )
.

Definition partition_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )
.

Definition partition_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (((arr + (low * sizeof(INT)))) # Int  |-> (Znth low l 0))
  **  (IntArray.missing_i arr low 0 n l )
.

Definition partition_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (pivot = (Znth low l 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (low <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH14 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i < j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l1 0))
  **  (IntArray.missing_i arr j 0 n l1 )
.

Definition partition_partial_solve_wit_3 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i < j) ”
  &&  “ ((Znth j l1 0) <= pivot) ”
  &&  “ (i < j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l1 0))
  **  (IntArray.missing_i arr j 0 n l1 )
.

Definition partition_partial_solve_wit_4 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth j l1 0) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i < j) ”
  &&  “ ((Znth j l1 0) <= pivot) ”
  &&  “ (i < j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr i 0 n l1 )
.

Definition partition_partial_solve_wit_5 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : (pivot = (Znth low l 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (low <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH14 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i < j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i arr i 0 n l1 )
.

Definition partition_partial_solve_wit_6 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth i l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i < j) ”
  &&  “ ((Znth i l1 0) > pivot) ”
  &&  “ (i < j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i arr i 0 n l1 )
.

Definition partition_partial_solve_wit_7 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i < j)) (PreH2 : ((Znth i l1 0) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH14 : (same_outside_range l l1 low high )) (PreH15 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH16 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i < j) ”
  &&  “ ((Znth i l1 0) > pivot) ”
  &&  “ (i < j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr j 0 n l1 )
.

Definition partition_partial_solve_wit_8 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i >= j) ”
  &&  “ (i >= j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (i) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr i 0 n l1 )
.

Definition partition_partial_solve_wit_9 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) )) (PreH13 : (same_outside_range l l1 low high )) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) )) (PreH15 : ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) )),
  (IntArray.full arr n l1 )
|--
  “ (i >= j) ”
  &&  “ (i >= j) ”
  &&  “ (pivot = (Znth low l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (low <= i) ”
  &&  “ (i <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (pivot) (l1)) ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (i) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.le (pivot)) ((@sublist Z) ((j + 1 )) ((high + 1 )) (l1)) ) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr i 0 n l1 )
.

(*----- Function quicksort_range -----*)

Definition quicksort_range_safety_wit_1 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (left <= retval)) (PreH2 : (retval <= right)) (PreH3 : (Permutation l l1 )) (PreH4 : (same_outside_range l l1 left right )) (PreH5 : (partitioned_at l1 left right retval )) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition quicksort_range_safety_wit_2 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (left <= retval)) (PreH2 : (retval <= right)) (PreH3 : (Permutation l l1 )) (PreH4 : (same_outside_range l l1 left right )) (PreH5 : (partitioned_at l1 left right retval )) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)) (PreH8 : (0 <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_3 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > (left + 1 ))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_range_safety_wit_4 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > (left + 1 ))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_5 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval <= (left + 1 ))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((right - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - 1 )) ”
.

Definition quicksort_range_safety_wit_6 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH3 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH4 : (retval > (left + 1 ))) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1 )) (PreH8 : (same_outside_range l l1 left right )) (PreH9 : (partitioned_at l1 left right retval )) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (0 <= left)) (PreH13 : (left <= right)) (PreH14 : (right < n)),
  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((right - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right - 1 )) ”
.

Definition quicksort_range_safety_wit_7 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH3 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH4 : (retval > (left + 1 ))) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1 )) (PreH8 : (same_outside_range l l1 left right )) (PreH9 : (partitioned_at l1 left right retval )) (PreH10 : (0 <= n)) (PreH11 : (n <= 50000)) (PreH12 : (0 <= left)) (PreH13 : (left <= right)) (PreH14 : (right < n)),
  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_8 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval <= (left + 1 ))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_9 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < (right - 1 ))) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > (left + 1 ))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_range_safety_wit_10 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < (right - 1 ))) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > (left + 1 ))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_11 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < (right - 1 ))) (PreH2 : (retval <= (left + 1 ))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_range_safety_wit_12 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < (right - 1 ))) (PreH2 : (retval <= (left + 1 ))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_return_wit_1 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < (right - 1 ))) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > (left + 1 ))) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (0 <= n)) (PreH15 : (n <= 50000)) (PreH16 : (0 <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)),
  (IntArray.full arr n l1_3 )
|--
  EX (l1_4: (@list Z)) ,
  “ (Permutation l l1_4 ) ”
  &&  “ (same_outside_range l l1_4 left right ) ”
  &&  “ (range_nondecreasing l1_4 left right ) ”
  &&  (IntArray.full arr n l1_4 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > (left + 1 ))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_3 left right ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (Permutation l l1_3 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > (left + 1 ))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)),
  (range_nondecreasing l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > (left + 1 ))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)),
  (same_outside_range l l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3 )) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (Permutation l1 l1_2 )) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH8 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH9 : (retval > (left + 1 ))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (0 <= n)) (PreH16 : (n <= 50000)) (PreH17 : (0 <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)),
  (Permutation l l1_3 )
.

Definition quicksort_range_return_wit_2 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < (right - 1 ))) (PreH5 : (retval <= (left + 1 ))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (retval <= (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (retval <= (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (retval <= (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH4 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH5 : (retval < (right - 1 ))) (PreH6 : (retval <= (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_3 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= (right - 1 ))) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > (left + 1 ))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= (right - 1 ))) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= (right - 1 ))) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= (right - 1 ))) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (retval >= (right - 1 ))) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH5 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH6 : (retval > (left + 1 ))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 left right )) (PreH11 : (partitioned_at l1 left right retval )) (PreH12 : (0 <= n)) (PreH13 : (n <= 50000)) (PreH14 : (0 <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_4 :=
(
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval >= (right - 1 ))) (PreH2 : (retval <= (left + 1 ))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (range_nondecreasing l1_2 left right ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (retval >= (right - 1 ))) (PreH3 : (retval <= (left + 1 ))) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1 )) (PreH7 : (same_outside_range l l1 left right )) (PreH8 : (partitioned_at l1 left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right < n)),
  TT && emp 
|--
  “ (range_nondecreasing l1 left right ) ”
  &&  emp
).

Definition quicksort_range_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (retval >= (right - 1 ))) (PreH3 : (retval <= (left + 1 ))) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1 )) (PreH7 : (same_outside_range l l1 left right )) (PreH8 : (partitioned_at l1 left right retval )) (PreH9 : (0 <= n)) (PreH10 : (n <= 50000)) (PreH11 : (0 <= left)) (PreH12 : (left <= right)) (PreH13 : (right < n)),
  (range_nondecreasing l1 left right )
.

Definition quicksort_range_partial_solve_wit_1 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= left)) (PreH4 : (left <= right)) (PreH5 : (right < n)),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )
.

Definition quicksort_range_partial_solve_wit_2 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > (left + 1 ))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (0 <= n)) (PreH8 : (n <= 50000)) (PreH9 : (0 <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (retval > (left + 1 )) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1 )
.

Definition quicksort_range_partial_solve_wit_3 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < (right - 1 ))) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > (left + 1 ))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (0 <= n)) (PreH12 : (n <= 50000)) (PreH13 : (0 <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((retval + 1 ) <= right) ”
  &&  “ (right < n) ”
  &&  “ (retval < (right - 1 )) ”
  &&  “ (Permutation l1 l1_2 ) ”
  &&  “ (same_outside_range l1 l1_2 left (retval - 1 ) ) ”
  &&  “ (range_nondecreasing l1_2 left (retval - 1 ) ) ”
  &&  “ (retval > (left + 1 )) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1_2 )
.

Definition quicksort_range_partial_solve_wit_4 :=
forall (l: (@list Z)) (n: Z) (arr: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < (right - 1 ))) (PreH2 : (retval <= (left + 1 ))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (0 <= n)) (PreH9 : (n <= 50000)) (PreH10 : (0 <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)),
  (IntArray.full arr n l1 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((retval + 1 ) <= right) ”
  &&  “ (right < n) ”
  &&  “ (retval < (right - 1 )) ”
  &&  “ (retval <= (left + 1 )) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1 )
.

(*----- Function quicksort -----*)

Definition quicksort_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition quicksort_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (l1: (@list Z))  (PreH1 : (Permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH4 : (n > 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (Permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (Permutation l l1 )) (PreH3 : (same_outside_range l l1 0 (n - 1 ) )) (PreH4 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH5 : (n > 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)),
  TT && emp 
|--
  “ (increasing l1 ) ”
  &&  emp
).

Definition quicksort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (Permutation l l1 )) (PreH3 : (same_outside_range l l1 0 (n - 1 ) )) (PreH4 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH5 : (n > 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 50000)),
  (increasing l1 )
.

Definition quicksort_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (n <= 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)),
  TT && emp 
|--
  “ (increasing l ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition quicksort_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (n <= 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)),
  (increasing l )
.

Definition quicksort_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z)  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (n <= 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)),
  (Permutation l l )
.

Definition quicksort_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  (IntArray.full arr n l )
|--
  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
.

Module Type VC_Correct.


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
Axiom proof_of_partition_safety_wit_13 : partition_safety_wit_13.
Axiom proof_of_partition_entail_wit_1 : partition_entail_wit_1.
Axiom proof_of_partition_entail_wit_2 : partition_entail_wit_2.
Axiom proof_of_partition_entail_wit_3 : partition_entail_wit_3.
Axiom proof_of_partition_entail_wit_4 : partition_entail_wit_4.
Axiom proof_of_partition_entail_wit_5 : partition_entail_wit_5.
Axiom proof_of_partition_entail_wit_6 : partition_entail_wit_6.
Axiom proof_of_partition_return_wit_1 : partition_return_wit_1.
Axiom proof_of_partition_return_wit_2 : partition_return_wit_2.
Axiom proof_of_partition_partial_solve_wit_1 : partition_partial_solve_wit_1.
Axiom proof_of_partition_partial_solve_wit_2 : partition_partial_solve_wit_2.
Axiom proof_of_partition_partial_solve_wit_3 : partition_partial_solve_wit_3.
Axiom proof_of_partition_partial_solve_wit_4 : partition_partial_solve_wit_4.
Axiom proof_of_partition_partial_solve_wit_5 : partition_partial_solve_wit_5.
Axiom proof_of_partition_partial_solve_wit_6 : partition_partial_solve_wit_6.
Axiom proof_of_partition_partial_solve_wit_7 : partition_partial_solve_wit_7.
Axiom proof_of_partition_partial_solve_wit_8 : partition_partial_solve_wit_8.
Axiom proof_of_partition_partial_solve_wit_9 : partition_partial_solve_wit_9.
Axiom proof_of_quicksort_range_safety_wit_1 : quicksort_range_safety_wit_1.
Axiom proof_of_quicksort_range_safety_wit_2 : quicksort_range_safety_wit_2.
Axiom proof_of_quicksort_range_safety_wit_3 : quicksort_range_safety_wit_3.
Axiom proof_of_quicksort_range_safety_wit_4 : quicksort_range_safety_wit_4.
Axiom proof_of_quicksort_range_safety_wit_5 : quicksort_range_safety_wit_5.
Axiom proof_of_quicksort_range_safety_wit_6 : quicksort_range_safety_wit_6.
Axiom proof_of_quicksort_range_safety_wit_7 : quicksort_range_safety_wit_7.
Axiom proof_of_quicksort_range_safety_wit_8 : quicksort_range_safety_wit_8.
Axiom proof_of_quicksort_range_safety_wit_9 : quicksort_range_safety_wit_9.
Axiom proof_of_quicksort_range_safety_wit_10 : quicksort_range_safety_wit_10.
Axiom proof_of_quicksort_range_safety_wit_11 : quicksort_range_safety_wit_11.
Axiom proof_of_quicksort_range_safety_wit_12 : quicksort_range_safety_wit_12.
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
Axiom proof_of_quicksort_safety_wit_4 : quicksort_safety_wit_4.
Axiom proof_of_quicksort_return_wit_1 : quicksort_return_wit_1.
Axiom proof_of_quicksort_return_wit_2 : quicksort_return_wit_2.
Axiom proof_of_quicksort_partial_solve_wit_1 : quicksort_partial_solve_wit_1.

End VC_Correct.
