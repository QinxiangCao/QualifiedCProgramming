From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_lib.
Local Open Scope sac.

Module Specs.
Module query_forward.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (map_l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as map), ((_ as map_size), (_ as target))) =>
  (“ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  (IntArray.full map map_size map_l )))
  (fun '((_ as map), ((_ as map_size), (_ as target))) retval =>
  (“ (query_forward_result map_l target retval ) ”
  &&  (IntArray.full map map_size map_l )))
  F.
End query_forward.
Module discretize.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (src_l: (@list Z)),
HoareFun ([ * i32; i32;  * i32], i32)%ctype
  (fun '((_ as src), ((_ as n), (_ as dest_map))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.undef_full dest_map n )))
  (fun '((_ as src), ((_ as n), (_ as dest_map))) retval =>
  (EX (out_l: (@list Z)) ,
  “ (discretize_result src_l out_l retval ) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n out_l )))
  F.
End discretize.
Module int_array_quicksort.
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
  “ (permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End int_array_quicksort.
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
  “ (permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (sorted_range l1 left right ) ”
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
  &&  “ (permutation l l1 ) ”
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
Module query_forward.
Definition default : Assertion :=
  func_ptr_spec ( &( "query_forward" ) ) Specs.query_forward.default.
End query_forward.
Module discretize.
Definition default : Assertion :=
  func_ptr_spec ( &( "discretize" ) ) Specs.discretize.default.
End discretize.
Module int_array_quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_array_quicksort" ) ) Specs.int_array_quicksort.default.
End int_array_quicksort.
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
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
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ ((Znth high l 0) = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= high) ”
  &&  “ (partition_scan_inv l l1 low high (Znth high l 0) (low - 1 ) low ) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)),
  TT && emp 
|--
  “ (partition_scan_inv l l low high (Znth high l 0) (low - 1 ) low ) ”
  &&  emp
).

Definition partition_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)),
  (partition_scan_inv l l low high (Znth high l 0) (low - 1 ) low )
.

Definition partition_entail_wit_2_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
|--
  EX (l1_2: (@list Z)) ,
  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (partition_scan_inv l l1_2 low high pivot (i + 1 ) (j + 1 ) ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  TT && emp 
|--
  “ (partition_scan_inv l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) low high pivot (i + 1 ) (j + 1 ) ) ”
  &&  emp
).

Definition partition_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  (partition_scan_inv l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) low high pivot (i + 1 ) (j + 1 ) )
.

Definition partition_entail_wit_2_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (partition_scan_inv l l1_2 low high pivot i (j + 1 ) ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  TT && emp 
|--
  “ (partition_scan_inv l l1 low high pivot i (j + 1 ) ) ”
  &&  emp
).

Definition partition_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  (partition_scan_inv l l1 low high pivot i (j + 1 ) )
.

Definition partition_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  (IntArray.full arr n ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
|--
  EX (l1_2: (@list Z)) ,
  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ (partitioned_at l1_2 low high (i + 1 ) ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) low high (i + 1 ) ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) low high ) ”
  &&  “ (permutation l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) ) ”
  &&  emp
).

Definition partition_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  (partitioned_at ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) low high (i + 1 ) )
.

Definition partition_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  (same_outside_range l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) low high )
.

Definition partition_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  (permutation l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j < high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  (IntArray.full arr n l1 )
|--
  “ (j < high) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (partition_scan_inv l l1 low high pivot i j ) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l1 0))
  **  (IntArray.missing_i arr j 0 n l1 )
.

Definition partition_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j )),
  (IntArray.full arr n l1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ ((Znth j l1 0) <= pivot) ”
  &&  “ (j < high) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (partition_scan_inv l l1 low high pivot i j ) ”
  &&  (IntArray.full arr n l1 )
.

Definition partition_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j )),
  (IntArray.full arr n l1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= high) ”
  &&  “ (high < n) ”
  &&  “ (j >= high) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (partition_scan_inv l l1 low high pivot i j ) ”
  &&  (IntArray.full arr n l1 )
.

(*----- Function quicksort_range -----*)

Definition quicksort_range_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (sorted_range l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (sorted_range l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (IntArray.full arr n l1_3 )
|--
  EX (l1_4: (@list Z)) ,
  “ (permutation l l1_4 ) ”
  &&  “ (same_outside_range l l1_4 left right ) ”
  &&  “ (sorted_range l1_4 left right ) ”
  &&  (IntArray.full arr n l1_4 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (sorted_range l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (sorted_range l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  TT && emp 
|--
  “ (sorted_range l1_3 left right ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (permutation l l1_3 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (sorted_range l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (sorted_range l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (sorted_range l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (sorted_range l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (sorted_range l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (same_outside_range l l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (sorted_range l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (sorted_range l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (permutation l l1_3 )
.

Definition quicksort_range_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (sorted_range l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (sorted_range l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (sorted_range l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  TT && emp 
|--
  “ (sorted_range l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (sorted_range l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (sorted_range l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (sorted_range l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (sorted_range l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (permutation l l1_2 )
.

Definition quicksort_range_return_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (sorted_range l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  TT && emp 
|--
  “ (sorted_range l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (sorted_range l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (permutation l l1_2 )
.

Definition quicksort_range_return_wit_4 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (sorted_range l1 left right ) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  TT && emp 
|--
  “ (sorted_range l left right ) ”
  &&  “ (same_outside_range l l left right ) ”
  &&  “ (permutation l l ) ”
  &&  emp
).

Definition quicksort_range_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (sorted_range l left right )
.

Definition quicksort_range_return_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (same_outside_range l l left right )
.

Definition quicksort_range_return_wit_4_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (permutation l l )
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
  (IntArray.full arr n l1 )
|--
  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (permutation l l1 ) ”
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (sorted_range l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (IntArray.full arr n l1_2 )
|--
  “ (0 <= n) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (retval < right) ”
  &&  “ (permutation l1 l1_2 ) ”
  &&  “ (same_outside_range l1 l1_2 left (retval - 1 ) ) ”
  &&  “ (sorted_range l1_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (permutation l l1 ) ”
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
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
  &&  “ (permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l1 )
.

(*----- Function int_array_quicksort -----*)

Definition int_array_quicksort_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition int_array_quicksort_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition int_array_quicksort_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition int_array_quicksort_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (l1: (@list Z))  (PreH1 : (permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (sorted_range l1 0 (n - 1 ) )) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (sorted_range l1 0 (n - 1 ) )) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)),
  TT && emp 
|--
  “ (increasing l1 ) ”
  &&  emp
).

Definition int_array_quicksort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (sorted_range l1 0 (n - 1 ) )) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)),
  (increasing l1 )
.

Definition int_array_quicksort_partial_solve_wit_1 :=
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

(*----- Function discretize -----*)

Definition discretize_safety_wit_1 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  (IntArray.full src n src_l )
  **  (IntArray.undef_full dest_map n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition discretize_safety_wit_2 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full dest_map (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_l))) (((@cons Z) ((Znth i src_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg dest_map (i + 1 ) n )
  **  (IntArray.full src n src_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition discretize_safety_wit_3 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full dest_map (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_l))) (((@cons Z) ((Znth i src_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg dest_map (i + 1 ) n )
  **  (IntArray.full src n src_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition discretize_safety_wit_4 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (l1: (@list Z))  (PreH1 : (permutation src_l l1 )) (PreH2 : (increasing l1 )) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)),
  ((( &( "slow" ) )) # Int  |->_)
  **  (IntArray.full dest_map n l1 )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full src n src_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition discretize_safety_wit_5 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (l1: (@list Z))  (PreH1 : (permutation src_l l1 )) (PreH2 : (increasing l1 )) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)),
  ((( &( "fast" ) )) # Int  |->_)
  **  ((( &( "slow" ) )) # Int  |-> 0)
  **  (IntArray.full dest_map n l1 )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full src n src_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition discretize_safety_wit_6 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> slow)
  **  ((( &( "fast" ) )) # Int  |-> fast)
  **  (IntArray.full src n src_l )
|--
  “ ((slow + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (slow + 1 )) ”
.

Definition discretize_safety_wit_7 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> slow)
  **  ((( &( "fast" ) )) # Int  |-> fast)
  **  (IntArray.full src n src_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition discretize_safety_wit_8 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n ((@replace_Znth Z) ((slow + 1 )) ((Znth fast cur_l 0)) (cur_l)) )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> (slow + 1 ))
  **  ((( &( "fast" ) )) # Int  |-> fast)
  **  (IntArray.full src n src_l )
|--
  “ ((fast + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (fast + 1 )) ”
.

Definition discretize_safety_wit_9 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n ((@replace_Znth Z) ((slow + 1 )) ((Znth fast cur_l 0)) (cur_l)) )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> (slow + 1 ))
  **  ((( &( "fast" ) )) # Int  |-> fast)
  **  (IntArray.full src n src_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition discretize_safety_wit_10 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) = (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> slow)
  **  ((( &( "fast" ) )) # Int  |-> fast)
  **  (IntArray.full src n src_l )
|--
  “ ((fast + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (fast + 1 )) ”
.

Definition discretize_safety_wit_11 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) = (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> slow)
  **  ((( &( "fast" ) )) # Int  |-> fast)
  **  (IntArray.full src n src_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition discretize_safety_wit_12 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> slow)
  **  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l )
|--
  “ ((slow + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (slow + 1 )) ”
.

Definition discretize_safety_wit_13 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "dest_map" ) )) # Ptr  |-> dest_map)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "slow" ) )) # Int  |-> slow)
  **  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition discretize_entail_wit_1 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  (IntArray.full src n src_l )
  **  (IntArray.undef_full dest_map n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map 0 ((@sublist Z) (0) (0) (src_l)) )
  **  (IntArray.undef_seg dest_map 0 n )
) \/
(
forall (src_l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (src_l)) = (@nil Z)) ”
  &&  emp
).

Definition discretize_entail_wit_1_split_goal_1 :=
forall (src_l: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  (((@sublist Z) (0) (0) (src_l)) = (@nil Z))
.

Definition discretize_entail_wit_2 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full dest_map (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_l))) (((@cons Z) ((Znth i src_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg dest_map (i + 1 ) n )
  **  (IntArray.full src n src_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (src_l)) )
  **  (IntArray.undef_seg dest_map (i + 1 ) n )
) \/
(
forall (src_l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (src_l))) (((@cons Z) ((Znth i src_l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (src_l))) ”
  &&  emp
).

Definition discretize_entail_wit_2_split_goal_1 :=
forall (src_l: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (((@app Z) (((@sublist Z) (0) (i) (src_l))) (((@cons Z) ((Znth i src_l 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (src_l)))
.

Definition discretize_entail_wit_3 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full src n src_l )
  **  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
  **  (IntArray.undef_seg dest_map i n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n src_l )
) \/
(
forall (src_l: (@list Z)) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
|--
  (IntArray.full dest_map n src_l )
).

Definition discretize_entail_wit_3_split_goal_spatial :=
forall (src_l: (@list Z)) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
|--
  (IntArray.full dest_map n src_l )
.

Definition discretize_entail_wit_4 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (l1: (@list Z))  (PreH1 : (permutation src_l l1 )) (PreH2 : (increasing l1 )) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)),
  (IntArray.full dest_map n l1 )
  **  (IntArray.full src n src_l )
|--
  EX (sorted_l: (@list Z))  (cur_l: (@list Z)) ,
  “ (n <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l cur_l 0 1 ) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l )
) \/
(
forall (src_l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (permutation src_l l1 )) (PreH2 : (increasing l1 )) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)),
  TT && emp 
|--
  EX (sorted_l: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (dedup_scan_inv src_l sorted_l l1 0 1 ) ”
  &&  emp
).

Definition discretize_entail_wit_5_1 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n ((@replace_Znth Z) ((slow + 1 )) ((Znth fast cur_l 0)) (cur_l)) )
  **  (IntArray.full src n src_l )
|--
  EX (sorted_l_2: (@list Z))  (cur_l_2: (@list Z)) ,
  “ (n <= 50000) ”
  &&  “ (0 <= (slow + 1 )) ”
  &&  “ ((slow + 1 ) < (fast + 1 )) ”
  &&  “ (1 <= (fast + 1 )) ”
  &&  “ ((fast + 1 ) <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l_2 cur_l_2 (slow + 1 ) (fast + 1 ) ) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l_2 )
) \/
(
forall (src_l: (@list Z)) (n: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  TT && emp 
|--
  EX (sorted_l_2: (@list Z)) ,
  “ (0 <= (slow + 1 )) ”
  &&  “ ((slow + 1 ) < (fast + 1 )) ”
  &&  “ (1 <= (fast + 1 )) ”
  &&  “ ((fast + 1 ) <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l_2 ((@replace_Znth Z) ((slow + 1 )) ((Znth fast cur_l 0)) (cur_l)) (slow + 1 ) (fast + 1 ) ) ”
  &&  emp
).

Definition discretize_entail_wit_5_2 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) = (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  (IntArray.full src n src_l )
|--
  EX (sorted_l_2: (@list Z))  (cur_l_2: (@list Z)) ,
  “ (n <= 50000) ”
  &&  “ (0 <= slow) ”
  &&  “ (slow < (fast + 1 )) ”
  &&  “ (1 <= (fast + 1 )) ”
  &&  “ ((fast + 1 ) <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l_2 cur_l_2 slow (fast + 1 ) ) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l_2 )
) \/
(
forall (src_l: (@list Z)) (n: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) = (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  TT && emp 
|--
  EX (sorted_l_2: (@list Z)) ,
  “ (slow < (fast + 1 )) ”
  &&  “ (1 <= (fast + 1 )) ”
  &&  “ ((fast + 1 ) <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l_2 cur_l slow (fast + 1 ) ) ”
  &&  emp
).

Definition discretize_return_wit_1 :=
(
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l )
|--
  EX (out_l: (@list Z)) ,
  “ (discretize_result src_l out_l (slow + 1 ) ) ”
  &&  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n out_l )
) \/
(
forall (src_l: (@list Z)) (n: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  TT && emp 
|--
  “ (discretize_result src_l cur_l (slow + 1 ) ) ”
  &&  emp
).

Definition discretize_return_wit_1_split_goal_1 :=
forall (src_l: (@list Z)) (n: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (discretize_result src_l cur_l (slow + 1 ) )
.

Definition discretize_partial_solve_wit_1 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full src n src_l )
  **  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
  **  (IntArray.undef_seg dest_map i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((src + (i * sizeof(INT)))) # Int  |-> (Znth i src_l 0))
  **  (IntArray.missing_i src i 0 n src_l )
  **  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
  **  (IntArray.undef_seg dest_map i n )
.

Definition discretize_partial_solve_wit_2 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)),
  (IntArray.full src n src_l )
  **  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
  **  (IntArray.undef_seg dest_map i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((dest_map + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg dest_map (i + 1 ) n )
  **  (IntArray.full src n src_l )
  **  (IntArray.full dest_map i ((@sublist Z) (0) (i) (src_l)) )
.

Definition discretize_partial_solve_wit_3 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)),
  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n src_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full dest_map n src_l )
  **  (IntArray.full src n src_l )
.

Definition discretize_partial_solve_wit_4 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast < n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full src n src_l )
  **  (IntArray.full dest_map n cur_l )
|--
  “ (fast < n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= slow) ”
  &&  “ (slow < fast) ”
  &&  “ (1 <= fast) ”
  &&  “ (fast <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l cur_l slow fast ) ”
  &&  (((dest_map + (fast * sizeof(INT)))) # Int  |-> (Znth fast cur_l 0))
  **  (IntArray.missing_i dest_map fast 0 n cur_l )
  **  (IntArray.full src n src_l )
.

Definition discretize_partial_solve_wit_5 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : (fast < n)) (PreH2 : (n <= 50000)) (PreH3 : (0 <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  (IntArray.full src n src_l )
|--
  “ (fast < n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= slow) ”
  &&  “ (slow < fast) ”
  &&  “ (1 <= fast) ”
  &&  “ (fast <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l cur_l slow fast ) ”
  &&  (((dest_map + (slow * sizeof(INT)))) # Int  |-> (Znth slow cur_l 0))
  **  (IntArray.missing_i dest_map slow 0 n cur_l )
  **  (IntArray.full src n src_l )
.

Definition discretize_partial_solve_wit_6 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  (IntArray.full src n src_l )
|--
  “ ((Znth fast cur_l 0) <> (Znth slow cur_l 0)) ”
  &&  “ (fast < n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= slow) ”
  &&  “ (slow < fast) ”
  &&  “ (1 <= fast) ”
  &&  “ (fast <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l cur_l slow fast ) ”
  &&  (((dest_map + (fast * sizeof(INT)))) # Int  |-> (Znth fast cur_l 0))
  **  (IntArray.missing_i dest_map fast 0 n cur_l )
  **  (IntArray.full src n src_l )
.

Definition discretize_partial_solve_wit_7 :=
forall (src_l: (@list Z)) (src: Z) (n: Z) (dest_map: Z) (sorted_l: (@list Z)) (cur_l: (@list Z)) (slow: Z) (fast: Z)  (PreH1 : ((Znth fast cur_l 0) <> (Znth slow cur_l 0))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : (0 <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast )),
  (IntArray.full dest_map n cur_l )
  **  (IntArray.full src n src_l )
|--
  “ ((Znth fast cur_l 0) <> (Znth slow cur_l 0)) ”
  &&  “ (fast < n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= slow) ”
  &&  “ (slow < fast) ”
  &&  “ (1 <= fast) ”
  &&  “ (fast <= n) ”
  &&  “ (dedup_scan_inv src_l sorted_l cur_l slow fast ) ”
  &&  (((dest_map + ((slow + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dest_map (slow + 1 ) 0 n cur_l )
  **  (IntArray.full src n src_l )
.

(*----- Function query_forward -----*)

Definition query_forward_safety_wit_1 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  ((( &( "low" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full map map_size map_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition query_forward_safety_wit_2 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full map map_size map_l )
|--
  “ ((map_size - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (map_size - 1 )) ”
) \/
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full map map_size map_l )
|--
  “ ((map_size - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (map_size - 1 )) ”
).

Definition query_forward_safety_wit_2_split_goal_1 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full map map_size map_l )
|--
  “ ((map_size - 1 ) <= INT_MAX) ”
.

Definition query_forward_safety_wit_2_split_goal_2 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full map map_size map_l )
|--
  “ ((INT_MIN) <= (map_size - 1 )) ”
.

Definition query_forward_safety_wit_3 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> 0)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  (IntArray.full map map_size map_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_forward_safety_wit_4 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low + ((high - low ) ÷ 2 ) )) ”
) \/
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low + ((high - low ) ÷ 2 ) )) ”
).

Definition query_forward_safety_wit_4_split_goal_1 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition query_forward_safety_wit_4_split_goal_2 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ ((INT_MIN) <= (low + ((high - low ) ÷ 2 ) )) ”
.

Definition query_forward_safety_wit_5 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ (((high - low ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition query_forward_safety_wit_6 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ ((high - low ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (high - low )) ”
.

Definition query_forward_safety_wit_7 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition query_forward_safety_wit_8 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) < target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((mid + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mid + 1 )) ”
.

Definition query_forward_safety_wit_9 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) < target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_forward_safety_wit_10 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) >= target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ ((mid - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mid - 1 )) ”
.

Definition query_forward_safety_wit_11 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) >= target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
  **  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "mid" ) )) # Int  |-> mid)
  **  ((( &( "high" ) )) # Int  |-> high)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_forward_safety_wit_12 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition query_forward_safety_wit_13 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((( &( "map" ) )) # Ptr  |-> map)
  **  ((( &( "map_size" ) )) # Int  |-> map_size)
  **  ((( &( "target" ) )) # Int  |-> target)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full map map_size map_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition query_forward_entail_wit_1 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  (IntArray.full map map_size map_l )
|--
  “ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((map_size - 1 ) + 1 )) ”
  &&  “ ((map_size - 1 ) < map_size) ”
  &&  “ (query_forward_search_inv map_l map_size target 0 (map_size - 1 ) ) ”
  &&  (IntArray.full map map_size map_l )
) \/
(
forall (map_l: (@list Z)) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  TT && emp 
|--
  “ (query_forward_search_inv map_l map_size target 0 (map_size - 1 ) ) ”
  &&  “ (0 <= ((map_size - 1 ) + 1 )) ”
  &&  emp
).

Definition query_forward_entail_wit_1_split_goal_1 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  (query_forward_search_inv map_l map_size target 0 (map_size - 1 ) )
.

Definition query_forward_entail_wit_1_split_goal_2 :=
forall (map_l: (@list Z)) (map_size: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )),
  (0 <= ((map_size - 1 ) + 1 ))
.

Definition query_forward_entail_wit_2 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= (low + ((high - low ) ÷ 2 ) )) ”
  &&  “ ((low + ((high - low ) ÷ 2 ) ) <= high) ”
  &&  “ (high < map_size) ”
  &&  “ (query_forward_search_inv map_l map_size target low high ) ”
  &&  (IntArray.full map map_size map_l )
) \/
(
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  TT && emp 
|--
  “ ((low + ((high - low ) ÷ 2 ) ) <= high) ”
  &&  “ (low <= (low + ((high - low ) ÷ 2 ) )) ”
  &&  emp
).

Definition query_forward_entail_wit_2_split_goal_1 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  ((low + ((high - low ) ÷ 2 ) ) <= high)
.

Definition query_forward_entail_wit_2_split_goal_2 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  (low <= (low + ((high - low ) ÷ 2 ) ))
.

Definition query_forward_entail_wit_3_1 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) < target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  “ (0 <= (mid + 1 )) ”
  &&  “ ((mid + 1 ) <= (high + 1 )) ”
  &&  “ (high < map_size) ”
  &&  “ (query_forward_search_inv map_l map_size target (mid + 1 ) high ) ”
  &&  (IntArray.full map map_size map_l )
) \/
(
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) < target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  TT && emp 
|--
  “ (query_forward_search_inv map_l map_size target (mid + 1 ) high ) ”
  &&  emp
).

Definition query_forward_entail_wit_3_1_split_goal_1 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) < target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (query_forward_search_inv map_l map_size target (mid + 1 ) high )
.

Definition query_forward_entail_wit_3_2 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) >= target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= ((mid - 1 ) + 1 )) ”
  &&  “ ((mid - 1 ) < map_size) ”
  &&  “ (query_forward_search_inv map_l map_size target low (mid - 1 ) ) ”
  &&  (IntArray.full map map_size map_l )
) \/
(
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) >= target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  TT && emp 
|--
  “ (query_forward_search_inv map_l map_size target low (mid - 1 ) ) ”
  &&  emp
).

Definition query_forward_entail_wit_3_2_split_goal_1 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) >= target)) (PreH2 : ((Znth mid map_l 0) <> target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l )) (PreH5 : (0 <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high )),
  (query_forward_search_inv map_l map_size target low (mid - 1 ) )
.

Definition query_forward_return_wit_1 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ (query_forward_result map_l target (-1) ) ”
  &&  (IntArray.full map map_size map_l )
) \/
(
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  TT && emp 
|--
  “ (query_forward_result map_l target (-1) ) ”
  &&  emp
).

Definition query_forward_return_wit_1_split_goal_1 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (high: Z)  (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= (high + 1 ))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  (query_forward_result map_l target (-1) )
.

Definition query_forward_return_wit_2 :=
(
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) = target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ (query_forward_result map_l target mid ) ”
  &&  (IntArray.full map map_size map_l )
) \/
(
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) = target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high )),
  TT && emp 
|--
  “ (query_forward_result map_l target mid ) ”
  &&  emp
).

Definition query_forward_return_wit_2_split_goal_1 :=
forall (map_l: (@list Z)) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) = target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high )),
  (query_forward_result map_l target mid )
.

Definition query_forward_partial_solve_wit_1 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l )) (PreH3 : (0 <= low)) (PreH4 : (low <= mid)) (PreH5 : (mid <= high)) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= mid) ”
  &&  “ (mid <= high) ”
  &&  “ (high < map_size) ”
  &&  “ (query_forward_search_inv map_l map_size target low high ) ”
  &&  (((map + (mid * sizeof(INT)))) # Int  |-> (Znth mid map_l 0))
  **  (IntArray.missing_i map mid 0 map_size map_l )
.

Definition query_forward_partial_solve_wit_2 :=
forall (map_l: (@list Z)) (map: Z) (map_size: Z) (target: Z) (low: Z) (mid: Z) (high: Z)  (PreH1 : ((Znth mid map_l 0) <> target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l )) (PreH4 : (0 <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high )),
  (IntArray.full map map_size map_l )
|--
  “ ((Znth mid map_l 0) <> target) ”
  &&  “ (map_size <= 50000) ”
  &&  “ (strict_increasing map_l ) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= mid) ”
  &&  “ (mid <= high) ”
  &&  “ (high < map_size) ”
  &&  “ (query_forward_search_inv map_l map_size target low high ) ”
  &&  (((map + (mid * sizeof(INT)))) # Int  |-> (Znth mid map_l 0))
  **  (IntArray.missing_i map mid 0 map_size map_l )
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
Axiom proof_of_int_array_quicksort_safety_wit_1 : int_array_quicksort_safety_wit_1.
Axiom proof_of_int_array_quicksort_safety_wit_2 : int_array_quicksort_safety_wit_2.
Axiom proof_of_int_array_quicksort_safety_wit_3 : int_array_quicksort_safety_wit_3.
Axiom proof_of_int_array_quicksort_return_wit_1 : int_array_quicksort_return_wit_1.
Axiom proof_of_int_array_quicksort_partial_solve_wit_1 : int_array_quicksort_partial_solve_wit_1.
Axiom proof_of_discretize_safety_wit_1 : discretize_safety_wit_1.
Axiom proof_of_discretize_safety_wit_2 : discretize_safety_wit_2.
Axiom proof_of_discretize_safety_wit_3 : discretize_safety_wit_3.
Axiom proof_of_discretize_safety_wit_4 : discretize_safety_wit_4.
Axiom proof_of_discretize_safety_wit_5 : discretize_safety_wit_5.
Axiom proof_of_discretize_safety_wit_6 : discretize_safety_wit_6.
Axiom proof_of_discretize_safety_wit_7 : discretize_safety_wit_7.
Axiom proof_of_discretize_safety_wit_8 : discretize_safety_wit_8.
Axiom proof_of_discretize_safety_wit_9 : discretize_safety_wit_9.
Axiom proof_of_discretize_safety_wit_10 : discretize_safety_wit_10.
Axiom proof_of_discretize_safety_wit_11 : discretize_safety_wit_11.
Axiom proof_of_discretize_safety_wit_12 : discretize_safety_wit_12.
Axiom proof_of_discretize_safety_wit_13 : discretize_safety_wit_13.
Axiom proof_of_discretize_entail_wit_1 : discretize_entail_wit_1.
Axiom proof_of_discretize_entail_wit_2 : discretize_entail_wit_2.
Axiom proof_of_discretize_entail_wit_3 : discretize_entail_wit_3.
Axiom proof_of_discretize_entail_wit_4 : discretize_entail_wit_4.
Axiom proof_of_discretize_entail_wit_5_1 : discretize_entail_wit_5_1.
Axiom proof_of_discretize_entail_wit_5_2 : discretize_entail_wit_5_2.
Axiom proof_of_discretize_return_wit_1 : discretize_return_wit_1.
Axiom proof_of_discretize_partial_solve_wit_1 : discretize_partial_solve_wit_1.
Axiom proof_of_discretize_partial_solve_wit_2 : discretize_partial_solve_wit_2.
Axiom proof_of_discretize_partial_solve_wit_3 : discretize_partial_solve_wit_3.
Axiom proof_of_discretize_partial_solve_wit_4 : discretize_partial_solve_wit_4.
Axiom proof_of_discretize_partial_solve_wit_5 : discretize_partial_solve_wit_5.
Axiom proof_of_discretize_partial_solve_wit_6 : discretize_partial_solve_wit_6.
Axiom proof_of_discretize_partial_solve_wit_7 : discretize_partial_solve_wit_7.
Axiom proof_of_query_forward_safety_wit_1 : query_forward_safety_wit_1.
Axiom proof_of_query_forward_safety_wit_2 : query_forward_safety_wit_2.
Axiom proof_of_query_forward_safety_wit_3 : query_forward_safety_wit_3.
Axiom proof_of_query_forward_safety_wit_4 : query_forward_safety_wit_4.
Axiom proof_of_query_forward_safety_wit_5 : query_forward_safety_wit_5.
Axiom proof_of_query_forward_safety_wit_6 : query_forward_safety_wit_6.
Axiom proof_of_query_forward_safety_wit_7 : query_forward_safety_wit_7.
Axiom proof_of_query_forward_safety_wit_8 : query_forward_safety_wit_8.
Axiom proof_of_query_forward_safety_wit_9 : query_forward_safety_wit_9.
Axiom proof_of_query_forward_safety_wit_10 : query_forward_safety_wit_10.
Axiom proof_of_query_forward_safety_wit_11 : query_forward_safety_wit_11.
Axiom proof_of_query_forward_safety_wit_12 : query_forward_safety_wit_12.
Axiom proof_of_query_forward_safety_wit_13 : query_forward_safety_wit_13.
Axiom proof_of_query_forward_entail_wit_1 : query_forward_entail_wit_1.
Axiom proof_of_query_forward_entail_wit_2 : query_forward_entail_wit_2.
Axiom proof_of_query_forward_entail_wit_3_1 : query_forward_entail_wit_3_1.
Axiom proof_of_query_forward_entail_wit_3_2 : query_forward_entail_wit_3_2.
Axiom proof_of_query_forward_return_wit_1 : query_forward_return_wit_1.
Axiom proof_of_query_forward_return_wit_2 : query_forward_return_wit_2.
Axiom proof_of_query_forward_partial_solve_wit_1 : query_forward_partial_solve_wit_1.
Axiom proof_of_query_forward_partial_solve_wit_2 : query_forward_partial_solve_wit_2.

End VC_Correct.
